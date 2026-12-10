#![allow(unused_imports)]

#[cfg(verus_keep_ghost)]
use super::super::arithmetic::power::pow;
use super::super::prelude::*;

verus! {

//////////////////////////////////////
// Define a model of Ptrs and PointsTo
// Notes on mutability:
//
//  - Unique vs shared ownership in Verus is always determined
//    via the PointsTo ghost tracked object.
//
//  - Thus, there is effectively no difference between *mut T and *const T,
//    so we encode both of these in the same way.
//    (In VIR, we distinguish these via a decoration.)
//    Thus we can cast freely between them both in spec and exec code.
//
//  - This is consistent with Rust's operational semantics;
//    casting between *mut T and *const T has no operational meaning.
//
//  - When creating a pointer from a reference, the mutability
//    of the pointer *does* have an effect because it determines
//    what kind of "tag" the pointer gets, i.e., whether that
//    tag is readonly or not. In our model here, this tag is folded
//    into the provenance.
//
//////////////////////////////////////
/// The identifier of the `Allocator` instance used to allocate memory.
#[cfg_attr(verus_verify_core, verus::trusted)]
pub type AllocId = int;

/// The `AllocId` of allocations made by the global allocator.
#[cfg_attr(verus_verify_core, verus::trusted)]
pub uninterp spec fn global_alloc_id() -> AllocId;

/// An allocation has a start address, length, and alignment.
/// Since the `Allocator` trait permits allocations that are larger than the originally-requested size,
/// we also keep track of this.
/// Similarly, we track an `Allocator` instance identifier to ensure that allocations
/// are deallocated with the same instance used to allocate them,
/// as per the `Allocator::deallocate` spec.
#[cfg_attr(verus_verify_core, verus::trusted)]
pub ghost struct AllocationData {
    /// The starting address of the allocation.
    pub start_addr: usize,
    /// The length of the allocation in bytes.
    pub alloc_len: nat,
    /// The alignment of the allocation. Must be a power of 2 bounded by `isize::MAX + 1`.
    pub alignment: nat,
    /// The originally requested allocation size.
    pub orig_size: nat,
    /// The ID of the `Allocator` instance used to allocate this memory.
    pub alloc_id: AllocId,
}

/// The tag a pointer carries in an aliasing model such as Stacked Borrows or Tree Borrows.
/// Reborrowing a reference, or casting it to a raw pointer, can give the result a fresh tag.
#[cfg_attr(verus_verify_core, verus::trusted)]
#[verifier::external_body]
pub ghost struct Tag {}

/// A pointer's provenance consists of its allocation (the spatial part)
/// and its tag, if it is not none.
#[cfg_attr(verus_verify_core, verus::trusted)]
#[verifier::external_body]
pub ghost struct ProvenanceData {}

impl ProvenanceData {
    /// The spatial provenance data which defines its allocation.
    #[cfg_attr(verus_verify_core, verus::trusted)]
    pub uninterp spec fn spatial_data(&self) -> AllocationData;

    /// The tag of this provenance, which tracks reborrows.
    #[cfg_attr(verus_verify_core, verus::trusted)]
    pub uninterp spec fn tag(&self) -> Tag;

    /// The starting address of the pointer's allocation.
    #[cfg_attr(verus_verify_core, verus::trusted)]
    pub open spec fn start_addr(&self) -> usize {
        self.spatial_data().start_addr
    }

    /// The length of the pointer's allocation in bytes.
    #[cfg_attr(verus_verify_core, verus::trusted)]
    pub open spec fn alloc_len(&self) -> nat {
        self.spatial_data().alloc_len
    }

    /// The alignment of the pointer's allocation. Must be a power of 2 bounded by `isize::MAX + 1`.
    #[cfg_attr(verus_verify_core, verus::trusted)]
    pub open spec fn alignment(&self) -> nat {
        self.spatial_data().alignment
    }

    /// The originally requested allocation size.
    #[cfg_attr(verus_verify_core, verus::trusted)]
    pub open spec fn orig_size(&self) -> nat {
        self.spatial_data().orig_size
    }

    /// The ID of the `Allocator` instance used to allocate this memory.
    #[cfg_attr(verus_verify_core, verus::trusted)]
    pub open spec fn alloc_id(&self) -> AllocId {
        self.spatial_data().alloc_id
    }
}

/// Two provenances are equal up to their tags:
/// either both are `None`, or both are `Some` with the same allocation.
#[cfg_attr(verus_verify_core, verus::trusted)]
pub open spec fn provenance_eq_up_to_tag(p: Provenance, q: Provenance) -> bool {
    match (p, q) {
        (Some(p), Some(q)) => p.spatial_data() == q.spatial_data(),
        (None, None) => true,
        _ => false,
    }
}

/// Provenance
///
/// A full model of provenance is given by formalisms such as "Stacked Borrows"
/// or "Tree Borrows."
///
/// None of these models are finalized, nor has Rust committed to them.
/// Rust's recent [RFC on provenance](https://rust-lang.github.io/rfcs/3559-rust-has-provenance.html)
/// simply details that there *is* some concept of provenance.
/// MiniRust currently declares a pointer has an `Option<Provenance>`
///
/// Likewise, our model here defines `Provenance` as an `Option<ProvenanceData>`,
/// which is `Some` if there is an actual allocation, and `None` otherwise.
/// If it is `Some`, it has all of the elements defined in `ProvenanceData`,
/// and the properties in `provenace_properties` will hold.
///
/// This is axiomatized at the Verus level and proven to be upheld by trusted specs and axioms
/// (e.g., they are guaranteed by the allocate spec and upheld by various transformations).
///
/// More reading for reference:
/// * [https://doc.rust-lang.org/std/ptr/](https://doc.rust-lang.org/std/ptr/)
/// * [https://github.com/minirust/minirust/tree/master](https://github.com/minirust/minirust/tree/master)
#[cfg_attr(verus_verify_core, verus::trusted)]
pub type Provenance = Option<ProvenanceData>;

/// Defines properties of an allocation:
/// - Allocations do not "wrap around" the address space.
///   From: <https://doc.rust-lang.org/std/ptr/index.html#allocation>:
///   For any allocation with `base` address and size `size`, it is guaranteed that
///   `base + size <= usize::MAX` and `size <= isize::MAX`.
/// - `Alignment` invariants hold of `p.alignment()` (since here we have a `nat`).
/// - The start address of an allocation should be aligned to the allocation's alignment,
///    as per the postcondition of `Allocator::allocate`.
/// - Allocations should always start with a non-null address, even zero-sized allocations.
///   `Allocator::allocate` returns a `NonNull` pointer, and documentation here
///   (<https://doc.rust-lang.org/1.88.0/core/alloc/trait.Allocator.html>)
///   implies that returning a null pointer should not happen.
///   Additionally, MiniRust's allocate cannot return a null address.
///   <https://github.com/minirust/minirust/blob/master/spec/mem/basic.md>
/// - The actual size of the allocation is at least as big as the originally requested size
///   (from the documentation for the `Allocator` trait).
/// - If memory was allocated with the `Global` allocator, the actual size is the requested size.
#[cfg_attr(verus_verify_core, verus::trusted)]
pub broadcast axiom fn provenance_properties(p: ProvenanceData)
    ensures
        #![trigger p.spatial_data()]
        p.start_addr() + p.alloc_len() <= usize::MAX,
        p.alloc_len() <= isize::MAX,
        exists|i: nat|
            pow(2, i) == p.alignment() as int && i < isize::BITS && 0 < p.alignment() <= isize::MAX
                + 1,
        p.start_addr() as nat % p.alignment() == 0,
        p.start_addr() != 0,
        p.orig_size() <= p.alloc_len(),
        p.alloc_id() == global_alloc_id() ==> p.alloc_len() == p.orig_size(),
;

/// Specifies that the pointer's address is within the bounds of its provenance.
pub open spec fn ptr_addr_in_bounds<T: ?Sized>(ptr: *mut T) -> bool {
    ptr@.provenance.is_some() ==> {
        &&& ptr@.addr as int >= ptr@.provenance.unwrap().start_addr()
        &&& ptr@.addr <= ptr@.provenance.unwrap().start_addr()
            + ptr@.provenance.unwrap().alloc_len()
    }
}

/// Metadata
///
/// For thin pointers (i.e., when T: Sized), the metadata is `()`.
/// For slices (`[T]`) and `str`, the metadata is `usize`.
/// For `dyn` types (not supported by Verus at the time of writing), this type is also nontrivial.
///
/// See: <https://doc.rust-lang.org/std/ptr/trait.Pointee.html>
#[cfg_attr(verus_verify_core, verus::trusted)]
#[cfg(verus_keep_ghost)]
pub type Metadata<T> = <T as core::ptr::Pointee>::Metadata;

#[cfg(not(verus_keep_ghost))]
pub struct FakeMetadata<T: ?Sized> {
    t: *mut T,
}

#[cfg(not(verus_keep_ghost))]
pub type Metadata<T> = FakeMetadata<T>;

/// A `Metadata<T>` value held in a type that is covariant in `T`.
/// `Metadata<T>` is a projection, so a type containing it is invariant in `T`;
/// a permission stores its pointer metadata as a `CovariantMetadata<T>` instead
/// so that the permission stays covariant in `T`.
#[cfg_attr(verus_verify_core, verus::trusted)]
#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub struct CovariantMetadata<T: ?Sized> {
    phantom: core::marker::PhantomData<T>,
}

impl<T: ?Sized> CovariantMetadata<T> {
    /// The metadata this value holds.
    #[cfg_attr(verus_verify_core, verus::trusted)]
    pub uninterp spec fn metadata(self) -> Metadata<T>;

    /// The value holding the given metadata.
    #[cfg_attr(verus_verify_core, verus::trusted)]
    pub uninterp spec fn from_metadata(metadata: Metadata<T>) -> Self;
}

/// `from_metadata` and `metadata` are inverses.
#[cfg_attr(verus_verify_core, verus::trusted)]
pub broadcast axiom fn axiom_covariant_metadata_from_metadata<T: ?Sized>(metadata: Metadata<T>)
    ensures
        (#[trigger] CovariantMetadata::<T>::from_metadata(metadata)).metadata() == metadata,
;

/// `from_metadata` and `metadata` are inverses, so values with the same metadata are equal.
#[cfg_attr(verus_verify_core, verus::trusted)]
pub broadcast axiom fn axiom_covariant_metadata_eq<T: ?Sized>(m: CovariantMetadata<T>)
    ensures
        CovariantMetadata::<T>::from_metadata(#[trigger] m.metadata()) == m,
;

/// Model of a pointer `*mut T` or `*const T` in Rust's abstract machine.
/// In addition to the address, each pointer has its corresponding provenance and metadata.
///
/// `is_real` marks a pointer to the real address space,
/// as opposed to, say, the pointer of a tracked reference to a made-up value.
/// Only permissions at real pointers give facts about memory addresses.
/// Executable operations that make pointers make real ones,
/// and operations that derive a pointer from another (casts, offsets) keep the flag.
#[cfg_attr(verus_verify_core, verus::trusted)]
#[cfg(verus_keep_ghost)]
pub ghost struct PtrData<T: core::marker::PointeeSized> {
    pub addr: usize,
    pub provenance: Provenance,
    pub metadata: Metadata<T>,
    pub is_real: bool,
}

#[cfg(verus_keep_ghost)]
impl<T: core::marker::PointeeSized> View for *mut T {
    type V = PtrData<T>;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    uninterp spec fn view(&self) -> Self::V;
}

#[cfg(verus_keep_ghost)]
impl<T: core::marker::PointeeSized> View for *const T {
    type V = PtrData<T>;

    #[verifier::inline]
    open spec fn view(&self) -> Self::V {
        (*self as *mut T).view()
    }
}

/////////////////////////////////////////////////////////////
// Inverse functions: Pointers are equivalent to their model
/////////////////////////////////////////////////////////////
/// Constructs a pointer from its underlying model.
#[cfg_attr(verus_verify_core, verus::trusted)]
pub uninterp spec fn ptr_mut_from_data<T: core::marker::PointeeSized>(data: PtrData<T>) -> *mut T;

/// Constructs a tracked pointer from the underlying data. This is safe because the pointer itself does contain store any tracked data.
#[cfg_attr(verus_verify_core, verus::trusted)]
pub axiom fn tracked_ptr_mut_from_data<T: ?Sized>(data: PtrData<T>) -> (tracked out: *mut T)
    ensures
        out == ptr_mut_from_data::<T>(data),
;

/// Constructs a pointer from its underlying model.
/// Since `*mut T` and `*const T` are [semantically the same](https://verus-lang.github.io/verus/verusdoc/vstd/raw_ptr/index.html#pointer-model),
/// we can define this operation in terms of the operation on `*mut T`.
#[cfg_attr(verus_verify_core, verus::trusted)]
#[verifier::inline]
pub open spec fn ptr_from_data<T: core::marker::PointeeSized>(data: PtrData<T>) -> *const T {
    ptr_mut_from_data(data) as *const T
}

/// The view of a pointer constructed from `data: PtrData` should be exactly that data.
#[cfg_attr(verus_verify_core, verus::trusted)]
pub broadcast axiom fn axiom_ptr_mut_from_data<T: ?Sized>(data: PtrData<T>)
    ensures
        (#[trigger] ptr_mut_from_data::<T>(data))@ == data,
;

// Equiv to ptr_mut_from_data, but named differently to avoid trigger issues
// Only use for ptrs_mut_eq
#[cfg_attr(verus_verify_core, verus::trusted)]
#[doc(hidden)]
pub uninterp spec fn view_reverse_for_eq<T: ?Sized>(data: PtrData<T>) -> *mut T;

/// Implies that `a@ == b@ ==> a == b`.
#[cfg_attr(verus_verify_core, verus::trusted)]
pub broadcast axiom fn ptrs_mut_eq<T: ?Sized>(a: *mut T)
    ensures
        view_reverse_for_eq::<T>(#[trigger] a@) == a,
;

// We do the same trick again, but specialized for Sized types. This improves automation.
// Specifically, this makes it easier to prove `a == b` without having to explicitly write
// `a@.metadata == b@.metadata`, since this condition is trivial; both values are always unit.
// (See the test_extensionality_sized test case.)
#[doc(hidden)]
pub closed spec fn view_reverse_for_eq_sized<T>(
    addr: usize,
    provenance: Provenance,
    is_real: bool,
) -> *mut T {
    view_reverse_for_eq(
        PtrData { addr: addr, provenance: provenance, metadata: (), is_real: is_real },
    )
}

/// Implies that `a@ == b@ ==> a == b` for `Sized` types.
pub broadcast proof fn ptrs_mut_eq_sized<T>(a: *mut T)
    ensures
        view_reverse_for_eq_sized::<T>((#[trigger] a@).addr, a@.provenance, a@.is_real) == a,
{
    assert(a@.metadata == ());
    ptrs_mut_eq(a);
}

pub broadcast group group_raw_ptr_axioms {
    axiom_ptr_mut_from_data,
    ptrs_mut_eq,
    ptrs_mut_eq_sized,
    provenance_properties,
    axiom_covariant_metadata_from_metadata,
    axiom_covariant_metadata_eq,
}

} // verus!
