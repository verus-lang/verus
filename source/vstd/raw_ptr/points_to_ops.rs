#![allow(unused_imports)]

use super::super::layout::{self, *};
use super::super::prelude::*;
#[cfg(verus_keep_ghost)]
use super::super::type_representation::*;
use super::abstract_bytes::*;
use super::points_to_model::*;
use super::points_to_structs::*;
use super::ptr_model;
use super::ptr_model::*;
use super::ptr_specs::*;
use crate::vstd::endian::{BasePow2, CompatibleSmallerBaseFor, EndianNat};
#[cfg(verus_keep_ghost)]
use crate::vstd::endian::{to_big_from_digits, to_big_from_digits_single, to_endian_from_digits};
#[cfg(verus_keep_ghost)]
use crate::vstd::modes::tracked_from_spec;

verus! {

broadcast use {
    crate::vstd::raw_ptr::ptr_model::group_raw_ptr_axioms,
    crate::vstd::layout::group_layout_axioms,
    crate::vstd::seq::group_seq_axioms,
};

/// Defines the typed data tracked by a `PointsTo` permission
/// to a single, possibly-valid value of type `Self::A`,
/// along with well-formedness conditions and the conditions that preserve them.
pub trait PTTypedValue: PTPhys {
    /// The (possibly-valid) typed value that this permission tracks.
    #[cfg_attr(verus_verify_core, verus::trusted)]
    spec fn typed_value(self) -> TypedValue<Self::A>;

    /// The abstract bytes of the memory that this permission tracks.
    #[cfg_attr(verus_verify_core, verus::trusted)]
    spec fn bytes(self) -> Seq<AbstractByte>;

    /// Well-formedness: the pointer-level conditions (`wf_basic`),
    /// the alignment requirement for this permission type,
    /// and validity constraints (`valid_value`).
    #[cfg_attr(verus_verify_core, verus::trusted)]
    open spec fn wf(self) -> bool {
        &&& self.wf_basic()
        &&& Self::satisfies_alignment(self.ptr()@.addr)
        &&& self.valid_value()
    }

    /// Validity constraints on the typed value:
    /// if it is valid, the bytes decode to it,
    /// and it satisfies `additional_validity_constraints`.
    #[cfg_attr(verus_verify_core, verus::trusted)]
    open spec fn valid_value(self) -> bool {
        self.typed_value().is_valid() ==> {
            &&& abstract_bytes_decode(self.bytes(), self.typed_value().value_ref())
            &&& Self::additional_validity_constraints(
                self.typed_value().value_ref(),
                self.ptr()@.metadata,
            )
        }
    }

    /// Validity constraints on a valid `value`, beyond its bytes decoding to it,
    /// given the pointer metadata `metadata`.
    /// For a slice, this means the slice has `metadata` elements;
    /// for a `Sized` type, it is always `true`.
    spec fn additional_validity_constraints(value: &Self::A, metadata: Metadata<Self::A>) -> bool;

    /// Whether `addr` satisfies this permission type's alignment requirement:
    /// alignment to `Self::A` for `PointsTo`,
    /// and no requirement (`true`) for `PointsToUnaligned`.
    spec fn satisfies_alignment(addr: usize) -> bool;

    /// Specifies conditions which must hold on the bytes and typed value if the permission is well-formed.
    proof fn bytes_decode(&self)
        requires
            self.wf(),
        ensures
            self.bytes().len() == Self::size(self.ptr()@.metadata),
            self.typed_value().is_valid() ==> {
                &&& abstract_bytes_decode(self.bytes(), self.typed_value().value_ref())
                &&& Self::additional_validity_constraints(
                    self.typed_value().value_ref(),
                    self.ptr()@.metadata,
                )
            },
    ;

    /// A well-formed permission's address satisfies the alignment requirement.
    proof fn satisfies_alignment_of_wf(&self)
        requires
            self.wf(),
        ensures
            Self::satisfies_alignment(self.ptr()@.addr),
    ;

    /// Well-formedness implies the pointer-level well-formedness.
    proof fn lemma_wf_basic(&self)
        requires
            self.wf(),
        ensures
            self.wf_basic(),
    ;

    /// Invariants which must hold between `old` and `new` to preserve well-formedness (see `stays_wf`).
    open spec fn ptrs_len_same_valid_value(old: Self, new: Self) -> bool {
        &&& Self::ptrs_len_same(old, new)
        &&& new.valid_value()
    }

    /// Two well-formed permissions with the same pointer satisfy `ptrs_len_same_valid_value`.
    broadcast proof fn lemma_ptrs_len_same_valid_value(old: Self, new: Self)
        requires
            old.wf(),
            new.wf(),
            new.ptr() == old.ptr(),
        ensures
            #[trigger] Self::ptrs_len_same_valid_value(old, new),
    ;

    /// If `old` is well-formed and `new` satisfies `ptrs_len_same_valid_value`,
    /// then `new` is well-formed.
    proof fn stays_wf(old: Self, new: Self)
        requires
            old.wf(),
            Self::ptrs_len_same_valid_value(old, new),
        ensures
            new.wf(),
    ;
}

/// Defines constructors and conversions
/// for a `PointsTo` permission to a single, possibly-valid value of type `Self::A`.
pub trait PTValueOps: PTTypedValue + PTProperties {
    /// Creates an empty permission to a zero-sized region,
    /// at any real, non-null, in-bounds pointer that satisfies the alignment requirement.
    proof fn zero_sized(ptr: *mut Self::A) -> (tracked out: Self)
        requires
            ptr@.is_real,
            ptr@.addr != 0,
            ptr_addr_in_bounds(ptr),
            Self::size(ptr@.metadata) == 0,
            Self::satisfies_alignment(ptr@.addr),
        ensures
            out.ptr() == ptr,
            out.bytes().len() == 0,
            out.typed_value().is_empty(),
            out.wf(),
    {
        // PointsToUntyped::zero_sized needs a pointer to a zero-sized type.
        let tracked pt_untyped = PointsToUntyped::zero_sized(
            ptr_mut_from_data::<()>(
                PtrData {
                    addr: ptr@.addr,
                    provenance: ptr@.provenance,
                    metadata: (),
                    is_real: ptr@.is_real,
                },
            ),
        );
        Self::from_untyped(pt_untyped, ptr@.metadata)
    }

    /// Borrows the typed value.
    proof fn borrow_typed_value(tracked &self) -> tracked &TypedValue<Self::A>
        requires
            self.wf(),
        returns
            self.typed_value(),
    ;

    /// Moves the typed value out, leaving `self` empty.
    proof fn take_typed_value(tracked &mut self) -> (tracked v: TypedValue<Self::A>)
        requires
            self.wf(),
        ensures
            v == old(self).typed_value(),
            final(self).ptr() == old(self).ptr(),
            final(self).bytes() == old(self).bytes(),
            final(self).typed_value().is_empty(),
            final(self).wf(),
    ;

    /// Replaces the typed value with `v`.
    /// If `v` is valid, the bytes must decode to its value and the metadata must match it.
    proof fn put_typed_value(tracked &mut self, tracked v: TypedValue<Self::A>)
        requires
            self.wf(),
            v.is_valid() ==> {
                &&& abstract_bytes_decode(self.bytes(), v.value_ref())
                &&& Self::additional_validity_constraints(v.value_ref(), self.ptr()@.metadata)
            },
        ensures
            final(self).ptr() == old(self).ptr(),
            final(self).bytes() == old(self).bytes(),
            final(self).typed_value() == v,
            final(self).wf(),
    ;

    /// Borrows the value, which must be valid.
    proof fn borrow(tracked &self) -> tracked &Self::A
        requires
            self.wf(),
            self.typed_value().is_valid(),
        returns
            self.typed_value().value_ref(),
    {
        match self.borrow_typed_value() {
            TypedValue::Valid(b) => b,
            TypedValue::Empty => proof_from_false(),
        }
    }

    /// Splits the permission into an untyped permission to the same bytes and the typed value.
    proof fn into_untyped_with_typed_value(tracked self) -> (tracked (pt_untyped, v): (
        PointsToUntyped,
        TypedValue<Self::A>,
    ))
        requires
            self.wf(),
        ensures
            pt_untyped.ptr() == ptr_mut_from_data::<[u8]>(
                PtrData {
                    addr: self.ptr()@.addr,
                    provenance: self.ptr()@.provenance,
                    metadata: Self::size(self.ptr()@.metadata) as usize,
                    is_real: self.ptr()@.is_real,
                },
            ),
            pt_untyped.bytes() == self.bytes(),
            pt_untyped.wf(),
            v == self.typed_value(),
    ;

    /// Creates a permission from an untyped permission, a typed value and pointer metadata.
    /// The inverse of `into_untyped_with_typed_value`.
    /// If `typed_value` is valid, the bytes must decode to its value and the metadata must match it.
    proof fn from_untyped_with_typed_value(
        tracked pt_untyped: PointsToUntyped,
        tracked typed_value: TypedValue<Self::A>,
        metadata: Metadata<Self::A>,
    ) -> (tracked out: Self)
        requires
            pt_untyped.wf(),
            pt_untyped.len() == Self::size(metadata),
            Self::satisfies_alignment(pt_untyped.ptr()@.addr),
            typed_value.is_valid() ==> {
                &&& abstract_bytes_decode(pt_untyped.bytes(), typed_value.value_ref())
                &&& Self::additional_validity_constraints(typed_value.value_ref(), metadata)
            },
        ensures
            out.ptr() == ptr_mut_from_data::<Self::A>(
                PtrData {
                    addr: pt_untyped.ptr()@.addr,
                    provenance: pt_untyped.ptr()@.provenance,
                    metadata,
                    is_real: pt_untyped.ptr()@.is_real,
                },
            ),
            out.bytes() == pt_untyped.bytes(),
            out.typed_value() == typed_value,
            out.wf(),
    ;

    /// Converts to an untyped permission for the same bytes,
    /// dropping the typed value, if any.
    proof fn into_untyped(tracked self) -> (tracked pt_untyped: PointsToUntyped)
        requires
            self.wf(),
        ensures
            pt_untyped.ptr() == ptr_mut_from_data::<[u8]>(
                PtrData {
                    addr: self.ptr()@.addr,
                    provenance: self.ptr()@.provenance,
                    metadata: Self::size(self.ptr()@.metadata) as usize,
                    is_real: self.ptr()@.is_real,
                },
            ),
            pt_untyped.bytes() == self.bytes(),
            pt_untyped.wf(),
    {
        let tracked (pt_untyped, _) = self.into_untyped_with_typed_value();
        pt_untyped
    }

    /// Borrows the underlying untyped permission.
    proof fn as_untyped(tracked &self) -> (tracked pt_untyped: &PointsToUntyped)
        requires
            self.wf(),
        ensures
            pt_untyped.ptr() == ptr_mut_from_data::<[u8]>(
                PtrData {
                    addr: self.ptr()@.addr,
                    provenance: self.ptr()@.provenance,
                    metadata: Self::size(self.ptr()@.metadata) as usize,
                    is_real: self.ptr()@.is_real,
                },
            ),
            pt_untyped.bytes() == self.bytes(),
            pt_untyped.wf(),
    ;

    /// Mutably borrows the underlying untyped permission.
    /// The typed value, if any, is dropped (call `take_typed_value` first to keep it).
    ///
    /// `final(self)` is empty
    /// and has the final untyped permission's bytes, address, and provenance,
    /// but keeps its original pointer metadata (since this is a separate field).
    /// If the final untyped permission has the same pointers and length as the original,
    /// `self` is well-formed afterwards
    /// (including that the metadata still defines the size of bytes).
    proof fn as_untyped_mut(tracked &mut self) -> (tracked pt_untyped: &mut PointsToUntyped)
        requires
            self.wf(),
        ensures
            pt_untyped.ptr() == ptr_mut_from_data::<[u8]>(
                PtrData {
                    addr: old(self).ptr()@.addr,
                    provenance: old(self).ptr()@.provenance,
                    metadata: Self::size(old(self).ptr()@.metadata) as usize,
                    is_real: old(self).ptr()@.is_real,
                },
            ),
            pt_untyped.bytes() == old(self).bytes(),
            pt_untyped.wf(),
            final(self).ptr() == ptr_mut_from_data::<Self::A>(
                PtrData {
                    addr: final(pt_untyped).ptr()@.addr,
                    provenance: final(pt_untyped).ptr()@.provenance,
                    metadata: old(self).ptr()@.metadata,
                    is_real: final(pt_untyped).ptr()@.is_real,
                },
            ),
            final(self).bytes() == final(pt_untyped).bytes(),
            final(self).typed_value().is_empty(),
            PointsToUntyped::ptrs_len_same(*pt_untyped, *final(pt_untyped)) ==> final(self).wf(),
    ;

    /// Creates an empty permission to `pt_untyped`'s bytes, with the given pointer metadata.
    proof fn from_untyped(
        tracked pt_untyped: PointsToUntyped,
        metadata: Metadata<Self::A>,
    ) -> (tracked out: Self)
        requires
            pt_untyped.wf(),
            pt_untyped.len() == Self::size(metadata),
            Self::satisfies_alignment(pt_untyped.ptr()@.addr),
        ensures
            out.ptr() == ptr_mut_from_data::<Self::A>(
                PtrData {
                    addr: pt_untyped.ptr()@.addr,
                    provenance: pt_untyped.ptr()@.provenance,
                    metadata,
                    is_real: pt_untyped.ptr()@.is_real,
                },
            ),
            out.bytes() == pt_untyped.bytes(),
            out.typed_value().is_empty(),
            out.wf(),
    {
        Self::from_untyped_with_typed_value(pt_untyped, TypedValue::Empty, metadata)
    }
}

/// Restricts `PTValueOps` to permissions whose value type is `Sized`,
/// so its value can be moved in and out of the permission.
/// `PointsTo<T>` permissions are the element permissions of a typed `SeqPointsTo`.
pub trait PTSizedValue: PTValueOps where <Self as PTPhys>::A: Sized {
    /// The alignment requirement is preserved by offsets that are multiples of the size.
    proof fn lemma_satisfies_alignment_offset(addr: usize, i: nat)
        requires
            Self::satisfies_alignment(addr),
            addr + i * Self::size(()) <= usize::MAX,
        ensures
            Self::satisfies_alignment((addr + i * Self::size(())) as usize),
    ;

    /// A `Sized` value has no additional validity constraints.
    proof fn lemma_additional_validity_constraints(value: &Self::A)
        ensures
            Self::additional_validity_constraints(value, ()),
    ;

    /// Moves the value out, leaving `self` empty.
    proof fn take(tracked &mut self) -> (tracked v: Self::A)
        requires
            self.wf(),
            self.typed_value().is_valid(),
        ensures
            v == old(self).typed_value().value(),
            final(self).ptr() == old(self).ptr(),
            final(self).bytes() == old(self).bytes(),
            final(self).typed_value().is_empty(),
            final(self).wf(),
    {
        match self.take_typed_value() {
            TypedValue::Valid(b) => b.get(),
            TypedValue::Empty => proof_from_false(),
        }
    }

    /// Puts `v` in the permission. The bytes must decode to `v`.
    proof fn put(tracked &mut self, tracked v: Self::A)
        requires
            self.wf(),
            abstract_bytes_decode(self.bytes(), &v),
        ensures
            final(self).ptr() == old(self).ptr(),
            final(self).bytes() == old(self).bytes(),
            final(self).typed_value().is_valid(),
            final(self).typed_value().value() == v,
            final(self).wf(),
    {
        Self::lemma_additional_validity_constraints(&v);
        self.put_typed_value(TypedValue::Valid(Tracked(v)));
    }

    /// Copies `*v` into the permission. The bytes must decode to `*v`.
    proof fn copy(tracked &mut self, tracked v: &Self::A) where Self::A: Copy
        requires
            self.wf(),
            abstract_bytes_decode(self.bytes(), v),
        ensures
            final(self).ptr() == old(self).ptr(),
            final(self).bytes() == old(self).bytes(),
            final(self).typed_value().is_valid(),
            final(self).typed_value().value() == *v,
            final(self).wf(),
    {
        self.put(*v);
    }

    /// Copies `*v` into the permission as its typed value.
    /// If `*v` is valid, the bytes must decode to its value.
    proof fn copy_typed_value(tracked &mut self, tracked v: &TypedValue<Self::A>) where
        Self::A: Copy,

        requires
            self.wf(),
            v.is_valid() ==> abstract_bytes_decode(self.bytes(), &v.value()),
        ensures
            final(self).ptr() == old(self).ptr(),
            final(self).bytes() == old(self).bytes(),
            final(self).typed_value() == *v,
            final(self).wf(),
    {
        if v.is_valid() {
            Self::lemma_additional_validity_constraints(&v.value());
        }
        self.put_typed_value(v.tracked_copy());
    }

    /// Creates a valid permission holding `value` from an untyped permission
    /// whose bytes decode to `value`.
    proof fn from_untyped_with_value(
        tracked pt_untyped: PointsToUntyped,
        tracked value: Self::A,
    ) -> (tracked out: Self)
        requires
            pt_untyped.wf(),
            pt_untyped.len() == Self::size(()),
            Self::satisfies_alignment(pt_untyped.ptr()@.addr),
            abstract_bytes_decode(pt_untyped.bytes(), &value),
        ensures
            out.ptr() == ptr_mut_from_data::<Self::A>(
                PtrData {
                    addr: pt_untyped.ptr()@.addr,
                    provenance: pt_untyped.ptr()@.provenance,
                    metadata: (),
                    is_real: pt_untyped.ptr()@.is_real,
                },
            ),
            out.bytes() == pt_untyped.bytes(),
            out.typed_value().is_valid(),
            out.typed_value().value() == value,
            out.wf(),
    {
        Self::lemma_additional_validity_constraints(&value);
        Self::from_untyped_with_typed_value(pt_untyped, TypedValue::Valid(Tracked(value)), ())
    }
}

impl<T, P: PTProperties<A = T>> PTProperties for SeqPointsTo<T, P> {
    /// Non-nullness is guaranteed by the invariant.
    proof fn is_nonnull(tracked &self) {
    }

    /// If the sequence is nonempty, this follows from the last element's `ptr_bounds`.
    /// Otherwise, `wf_basic`'s provenance clause guarantees it.
    proof fn ptr_bounds(tracked &self) {
        if self.len() > 0 {
            self.tracked_seq_pt().tracked_borrow(self.len() - 1).ptr_bounds();
            crate::vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(
                P::size(()) as int,
                (self.len() - 1) as int,
                1,
            );
        }
    }

    /// If the size is non-zero, the length must be nonzero.
    /// Then this follows from the `provenance_not_none` property of an individual `P`.
    proof fn provenance_not_none(tracked &self) {
        let n = self.len();
        let s = P::size(());
        assert(n != 0 && s != 0) by (nonlinear_arith)
            requires
                n * s != 0,
        ;
        self.tracked_seq_pt().tracked_borrow(0).provenance_not_none();
    }

    /// Finds the element whose range contains `other`'s start address
    /// (or the first or last element, if `other` starts outside `self`'s range),
    /// and uses that element's `is_disjoint`.
    proof fn is_disjoint<OtherPointsToPerm: PTPhys>(
        tracked &mut self,
        tracked other: &OtherPointsToPerm,
    ) {
        let ghost old_self = *self;
        let self_ref = self;
        let self_addr = self.ptr()@.addr as int;
        let other_addr = other.ptr()@.addr as int;
        let csize = P::size(()) as int;
        let len = self.len() as int;
        assert(len != 0 && csize != 0) by (nonlinear_arith)
            requires
                len * csize != 0,
        ;

        let tracked seq_pt = self.tracked_seq_pt_mut();
        let seq_pt_ref = seq_pt;
        if other_addr < self_addr {
            // `other` starts strictly before `self`'s whole range: since element 0
            // starts exactly where `self` does, its disjointness from `other` is
            // exactly the disjointness we need for the whole array.
            seq_pt.tracked_borrow_mut(0).is_disjoint(other);
        } else if other_addr >= self_addr + len * csize {
            // `other` starts at or after `self`'s whole range ends: the last
            // element ends exactly where `self` does, so its disjointness from
            // `other` gives us what we need.
            seq_pt.tracked_borrow_mut(len - 1).is_disjoint(other);
            crate::vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(
                csize,
                len - 1,
                1,
            );
        } else {
            // `other` starts strictly inside `self`'s range: find the element `k`
            // whose byte range contains `other`'s start address, and derive a
            // contradiction from the fact that it can't possibly be disjoint from
            // `other` (since `other`'s own start address lies within it).
            let k = (other_addr - self_addr) / csize;
            crate::vstd::arithmetic::div_mod::lemma_fundamental_div_mod(
                other_addr - self_addr,
                csize,
            );
            crate::vstd::arithmetic::div_mod::lemma_remainder(other_addr - self_addr, csize);
            crate::vstd::arithmetic::div_mod::lemma_multiply_divide_lt(
                other_addr - self_addr,
                csize,
                len,
            );
            crate::vstd::arithmetic::div_mod::lemma_div_pos_is_pos(other_addr - self_addr, csize);
            seq_pt.tracked_borrow_mut(k).is_disjoint(other);
        }
        assert(*final(seq_pt_ref) =~= old_self.seq_pt());
        Self::lemma_ext(old_self, *final(self_ref));
    }
}

impl<T, P: PTProperties<A = T>> SeqPointsTo<T, P> {
    /// Mutably borrows the permission at index `i`, leaving the pointer unchanged.
    pub proof fn index_mut(tracked &mut self, i: int) -> (tracked ret: &mut P)
        requires
            0 <= i < self.len(),
        ensures
            *ret == old(self)[i],
            final(self).seq_pt() == old(self).seq_pt().update(i, *final(ret)),
            final(self).ptr() == old(self).ptr(),
            old(self).wf_basic() && P::ptrs_len_same(*ret, *final(ret)) && final(ret).ptr()
                == ret.ptr() ==> final(self).wf_basic(),
    {
        let old_self = *self;
        let tracked ret = self.tracked_seq_pt_mut().tracked_borrow_mut(i);
        let ret_ref = ret;
        if old_self.wf_basic() && P::ptrs_len_same(*ret_ref, *final(ret_ref))
            && final(ret_ref).ptr() == ret_ref.ptr() {
            P::stays_wf_basic(*ret_ref, *final(ret_ref));
        }
        ret
    }

    /// Creates a `SeqPointsTo` from a sequence of permissions at consecutive offsets from `ptr`.
    pub proof fn from_seq_pt(tracked perms: Seq<P>, ptr: *mut T) -> (tracked out: Self)
        requires
            forall|i: int| 0 <= i < perms.len() ==> #[trigger] perms[i].wf_basic(),
            forall|i: int|
                0 <= i < perms.len() ==> {
                    &&& (#[trigger] perms[i]).ptr()@.provenance == ptr@.provenance
                    &&& perms[i].ptr()@.is_real
                    &&& perms[i].ptr()@.addr == ptr@.addr + i * P::size(())
                },
            ptr@.is_real,
            ptr@.addr != 0,
            ptr_addr_in_bounds(ptr),
            perms.len() <= usize::MAX,
        ensures
            out.seq_pt() == perms,
            out.ptr() as *mut T == ptr,
            out.wf_basic(),
    {
        let slice_ptr = ptr_mut_from_data::<[T]>(
            PtrData {
                addr: ptr@.addr,
                provenance: ptr@.provenance,
                metadata: perms.len() as usize,
                is_real: ptr@.is_real,
            },
        );
        Self::from_seq(perms, slice_ptr)
    }

    /// Creates an empty sequence at `ptr`.
    pub proof fn empty(ptr: *mut T) -> (tracked out: Self)
        requires
            ptr@.is_real,
            ptr@.addr != 0,
            ptr_addr_in_bounds(ptr),
        ensures
            out.seq_pt() == Seq::<P>::empty(),
            out.ptr() as *mut T == ptr,
            out.wf_basic(),
    {
        Self::from_seq_pt(Seq::tracked_empty(), ptr)
    }

    /// Splits into the first `mid` permissions and the rest.
    pub proof fn split_basic(tracked self, mid: nat) -> (tracked (first, second): (Self, Self))
        requires
            self.wf_basic(),
            mid <= self.len(),
        ensures
            first.seq_pt() == self.seq_pt().take(mid as int),
            second.seq_pt() == self.seq_pt().skip(mid as int),
            first.ptr() == ptr_mut_from_data::<[T]>(
                PtrData {
                    addr: self.ptr()@.addr,
                    provenance: self.ptr()@.provenance,
                    metadata: mid as usize,
                    is_real: self.ptr()@.is_real,
                },
            ),
            second.ptr() == ptr_mut_from_data::<[T]>(
                PtrData {
                    addr: (self.ptr()@.addr + mid * P::size(())) as usize,
                    provenance: self.ptr()@.provenance,
                    metadata: (self.len() - mid) as usize,
                    is_real: self.ptr()@.is_real,
                },
            ),
            first.wf_basic(),
            second.wf_basic(),
    {
        let old_self = self;
        let n = self.len();
        let s = P::size(());
        if n * s != 0 {
            self.provenance_not_none();
            self.ptr_bounds();
        }
        assert(mid * s <= n * s) by (nonlinear_arith)
            requires
                mid <= n,
        ;
        let p1 = ptr_mut_from_data::<[T]>(
            PtrData {
                addr: self.ptr()@.addr,
                provenance: self.ptr()@.provenance,
                metadata: mid as usize,
                is_real: self.ptr()@.is_real,
            },
        );
        let p2 = ptr_mut_from_data::<[T]>(
            PtrData {
                addr: (self.ptr()@.addr + mid * s) as usize,
                provenance: self.ptr()@.provenance,
                metadata: (n - mid) as usize,
                is_real: self.ptr()@.is_real,
            },
        );

        let tracked mut seq_pt = self.into_seq();
        let tracked other = seq_pt.tracked_split_at(mid as int);
        let tracked first = Self::from_seq(seq_pt, p1);
        let tracked second = Self::from_seq(other, p2);

        assert forall|i: int| 0 <= i < second.len() implies {
            &&& #[trigger] second[i].ptr()@.provenance == second.ptr()@.provenance
            &&& second[i].ptr()@.addr == second.ptr()@.addr + i * s
            &&& second[i].wf_basic()
        } by {
            assert(old_self.ptr()@.addr + (i + mid) * s == old_self.ptr()@.addr + mid * s + i * s)
                by (nonlinear_arith);
        }
        (first, second)
    }

    /// Concatenates two sequences, provided that `other` starts where `self` ends
    /// and they have the same provenance.
    pub proof fn join_basic(tracked self, tracked other: Self) -> (tracked joined: Self)
        requires
            self.wf_basic(),
            other.wf_basic(),
            self.ptr()@.provenance == other.ptr()@.provenance,
            other.ptr()@.addr == self.ptr()@.addr + self.len() * P::size(()),
            P::size(()) == 0 ==> self.len() + other.len() <= usize::MAX,
        ensures
            joined.seq_pt() == self.seq_pt() + other.seq_pt(),
            joined.ptr() == ptr_mut_from_data::<[T]>(
                PtrData {
                    addr: self.ptr()@.addr,
                    provenance: self.ptr()@.provenance,
                    metadata: (self.len() + other.len()) as usize,
                    is_real: self.ptr()@.is_real,
                },
            ),
            joined.wf_basic(),
    {
        let p = ptr_mut_from_data::<[T]>(
            PtrData {
                addr: self.ptr()@.addr,
                provenance: self.ptr()@.provenance,
                metadata: (self.len() + other.len()) as usize,
                is_real: self.ptr()@.is_real,
            },
        );
        self.lemma_join_len(&other);
        let old_self = self;
        let old_other = other;

        let tracked mut seq_pt = self.into_seq();
        seq_pt.tracked_add(other.into_seq());
        let tracked joined = Self::from_seq(seq_pt, p);
        Self::lemma_join_wf_basic(old_self, old_other, joined);
        joined
    }

    /// Under `join_basic`'s requirements, the joined length fits in a `usize`.
    proof fn lemma_join_len(tracked &self, tracked other: &Self)
        requires
            self.wf_basic(),
            other.wf_basic(),
            self.ptr()@.provenance == other.ptr()@.provenance,
            other.ptr()@.addr == self.ptr()@.addr + self.len() * P::size(()),
            P::size(()) == 0 ==> self.len() + other.len() <= usize::MAX,
        ensures
            self.len() + other.len() <= usize::MAX,
    {
        let s = P::size(());
        // For non-zero-sized permissions, the joined length fits in a `usize`,
        // since `other`'s range ends within its provenance.
        if s != 0 && other.len() != 0 {
            let a = self.len();
            let b = other.len();
            assert(b * s != 0) by (nonlinear_arith)
                requires
                    b != 0,
                    s != 0,
            ;
            other.provenance_not_none();
            other.ptr_bounds();
            assert(a + b <= (a + b) * s && (a + b) * s == a * s + b * s) by (nonlinear_arith)
                requires
                    s != 0,
            ;
        }
    }

    /// A permission made of `a`'s permissions followed by `b`'s,
    /// starting at `a`'s pointer, is well-formed under `join_basic`'s requirements.
    proof fn lemma_join_wf_basic(a: Self, b: Self, joined: Self)
        requires
            a.wf_basic(),
            b.wf_basic(),
            a.ptr()@.provenance == b.ptr()@.provenance,
            b.ptr()@.addr == a.ptr()@.addr + a.len() * P::size(()),
            a.len() + b.len() <= usize::MAX,
            joined.seq_pt() == a.seq_pt() + b.seq_pt(),
            joined.ptr() == ptr_mut_from_data::<[T]>(
                PtrData {
                    addr: a.ptr()@.addr,
                    provenance: a.ptr()@.provenance,
                    metadata: (a.len() + b.len()) as usize,
                    is_real: a.ptr()@.is_real,
                },
            ),
        ensures
            joined.wf_basic(),
    {
        let s = P::size(());
        assert forall|i: int| 0 <= i < joined.len() implies {
            &&& #[trigger] joined[i].ptr()@.provenance == joined.ptr()@.provenance
            &&& joined[i].ptr()@.addr == joined.ptr()@.addr + i * s
            &&& joined[i].wf_basic()
        } by {
            if i >= a.len() {
                assert(a.ptr()@.addr + a.len() * s + (i - a.len()) * s == a.ptr()@.addr + i * s)
                    by (nonlinear_arith);
            }
        }
    }

    /// Borrows the sub-sequence of permissions in `[start, end)`.
    pub proof fn subrange_basic(tracked &self, start: nat, end: nat) -> (tracked sub: &Self)
        requires
            self.wf_basic(),
            start <= end <= self.len(),
        ensures
            sub.seq_pt() == self.seq_pt().subrange(start as int, end as int),
            sub.ptr() == ptr_mut_from_data::<[T]>(
                PtrData {
                    addr: (self.ptr()@.addr + start * P::size(())) as usize,
                    provenance: self.ptr()@.provenance,
                    metadata: (end - start) as usize,
                    is_real: self.ptr()@.is_real,
                },
            ),
            sub.wf_basic(),
    {
        let n = self.len();
        let s = P::size(());
        if n * s != 0 {
            self.provenance_not_none();
            self.ptr_bounds();
        }
        assert(start * s <= n * s) by (nonlinear_arith)
            requires
                start <= n,
        ;
        let sub_ptr = ptr_mut_from_data::<[T]>(
            PtrData {
                addr: (self.ptr()@.addr + start * s) as usize,
                provenance: self.ptr()@.provenance,
                metadata: (end - start) as usize,
                is_real: self.ptr()@.is_real,
            },
        );

        let tracked seq_pt = self.tracked_seq_pt().tracked_borrow_subrange(
            start as int,
            end as int,
        );
        let tracked sub = Self::from_seq_ref(seq_pt, sub_ptr);

        assert forall|i: int| 0 <= i < sub.len() implies {
            &&& #[trigger] sub[i].ptr()@.provenance == sub.ptr()@.provenance
            &&& sub[i].ptr()@.addr == sub.ptr()@.addr + i * s
            &&& sub[i].wf_basic()
        } by {
            assert(self.ptr()@.addr + (i + start) * s == self.ptr()@.addr + start * s + i * s)
                by (nonlinear_arith);
        }
        sub
    }
}

impl PointsToUntyped {
    /// If `old` is well-formed
    /// and `new` has the same pointers and length (`ptrs_len_same`),
    /// then `new` is well-formed.
    pub proof fn stays_wf(old: Self, new: Self)
        requires
            old.wf(),
            Self::ptrs_len_same(old, new),
        ensures
            new.wf(),
    {
        Self::stays_wf_basic(old, new);
    }

    /// If `old` and `new` are both well-formed with the same pointer,
    /// then `new` keeps `old`'s pointers and length.
    pub broadcast proof fn lemma_ptrs_len_same_untyped(old: Self, new: Self)
        requires
            old.wf(),
            new.wf(),
            new.ptr() == old.ptr(),
        ensures
            #[trigger] Self::ptrs_len_same(old, new),
    {
        assert forall|j: int| 0 <= j < new.len() implies #[trigger] new[j].ptr()
            == old[j].ptr() by {
            assert(new[j].ptr()@.addr == old[j].ptr()@.addr);
        }
    }

    /// If `T` is zero sized,
    /// then we can construct a `PointsToUntyped` from any real, non-null `*mut T`
    /// whose address is within bounds of its provenance.
    /// The range of memory pointed to by this permission will be empty.
    pub proof fn zero_sized<T>(ptr: *mut T) -> (tracked perm: Self)
        requires
            ptr@.is_real,
            ptr@.addr != 0,
            size_of::<T>() == 0,
            ptr_addr_in_bounds(ptr),
        ensures
            perm.ptr()@.addr == ptr@.addr,
            perm.ptr()@.provenance == ptr@.provenance,
            perm.ptr()@.is_real,
            perm.bytes().len() == size_of::<T>(),
            perm.wf(),
    {
        let byte_ptr: *mut [u8] = ptr_mut_from_data(
            PtrData::<[u8]> {
                addr: ptr@.addr,
                provenance: ptr@.provenance,
                metadata: 0,
                is_real: ptr@.is_real,
            },
        );
        Self::from_seq(Seq::tracked_empty(), byte_ptr)
    }

    /// Specializes `is_disjoint` to the case when the other permission is a `PointsToUntyped`.
    pub proof fn is_disjoint_untyped(tracked &mut self, tracked other: &PointsToUntyped)
        requires
            self.len() != 0,
            other.len() != 0,
            self.wf(),
            other.wf(),
        ensures
            *old(self) == *final(self),
            final(self).ptr()@.addr + final(self).len() <= other.ptr()@.addr || other.ptr()@.addr
                + other.len() <= final(self).ptr()@.addr,
    {
        self.is_disjoint(other);
    }

    /// Splits the `PointsToUntyped` into two permissions at the index boundary `mid`.
    /// The first covers bytes `[0, mid)` and the second covers bytes `[mid, len)`.
    pub proof fn split(tracked self, mid: nat) -> (tracked (first, second): (Self, Self))
        requires
            0 <= mid <= self.len(),
            self.wf(),
        ensures
            first.seq_pt() == self.seq_pt().take(mid as int),
            second.seq_pt() == self.seq_pt().skip(mid as int),
            first.bytes() == self.bytes().take(mid as int),
            second.bytes() == self.bytes().skip(mid as int),
            first.ptr() == ptr_mut_from_data::<[u8]>(
                PtrData {
                    addr: self.ptr()@.addr,
                    provenance: self.ptr()@.provenance,
                    metadata: mid as usize,
                    is_real: self.ptr()@.is_real,
                },
            ),
            second.ptr() == ptr_mut_from_data::<[u8]>(
                PtrData {
                    addr: (self.ptr()@.addr + mid) as usize,
                    provenance: self.ptr()@.provenance,
                    metadata: (self.len() - mid) as usize,
                    is_real: self.ptr()@.is_real,
                },
            ),
            first.wf(),
            second.wf(),
    {
        self.split_basic(mid)
    }

    /// Splits a shared borrow of a `PointsToUntyped`
    /// into shared borrows of bytes `[0, mid)` and `[mid, len)`.
    /// This is the shared-borrow analogue of `split`.
    pub proof fn split_ref(tracked &self, mid: nat) -> (tracked (first, second): (&Self, &Self))
        requires
            0 <= mid <= self.len(),
            self.wf(),
        ensures
            first.seq_pt() == self.seq_pt().take(mid as int),
            second.seq_pt() == self.seq_pt().skip(mid as int),
            first.bytes() == self.bytes().take(mid as int),
            second.bytes() == self.bytes().skip(mid as int),
            first.ptr() == ptr_mut_from_data::<[u8]>(
                PtrData {
                    addr: self.ptr()@.addr,
                    provenance: self.ptr()@.provenance,
                    metadata: mid as usize,
                    is_real: self.ptr()@.is_real,
                },
            ),
            second.ptr() == ptr_mut_from_data::<[u8]>(
                PtrData {
                    addr: (self.ptr()@.addr + mid) as usize,
                    provenance: self.ptr()@.provenance,
                    metadata: (self.len() - mid) as usize,
                    is_real: self.ptr()@.is_real,
                },
            ),
            first.wf(),
            second.wf(),
    {
        (self.subrange_basic(0, mid), self.subrange_basic(mid, self.len()))
    }

    /// Splits a mutable borrow of a `PointsToUntyped`
    /// into mutable borrows of bytes `[0, mid)` and `[mid, len)`.
    /// This is the mutable-borrow analogue of `split`.
    ///
    /// The final pointer stays the same,
    /// and `self`'s final bytes and `seq_pt` are the concatenation
    /// of `first` and `second`'s final bytes and `seq_pt`.
    /// If both halves keep their pointers and lengths (`ptrs_len_same`),
    /// then `final(self)` is also still well-formed.
    pub proof fn split_mut(tracked &mut self, mid: nat) -> (tracked (first, second): (
        &mut Self,
        &mut Self,
    ))
        requires
            0 <= mid <= self.len(),
            self.wf(),
        ensures
            first.seq_pt() == old(self).seq_pt().take(mid as int),
            second.seq_pt() == old(self).seq_pt().skip(mid as int),
            first.bytes() == old(self).bytes().take(mid as int),
            second.bytes() == old(self).bytes().skip(mid as int),
            first.ptr() == ptr_mut_from_data::<[u8]>(
                PtrData {
                    addr: old(self).ptr()@.addr,
                    provenance: old(self).ptr()@.provenance,
                    metadata: mid as usize,
                    is_real: old(self).ptr()@.is_real,
                },
            ),
            second.ptr() == ptr_mut_from_data::<[u8]>(
                PtrData {
                    addr: (old(self).ptr()@.addr + mid) as usize,
                    provenance: old(self).ptr()@.provenance,
                    metadata: (old(self).len() - mid) as usize,
                    is_real: old(self).ptr()@.is_real,
                },
            ),
            first.wf(),
            second.wf(),
            final(self).ptr() == old(self).ptr(),
            final(self).seq_pt() == final(first).seq_pt() + final(second).seq_pt(),
            final(self).bytes() == final(first).bytes() + final(second).bytes(),
            // Criteria necessary for re-establishing invariants
            Self::ptrs_len_same(*first, *final(first)) && Self::ptrs_len_same(
                *second,
                *final(second),
            ) ==> final(self).wf(),
    {
        let old_self = *self;
        if old_self.len() != 0 {
            self.provenance_not_none();
            self.ptr_bounds();
        }
        let p1 = ptr_mut_from_data::<[u8]>(
            PtrData {
                addr: old_self.ptr()@.addr,
                provenance: old_self.ptr()@.provenance,
                metadata: mid as usize,
                is_real: old_self.ptr()@.is_real,
            },
        );
        let p2 = ptr_mut_from_data::<[u8]>(
            PtrData {
                addr: (old_self.ptr()@.addr + mid) as usize,
                provenance: old_self.ptr()@.provenance,
                metadata: (old_self.len() - mid) as usize,
                is_real: old_self.ptr()@.is_real,
            },
        );
        let tracked (s1, s2) = self.tracked_seq_pt_mut().tracked_borrow_mut_split(mid as int);
        let tracked first = Self::from_seq_mut(s1, p1);
        let tracked second = Self::from_seq_mut(s2, p2);
        (first, second)
    }

    /// Concatenates `PointsToUntyped` permissions `self` and `other`,
    /// provided their pointers have the same provenance
    /// and `other`'s pointer starts at the end of `self`'s range.
    pub proof fn join(tracked self, tracked other: Self) -> (tracked joined: Self)
        requires
            self.wf(),
            other.wf(),
            self.ptr()@.provenance == other.ptr()@.provenance,
            other.ptr()@.addr == self.ptr()@.addr + self.len(),
        ensures
            joined.seq_pt() == self.seq_pt() + other.seq_pt(),
            joined.bytes() == self.bytes() + other.bytes(),
            joined.ptr() == ptr_mut_from_data::<[u8]>(
                PtrData {
                    addr: self.ptr()@.addr,
                    provenance: self.ptr()@.provenance,
                    metadata: (self.len() + other.len()) as usize,
                    is_real: self.ptr()@.is_real,
                },
            ),
            joined.wf(),
    {
        self.join_basic(other)
    }

    /// Joins shared borrows of two `PointsToUntyped` permissions into a shared borrow of a
    /// single `PointsToUntyped`, under the same conditions as `join`.
    pub proof fn join_ref<'a>(tracked &'a self, tracked other: &'a Self) -> (tracked joined:
        &'a Self)
        requires
            self.wf(),
            other.wf(),
            self.ptr()@.provenance == other.ptr()@.provenance,
            other.ptr()@.addr == self.ptr()@.addr + self.len(),
        ensures
            joined.seq_pt() == self.seq_pt() + other.seq_pt(),
            joined.bytes() == self.bytes() + other.bytes(),
            joined.ptr() == ptr_mut_from_data::<[u8]>(
                PtrData {
                    addr: self.ptr()@.addr,
                    provenance: self.ptr()@.provenance,
                    metadata: (self.len() + other.len()) as usize,
                    is_real: self.ptr()@.is_real,
                },
            ),
            joined.wf(),
    {
        let p = ptr_mut_from_data::<[u8]>(
            PtrData {
                addr: self.ptr()@.addr,
                provenance: self.ptr()@.provenance,
                metadata: (self.len() + other.len()) as usize,
                is_real: self.ptr()@.is_real,
            },
        );
        self.lemma_join_len(other);
        let tracked seq_pt = self.tracked_seq_pt().tracked_add_borrow(other.tracked_seq_pt());
        let tracked joined = Self::from_seq_ref(seq_pt, p);
        Self::lemma_join_wf_basic(*self, *other, *joined);
        joined
    }

    /// Joins mutable borrows of two `PointsToUntyped` permissions into a mutable borrow of a
    /// single `PointsToUntyped`, under the same conditions as `join`.
    ///
    /// If the joined permission keeps its pointers and length, then so do `self` and `other`, and
    /// their final byte permissions concatenate to the joined permission's final ones.
    pub proof fn join_mut<'a>(tracked &'a mut self, tracked other: &'a mut Self) -> (tracked joined:
        &'a mut Self)
        requires
            self.wf(),
            other.wf(),
            self.ptr()@.provenance == other.ptr()@.provenance,
            other.ptr()@.addr == self.ptr()@.addr + self.len(),
        ensures
            joined.seq_pt() == old(self).seq_pt() + old(other).seq_pt(),
            joined.bytes() == old(self).bytes() + old(other).bytes(),
            joined.ptr() == ptr_mut_from_data::<[u8]>(
                PtrData {
                    addr: old(self).ptr()@.addr,
                    provenance: old(self).ptr()@.provenance,
                    metadata: (old(self).len() + old(other).len()) as usize,
                    is_real: old(self).ptr()@.is_real,
                },
            ),
            joined.wf(),
            Self::ptrs_len_same(*joined, *final(joined)) ==> {
                &&& final(self).ptr() == old(self).ptr()
                &&& final(other).ptr() == old(other).ptr()
                &&& final(self).wf()
                &&& final(other).wf()
                &&& final(joined).seq_pt() == final(self).seq_pt() + final(other).seq_pt()
                &&& final(joined).bytes() == final(self).bytes() + final(other).bytes()
            },
    {
        let old_self = *self;
        let old_other = *other;
        let p = ptr_mut_from_data::<[u8]>(
            PtrData {
                addr: old_self.ptr()@.addr,
                provenance: old_self.ptr()@.provenance,
                metadata: (old_self.len() + old_other.len()) as usize,
                is_real: old_self.ptr()@.is_real,
            },
        );
        self.lemma_join_len(other);

        let tracked s1 = self.tracked_seq_pt_mut();
        let tracked s2 = other.tracked_seq_pt_mut();
        let tracked seq_pt = s1.tracked_add_borrow_mut(s2);
        let tracked joined = Self::from_seq_mut(seq_pt, p);
        Self::lemma_join_wf_basic(old_self, old_other, *joined);
        joined
    }
}

/// The interface for a `PointsToUnaligned` or `PointsTo` permission,
/// which represents permission to access memory
/// whose bytes may decode to a valid value of type `T`.
/// We track the pointer to that memory,
/// the (possibly-valid) typed value, and its abstract bytes.
///
/// If `value` is `Valid(v)`, this signifies that `ptr` points to initialized memory,
/// and `v` is consistent with the bytes `ptr` points to.
/// We also have all the ghost state associated with type `T`.
///
/// If `value` is `Empty`, then we have no knowledge about what's in memory,
/// and we assume `ptr` points to uninitialized memory.
/// (To be pedantic, the bytes might be initialized in Rust's abstract machine,
///  but we don't know, so we have to pretend they're uninitialized.)
#[cfg(verus_keep_ghost)]
pub ghost struct PointsToData<T: ?Sized> {
    pub ptr: *mut T,
    pub value: TypedValue<T>,
    pub bytes: Seq<AbstractByte>,
}

#[cfg(verus_keep_ghost)]
impl<T: ?Sized> View for PointsToUnaligned<T> where PointsToUnaligned<T>: PTTypedValue<A = T> {
    type V = PointsToData<T>;

    open spec fn view(&self) -> Self::V {
        PointsToData {
            ptr: self.ptr(),
            value: <Self as PTTypedValue>::typed_value(*self),
            bytes: <Self as PTTypedValue>::bytes(*self),
        }
    }
}

impl<T> PTPhys for PointsToUnaligned<T> {
    type A = T;

    /// Builds the `*mut T` from the underlying untyped pointer's address and provenance
    /// and the stored metadata.
    open spec fn ptr(self) -> *mut T {
        ptr_mut_from_data::<T>(
            PtrData {
                addr: self.pt_untyped().ptr()@.addr,
                provenance: self.pt_untyped().ptr()@.provenance,
                metadata: self.metadata(),
                is_real: self.pt_untyped().ptr()@.is_real,
            },
        )
    }

    /// The size of the pointed-to region is the size of `T`.
    open spec fn size(metadata: ()) -> nat {
        size_of::<T>()
    }

    /// A `PointsToUnaligned` is well-formed at the pointer level
    /// if its memory region is `size_of::<T>()` bytes,
    /// and the underlying `PointsToUntyped` is well-formed.
    open spec fn wf_basic(self) -> bool {
        &&& self.pt_untyped().wf()
        &&& self.pt_untyped().len() == Self::size(self.ptr()@.metadata)
    }

    /// `new` has the same pointer
    /// and the same underlying `PointsToUntyped` pointers and length as `old`.
    open spec fn ptrs_len_same(old: Self, new: Self) -> bool {
        &&& new.ptr() == old.ptr()
        &&& PointsToUntyped::ptrs_len_same(old.pt_untyped(), new.pt_untyped())
    }

    proof fn stays_wf_basic(old: Self, new: Self) {
    }

    proof fn borrow_byte(tracked &self, addr: int) -> (tracked b: &PointsToByte) {
        self.tracked_pt_untyped().borrow_byte(addr)
    }
}

impl<T> PTPhys for PointsToUnaligned<[T]> {
    type A = [T];

    /// Builds the `*mut [T]` from the underlying untyped pointer's address and provenance
    /// and the stored metadata.
    open spec fn ptr(self) -> *mut [T] {
        ptr_mut_from_data::<[T]>(
            PtrData {
                addr: self.pt_untyped().ptr()@.addr,
                provenance: self.pt_untyped().ptr()@.provenance,
                metadata: self.metadata(),
                is_real: self.pt_untyped().ptr()@.is_real,
            },
        )
    }

    /// The size of the pointed-to region is the number of elements times the size of `T`.
    open spec fn size(metadata: usize) -> nat {
        metadata as nat * size_of::<T>()
    }

    /// A `PointsToUnaligned<[T]>` is well-formed at the pointer level
    /// if its memory region is `Self::size(self.ptr()@.metadata)` bytes,
    /// and the underlying `PointsToUntyped` is well-formed.
    open spec fn wf_basic(self) -> bool {
        &&& self.pt_untyped().wf()
        &&& self.pt_untyped().len() == Self::size(self.ptr()@.metadata)
    }

    /// `new` has the same pointer
    /// and the same underlying `PointsToUntyped` pointers and length as `old`.
    open spec fn ptrs_len_same(old: Self, new: Self) -> bool {
        &&& new.ptr() == old.ptr()
        &&& PointsToUntyped::ptrs_len_same(old.pt_untyped(), new.pt_untyped())
    }

    proof fn stays_wf_basic(old: Self, new: Self) {
    }

    proof fn borrow_byte(tracked &self, addr: int) -> (tracked b: &PointsToByte) {
        self.tracked_pt_untyped().borrow_byte(addr)
    }
}

impl<T> PTTypedValue for PointsToUnaligned<T> {
    /// The inherent `typed_value` accessor.
    open spec fn typed_value(self) -> TypedValue<T> {
        PointsToUnaligned::<T>::typed_value(self)
    }

    /// The underlying untyped permission's bytes.
    open spec fn bytes(self) -> Seq<AbstractByte> {
        self.pt_untyped().bytes()
    }

    /// Always `true`: a `Sized` value has no additional validity constraints.
    open spec fn additional_validity_constraints(value: &T, metadata: ()) -> bool {
        true
    }

    /// Always `true`: a `PointsToUnaligned` has no alignment requirement.
    open spec fn satisfies_alignment(addr: usize) -> bool {
        true
    }

    proof fn bytes_decode(&self) {
        // This assert is only there so Verus unfolds the inherited default `wf` here,
        // which it otherwise doesn't do at `PointsToUnaligned<T>`.
        assert(self.wf());
    }

    proof fn satisfies_alignment_of_wf(&self) {
    }

    proof fn lemma_wf_basic(&self) {
    }

    // ptrs_len_same_valid_value: the trait's default body.
    /// From `PointsToUntyped::lemma_ptrs_len_same_untyped` on the underlying permissions.
    proof fn lemma_ptrs_len_same_valid_value(old: Self, new: Self) {
        PointsToUntyped::lemma_ptrs_len_same_untyped(old.pt_untyped(), new.pt_untyped());
        // As in `bytes_decode`, this assert unfolds the default `ptrs_len_same_valid_value`.
        assert(Self::ptrs_len_same_valid_value(old, new));
    }

    /// From `PointsToUntyped::stays_wf` on the underlying permissions.
    proof fn stays_wf(old: Self, new: Self) {
        PointsToUntyped::stays_wf(old.pt_untyped(), new.pt_untyped());
    }
}

impl<T> PTTypedValue for PointsToUnaligned<[T]> {
    /// The inherent `typed_value` accessor.
    open spec fn typed_value(self) -> TypedValue<[T]> {
        PointsToUnaligned::<[T]>::typed_value(self)
    }

    /// The underlying untyped permission's bytes.
    open spec fn bytes(self) -> Seq<AbstractByte> {
        self.pt_untyped().bytes()
    }

    /// The slice has `metadata` elements.
    open spec fn additional_validity_constraints(value: &[T], metadata: usize) -> bool {
        value@.len() == metadata
    }

    /// Always `true`: a `PointsToUnaligned` has no alignment requirement.
    open spec fn satisfies_alignment(addr: usize) -> bool {
        true
    }

    proof fn bytes_decode(&self) {
        // As in `PointsToUnaligned<T>`'s `bytes_decode`,
        // this assert unfolds the inherited default `wf`.
        assert(self.wf());
    }

    proof fn satisfies_alignment_of_wf(&self) {
    }

    proof fn lemma_wf_basic(&self) {
    }

    // ptrs_len_same_valid_value: the trait's default body.
    /// From `PointsToUntyped::lemma_ptrs_len_same_untyped` on the underlying permissions.
    proof fn lemma_ptrs_len_same_valid_value(old: Self, new: Self) {
        PointsToUntyped::lemma_ptrs_len_same_untyped(old.pt_untyped(), new.pt_untyped());
        // As in `bytes_decode`, this assert unfolds the default `ptrs_len_same_valid_value`.
        assert(Self::ptrs_len_same_valid_value(old, new));
    }

    /// From `PointsToUntyped::stays_wf` on the underlying permissions.
    proof fn stays_wf(old: Self, new: Self) {
        PointsToUntyped::stays_wf(old.pt_untyped(), new.pt_untyped());
    }
}

impl<T> PTProperties for PointsToUnaligned<T> {
    /// Non-nullness follows from the underlying `PointsToUntyped`'s invariant,
    /// since `self.ptr()` and `self.pt_untyped().ptr()` have the same address.
    proof fn is_nonnull(tracked &self) {
        self.tracked_pt_untyped().is_nonnull();
    }

    /// Delegates to the underlying `PointsToUntyped`'s `ptr_bounds`,
    /// since `self.ptr()` and `self.pt_untyped().ptr()` have the same address.
    proof fn ptr_bounds(tracked &self) {
        self.tracked_pt_untyped().ptr_bounds();
    }

    /// Delegates to the underlying `PointsToUntyped`'s `provenance_not_none`,
    /// since `self.ptr()` and `self.pt_untyped().ptr()` have the same address.
    proof fn provenance_not_none(tracked &self) {
        self.tracked_pt_untyped().provenance_not_none();
    }

    /// Delegates to the underlying `PointsToUntyped`'s `is_disjoint`,
    /// since the two permissions track the same memory range.
    proof fn is_disjoint<OtherPointsToPerm: PTPhys>(
        tracked &mut self,
        tracked other: &OtherPointsToPerm,
    ) {
        let ghost old_self = *self;
        let self_ref = self;
        let tracked (pt_untyped, _) = self.as_raw_parts_mut();
        pt_untyped.is_disjoint(other);
        PointsToUnaligned::<T>::lemma_ext(old_self, *final(self_ref));
    }
}

impl<T> PTProperties for PointsToUnaligned<[T]> {
    /// Non-nullness follows from the underlying `PointsToUntyped`'s invariant,
    /// since `self.ptr()` and `self.pt_untyped().ptr()` have the same address.
    proof fn is_nonnull(tracked &self) {
        self.tracked_pt_untyped().is_nonnull();
    }

    /// Delegates to the underlying `PointsToUntyped`'s `ptr_bounds`,
    /// since `self.ptr()` and `self.pt_untyped().ptr()` have the same address.
    proof fn ptr_bounds(tracked &self) {
        self.tracked_pt_untyped().ptr_bounds();
    }

    /// Delegates to the underlying `PointsToUntyped`'s `provenance_not_none`,
    /// since `self.ptr()` and `self.pt_untyped().ptr()` have the same address.
    proof fn provenance_not_none(tracked &self) {
        self.tracked_pt_untyped().provenance_not_none();
    }

    /// Delegates to the underlying `PointsToUntyped`'s `is_disjoint`,
    /// since the two permissions track the same memory range.
    proof fn is_disjoint<OtherPointsToPerm: PTPhys>(
        tracked &mut self,
        tracked other: &OtherPointsToPerm,
    ) {
        let ghost old_self = *self;
        let self_ref = self;
        let tracked (pt_untyped, _) = self.as_raw_parts_mut();
        pt_untyped.is_disjoint(other);
        PointsToUnaligned::<[T]>::lemma_ext(old_self, *final(self_ref));
    }
}

impl<T> PTValueOps for PointsToUnaligned<T> {
    // zero_sized, borrow, into_untyped, from_untyped: the trait's default bodies.
    /// Borrows the `val` field.
    proof fn borrow_typed_value(tracked &self) -> tracked &TypedValue<T> {
        self.tracked_typed_value()
    }

    /// Swaps `Empty` into the `val` field.
    proof fn take_typed_value(tracked &mut self) -> (tracked v: TypedValue<T>) {
        let tracked (_, typed_value) = self.as_raw_parts_mut();
        let tracked mut v = TypedValue::Empty;
        crate::vstd::modes::tracked_swap(&mut v, typed_value);
        v
    }

    /// Replaces the `val` field.
    proof fn put_typed_value(tracked &mut self, tracked v: TypedValue<T>) {
        let tracked (_, typed_value) = self.as_raw_parts_mut();
        *typed_value = v;
    }

    /// Splits into well-formed `pt_untyped` and `val` fields.
    proof fn into_untyped_with_typed_value(tracked self) -> (tracked (pt_untyped, v): (
        PointsToUntyped,
        TypedValue<T>,
    )) {
        // As in `PTTypedValue::bytes_decode`, this assert unfolds the inherited default `wf`.
        assert(self.wf());
        self.into_raw_parts()
    }

    /// Builds the struct from its well-formed fields.
    proof fn from_untyped_with_typed_value(
        tracked pt_untyped: PointsToUntyped,
        tracked typed_value: TypedValue<T>,
        metadata: (),
    ) -> (tracked out: Self) {
        let tracked out = PointsToUnaligned::<T>::from_raw_parts(pt_untyped, typed_value, metadata);
        // As in `into_untyped_with_typed_value`, this assert unfolds the inherited default `wf`.
        assert(out.wf());
        out
    }

    /// Borrows the `pt_untyped` field.
    proof fn as_untyped(tracked &self) -> (tracked pt_untyped: &PointsToUntyped) {
        self.tracked_pt_untyped()
    }

    /// Mutably borrows the `pt_untyped` field, setting the `val` field to `Empty`.
    proof fn as_untyped_mut(tracked &mut self) -> (tracked pt_untyped: &mut PointsToUntyped) {
        let tracked (pt_untyped, typed_value) = self.as_raw_parts_mut();
        *typed_value = TypedValue::Empty;
        pt_untyped
    }
}

impl<T> PTValueOps for PointsToUnaligned<[T]> {
    // zero_sized, borrow, into_untyped, from_untyped: the trait's default bodies.
    /// Borrows the `val` field.
    proof fn borrow_typed_value(tracked &self) -> tracked &TypedValue<[T]> {
        self.tracked_typed_value()
    }

    /// Swaps `Empty` into the `val` field.
    proof fn take_typed_value(tracked &mut self) -> (tracked v: TypedValue<[T]>) {
        let tracked (_, typed_value) = self.as_raw_parts_mut();
        let tracked mut v = TypedValue::Empty;
        crate::vstd::modes::tracked_swap(&mut v, typed_value);
        v
    }

    /// Replaces the `val` field.
    proof fn put_typed_value(tracked &mut self, tracked v: TypedValue<[T]>) {
        let tracked (_, typed_value) = self.as_raw_parts_mut();
        *typed_value = v;
    }

    /// Splits into well-formed `pt_untyped` and `val` fields.
    proof fn into_untyped_with_typed_value(tracked self) -> (tracked (pt_untyped, v): (
        PointsToUntyped,
        TypedValue<[T]>,
    )) {
        // As in `PTTypedValue::bytes_decode`, this assert unfolds the inherited default `wf`.
        assert(self.wf());
        self.into_raw_parts()
    }

    /// Builds the struct from its well-formed fields.
    proof fn from_untyped_with_typed_value(
        tracked pt_untyped: PointsToUntyped,
        tracked typed_value: TypedValue<[T]>,
        metadata: usize,
    ) -> (tracked out: Self) {
        let tracked out = PointsToUnaligned::<[T]>::from_raw_parts(
            pt_untyped,
            typed_value,
            metadata,
        );
        // As in `into_untyped_with_typed_value`, this assert unfolds the inherited default `wf`.
        assert(out.wf());
        out
    }

    /// Borrows the `pt_untyped` field.
    proof fn as_untyped(tracked &self) -> (tracked pt_untyped: &PointsToUntyped) {
        self.tracked_pt_untyped()
    }

    /// Mutably borrows the `pt_untyped` field, setting the `val` field to `Empty`.
    proof fn as_untyped_mut(tracked &mut self) -> (tracked pt_untyped: &mut PointsToUntyped) {
        let tracked (pt_untyped, typed_value) = self.as_raw_parts_mut();
        *typed_value = TypedValue::Empty;
        pt_untyped
    }
}

impl<T> PTSizedValue for PointsToUnaligned<T> {
    // take, put, copy, copy_typed_value, from_untyped_with_value: the trait's default bodies.
    /// Trivial, since a `PointsToUnaligned` has no alignment requirement.
    proof fn lemma_satisfies_alignment_offset(addr: usize, i: nat) {
    }

    /// Trivial, since `additional_validity_constraints` is always `true` for a `Sized` value.
    proof fn lemma_additional_validity_constraints(value: &T) {
    }
}

impl<T> PointsToUnaligned<T> {
    /// If the permission's associated memory is valid,
    /// returns the value that the pointer points to.
    /// Otherwise, the result is meaningless.
    #[cfg_attr(verus_verify_core, verus::trusted)]
    #[verifier::inline]
    pub open spec fn value(&self) -> T
        recommends
            self.is_valid(),
    {
        self.typed_value().value()
    }

    /// Specializes `is_disjoint` to the case when the other permission is a `PointsToUnaligned<S>`.
    pub proof fn is_disjoint_unaligned<S>(tracked &mut self, tracked other: &PointsToUnaligned<S>)
        requires
            size_of::<T>() != 0,
            size_of::<S>() != 0,
            self.wf(),
            other.wf(),
        ensures
            *old(self) == *final(self),
            final(self).ptr()@.addr + size_of::<T>() <= other.ptr()@.addr || other.ptr()@.addr
                + size_of::<S>() <= final(self).ptr()@.addr,
    {
        self.is_disjoint(other);
    }
}

#[cfg(verus_keep_ghost)]
impl<T: ?Sized> View for PointsTo<T> where PointsToUnaligned<T>: PTValueOps<A = T> {
    type V = PointsToData<T>;

    open spec fn view(&self) -> Self::V {
        PointsToData {
            ptr: self.ptr(),
            value: <Self as PTTypedValue>::typed_value(*self),
            bytes: <Self as PTTypedValue>::bytes(*self),
        }
    }
}

impl<T: ?Sized> PointsTo<T> {
    /// The (possibly-valid) typed value that this permission tracks.
    #[cfg_attr(verus_verify_core, verus::trusted)]
    pub open spec fn typed_value(self) -> TypedValue<T> {
        self.pt_unaligned().typed_value()
    }

    /// The metadata of the `*mut T` pointer this permission is for.
    pub open spec fn metadata(self) -> Metadata<T> {
        self.pt_unaligned().metadata()
    }

    /// The contiguous sequence of bytes that this permission tracks.
    #[verifier::inline]
    pub open spec fn bytes(self) -> Seq<AbstractByte> {
        self.pt_unaligned().bytes()
    }

    /// Returns `true` if the permission's associated memory is valid for the type `T`.
    #[cfg_attr(verus_verify_core, verus::trusted)]
    #[verifier::inline]
    pub open spec fn is_valid(&self) -> bool {
        self.typed_value().is_valid()
    }

    /// Returns `true` if the permission's associated memory is not valid for the type `T`.
    #[verifier::inline]
    pub open spec fn is_empty(&self) -> bool {
        self.typed_value().is_empty()
    }
}

impl<T: ?Sized> PTPhys for PointsTo<T> where PointsToUnaligned<T>: PTValueOps<A = T> {
    type A = T;

    /// Delegates to the underlying `PointsToUnaligned`'s pointer.
    open spec fn ptr(self) -> *mut T {
        self.pt_unaligned().ptr()
    }

    /// Delegates to the underlying `PointsToUnaligned`'s size.
    open spec fn size(metadata: Metadata<T>) -> nat {
        <PointsToUnaligned<T> as PTPhys>::size(metadata)
    }

    /// Delegates to the underlying `PointsToUnaligned`'s `wf_basic`.
    /// This does not capture all well-formedness conditions:
    /// pointer alignment is specified in `PTTypedValue::wf`.
    open spec fn wf_basic(self) -> bool {
        self.pt_unaligned().wf_basic()
    }

    /// `new` has the same pointer as `old`,
    /// and they satisfy the `PointsToUnaligned` requirements
    /// for preserving pointer-level well-formed-ness.
    open spec fn ptrs_len_same(old: Self, new: Self) -> bool {
        &&& new.ptr() == old.ptr()
        &&& <PointsToUnaligned<T> as PTPhys>::ptrs_len_same(old.pt_unaligned(), new.pt_unaligned())
    }

    /// Delegates to `PointsToUnaligned`'s `stays_wf_basic`.
    proof fn stays_wf_basic(old: Self, new: Self) {
        <PointsToUnaligned<T> as PTPhys>::stays_wf_basic(old.pt_unaligned(), new.pt_unaligned());
    }

    proof fn borrow_byte(tracked &self, addr: int) -> (tracked b: &PointsToByte) {
        self.tracked_pt_unaligned().borrow_byte(addr)
    }
}

impl<T: ?Sized> PTTypedValue for PointsTo<T> where PointsToUnaligned<T>: PTValueOps<A = T> {
    /// Delegates to the underlying `PointsToUnaligned`'s typed value.
    open spec fn typed_value(self) -> TypedValue<T> {
        <PointsToUnaligned<T> as PTTypedValue>::typed_value(self.pt_unaligned())
    }

    /// Delegates to the underlying `PointsToUnaligned`'s bytes.
    open spec fn bytes(self) -> Seq<AbstractByte> {
        <PointsToUnaligned<T> as PTTypedValue>::bytes(self.pt_unaligned())
    }

    /// A `PointsTo` is well-formed if its pointer is aligned to `T`,
    /// and the underlying `PointsToUnaligned` is well-formed.
    open spec fn wf(self) -> bool {
        &&& self.pt_unaligned().wf()
        &&& Self::satisfies_alignment(self.ptr()@.addr)
    }

    /// Delegates to `PointsToUnaligned::additional_validity_constraints`.
    open spec fn additional_validity_constraints(value: &T, metadata: Metadata<T>) -> bool {
        <PointsToUnaligned<T> as PTTypedValue>::additional_validity_constraints(value, metadata)
    }

    /// The pointer's address is aligned to `T`.
    /// Includes the (trivial) `PointsToUnaligned` requirement
    /// to satisfy generic preconditions defined over the trait `PTValueOps`.
    open spec fn satisfies_alignment(addr: usize) -> bool {
        &&& <PointsToUnaligned<T> as PTTypedValue>::satisfies_alignment(addr)
        &&& addr as nat % spec_align_of_val::<T>(arbitrary()) == 0
    }

    proof fn bytes_decode(&self) {
        let pt_unaligned = self.pt_unaligned();
        pt_unaligned.bytes_decode();
        // Unfold the delegations explicitly:
        // without these, the proof fails in some contexts (e.g. rustlib).
        assert(<Self as PTPhys>::ptr(*self) == <PointsToUnaligned<T> as PTPhys>::ptr(pt_unaligned));
        assert(<Self as PTTypedValue>::bytes(*self) == <PointsToUnaligned<
            T,
        > as PTTypedValue>::bytes(pt_unaligned));
        assert(<Self as PTTypedValue>::typed_value(*self) == <PointsToUnaligned<
            T,
        > as PTTypedValue>::typed_value(pt_unaligned));
        let value = <Self as PTTypedValue>::typed_value(*self).value_ref();
        assert(Self::additional_validity_constraints(value, self.ptr()@.metadata)
            == <PointsToUnaligned<T> as PTTypedValue>::additional_validity_constraints(
            value,
            self.ptr()@.metadata,
        ));
    }

    proof fn satisfies_alignment_of_wf(&self) {
    }

    proof fn lemma_wf_basic(&self) {
        self.pt_unaligned().lemma_wf_basic();
    }

    /// Delegates to the underlying `PointsToUnaligned`.
    open spec fn valid_value(self) -> bool {
        <PointsToUnaligned<T> as PTTypedValue>::valid_value(self.pt_unaligned())
    }

    /// `new` has the same pointer as `old`,
    /// and they satisfy the `PointsToUnaligned` requirements
    /// for preserving well-formed-ness.
    open spec fn ptrs_len_same_valid_value(old: Self, new: Self) -> bool {
        &&& new.ptr() == old.ptr()
        &&& <PointsToUnaligned<T> as PTTypedValue>::ptrs_len_same_valid_value(
            old.pt_unaligned(),
            new.pt_unaligned(),
        )
    }

    /// Delegates to the underlying `PointsToUnaligned`.
    proof fn lemma_ptrs_len_same_valid_value(old: Self, new: Self) {
        <PointsToUnaligned<T> as PTTypedValue>::lemma_ptrs_len_same_valid_value(
            old.pt_unaligned(),
            new.pt_unaligned(),
        );
    }

    /// Delegates to the underlying `PointsToUnaligned`.
    proof fn stays_wf(old: Self, new: Self) {
        <PointsToUnaligned<T> as PTTypedValue>::stays_wf(old.pt_unaligned(), new.pt_unaligned());
    }
}

impl<T: ?Sized> PTProperties for PointsTo<T> where PointsToUnaligned<T>: PTValueOps<A = T> {
    /// Non-nullness follows from the underlying `PointsToUnaligned`'s invariant,
    /// since `self.ptr()` is `self.pt_unaligned().ptr()`.
    proof fn is_nonnull(tracked &self) {
        self.tracked_pt_unaligned().is_nonnull();
    }

    /// Delegates to the underlying `PointsToUnaligned`'s `ptr_bounds`,
    /// since `self.ptr()` is `self.pt_unaligned().ptr()`.
    proof fn ptr_bounds(tracked &self) {
        self.tracked_pt_unaligned().ptr_bounds();
    }

    /// Delegates to the underlying `PointsToUnaligned`'s `provenance_not_none`.
    proof fn provenance_not_none(tracked &self) {
        self.tracked_pt_unaligned().provenance_not_none();
    }

    /// Delegates to the underlying `PointsToUnaligned`'s `is_disjoint`,
    /// since the two permissions track the same memory range.
    proof fn is_disjoint<OtherPointsToPerm: PTPhys>(
        tracked &mut self,
        tracked other: &OtherPointsToPerm,
    ) {
        let ghost old_self = *self;
        let self_ref = self;
        self.as_raw_parts_mut().is_disjoint(other);
        PointsTo::<T>::lemma_ext(old_self, *final(self_ref));
    }
}

impl<T: ?Sized> PTValueOps for PointsTo<T> where PointsToUnaligned<T>: PTValueOps<A = T> {
    // zero_sized, borrow, into_untyped, from_untyped: the trait's default bodies.
    /// Delegates to the underlying `PointsToUnaligned`.
    proof fn borrow_typed_value(tracked &self) -> tracked &TypedValue<T> {
        self.tracked_pt_unaligned().borrow_typed_value()
    }

    /// Delegates to the underlying `PointsToUnaligned`.
    proof fn take_typed_value(tracked &mut self) -> (tracked v: TypedValue<T>) {
        self.as_raw_parts_mut().take_typed_value()
    }

    /// Delegates to the underlying `PointsToUnaligned`.
    proof fn put_typed_value(tracked &mut self, tracked v: TypedValue<T>) {
        self.as_raw_parts_mut().put_typed_value(v);
    }

    /// Delegates to the underlying `PointsToUnaligned`.
    proof fn into_untyped_with_typed_value(tracked self) -> (tracked (pt_untyped, v): (
        PointsToUntyped,
        TypedValue<T>,
    )) {
        self.into_raw_parts().into_untyped_with_typed_value()
    }

    /// Wraps the `PointsToUnaligned` built from the same parts.
    /// (`satisfies_alignment` includes `PointsToUnaligned`'s, which its `from_untyped_with_typed_value` requires.)
    proof fn from_untyped_with_typed_value(
        tracked pt_untyped: PointsToUntyped,
        tracked typed_value: TypedValue<T>,
        metadata: Metadata<T>,
    ) -> (tracked out: Self) {
        let tracked pt_unaligned = PointsToUnaligned::<T>::from_untyped_with_typed_value(
            pt_untyped,
            typed_value,
            metadata,
        );
        PointsTo::from_raw_parts(pt_unaligned)
    }

    /// Delegates to the underlying `PointsToUnaligned`.
    proof fn as_untyped(tracked &self) -> (tracked pt_untyped: &PointsToUntyped) {
        self.tracked_pt_unaligned().as_untyped()
    }

    /// Delegates to the underlying `PointsToUnaligned`.
    proof fn as_untyped_mut(tracked &mut self) -> (tracked pt_untyped: &mut PointsToUntyped) {
        self.as_raw_parts_mut().as_untyped_mut()
    }
}

impl<T> PTSizedValue for PointsTo<T> {
    // take, put, copy, copy_typed_value, from_untyped_with_value: the trait's default bodies.
    /// Offsetting a pointer by multiples of `size_of::<T>()` preserves its alignment to `T`,
    /// since `size_of::<T>()` is a multiple of `align_of::<T>()`.
    proof fn lemma_satisfies_alignment_offset(addr: usize, i: nat) {
        let a = align_of::<T>() as int;
        let s = size_of::<T>() as int;
        // `s` is a multiple of `a`, so `i * s` is too
        crate::vstd::arithmetic::div_mod::lemma_fundamental_div_mod(s, a);
        crate::vstd::arithmetic::mul::lemma_mul_is_associative(i as int, s / a, a);
        assert(i * s == (i * (s / a)) * a) by {
            crate::vstd::arithmetic::mul::lemma_mul_is_commutative(a, s / a);
        }
        crate::vstd::arithmetic::div_mod::lemma_mod_multiples_basic(i * (s / a), a);
        crate::vstd::arithmetic::div_mod::lemma_add_mod_noop(addr as int, i * s, a);
        crate::vstd::arithmetic::div_mod::lemma_small_mod(0, a as nat);
    }

    /// Trivial, since `additional_validity_constraints` is `PointsToUnaligned<T>`'s, which is always `true`.
    proof fn lemma_additional_validity_constraints(value: &T) {
        PointsToUnaligned::<T>::lemma_additional_validity_constraints(value);
    }
}

impl<T> PointsTo<T> {
    /// If the permission's associated memory is valid,
    /// returns the value that the pointer points to.
    /// Otherwise, the result is meaningless.
    #[verifier::inline]
    pub open spec fn value(&self) -> T
        recommends
            self.is_valid(),
    {
        self.typed_value().value()
    }

    /// A `PointsTo<T>` is always aligned.
    pub proof fn is_aligned(tracked &self)
        requires
            self.wf(),
        ensures
            self.ptr()@.addr as nat % align_of::<T>() == 0,
    {
    }

    /// Specializes `is_disjoint` to the case when the other permission is a `PointsTo<S>`.
    pub proof fn is_disjoint_pointsto<S>(tracked &mut self, tracked other: &PointsTo<S>)
        requires
            size_of::<T>() != 0,
            size_of::<S>() != 0,
            self.wf(),
            other.wf(),
        ensures
            *old(self) == *final(self),
            final(self).ptr()@.addr + size_of::<T>() <= other.ptr()@.addr || other.ptr()@.addr
                + size_of::<S>() <= final(self).ptr()@.addr,
    {
        self.is_disjoint(other);
    }

    /// A `PointsTo<T>` is well-formed exactly when its parts are (`pt_parts_wf`).
    pub proof fn lemma_pt_parts_wf(self)
        ensures
            self.wf() <==> pt_parts_wf(
                self.ptr()@,
                self.pt_unaligned().pt_untyped(),
                self.typed_value(),
            ),
    {
    }

    /// Borrows the valid value as a `&T` at the permission's pointer.
    #[verifier::shadow_data]
    pub proof fn borrow_ref(tracked &self) -> (tracked r: &T)
        requires
            self.wf(),
            self.is_valid(),
        ensures
            r == self.value(),
            shared_ref_ptr(shadow_data(r)) == self.ptr() as *const T,
    {
        PointsTo::<T>::lemma_pt_parts_wf(*self);
        let tracked pt_unaligned = self.tracked_pt_unaligned();
        ref_from_parts(
            self.ptr() as *const T,
            pt_unaligned.tracked_pt_untyped(),
            pt_unaligned.tracked_typed_value(),
        )
    }

    /// This takes a mutable borrow of the `T` from a mutable borrow of a `PointsTo<T>`.
    /// The pointer of this borrow matches the permission's pointer.
    ///
    /// Writing through the reference updates both the value and the underlying bytes,
    /// so `final(self)` is well-formed with bytes that decode to the final value.
    pub proof fn borrow_mut(tracked &mut self) -> (tracked val: &mut T)
        requires
            self.wf(),
            self.is_valid(),
        ensures
            *val == old(self).value(),
            mut_ref_ptr(val) == old(self).ptr(),
            final(self).is_valid(),
            final(self).ptr() == old(self).ptr(),
            final(self).value() == *final(val),
            final(self).wf(),
    {
        let ghost old_self = *self;
        let self_ref = self;
        PointsTo::<T>::lemma_pt_parts_wf(old_self);
        let tracked (pt_untyped, typed_value) = self.as_raw_parts_mut().as_raw_parts_mut();
        let tracked val = mut_ref_from_parts(old_self.ptr(), pt_untyped, typed_value);
        PointsTo::<T>::lemma_pt_parts_wf(*final(self_ref));
        val
    }

    /// "Forgets" about the value stored behind the pointer.
    /// Updates the `PointsTo` value to [`TypedValue::Empty`].
    /// Note that this is a `proof` function, i.e.,
    /// it is operationally a no-op in executable code, even on the Rust Abstract Machine.
    /// Only the proof-code representation changes.
    pub proof fn leak_contents(tracked &mut self)
        requires
            self.wf(),
        ensures
            final(self).ptr() == old(self).ptr(),
            final(self).bytes() == old(self).bytes(),
            final(self).is_empty(),
            final(self).wf(),
    {
        let tracked _ = self.take_typed_value();
    }
}

impl<T: ?Sized> PointsToUnaligned<T> {
    /// The contiguous sequence of bytes that this permission tracks.
    #[verifier::inline]
    pub open spec fn bytes(self) -> Seq<AbstractByte> {
        self.pt_untyped().bytes()
    }

    /// Returns `true` if the permission's associated memory is valid for the type `T`.
    #[cfg_attr(verus_verify_core, verus::trusted)]
    #[verifier::inline]
    pub open spec fn is_valid(&self) -> bool {
        self.typed_value().is_valid()
    }

    /// Returns `true` if the permission's associated memory is not valid for the type `T`.
    #[verifier::inline]
    pub open spec fn is_empty(&self) -> bool {
        self.typed_value().is_empty()
    }

    /// Permissions with the same untyped permission, typed value and metadata are equal.
    pub proof fn lemma_eq_from_raw_parts(a: Self, b: Self)
        requires
            a.pt_untyped() == b.pt_untyped(),
            a.typed_value() == b.typed_value(),
            a.metadata() == b.metadata(),
        ensures
            a == b,
    {
        Self::lemma_ext(a, b);
    }
}

impl<T: ?Sized> PointsToUnaligned<T> where PointsToUnaligned<T>: PTValueOps<A = T> {
    /// Converts to a `PointsTo<T>`, given that the address is aligned.
    pub proof fn into_aligned(tracked self) -> (tracked out: PointsTo<T>)
        requires
            self.wf(),
            <PointsTo<T> as PTTypedValue>::satisfies_alignment(self.ptr()@.addr),
        ensures
            out.pt_unaligned() == self,
            out.wf(),
    {
        PointsTo::from_raw_parts(self)
    }

    /// Borrows as a `PointsTo<T>`, given that the address is aligned.
    pub proof fn as_aligned(tracked &self) -> (tracked out: &PointsTo<T>)
        requires
            self.wf(),
            <PointsTo<T> as PTTypedValue>::satisfies_alignment(self.ptr()@.addr),
        ensures
            out.pt_unaligned() == *self,
            out.wf(),
    {
        PointsTo::from_raw_parts_ref(self)
    }

    /// Mutably borrows as a `PointsTo<T>`, given that the address is aligned.
    /// `final(self)` is the final `PointsTo<T>`'s underlying `PointsToUnaligned<T>`.
    /// If the final `PointsTo<T>` satisfies `ptrs_len_same_valid_value` with the original,
    /// `self` is well-formed afterwards.
    pub proof fn as_aligned_mut(tracked &mut self) -> (tracked out: &mut PointsTo<T>)
        requires
            self.wf(),
            <PointsTo<T> as PTTypedValue>::satisfies_alignment(self.ptr()@.addr),
        ensures
            out.pt_unaligned() == *old(self),
            out.wf(),
            *final(self) == final(out).pt_unaligned(),
            <PointsTo<T> as PTTypedValue>::ptrs_len_same_valid_value(*out, *final(out))
                ==> final(self).wf(),
    {
        let tracked out = PointsTo::from_raw_parts_mut(self);
        let out_ref = out;
        if <PointsTo<T> as PTTypedValue>::ptrs_len_same_valid_value(*out_ref, *final(out_ref)) {
            <PointsToUnaligned<T> as PTTypedValue>::stays_wf(
                out_ref.pt_unaligned(),
                final(out_ref).pt_unaligned(),
            );
        }
        out
    }
}

impl<T: ?Sized> PointsTo<T> where PointsToUnaligned<T>: PTValueOps<A = T> {
    /// Converts to a `PointsToUnaligned<T>`.
    pub proof fn into_unaligned(tracked self) -> (tracked out: PointsToUnaligned<T>)
        requires
            self.wf(),
        ensures
            out == self.pt_unaligned(),
            out.wf(),
    {
        self.into_raw_parts()
    }

    /// Borrows as a `PointsToUnaligned<T>`.
    pub proof fn as_unaligned(tracked &self) -> (tracked out: &PointsToUnaligned<T>)
        requires
            self.wf(),
        ensures
            *out == self.pt_unaligned(),
            out.wf(),
    {
        self.tracked_pt_unaligned()
    }

    /// Mutably borrows the underlying `PointsToUnaligned<T>`.
    /// `final(self)` holds the final `PointsToUnaligned<T>`.
    /// If the final unaligned permission preserves the pointer
    /// and satisfies `ptrs_len_same_valid_value` with it,
    /// `self` is well-formed afterwards.
    pub proof fn as_unaligned_mut(tracked &mut self) -> (tracked out: &mut PointsToUnaligned<T>)
        requires
            self.wf(),
        ensures
            *out == old(self).pt_unaligned(),
            out.wf(),
            final(self).pt_unaligned() == *final(out),
            final(out).ptr() == out.ptr() && PointsToUnaligned::<T>::ptrs_len_same_valid_value(
                *out,
                *final(out),
            ) ==> final(self).wf(),
    {
        let tracked out = self.as_raw_parts_mut();
        let out_ref = out;
        if PointsToUnaligned::<T>::ptrs_len_same_valid_value(*out_ref, *final(out_ref)) {
            PointsToUnaligned::<T>::stays_wf(*out_ref, *final(out_ref));
        }
        out
    }
}

/// Borrows the typed values of elements `[i, j)` of a borrowed slice, in order.
proof fn tracked_slice_elem_refs<'a, T>(tracked v: &'a [T], i: int, j: int) -> (tracked out: Seq<
    &'a TypedValue<T>,
>)
    requires
        0 <= i <= j <= v@.len(),
    ensures
        out.len() == j - i,
        forall|k: int|
            #![trigger out[k]]
            0 <= k < j - i ==> out[k].is_valid() && out[k].value() == v@[i + k],
    decreases j - i,
{
    broadcast use crate::vstd::slice::group_slice_axioms;

    if i == j {
        Seq::tracked_empty()
    } else {
        let tracked mut out = tracked_slice_elem_refs(v, i, j - 1);
        out.tracked_push(TypedValue::valid_ref(crate::vstd::slice::tracked_borrow(v, j - 1)));
        out
    }
}

impl<T> PointsToUnaligned<[T]> {
    /// The number of elements in the slice (the pointer's metadata).
    #[verifier::inline]
    pub open spec fn len(self) -> nat {
        self.ptr()@.metadata as nat
    }

    /// If the permission's associated memory is valid,
    /// returns the slice's elements.
    /// Otherwise, the result is meaningless.
    #[verifier::inline]
    pub open spec fn value(&self) -> Seq<T>
        recommends
            self.is_valid(),
    {
        self.typed_value().value_ref()@
    }

    /// Borrows the permission to the element at index `i`.
    /// If the slice permission is empty, so is the element's.
    pub proof fn borrow_index(tracked &self, i: int) -> (tracked out: &PointsToUnaligned<T>)
        requires
            self.wf(),
            0 <= i < self.len(),
        ensures
            out.ptr() == ptr_mut_from_data::<T>(
                PtrData {
                    addr: (self.ptr()@.addr + i * size_of::<T>()) as usize,
                    provenance: self.ptr()@.provenance,
                    metadata: (),
                    is_real: self.ptr()@.is_real,
                },
            ),
            out.bytes() == self.bytes().subrange(i * size_of::<T>(), (i + 1) * size_of::<T>()),
            self.typed_value().is_valid() ==> {
                &&& out.typed_value().is_valid()
                &&& out.typed_value().value() == self.value()[i]
            },
            self.typed_value().is_empty() ==> out.typed_value().is_empty(),
            out.wf(),
    {
        broadcast use abstract_bytes_decode_slice, crate::vstd::slice::group_slice_axioms;

        let s = size_of::<T>() as int;
        let n = self.len() as int;
        crate::vstd::arithmetic::mul::lemma_mul_inequality(i + 1, n, s);
        crate::vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(s, i, 1);
        crate::vstd::arithmetic::mul::lemma_mul_nonnegative(i, s);

        // The element's bytes
        let tracked (_, tail) = self.tracked_pt_untyped().split_ref((i * s) as nat);
        let tracked (elem, _) = tail.split_ref(s as nat);
        assert(elem.bytes() =~= self.bytes().subrange(i * s, (i + 1) * s));

        // The element's typed value
        let tracked typed_value: &TypedValue<T> = match self.tracked_typed_value() {
            TypedValue::Valid(b) => {
                let tracked v: &[T] = b;
                TypedValue::valid_ref(crate::vstd::slice::tracked_borrow(v, i))
            },
            TypedValue::Empty => &TypedValue::Empty,
        };
        PointsToUnaligned::<T>::from_raw_parts_ref(elem, typed_value, ())
    }

    /// Borrows the permission to elements `[start, end)`.
    /// If the slice permission is empty, so is the subrange's.
    pub proof fn subrange(tracked &self, start: nat, end: nat) -> (tracked out: &PointsToUnaligned<
        [T],
    >)
        requires
            self.wf(),
            start <= end <= self.len(),
        ensures
            out.ptr() == ptr_mut_from_data::<[T]>(
                PtrData {
                    addr: (self.ptr()@.addr + start * size_of::<T>()) as usize,
                    provenance: self.ptr()@.provenance,
                    metadata: (end - start) as usize,
                    is_real: self.ptr()@.is_real,
                },
            ),
            out.bytes() == self.bytes().subrange(
                (start * size_of::<T>()) as int,
                (end * size_of::<T>()) as int,
            ),
            self.typed_value().is_valid() ==> {
                &&& out.typed_value().is_valid()
                &&& out.value() == self.value().subrange(start as int, end as int)
            },
            self.typed_value().is_empty() ==> out.typed_value().is_empty(),
            out.wf(),
    {
        broadcast use abstract_bytes_decode_slice;

        let s = size_of::<T>() as int;
        let n = self.len() as int;
        let i = start as int;
        let j = end as int;
        assert(0 <= i * s <= j * s <= n * s && (j - i) * s == j * s - i * s) by (nonlinear_arith)
            requires
                0 <= i <= j <= n,
                0 <= s,
        ;

        // The subrange's bytes
        let tracked (_, tail) = self.tracked_pt_untyped().split_ref((i * s) as nat);
        let tracked (sub, _) = tail.split_ref(((j - i) * s) as nat);

        // The subrange's typed value
        let tracked typed_value: &TypedValue<[T]> = match self.tracked_typed_value() {
            TypedValue::Valid(b) => {
                let tracked v: &[T] = b;
                TypedValue::from_elems_ref(tracked_slice_elem_refs(v, i, j))
            },
            TypedValue::Empty => &TypedValue::Empty,
        };
        let tracked out = PointsToUnaligned::<[T]>::from_raw_parts_ref(
            sub,
            typed_value,
            (j - i) as usize,
        );

        if self.typed_value().is_valid() {
            let w = out.value();
            // Each element's slot in the subrange's bytes is its slot in `self`'s bytes
            assert forall|k: int| 0 <= k < w.len() implies abstract_bytes_decode::<T>(
                out.bytes().subrange(k * s, (k + 1) * s),
                &#[trigger] w[k],
            ) by {
                assert((k + 1) * s == k * s + s && (k + 1) * s <= (j - i) * s && (i + k) * s == i
                    * s + k * s && (i + k + 1) * s == i * s + (k + 1) * s && (i + k + 1) * s <= n
                    * s) by (nonlinear_arith)
                    requires
                        0 <= k < j - i,
                        j <= n,
                        0 <= s,
                ;
                assert(out.bytes().subrange(k * s, (k + 1) * s) =~= self.bytes().subrange(
                    (i + k) * s,
                    (i + k + 1) * s,
                ));
            }
        }
        out
    }

    /// Borrows a `&PointsToUntyped` as a `&PointsToUnaligned<[T]>`
    /// with an empty typed value of length `len`,
    /// provided that the length matches the bytes.
    pub proof fn from_untyped_ref<'a>(
        tracked pt_untyped: &'a PointsToUntyped,
        len: usize,
    ) -> (tracked out: &'a Self)
        requires
            pt_untyped.wf(),
            pt_untyped.len() == len * size_of::<T>(),
        ensures
            out.ptr()@ == (PtrData {
                addr: pt_untyped.ptr()@.addr,
                provenance: pt_untyped.ptr()@.provenance,
                metadata: len,
                is_real: pt_untyped.ptr()@.is_real,
            }),
            out.bytes() == pt_untyped.bytes(),
            out.typed_value().is_empty(),
            out.wf(),
    {
        let tracked typed_value: &'a TypedValue<[T]> = &TypedValue::Empty;
        PointsToUnaligned::<[T]>::from_raw_parts_ref(pt_untyped, typed_value, len)
    }

    /// Borrows a `&PointsToUntyped` and `tracked &[T]` as a `&PointsToUnaligned<[T]>`
    /// with a valid typed value set to `value`,
    /// provided that the bytes decode to the value.
    pub proof fn from_untyped_with_value_ref<'a>(
        tracked pt_untyped: &'a PointsToUntyped,
        tracked value: &'a [T],
    ) -> (tracked out: &'a Self)
        requires
            pt_untyped.wf(),
            abstract_bytes_decode::<[T]>(pt_untyped.bytes(), value),
        ensures
            out.ptr()@ == (PtrData {
                addr: pt_untyped.ptr()@.addr,
                provenance: pt_untyped.ptr()@.provenance,
                metadata: value@.len() as usize,
                is_real: pt_untyped.ptr()@.is_real,
            }),
            out.bytes() == pt_untyped.bytes(),
            out.typed_value().is_valid(),
            out.typed_value().value_ref() == value,
            out.wf(),
    {
        broadcast use crate::vstd::slice::group_slice_axioms, abstract_bytes_decode_slice;

        assert(value@.len() == crate::vstd::slice::spec_slice_len(value));
        let tracked typed_value = TypedValue::valid_ref(value);
        PointsToUnaligned::<[T]>::from_raw_parts_ref(pt_untyped, typed_value, value@.len() as usize)
    }
}

impl<T> PointsTo<[T]> {
    /// If the permission's associated memory is valid,
    /// returns the slice's elements.
    /// Otherwise, the result is meaningless.
    #[verifier::inline]
    pub open spec fn value(&self) -> Seq<T>
        recommends
            self.is_valid(),
    {
        self.typed_value().value_ref()@
    }

    /// The number of elements in the slice (the pointer's metadata).
    #[verifier::inline]
    pub open spec fn len(self) -> nat {
        self.ptr()@.metadata as nat
    }

    /// A `PointsTo<[T]>` is well-formed exactly when its parts are (`pt_parts_wf_slice`).
    pub proof fn lemma_pt_parts_wf(self)
        ensures
            self.wf() <==> pt_parts_wf_slice(
                self.ptr()@,
                self.pt_unaligned().pt_untyped(),
                self.typed_value(),
            ),
    {
    }

    /// Borrows the valid value as a `&[T]` at the permission's pointer.
    #[verifier::shadow_data]
    pub proof fn borrow_ref(tracked &self) -> (tracked r: &[T])
        requires
            self.wf(),
            self.is_valid(),
        ensures
            r@ == self.value(),
            shared_ref_ptr(shadow_data(r)) == self.ptr() as *const [T],
    {
        PointsTo::<[T]>::lemma_pt_parts_wf(*self);
        let tracked pt_unaligned = self.tracked_pt_unaligned();
        ref_from_parts_slice(
            self.ptr() as *const [T],
            pt_unaligned.tracked_pt_untyped(),
            pt_unaligned.tracked_typed_value(),
        )
    }

    /// This takes a mutable borrow of the `[T]` from a mutable borrow of a `PointsTo<[T]>`.
    /// The pointer of this borrow matches the permission's pointer.
    ///
    /// Writing through the reference updates both the elements and the underlying bytes,
    /// so `final(self)` is well-formed with bytes that decode to the final elements.
    pub proof fn borrow_mut(tracked &mut self) -> (tracked val: &mut [T])
        requires
            self.wf(),
            self.is_valid(),
        ensures
            val@ == old(self).value(),
            mut_ref_ptr(val) == old(self).ptr(),
            final(self).is_valid(),
            final(self).ptr() == old(self).ptr(),
            final(self).value() == final(val)@,
            final(self).wf(),
    {
        let ghost old_self = *self;
        let self_ref = self;
        PointsTo::<[T]>::lemma_pt_parts_wf(old_self);
        let tracked (pt_untyped, typed_value) = self.as_raw_parts_mut().as_raw_parts_mut();
        let tracked val = mut_ref_from_parts_slice(old_self.ptr(), pt_untyped, typed_value);
        PointsTo::<[T]>::lemma_pt_parts_wf(*final(self_ref));
        val
    }

    /// Borrows the permission to the element at index `i`.
    /// If the slice permission is empty, so is the element's.
    pub proof fn borrow_index(tracked &self, i: int) -> (tracked out: &PointsTo<T>)
        requires
            self.wf(),
            0 <= i < self.len(),
        ensures
            out.ptr() == ptr_mut_from_data::<T>(
                PtrData {
                    addr: (self.ptr()@.addr + i * size_of::<T>()) as usize,
                    provenance: self.ptr()@.provenance,
                    metadata: (),
                    is_real: self.ptr()@.is_real,
                },
            ),
            out.bytes() == self.bytes().subrange(i * size_of::<T>(), (i + 1) * size_of::<T>()),
            self.typed_value().is_valid() ==> {
                &&& out.typed_value().is_valid()
                &&& out.typed_value().value() == self.value()[i]
            },
            self.typed_value().is_empty() ==> out.typed_value().is_empty(),
            out.wf(),
    {
        let tracked elem = self.tracked_pt_unaligned().borrow_index(i);
        let addr = self.ptr()@.addr;
        // The element's address doesn't overflow:
        // if it's not zero-sized, its first byte is in `self`'s bytes.
        let s = size_of::<T>() as int;
        if s > 0 {
            crate::vstd::arithmetic::mul::lemma_mul_strict_inequality(i, self.len() as int, s);
            let tracked bytes = self.tracked_pt_unaligned().tracked_pt_untyped();
            bytes.provenance_not_none();
            bytes.ptr_bounds();
        } else {
            assert(i * s == 0) by (nonlinear_arith)
                requires
                    s == 0,
            ;
        }
        PointsTo::<T>::lemma_satisfies_alignment_offset(addr, i as nat);
        elem.as_aligned()
    }

    /// Borrows the permission to elements `[start, end)`.
    /// If the slice permission is empty, so is the subrange's.
    pub proof fn subrange(tracked &self, start: nat, end: nat) -> (tracked out: &PointsTo<[T]>)
        requires
            self.wf(),
            start <= end <= self.len(),
        ensures
            out.ptr() == ptr_mut_from_data::<[T]>(
                PtrData {
                    addr: (self.ptr()@.addr + start * size_of::<T>()) as usize,
                    provenance: self.ptr()@.provenance,
                    metadata: (end - start) as usize,
                    is_real: self.ptr()@.is_real,
                },
            ),
            out.bytes() == self.bytes().subrange(
                (start * size_of::<T>()) as int,
                (end * size_of::<T>()) as int,
            ),
            self.typed_value().is_valid() ==> {
                &&& out.typed_value().is_valid()
                &&& out.value() == self.value().subrange(start as int, end as int)
            },
            self.typed_value().is_empty() ==> out.typed_value().is_empty(),
            out.wf(),
    {
        let tracked sub = self.tracked_pt_unaligned().subrange(start, end);
        let addr = self.ptr()@.addr;
        // The subrange's address doesn't overflow:
        // if `self` isn't zero-sized, its bytes are in bounds of its provenance.
        let s = size_of::<T>() as int;
        let n = self.len() as int;
        assert(0 <= start * s <= n * s) by (nonlinear_arith)
            requires
                start <= n,
                0 <= s,
        ;
        if n * s > 0 {
            let tracked bytes = self.tracked_pt_unaligned().tracked_pt_untyped();
            bytes.provenance_not_none();
            bytes.ptr_bounds();
        }
        PointsTo::<T>::lemma_satisfies_alignment_offset(addr, start);
        sub.as_aligned()
    }

    /// Borrows a `&PointsToUntyped` as a `&PointsTo<[T]>`
    /// with an empty typed value of length `len`,
    /// provided that the length matches the bytes and the `PointsToUntyped`'s pointer is aligned.
    pub proof fn from_untyped_ref<'a>(
        tracked pt_untyped: &'a PointsToUntyped,
        len: usize,
    ) -> (tracked out: &'a Self)
        requires
            pt_untyped.wf(),
            pt_untyped.len() == len * size_of::<T>(),
            Self::satisfies_alignment(pt_untyped.ptr()@.addr),
        ensures
            out.ptr()@ == (PtrData {
                addr: pt_untyped.ptr()@.addr,
                provenance: pt_untyped.ptr()@.provenance,
                metadata: len,
                is_real: pt_untyped.ptr()@.is_real,
            }),
            out.bytes() == pt_untyped.bytes(),
            out.typed_value().is_empty(),
            out.wf(),
    {
        PointsToUnaligned::<[T]>::from_untyped_ref(pt_untyped, len).as_aligned()
    }

    /// Borrows a `&PointsToUntyped` and `tracked &[T]` as a `&PointsTo<[T]>`
    /// with a valid typed value set to `value`,
    /// provided that the bytes decode to the value and the `PointsToUntyped`'s pointer is aligned.
    pub proof fn from_untyped_with_value_ref<'a>(
        tracked pt_untyped: &'a PointsToUntyped,
        tracked value: &'a [T],
    ) -> (tracked out: &'a Self)
        requires
            pt_untyped.wf(),
            abstract_bytes_decode::<[T]>(pt_untyped.bytes(), value),
            Self::satisfies_alignment(pt_untyped.ptr()@.addr),
        ensures
            out.ptr()@ == (PtrData {
                addr: pt_untyped.ptr()@.addr,
                provenance: pt_untyped.ptr()@.provenance,
                metadata: value@.len() as usize,
                is_real: pt_untyped.ptr()@.is_real,
            }),
            out.bytes() == pt_untyped.bytes(),
            out.typed_value().is_valid(),
            out.typed_value().value_ref() == value,
            out.wf(),
    {
        PointsToUnaligned::<[T]>::from_untyped_with_value_ref(pt_untyped, value).as_aligned()
    }

    /// Borrows a `[T]` permission as an unaligned permission to one bigger integer `V`, under the following conditions:
    ///
    /// (1) `T` and `V` are integer types whose bytes decode to the natural number which represents them (`DecodesToNat`),
    /// where the bit encoding of a `V` can be viewed as the bit encoding for multiple `T`s
    /// (as defined precisely in the trait `CompatibleSmallerBaseFor<V>`).
    ///
    /// (2) The permission is well-formed and its memory is initialized.
    ///
    /// (3) `self.len() * size_of::<T>() == size_of::<V>()`.
    ///
    /// The `V`'s value is the integer with the `T`s as its digits,
    /// in this platform's endianness (`to_big_from_digits`),
    /// and the bytes are unchanged.
    /// Unlike `as_big_aligned`, there is no alignment precondition.
    // We require the `'static` bound because the new typed value is borrowed through `tracked_static_ref`:
    // it isn't stored anywhere that could be borrowed for `self`'s lifetime.
    // This bound is satisfied by all the unsigned primitive integers,
    // which are `vstd`'s only `DecodesToNat` impls.
    pub proof fn as_big_unaligned<V>(tracked &self) -> (tracked out: &PointsToUnaligned<V>) where
        T: DecodesToNat + CompatibleSmallerBaseFor<V>,
        V: DecodesToNat + 'static,

        requires
            self.wf(),
            self.is_valid(),
            self.len() * size_of::<T>() == size_of::<V>(),
        ensures
            out.ptr() == ptr_mut_from_data::<V>(
                PtrData {
                    addr: self.ptr()@.addr,
                    provenance: self.ptr()@.provenance,
                    metadata: (),
                    is_real: self.ptr()@.is_real,
                },
            ),
            out.bytes() == self.bytes(),
            out.is_valid(),
            out.value() as int == to_big_from_digits::<V, T>(self.value()).index(0),
            out.wf(),
    {
        broadcast use abstract_bytes_decode_slice, EndianNat::exp_properties;

        let ghost digits = self.value();
        let ghost k = digits.len() as int;
        let ghost s = size_of::<T>() as int;
        T::lemma_base_size();
        T::bits_to_base();
        V::lemma_base_size();
        // Each element is a digit in base `T`, since its bytes decode to it
        assert forall|i: int| 0 <= i < k implies {
            &&& 0 <= (#[trigger] digits[i] as int) < T::base()
            &&& T::decode(self.bytes().subrange(i * s, (i + 1) * s), &digits[i], arbitrary())
        } by {
            assert(0 <= i * s && (i + 1) * s <= k * s) by (nonlinear_arith)
                requires
                    0 <= i < k,
                    s >= 0,
            ;
            let chunk = self.bytes().subrange(i * s, (i + 1) * s);
            T::lemma_decode(chunk, digits[i]);
            type_representation_implements_encode_decode::<T>(&digits[i], chunk);
            bytes_to_endian(chunk).to_nat_properties();
        }
        // The elements are one digit in base `V`
        assert(k == EndianNat::<T>::exp::<V>()) by {
            assert(s > 0) by (nonlinear_arith)
                requires
                    T::bits() == 8 * s,
                    T::bits() > 1,
            ;
            assert((8 * (k * s)) / (8 * s) == k) by (nonlinear_arith)
                requires
                    s > 0,
            ;
        }
        to_big_from_digits_single::<V, T>(digits);
        to_endian_from_digits::<T>(digits).to_nat_properties();
        let ghost n = to_big_from_digits::<V, T>(digits).index(0);
        V::lemma_from_nat(n as nat);
        let ghost v = V::from_nat(n as nat);
        lemma_decode_to_big::<V, T>(self.bytes(), digits, v);
        V::lemma_decode(self.bytes(), v);
        type_representation_implements_encode_decode::<V>(&v, self.bytes());

        let tracked typed_value: &TypedValue<V> = crate::vstd::modes::tracked_static_ref(
            TypedValue::Valid(Tracked(tracked_from_spec(v))),
        );
        PointsToUnaligned::<V>::from_raw_parts_ref(self.as_untyped(), typed_value, ())
    }

    /// Borrows a `[T]` permission as an aligned permission to one bigger integer `V`, under the following conditions:
    ///
    /// (1) `T` and `V` are integer types whose bytes decode to the natural number which represents them (`DecodesToNat`),
    /// where the bit encoding of a `V` can be viewed as the bit encoding for multiple `T`s
    /// (as defined precisely in the trait `CompatibleSmallerBaseFor<V>`).
    ///
    /// (2) The permission is well-formed and its memory is initialized.
    ///
    /// (3) `self.len() * size_of::<T>() == size_of::<V>()`.
    ///
    /// (4) The pointer's address is aligned to `V`.
    ///
    /// The `V`'s value is the integer with the `T`s as its digits,
    /// in this platform's endianness (`to_big_from_digits`),
    /// and the bytes are unchanged.
    // `V: 'static` for the same reason as `as_big_unaligned`.
    pub proof fn as_big_aligned<V>(tracked &self) -> (tracked out: &PointsTo<V>) where
        T: DecodesToNat + CompatibleSmallerBaseFor<V>,
        V: DecodesToNat + 'static,

        requires
            self.wf(),
            self.is_valid(),
            self.len() * size_of::<T>() == size_of::<V>(),
            self.ptr()@.addr as int % align_of::<V>() as int == 0,
        ensures
            out.ptr() == ptr_mut_from_data::<V>(
                PtrData {
                    addr: self.ptr()@.addr,
                    provenance: self.ptr()@.provenance,
                    metadata: (),
                    is_real: self.ptr()@.is_real,
                },
            ),
            out.bytes() == self.bytes(),
            out.is_valid(),
            out.value() as int == to_big_from_digits::<V, T>(self.value()).index(0),
            out.wf(),
    {
        self.as_big_unaligned::<V>().as_aligned()
    }
}

pub broadcast group group_points_to_lemmas {
    SeqPointsTo::lemma_ptrs_len_same_untyped,
    PTTypedValue::lemma_ptrs_len_same_valid_value,
}

} // verus!
