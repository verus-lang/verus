#![allow(unused_imports)]

use super::super::layout::*;
use super::super::prelude::*;
#[cfg(verus_keep_ghost)]
use super::super::type_representation::*;
use super::ptr_model::Provenance;

verus! {

broadcast use super::super::seq::group_seq_axioms;
// https://github.com/minirust/minirust/blob/master/spec/mem/interface.md#abstract-bytes

/// The Rust memory model treats memory as a sequence of abstract bytes. Each byte is uninitialized or initialized.
/// An initialized byte may optionally have a provenance.
pub enum AbstractByte {
    Uninit,
    Init(u8, Option<Provenance>),
}

impl AbstractByte {
    /// Returns true if all `AbstractByte`s in this sequence are `Init`.
    pub open spec fn all_init(bytes: Seq<Self>) -> bool {
        bytes.all(
            |b|
                match b {
                    AbstractByte::Init(_, _) => true,
                    _ => false,
                },
        )
    }

    /// Returns the Provenance shared by all of the (initialized) bytes in the sequence.
    /// If some bytes are uninitialized, or if some bytes do not share the same provenance (including having no provenance),
    /// then `Provenance::None` is returned.
    pub open spec fn shared_provenance(bytes: Seq<Self>) -> Provenance
        decreases bytes.len(),
    {
        if bytes.len() == 0 {
            Provenance::None
        } else if bytes.len() == 1 {
            bytes.last().provenance_or_null()
        } else {
            let last_p = bytes.last().provenance_or_null();
            if Self::shared_provenance(bytes.drop_last()) == last_p {
                last_p
            } else {
                Provenance::None
            }
        }
    }

    /// The byte value associated with this `AbstractByte`.
    pub open spec fn byte(self) -> u8
        recommends
            self is Init,
    {
        self->0
    }

    /// The optional `Provenance` associated with this `AbstractByte`.
    pub open spec fn provenance(self) -> Option<Provenance> {
        match self {
            AbstractByte::Init(_, p) => p,
            _ => None,
        }
    }

    /// The `Provenance` associated with this `AbstractByte`, if there is one, otherwise `Provenance::None`.
    pub open spec fn provenance_or_null(self) -> Provenance {
        match self.provenance() {
            Some(p) => p,
            _ => Provenance::None,
        }
    }
}

/// Can the given value be encoded into the abstract bytes?
pub uninterp spec fn abstract_bytes_encode<T: ?Sized>(value: &T, bytes: Seq<AbstractByte>) -> bool;

/// Can the given abstract bytes be decoded to the given value?
pub uninterp spec fn abstract_bytes_decode<T: ?Sized>(bytes: Seq<AbstractByte>, value: &T) -> bool;

/// For any type `T`, the abstract byte encoding must match the size of the type.
pub broadcast axiom fn abstract_bytes_encode_decode_len<T: ?Sized>(
    value: &T,
    bytes: Seq<AbstractByte>,
)
    ensures
        #![trigger abstract_bytes_encode::<T>(value, bytes)]
        #![trigger abstract_bytes_decode::<T>(bytes, value)]
        abstract_bytes_encode::<T>(&value, bytes) ==> bytes.len() == spec_size_of_val::<T>(value),
        abstract_bytes_decode::<T>(bytes, &value) ==> bytes.len() == spec_size_of_val::<T>(value),
;

/// The abstract byte encoding can always be decoded back into the same value
pub axiom fn encode_decode_inverse<T: ?Sized>(tracked value: &T)
    ensures
        forall|bytes| #[trigger]
            abstract_bytes_encode::<T>(value, bytes) ==> abstract_bytes_decode::<T>(bytes, value),
;

/// For types whose `TypeRepresentation` encoding does not depend on shadow data,
/// the uninterp `abstract_bytes_decode` and `abstract_bytes_encode` match exactly
/// the concrete encoding on `TypeRepresentation`.
pub broadcast axiom fn type_representation_implements_encode_decode<T: ?Sized + TypeRepresentation>(
    value: &T,
    bytes: Seq<AbstractByte>,
)
    requires
        T::can_be_encoded(),
        !T::encoding_depends_on_shadow_data(),
    ensures
        #![trigger abstract_bytes_encode::<T>(value, bytes)]
        #![trigger abstract_bytes_decode::<T>(bytes, value)]
        #![trigger T::encode(value, arbitrary(), bytes)]
        #![trigger T::decode(bytes, value, arbitrary())]
        abstract_bytes_encode::<T>(value, bytes) <==> T::encode(value, arbitrary(), bytes),
        abstract_bytes_decode::<T>(bytes, value) <==> T::decode(bytes, value, arbitrary()),
;

/// The bytes decode to a slice exactly when there is one `size_of::<T>()`-byte slot per element,
/// and each slot decodes to its element.
pub broadcast axiom fn abstract_bytes_decode_slice<T>(bytes: Seq<AbstractByte>, v: &[T])
    ensures
        #[trigger] abstract_bytes_decode::<[T]>(bytes, v) <==> {
            &&& bytes.len() == v@.len() * size_of::<T>()
            &&& forall|i: int|
                #![trigger v@[i]]
                0 <= i < v@.len() ==> abstract_bytes_decode::<T>(
                    bytes.subrange(i * size_of::<T>(), (i + 1) * size_of::<T>()),
                    &v@[i],
                )
        },
;

pub broadcast group group_abstract_bytes_axioms {
    abstract_bytes_encode_decode_len,
    type_representation_implements_encode_decode,
    abstract_bytes_decode_slice,
}

} // verus!
