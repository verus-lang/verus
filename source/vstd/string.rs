#![feature(rustc_attrs)]
#![allow(unused_imports)]

#[cfg(all(feature = "alloc", not(verus_verify_core)))]
use alloc::str::Chars;
#[cfg(all(feature = "alloc", not(verus_verify_core)))]
use alloc::string::{self, String, ToString};
#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
use core::ops::{Bound, Range, RangeFrom, RangeFull, RangeInclusive, RangeTo, RangeToInclusive};
#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
use core::slice::SliceIndex;

use super::prelude::*;
use super::seq::Seq;
use super::slice::*;
#[cfg(all(verus_keep_ghost, feature = "alloc", not(verus_verify_core)))]
use super::std_specs::fmt::DisplaySpec;
#[cfg(verus_keep_ghost)]
#[cfg(all(feature = "alloc", not(verus_verify_core)))]
use super::std_specs::iter::IteratorSpec;
#[cfg(verus_keep_ghost)]
use super::std_specs::range::{
    ExRange, RangeBoundsSpec, slice_range_end, slice_range_start, slice_range_valid,
    spec_range_inclusive_is_empty,
};
use super::utf8::*;
use super::view::*;

#[cfg(verus_keep_ghost)]
#[cfg(not(verus_verify_core))]
use super::std_specs::cmp::PartialEqSpecImpl;

verus! {

broadcast use {super::seq::group_seq_lemmas, super::slice::group_slice_axioms};

#[cfg(not(verus_verify_core))]
impl View for str {
    type V = Seq<char>;

    uninterp spec fn view(&self) -> Seq<char>;
}

#[cfg(not(verus_verify_core))]
impl DeepView for str {
    type V = Seq<char>;

    open spec fn deep_view(&self) -> Seq<char> {
        self.view()
    }
}

#[cfg(verus_keep_ghost)]
#[cfg(not(verus_verify_core))]
impl PartialEqSpecImpl for str {
    open spec fn obeys_eq_spec() -> bool {
        true
    }

    open spec fn eq_spec(&self, other: &str) -> bool {
        self@ == other@
    }
}

#[cfg(not(verus_verify_core))]
pub trait StringSliceAdditionalSpecFns {
    spec fn spec_bytes(&self) -> Seq<u8>;
}

#[cfg(not(verus_verify_core))]
impl StringSliceAdditionalSpecFns for str {
    open spec fn spec_bytes(&self) -> Seq<u8> {
        encode_utf8(self@)
    }
}

#[cfg(not(verus_verify_core))]
pub open spec fn is_ascii(s: &str) -> bool {
    is_ascii_chars(s@)
}

#[cfg(not(verus_verify_core))]
pub broadcast proof fn is_ascii_spec_bytes(s: &str)
    ensures
        #[trigger] is_ascii(s) ==> #[trigger] s.spec_bytes() =~= Seq::new(
            s@.len(),
            |i| s@.index(i) as u8,
        ),
{
    if (is_ascii(s)) {
        is_ascii_chars_encode_utf8(s@);
    }
}

#[cfg(not(verus_verify_core))]
pub broadcast proof fn is_ascii_concat(s1: &str, s2: &str, s3: &str)
    requires
        s1@ =~= s2@ + s3@,
    ensures
        #![trigger s2@ + s3@, is_ascii(s1), is_ascii(s2), is_ascii(s3)]
        is_ascii(s1) <==> is_ascii(s2) && is_ascii(s3),
{
    broadcast use is_ascii_chars_concat;

    if (is_ascii(s1)) {
        is_ascii_chars_concat(s1@, s2@, s3@);
    }
}

#[cfg(not(verus_verify_core))]
#[verifier::when_used_as_spec(is_ascii)]
pub assume_specification[ str::is_ascii ](s: &str) -> (b: bool)
    ensures
        b == is_ascii(s),
;

#[cfg(all(feature = "alloc", not(verus_verify_core)))]
use crate::alloc::borrow::ToOwned;

#[cfg(all(feature = "alloc", not(verus_verify_core)))]
pub assume_specification[ str::to_owned ](s: &str) -> (res: String)
    ensures
        s@ == res@,
;

#[cfg(not(verus_verify_core))]
pub assume_specification[ str::as_bytes ](s: &str) -> (b: &[u8])
    ensures
        b@ == s.spec_bytes(),
    opens_invariants none
    no_unwind
;

#[cfg(not(verus_verify_core))]
#[verifier::allow_in_spec]
pub assume_specification[ str::len ](s: &str) -> usize
    returns
        s.spec_bytes().len() as usize,
    opens_invariants none
    no_unwind
;

#[cfg(not(verus_verify_core))]
#[verifier::allow_in_spec]
pub assume_specification[ str::is_empty ](s: &str) -> bool
    returns
        s@.len() == 0,
    opens_invariants none
    no_unwind
;

#[cfg(not(verus_verify_core))]
#[verifier::allow_in_spec]
pub assume_specification[ str::is_char_boundary ](s: &str, index: usize) -> bool
    returns
        is_char_boundary(s.spec_bytes(), index as int),
;

#[cfg(not(verus_verify_core))]
pub assume_specification[ str::split_at ](s: &str, mid: usize) -> (res: (&str, &str))
    requires
        is_char_boundary(s.spec_bytes(), mid as int),
    ensures
        res.0.spec_bytes() =~= s.spec_bytes()[..mid],
        res.1.spec_bytes() =~= s.spec_bytes()[mid..],
;

// `verus_keep_ghost` only: a plain cargo build can't name `Pattern` (nightly `pattern`
// feature), but `--is-core` still needs the trait registered.
#[cfg(verus_keep_ghost)]
#[verifier::external_trait_specification]
#[verifier::external_trait_extension(PatternSpec via PatternSpecImpl)]
pub trait ExPattern: Sized {
    type ExternalTraitSpecificationFor: core::str::pattern::Pattern;

    /// When false, the `str` search methods give no guarantees for this pattern.
    #[verifier::prophetic]
    spec fn obeys_pattern_spec(&self) -> bool;

    /// True iff this pattern instance matches exactly the bytes haystack[start..end).
    /// See `pattern_matches_at` for the char-indexed view.
    #[verifier::prophetic]
    spec fn matches_at_bytes(&self, haystack: Seq<u8>, start: int, end: int) -> bool;

    type Searcher<'a>: core::str::pattern::Searcher<'a>;

    fn into_searcher(self, haystack: &str) -> (r: Self::Searcher<'_>)
        ensures
            self.obeys_pattern_spec() ==> searcher_built_from(
                r,
                haystack,
                |b: Seq<u8>, i: int, j: int| self.matches_at_bytes(b, i, j),
            ),
    ;

    // `str::contains`/`starts_with`/`ends_with` call these, and impls may override them.
    fn is_contained_in(self, haystack: &str) -> (r: bool)
        ensures
            self.obeys_pattern_spec() ==> r == str_has_match(
                haystack,
                |b: Seq<u8>, i: int, j: int| self.matches_at_bytes(b, i, j),
                false,
                false,
            ),
    ;

    fn is_prefix_of(self, haystack: &str) -> (r: bool)
        ensures
            self.obeys_pattern_spec() ==> r == str_has_match(
                haystack,
                |b: Seq<u8>, i: int, j: int| self.matches_at_bytes(b, i, j),
                true,
                false,
            ),
    ;

    fn is_suffix_of<'a>(self, haystack: &'a str) -> (r: bool) where
        Self::Searcher<'a>: core::str::pattern::ReverseSearcher<'a>,

        ensures
            self.obeys_pattern_spec() ==> r == str_has_match(
                haystack,
                |b: Seq<u8>, i: int, j: int| self.matches_at_bytes(b, i, j),
                false,
                true,
            ),
    ;
}

/// `matches` holds between the byte offsets of some chars `start <= end` of `haystack`, with
/// `start` at the beginning if `at_start` and `end` at the end if `at_end`. `ExPattern` can't
/// name `pattern_matches_at` (`Self: Pattern` isn't known there), so it states its specs with this.
#[cfg(not(verus_verify_core))]
pub open spec fn str_has_match(
    haystack: &str,
    matches: spec_fn(Seq<u8>, int, int) -> bool,
    at_start: bool,
    at_end: bool,
) -> bool {
    exists|start: int, end: int|
        #![trigger char_offset(haystack@, start), char_offset(haystack@, end)]
        {
            &&& 0 <= start <= end <= haystack@.len()
            &&& at_start ==> start == 0
            &&& at_end ==> end == haystack@.len()
            &&& matches(
                haystack.spec_bytes(),
                char_offset(haystack@, start),
                char_offset(haystack@, end),
            )
        }
}

#[cfg(verus_verify_core)]
pub uninterp spec fn str_has_match(
    haystack: &str,
    matches: spec_fn(Seq<u8>, int, int) -> bool,
    at_start: bool,
    at_end: bool,
) -> bool;

/// Byte offset of the char at index `i` in `chars`' UTF-8 encoding.
pub open spec fn char_offset(chars: Seq<char>, i: int) -> int {
    encode_utf8(chars.subrange(0, i)).len() as int
}

/// `pat` matches the chars haystack[start..end): `matches_at_bytes` between their byte offsets.
#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
#[verifier::prophetic]
pub open spec fn pattern_matches_at<P: core::str::pattern::Pattern>(
    pat: P,
    haystack: Seq<char>,
    start: int,
    end: int,
) -> bool {
    &&& 0 <= start <= end <= haystack.len()
    &&& pat.matches_at_bytes(
        encode_utf8(haystack),
        char_offset(haystack, start),
        char_offset(haystack, end),
    )
}

/// A byte match a searcher can report: `Searcher` only returns indices on char boundaries.
#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
#[verifier::prophetic]
pub open spec fn pattern_matches_at_boundaries<P: core::str::pattern::Pattern>(
    pat: P,
    haystack: Seq<char>,
    start: int,
    end: int,
) -> bool {
    &&& pat.matches_at_bytes(encode_utf8(haystack), start, end)
    &&& is_char_offset(haystack, start)
    &&& is_char_offset(haystack, end)
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
/// Shared by the `&str`-like `Pattern` impls: matches exactly the bytes of `pat`.
pub open spec fn str_pattern_matches_at_bytes(pat: Seq<char>, h: Seq<u8>, i: int, j: int) -> bool {
    0 <= i <= j <= h.len() && h.subrange(i, j) =~= encode_utf8(pat)
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
/// Shared by the char-set `Pattern` impls: matches the bytes of any single char in `set`.
pub open spec fn char_set_matches_at_bytes(set: Seq<char>, h: Seq<u8>, i: int, j: int) -> bool {
    0 <= i <= j <= h.len() && exists|c: char|
        set.contains(c) && h.subrange(i, j) =~= encode_scalar(c as u32)
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
impl PatternSpecImpl for char {
    open spec fn obeys_pattern_spec(&self) -> bool {
        true
    }

    open spec fn matches_at_bytes(&self, haystack: Seq<u8>, start: int, end: int) -> bool {
        0 <= start <= end <= haystack.len() && haystack.subrange(start, end) =~= encode_scalar(
            *self as u32,
        )
    }
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
impl<'b> PatternSpecImpl for &'b str {
    open spec fn obeys_pattern_spec(&self) -> bool {
        true
    }

    open spec fn matches_at_bytes(&self, haystack: Seq<u8>, start: int, end: int) -> bool {
        str_pattern_matches_at_bytes(self@, haystack, start, end)
    }
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
impl<'b> PatternSpecImpl for &'b [char] {
    open spec fn obeys_pattern_spec(&self) -> bool {
        true
    }

    open spec fn matches_at_bytes(&self, haystack: Seq<u8>, start: int, end: int) -> bool {
        char_set_matches_at_bytes(self@, haystack, start, end)
    }
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
impl<const N: usize> PatternSpecImpl for [char; N] {
    open spec fn obeys_pattern_spec(&self) -> bool {
        true
    }

    open spec fn matches_at_bytes(&self, haystack: Seq<u8>, start: int, end: int) -> bool {
        char_set_matches_at_bytes(self@, haystack, start, end)
    }
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
impl<'b, const N: usize> PatternSpecImpl for &'b [char; N] {
    open spec fn obeys_pattern_spec(&self) -> bool {
        true
    }

    open spec fn matches_at_bytes(&self, haystack: Seq<u8>, start: int, end: int) -> bool {
        char_set_matches_at_bytes(self@, haystack, start, end)
    }
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
impl<'b, 'c> PatternSpecImpl for &'c &'b str {
    open spec fn obeys_pattern_spec(&self) -> bool {
        true
    }

    open spec fn matches_at_bytes(&self, haystack: Seq<u8>, start: int, end: int) -> bool {
        str_pattern_matches_at_bytes(self@, haystack, start, end)
    }
}

#[cfg(all(feature = "alloc", verus_keep_ghost, not(verus_verify_core)))]
impl<'b> PatternSpecImpl for &'b String {
    open spec fn obeys_pattern_spec(&self) -> bool {
        true
    }

    open spec fn matches_at_bytes(&self, haystack: Seq<u8>, start: int, end: int) -> bool {
        str_pattern_matches_at_bytes(self@, haystack, start, end)
    }
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
impl<F: FnMut(char) -> bool> PatternSpecImpl for F {
    // The closure must accept every char, and can't promise both results for one char
    // (NAND rather than XOR: closure `ensures` axioms only go one way).
    #[verifier::prophetic]
    open spec fn obeys_pattern_spec(&self) -> bool {
        &&& forall|c: char| #[trigger] self.requires((c,))
        &&& forall|c: char| !(self.ensures((c,), true) && self.ensures((c,), false))
    }

    #[verifier::prophetic]
    open spec fn matches_at_bytes(&self, haystack: Seq<u8>, start: int, end: int) -> bool {
        0 <= start <= end <= haystack.len() && exists|c: char|
            self.ensures((c,), true) && haystack.subrange(start, end) =~= encode_scalar(c as u32)
    }
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
/// `h`'s bytes between the offsets of chars `i` and `j` encode `pat` iff `h[i..j]` is `pat`.
proof fn lemma_encode_utf8_subrange_eq(h: Seq<char>, i: int, j: int, pat: Seq<char>)
    requires
        0 <= i <= j <= h.len(),
    ensures
        0 <= char_offset(h, i) <= char_offset(h, j) <= encode_utf8(h).len(),
        (encode_utf8(h).subrange(char_offset(h, i), char_offset(h, j)) == encode_utf8(pat)) <==> (
        h.subrange(i, j) == pat),
{
    if i < j {
        lemma_encode_utf8_len_strictly_monotonic(h, i, j);
    }
    assert(h.subrange(0, h.len() as int) =~= h);
    if j < h.len() {
        lemma_encode_utf8_len_strictly_monotonic(h, j, h.len() as int);
    }
    lemma_encode_utf8_subrange(h, i, j);
    encode_utf8_decode_utf8(h.subrange(i, j));
    encode_utf8_decode_utf8(pat);
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
/// Shared by the single-char patterns: the bytes between chars `i` and `j` encode `c` iff
/// `h[i..j]` is just `c`.
proof fn lemma_one_char_subrange(h: Seq<char>, i: int, j: int)
    requires
        0 <= i <= j <= h.len(),
    ensures
        0 <= char_offset(h, i) <= char_offset(h, j) <= encode_utf8(h).len(),
        forall|c: char|
            (encode_utf8(h).subrange(char_offset(h, i), char_offset(h, j))
                =~= #[trigger] encode_scalar(c as u32)) <==> (j == i + 1 && h[i] == c),
{
    assert forall|c: char|
        (encode_utf8(h).subrange(char_offset(h, i), char_offset(h, j)) =~= #[trigger] encode_scalar(
            c as u32,
        )) <==> (j == i + 1 && h[i] == c) by {
        encode_utf8_push(Seq::empty(), c);
        assert(Seq::<char>::empty().push(c) =~= seq![c]);
        assert(encode_utf8(Seq::<char>::empty()) =~= Seq::<u8>::empty());
        assert(Seq::<u8>::empty() + encode_scalar(c as u32) =~= encode_scalar(c as u32));
        lemma_encode_utf8_subrange_eq(h, i, j, seq![c]);
        if j == i + 1 && h[i] == c {
            assert(h.subrange(i, j) =~= seq![c]);
        }
        if h.subrange(i, j) == seq![c] {
            assert(h.subrange(i, j).len() == 1 && h.subrange(i, j)[0] == h[i]);
        }
    }
    lemma_encode_utf8_subrange_eq(h, i, j, h.subrange(i, j));
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
proof fn lemma_char_set_matches(set: Seq<char>, h: Seq<char>, i: int, j: int)
    ensures
        (0 <= i <= j <= h.len() && char_set_matches_at_bytes(
            set,
            encode_utf8(h),
            char_offset(h, i),
            char_offset(h, j),
        )) <==> (0 <= i && j == i + 1 && j <= h.len() && set.contains(h[i])),
{
    if 0 <= i <= j <= h.len() {
        lemma_one_char_subrange(h, i, j);
        if j == i + 1 && set.contains(h[i]) {
            assert(encode_utf8(h).subrange(char_offset(h, i), char_offset(h, j)) =~= encode_scalar(
                h[i] as u32,
            ));
        }
    }
}

// The char-indexed meaning of `pattern_matches_at` for std's own patterns.
#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub broadcast proof fn lemma_pattern_matches_at_char(pat: char, h: Seq<char>, i: int, j: int)
    ensures
        #[trigger] pattern_matches_at(pat, h, i, j) <==> 0 <= i && j == i + 1 && j <= h.len()
            && h[i] == pat,
{
    if 0 <= i <= j <= h.len() {
        lemma_one_char_subrange(h, i, j);
    }
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub broadcast proof fn lemma_pattern_matches_at_str(pat: &str, h: Seq<char>, i: int, j: int)
    ensures
        #[trigger] pattern_matches_at(pat, h, i, j) <==> 0 <= i <= j <= h.len() && h.subrange(i, j)
            == pat@,
{
    if 0 <= i <= j <= h.len() {
        lemma_encode_utf8_subrange_eq(h, i, j, pat@);
    }
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub broadcast proof fn lemma_pattern_matches_at_str_ref(pat: &&str, h: Seq<char>, i: int, j: int)
    ensures
        #[trigger] pattern_matches_at(pat, h, i, j) <==> 0 <= i <= j <= h.len() && h.subrange(i, j)
            == pat@,
{
    if 0 <= i <= j <= h.len() {
        lemma_encode_utf8_subrange_eq(h, i, j, pat@);
    }
}

#[cfg(all(feature = "alloc", verus_keep_ghost, not(verus_verify_core)))]
pub broadcast proof fn lemma_pattern_matches_at_string_ref(
    pat: &String,
    h: Seq<char>,
    i: int,
    j: int,
)
    ensures
        #[trigger] pattern_matches_at(pat, h, i, j) <==> 0 <= i <= j <= h.len() && h.subrange(i, j)
            == pat@,
{
    if 0 <= i <= j <= h.len() {
        lemma_encode_utf8_subrange_eq(h, i, j, pat@);
    }
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub broadcast proof fn lemma_pattern_matches_at_char_slice(
    pat: &[char],
    h: Seq<char>,
    i: int,
    j: int,
)
    ensures
        #[trigger] pattern_matches_at(pat, h, i, j) <==> 0 <= i && j == i + 1 && j <= h.len()
            && pat@.contains(h[i]),
{
    lemma_char_set_matches(pat@, h, i, j);
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub broadcast proof fn lemma_pattern_matches_at_char_array<const N: usize>(
    pat: [char; N],
    h: Seq<char>,
    i: int,
    j: int,
)
    ensures
        #[trigger] pattern_matches_at(pat, h, i, j) <==> 0 <= i && j == i + 1 && j <= h.len()
            && pat@.contains(h[i]),
{
    lemma_char_set_matches(pat@, h, i, j);
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub broadcast proof fn lemma_pattern_matches_at_char_array_ref<const N: usize>(
    pat: &[char; N],
    h: Seq<char>,
    i: int,
    j: int,
)
    ensures
        #[trigger] pattern_matches_at(pat, h, i, j) <==> 0 <= i && j == i + 1 && j <= h.len()
            && pat@.contains(h[i]),
{
    lemma_char_set_matches(pat@, h, i, j);
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub broadcast proof fn lemma_pattern_matches_at_pred<F: FnMut(char) -> bool>(
    pat: F,
    h: Seq<char>,
    i: int,
    j: int,
)
    ensures
        #[trigger] pattern_matches_at(pat, h, i, j) <==> 0 <= i && j == i + 1 && j <= h.len()
            && pat.ensures((h[i],), true),
{
    if 0 <= i <= j <= h.len() {
        lemma_one_char_subrange(h, i, j);
        if j == i + 1 && pat.ensures((h[i],), true) {
            assert(encode_utf8(h).subrange(char_offset(h, i), char_offset(h, j)) =~= encode_scalar(
                h[i] as u32,
            ));
        }
    }
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub broadcast group group_pattern_matches_at {
    lemma_pattern_matches_at_char,
    lemma_pattern_matches_at_str,
    lemma_pattern_matches_at_str_ref,
    lemma_pattern_matches_at_char_slice,
    lemma_pattern_matches_at_char_array,
    lemma_pattern_matches_at_char_array_ref,
    lemma_pattern_matches_at_pred,
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub assume_specification<P: core::str::pattern::Pattern>[ str::starts_with::<P> ](
    s: &str,
    pat: P,
) -> (r: bool)
    ensures
        pat.obeys_pattern_spec() ==> r == exists|end: int| pattern_matches_at(pat, s@, 0, end),
;

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub assume_specification<P: core::str::pattern::Pattern>[ str::contains::<P> ](
    s: &str,
    pat: P,
) -> (r: bool)
    ensures
        pat.obeys_pattern_spec() ==> r == exists|start: int, end: int|
            pattern_matches_at(pat, s@, start, end),
;

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
#[verifier::allow(undeclared_external_trait)]
pub assume_specification<P: core::str::pattern::Pattern>[ str::ends_with::<P> ](
    s: &str,
    pat: P,
) -> (r: bool) where for <'a>P::Searcher<'a>: core::str::pattern::ReverseSearcher<'a>
    ensures
        pat.obeys_pattern_spec() ==> r == exists|start: int|
            pattern_matches_at(pat, s@, start, s@.len() as int),
;

// `find`/`rfind` return the byte offset of the first/last match start.
#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub assume_specification<P: core::str::pattern::Pattern>[ str::find::<P> ](s: &str, pat: P) -> (res:
    Option<usize>)
    ensures
        pat.obeys_pattern_spec() ==> {
            let bytes = s.spec_bytes();
            match res {
                Some(i) => {
                    &&& exists|end: int|
                        i <= end <= bytes.len() && pattern_matches_at_boundaries(
                            pat,
                            s@,
                            i as int,
                            end,
                        )
                    &&& forall|k: int, end: int|
                        0 <= k < i && k <= end <= bytes.len() ==> !pattern_matches_at_boundaries(
                            pat,
                            s@,
                            k,
                            end,
                        )
                },
                None => forall|k: int, end: int|
                    0 <= k <= end <= bytes.len() ==> !pattern_matches_at_boundaries(
                        pat,
                        s@,
                        k,
                        end,
                    ),
            }
        },
;

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
#[verifier::allow(undeclared_external_trait)]
pub assume_specification<P: core::str::pattern::Pattern>[ str::rfind::<P> ](
    s: &str,
    pat: P,
) -> (res: Option<usize>) where for <'a>P::Searcher<'a>: core::str::pattern::ReverseSearcher<'a>
    ensures
        pat.obeys_pattern_spec() ==> {
            let bytes = s.spec_bytes();
            match res {
                Some(i) => {
                    &&& exists|end: int|
                        i <= end <= bytes.len() && pattern_matches_at_boundaries(
                            pat,
                            s@,
                            i as int,
                            end,
                        )
                    &&& forall|k: int, end: int|
                        i < k <= end <= bytes.len() ==> !pattern_matches_at_boundaries(
                            pat,
                            s@,
                            k,
                            end,
                        )
                },
                None => forall|k: int, end: int|
                    0 <= k <= end <= bytes.len() ==> !pattern_matches_at_boundaries(
                        pat,
                        s@,
                        k,
                        end,
                    ),
            }
        },
;

/// Byte offset `k` of `chars`' UTF-8 encoding is a char boundary.
pub open spec fn is_char_offset(chars: Seq<char>, k: int) -> bool {
    exists|i: int| 0 <= i <= chars.len() && #[trigger] encode_utf8(chars.subrange(0, i)).len() == k
}

/// `searcher.haystack()` returns the haystack the searcher was built on.
#[cfg(not(verus_verify_core))]
pub open spec fn searcher_haystack_is(r: &str, haystack: Seq<char>) -> bool {
    r@ == haystack
}

#[cfg(verus_verify_core)]
pub uninterp spec fn searcher_haystack_is(r: &str, haystack: Seq<char>) -> bool;

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExSearchStep(core::str::pattern::SearchStep);

// A searcher's state: the haystack, the unsearched byte window [front, back), and whether an
// empty match at `front`/`back` was already returned (only the empty `&str` pattern has those).
// Double-ended searchers share the window between both directions. `StrSearcher` doesn't (its
// forward and backward searches ignore each other's cursor), so a direction is exact only while
// the other one is unused.
#[cfg(verus_keep_ghost)]
#[verifier::external_trait_specification]
#[verifier::external_trait_extension(SearcherSpec via SearcherSpecImpl)]
pub unsafe trait ExSearcher<'a> {
    type ExternalTraitSpecificationFor: core::str::pattern::Searcher<'a>;

    /// When false, the methods below give no guarantees.
    spec fn obeys_searcher_spec(&self) -> bool;

    spec fn haystack_view(&self) -> Seq<char>;

    /// The pattern matches bytes [start, end) of the haystack.
    spec fn searcher_matches_at(&self, start: int, end: int) -> bool;

    spec fn front(&self) -> int;

    spec fn back(&self) -> int;

    spec fn front_empty_match_done(&self) -> bool;

    spec fn back_empty_match_done(&self) -> bool;

    spec fn is_double_ended(&self) -> bool;

    fn haystack(&self) -> (r: &'a str)
        ensures
            self.obeys_searcher_spec() ==> searcher_haystack_is(r, self.haystack_view()),
    ;

    fn next(&mut self) -> (r: core::str::pattern::SearchStep)
        ensures
            old(self).obeys_searcher_spec() ==> {
                &&& final(self).obeys_searcher_spec()
                &&& final(self).haystack_view() == old(self).haystack_view()
                &&& final(self).is_double_ended() == old(self).is_double_ended()
                &&& forall|k: int, e: int| #[trigger]
                    final(self).searcher_matches_at(k, e) == old(self).searcher_matches_at(k, e)
                &&& final(self).back() == old(self).back()
                &&& r matches core::str::pattern::SearchStep::Match(a, b) ==> old(
                    self,
                ).searcher_matches_at(a as int, b as int)
            },
    ;

    fn next_match(&mut self) -> (r: Option<(usize, usize)>)
        ensures
            old(self).obeys_searcher_spec() ==> {
                &&& final(self).obeys_searcher_spec()
                &&& final(self).haystack_view() == old(self).haystack_view()
                &&& final(self).is_double_ended() == old(self).is_double_ended()
                &&& forall|k: int, e: int| #[trigger]
                    final(self).searcher_matches_at(k, e) == old(self).searcher_matches_at(k, e)
                &&& final(self).back() == old(self).back()
                &&& r matches Some((a, b)) ==> old(self).searcher_matches_at(a as int, b as int)
                &&& r is Some ==> final(self).back_empty_match_done() == old(
                    self,
                ).back_empty_match_done()
            },
            // The leftmost match in the window not already returned.
            old(self).obeys_searcher_spec() && (old(self).is_double_ended() || (old(self).back()
                == encode_utf8(old(self).haystack_view()).len() && !old(
                self,
            ).back_empty_match_done())) ==> {
                let s = old(self);
                // An empty match already returned at either cursor (only the empty `&str`
                // pattern sets these flags; for the other searchers they stay false).
                let returned = |k: int, e: int|
                    k == e && ((s.front_empty_match_done() && k == s.front()) || (
                    s.back_empty_match_done() && e == s.back()));
                match r {
                    Some((a, b)) => {
                        &&& s.front() <= a <= b <= s.back()
                        &&& !returned(a as int, b as int)
                        &&& forall|k: int, e: int|
                            #![trigger s.searcher_matches_at(k, e)]
                            s.front() <= k < a && k <= e <= s.back() && s.searcher_matches_at(k, e)
                                ==> returned(k, e)
                        &&& final(self).front() == b
                        &&& final(self).front_empty_match_done() == (a == b)
                    },
                    // The empty-match flags are left unconstrained on `None`: `StrSearcher`'s
                    // two directions share one `is_finished`, so a later call on the other side
                    // can return `None` even though its own flag is still unset.
                    None => {
                        &&& forall|k: int, e: int|
                            #![trigger s.searcher_matches_at(k, e)]
                            s.front() <= k <= e <= s.back() && s.searcher_matches_at(k, e)
                                ==> returned(k, e)
                        &&& final(self).front() == s.back()
                    },
                }
            },
    ;

    fn next_reject(&mut self) -> (r: Option<(usize, usize)>)
        ensures
            old(self).obeys_searcher_spec() ==> {
                &&& final(self).obeys_searcher_spec()
                &&& final(self).haystack_view() == old(self).haystack_view()
                &&& final(self).is_double_ended() == old(self).is_double_ended()
                &&& forall|k: int, e: int| #[trigger]
                    final(self).searcher_matches_at(k, e) == old(self).searcher_matches_at(k, e)
                &&& final(self).back() == old(self).back()
            },
    ;
}

#[cfg(verus_keep_ghost)]
#[verifier::external_trait_specification]
pub unsafe trait ExReverseSearcher<'a>: core::str::pattern::Searcher<'a> {
    type ExternalTraitSpecificationFor: core::str::pattern::ReverseSearcher<'a>;

    fn next_back(&mut self) -> (r: core::str::pattern::SearchStep)
        ensures
            old(self).obeys_searcher_spec() ==> {
                &&& final(self).obeys_searcher_spec()
                &&& final(self).haystack_view() == old(self).haystack_view()
                &&& final(self).is_double_ended() == old(self).is_double_ended()
                &&& forall|k: int, e: int| #[trigger]
                    final(self).searcher_matches_at(k, e) == old(self).searcher_matches_at(k, e)
                &&& final(self).front() == old(self).front()
                &&& r matches core::str::pattern::SearchStep::Match(a, b) ==> old(
                    self,
                ).searcher_matches_at(a as int, b as int)
            },
    ;

    fn next_match_back(&mut self) -> (r: Option<(usize, usize)>)
        ensures
            old(self).obeys_searcher_spec() ==> {
                &&& final(self).obeys_searcher_spec()
                &&& final(self).haystack_view() == old(self).haystack_view()
                &&& final(self).is_double_ended() == old(self).is_double_ended()
                &&& forall|k: int, e: int| #[trigger]
                    final(self).searcher_matches_at(k, e) == old(self).searcher_matches_at(k, e)
                &&& final(self).front() == old(self).front()
                &&& r matches Some((a, b)) ==> old(self).searcher_matches_at(a as int, b as int)
                &&& r is Some ==> final(self).front_empty_match_done() == old(
                    self,
                ).front_empty_match_done()
            },
            // The rightmost match in the window not already returned.
            old(self).obeys_searcher_spec() && (old(self).is_double_ended() || (old(self).front()
                == 0 && !old(self).front_empty_match_done())) ==> {
                let s = old(self);
                // An empty match already returned at either cursor (only the empty `&str`
                // pattern sets these flags; for the other searchers they stay false).
                let returned = |k: int, e: int|
                    k == e && ((s.front_empty_match_done() && k == s.front()) || (
                    s.back_empty_match_done() && e == s.back()));
                match r {
                    Some((a, b)) => {
                        &&& s.front() <= a <= b <= s.back()
                        &&& !returned(a as int, b as int)
                        &&& forall|k: int, e: int|
                            #![trigger s.searcher_matches_at(k, e)]
                            a < k && k <= e <= s.back() && s.searcher_matches_at(k, e) ==> returned(
                                k,
                                e,
                            )
                        &&& final(self).back() == a
                        &&& final(self).back_empty_match_done() == (a == b)
                    },
                    // The empty-match flags are left unconstrained on `None`: `StrSearcher`'s
                    // two directions share one `is_finished`, so a later call on the other side
                    // can return `None` even though its own flag is still unset.
                    None => {
                        &&& forall|k: int, e: int|
                            #![trigger s.searcher_matches_at(k, e)]
                            s.front() <= k <= e <= s.back() && s.searcher_matches_at(k, e)
                                ==> returned(k, e)
                        &&& final(self).back() == s.front()
                    },
                }
            },
    ;

    fn next_reject_back(&mut self) -> (r: Option<(usize, usize)>)
        ensures
            old(self).obeys_searcher_spec() ==> {
                &&& final(self).obeys_searcher_spec()
                &&& final(self).haystack_view() == old(self).haystack_view()
                &&& final(self).is_double_ended() == old(self).is_double_ended()
                &&& forall|k: int, e: int| #[trigger]
                    final(self).searcher_matches_at(k, e) == old(self).searcher_matches_at(k, e)
                &&& final(self).front() == old(self).front()
            },
    ;
}

// Each searcher type's state is uninterpreted; `into_searcher` (in `ExPattern`) ties it to the
// haystack and the pattern it was built from.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExCharSearcher<'a>(core::str::pattern::CharSearcher<'a>);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExStrSearcher<'a, 'b>(core::str::pattern::StrSearcher<'a, 'b>);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExCharArraySearcher<'a, const N: usize>(core::str::pattern::CharArraySearcher<'a, N>);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExCharArrayRefSearcher<'a, 'b, const N: usize>(
    core::str::pattern::CharArrayRefSearcher<'a, 'b, N>,
);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExCharSliceSearcher<'a, 'b>(core::str::pattern::CharSliceSearcher<'a, 'b>);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(F)]
pub struct ExCharPredicateSearcher<'a, F: FnMut(char) -> bool>(
    core::str::pattern::CharPredicateSearcher<'a, F>,
);

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
impl<'a> SearcherSpecImpl<'a> for core::str::pattern::CharSearcher<'a> {
    open spec fn obeys_searcher_spec(&self) -> bool {
        true
    }

    uninterp spec fn haystack_view(&self) -> Seq<char>;

    uninterp spec fn searcher_matches_at(&self, start: int, end: int) -> bool;

    uninterp spec fn front(&self) -> int;

    uninterp spec fn back(&self) -> int;

    open spec fn front_empty_match_done(&self) -> bool {
        false
    }

    open spec fn back_empty_match_done(&self) -> bool {
        false
    }

    open spec fn is_double_ended(&self) -> bool {
        true
    }
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
impl<'a, 'b> SearcherSpecImpl<'a> for core::str::pattern::StrSearcher<'a, 'b> {
    open spec fn obeys_searcher_spec(&self) -> bool {
        true
    }

    uninterp spec fn haystack_view(&self) -> Seq<char>;

    uninterp spec fn searcher_matches_at(&self, start: int, end: int) -> bool;

    uninterp spec fn front(&self) -> int;

    uninterp spec fn back(&self) -> int;

    uninterp spec fn front_empty_match_done(&self) -> bool;

    uninterp spec fn back_empty_match_done(&self) -> bool;

    open spec fn is_double_ended(&self) -> bool {
        false
    }
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
impl<'a, const N: usize> SearcherSpecImpl<'a> for core::str::pattern::CharArraySearcher<'a, N> {
    open spec fn obeys_searcher_spec(&self) -> bool {
        true
    }

    uninterp spec fn haystack_view(&self) -> Seq<char>;

    uninterp spec fn searcher_matches_at(&self, start: int, end: int) -> bool;

    uninterp spec fn front(&self) -> int;

    uninterp spec fn back(&self) -> int;

    open spec fn front_empty_match_done(&self) -> bool {
        false
    }

    open spec fn back_empty_match_done(&self) -> bool {
        false
    }

    open spec fn is_double_ended(&self) -> bool {
        true
    }
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
impl<'a, 'b, const N: usize> SearcherSpecImpl<'a> for core::str::pattern::CharArrayRefSearcher<
    'a,
    'b,
    N,
> {
    open spec fn obeys_searcher_spec(&self) -> bool {
        true
    }

    uninterp spec fn haystack_view(&self) -> Seq<char>;

    uninterp spec fn searcher_matches_at(&self, start: int, end: int) -> bool;

    uninterp spec fn front(&self) -> int;

    uninterp spec fn back(&self) -> int;

    open spec fn front_empty_match_done(&self) -> bool {
        false
    }

    open spec fn back_empty_match_done(&self) -> bool {
        false
    }

    open spec fn is_double_ended(&self) -> bool {
        true
    }
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
impl<'a, 'b> SearcherSpecImpl<'a> for core::str::pattern::CharSliceSearcher<'a, 'b> {
    open spec fn obeys_searcher_spec(&self) -> bool {
        true
    }

    uninterp spec fn haystack_view(&self) -> Seq<char>;

    uninterp spec fn searcher_matches_at(&self, start: int, end: int) -> bool;

    uninterp spec fn front(&self) -> int;

    uninterp spec fn back(&self) -> int;

    open spec fn front_empty_match_done(&self) -> bool {
        false
    }

    open spec fn back_empty_match_done(&self) -> bool {
        false
    }

    open spec fn is_double_ended(&self) -> bool {
        true
    }
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
impl<'a, F: FnMut(char) -> bool> SearcherSpecImpl<'a> for core::str::pattern::CharPredicateSearcher<
    'a,
    F,
> {
    uninterp spec fn obeys_searcher_spec(&self) -> bool;

    uninterp spec fn haystack_view(&self) -> Seq<char>;

    uninterp spec fn searcher_matches_at(&self, start: int, end: int) -> bool;

    uninterp spec fn front(&self) -> int;

    uninterp spec fn back(&self) -> int;

    open spec fn front_empty_match_done(&self) -> bool {
        false
    }

    open spec fn back_empty_match_done(&self) -> bool {
        false
    }

    open spec fn is_double_ended(&self) -> bool {
        true
    }
}

/// A freshly built searcher over `haystack`: the whole haystack unsearched, no match returned.
#[cfg(not(verus_verify_core))]
pub open spec fn searcher_fresh<'a, S: core::str::pattern::Searcher<'a>>(
    s: S,
    haystack: &str,
) -> bool {
    &&& SearcherSpec::haystack_view(&s) == haystack@
    &&& SearcherSpec::front(&s) == 0
    &&& SearcherSpec::back(&s) == haystack.spec_bytes().len()
    &&& !SearcherSpec::front_empty_match_done(&s)
    &&& !SearcherSpec::back_empty_match_done(&s)
}

/// `s` is a fresh searcher over `haystack` for a pattern whose byte matches are `matches`.
/// Searchers only report matches on char boundaries (the `Searcher` safety contract).
#[cfg(not(verus_verify_core))]
pub open spec fn searcher_built_from<'a, S: core::str::pattern::Searcher<'a>>(
    s: S,
    haystack: &str,
    matches: spec_fn(Seq<u8>, int, int) -> bool,
) -> bool {
    &&& searcher_fresh(s, haystack)
    &&& SearcherSpec::obeys_searcher_spec(&s)
    &&& forall|i: int, j: int| #[trigger]
        SearcherSpec::searcher_matches_at(&s, i, j) == (matches(haystack.spec_bytes(), i, j)
            && is_char_offset(haystack@, i) && is_char_offset(haystack@, j))
}

#[cfg(verus_verify_core)]
pub uninterp spec fn searcher_built_from<'a, S: core::str::pattern::Searcher<'a>>(
    s: S,
    haystack: &str,
    matches: spec_fn(Seq<u8>, int, int) -> bool,
) -> bool;

#[cfg(not(verus_verify_core))]
pub assume_specification[ str::from_utf8_unchecked ](v: &[u8]) -> (res: &str)
    requires
        valid_utf8(v@),
    ensures
        res.spec_bytes() =~= v@,
;

#[cfg(all(feature = "alloc", not(verus_verify_core)))]
pub uninterp spec fn to_string_from_display_ensures<T: core::fmt::Display + ?Sized>(
    t: &T,
    s: String,
) -> bool;

#[cfg(all(feature = "alloc", not(verus_verify_core)))]
pub broadcast proof fn to_string_from_display_ensures_for_str(t: &str, res: String)
    ensures
        #[trigger] to_string_from_display_ensures::<str>(t, res) <==> (t@ == res@),
{
    admit();
}

#[cfg(all(feature = "alloc", not(verus_verify_core)))]
pub assume_specification<T: core::fmt::Display + ?Sized>[ <T as ToString>::to_string ](
    t: &T,
) -> (res: String)
    ensures
        to_string_from_display_ensures::<T>(t, res),
;

#[cfg(not(verus_verify_core))]
#[verifier::external]
pub trait StrSliceExecFns {
    fn unicode_len(&self) -> usize;

    fn get_char(&self, i: usize) -> char;

    fn substring_ascii<'a>(&'a self, from: usize, to: usize) -> &'a str;

    fn substring_char<'a>(&'a self, from: usize, to: usize) -> &'a str;

    fn get_ascii(&self, i: usize) -> u8;

    #[cfg(feature = "alloc")]
    fn as_bytes_vec(&self) -> alloc::vec::Vec<u8>;
}

#[cfg(not(verus_verify_core))]
impl StrSliceExecFns for str {
    /// The len() function in rust returns the byte length.
    /// It is more useful to talk about the length of characters and therefore this function was added.
    /// Please note that this function counts the unicode variation selectors as characters.
    /// Warning: O(n)
    #[verifier::external_body]
    fn unicode_len(&self) -> (l: usize)
        ensures
            l as nat == self@.len(),
    {
        self.chars().count()
    }

    /// Warning: O(n) not O(1) due to unicode decoding needed
    #[verifier::external_body]
    fn get_char(&self, i: usize) -> (c: char)
        requires
            i < self@.len(),
        ensures
            self@.index(i as int) == c,
    {
        self.chars().nth(i).unwrap()
    }

    #[verifier::external_body]
    fn substring_ascii<'a>(&'a self, from: usize, to: usize) -> (ret: &'a str)
        requires
            self.is_ascii(),
            from <= to <= self@.len(),
        ensures
            ret@ == self@[from..to],
            ret.is_ascii(),
    {
        // Range::index panics if from > to or from > self@.len()
        &self[from..to]
    }

    #[verifier::external_body]
    fn substring_char<'a>(&'a self, from: usize, to: usize) -> (ret: &'a str)
        requires
            from <= to <= self@.len(),
        ensures
            ret@ == self@[from..to],
    {
        let mut char_pos = 0;
        let mut byte_start = None;
        let mut byte_end = None;
        let mut byte_pos = 0;
        let mut it = self.chars();
        loop {
            if char_pos == from {
                byte_start = Some(byte_pos);
            }
            if char_pos == to {
                byte_end = Some(byte_pos);
                break;
            }
            if let Some(c) = it.next() {
                char_pos += 1;
                byte_pos += c.len_utf8();
            } else {
                break;
            }
        }
        let byte_start = byte_start.unwrap();
        let byte_end = byte_end.unwrap();
        // Range::index panics if from > to or from > self@.len()
        &self[byte_start..byte_end]
    }

    fn get_ascii(&self, i: usize) -> (b: u8)
        requires
            self.is_ascii(),
            i < self@.len(),
        ensures
            self@.index(i as int) as u8 == b,
    {
        broadcast use is_ascii_spec_bytes;
        // panics if i is not a valid index

        self.as_bytes()[i]
    }

    #[cfg(feature = "alloc")]
    fn as_bytes_vec(&self) -> (ret: alloc::vec::Vec<u8>)
        ensures
            ret@ == self.spec_bytes(),
    {
        slice_to_vec(self.as_bytes())
    }
}

#[cfg(not(verus_verify_core))]
pub uninterp spec fn strlit_view_id(s: Seq<char>) -> int;

/// Distinct string literals have provably distinct views.
#[cfg(not(verus_verify_core))]
pub broadcast axiom fn axiom_new_strlit_view_id(id: int)
    ensures
        strlit_view_id(#[trigger] strslice_new_strlit(id).view()) == id,
;

#[cfg(not(verus_verify_core))]
pub broadcast axiom fn axiom_str_literal_len<'a>(s: &'a str)
    ensures
        #[trigger] s@.len() == strslice_len(s),
;

#[cfg(not(verus_verify_core))]
pub broadcast axiom fn axiom_str_literal_get_char<'a>(s: &'a str, i: int)
    ensures
        #[trigger] s@.index(i) == strslice_get_char(s, i),
;

#[cfg(all(not(feature = "alloc"), not(verus_verify_core)))]
pub broadcast group group_string_axioms {
    axiom_new_strlit_view_id,
    axiom_str_literal_len,
    axiom_str_literal_get_char,
    is_ascii_spec_bytes,
    is_ascii_concat,
}

#[cfg(all(feature = "alloc", not(verus_verify_core)))]
pub broadcast group group_string_axioms {
    axiom_new_strlit_view_id,
    axiom_str_literal_len,
    axiom_str_literal_get_char,
    to_string_from_display_ensures_for_str,
    is_ascii_spec_bytes,
    is_ascii_concat,
}

#[cfg(all(feature = "alloc", not(verus_verify_core)))]
impl View for String {
    type V = Seq<char>;

    uninterp spec fn view(&self) -> Seq<char>;
}

#[cfg(all(feature = "alloc", not(verus_verify_core)))]
impl DeepView for String {
    type V = Seq<char>;

    open spec fn deep_view(&self) -> Seq<char> {
        self.view()
    }
}

#[cfg(verus_keep_ghost)]
#[cfg(all(feature = "alloc", not(verus_verify_core)))]
impl PartialEqSpecImpl for String {
    open spec fn obeys_eq_spec() -> bool {
        true
    }

    open spec fn eq_spec(&self, other: &String) -> bool {
        self@ == other@
    }
}

#[cfg(all(feature = "alloc", not(verus_verify_core)))]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExString(String);

#[cfg(all(feature = "alloc", not(verus_verify_core)))]
pub open spec fn string_is_ascii(s: &String) -> bool {
    is_ascii_chars(s@)
}

#[cfg(all(feature = "alloc", not(verus_verify_core)))]
pub assume_specification<'a>[ String::as_str ](s: &'a String) -> (res: &'a str)
    ensures
        res@ == s@,
    opens_invariants none
    no_unwind
;

// same as above
#[cfg(all(feature = "alloc", not(verus_verify_core)))]
pub assume_specification<'a>[ <String as core::ops::Deref>::deref ](s: &'a String) -> (res: &'a str)
    ensures
        res@ == s@,
;

#[cfg(all(feature = "alloc", not(verus_verify_core)))]
pub assume_specification[ <String as Clone>::clone ](s: &String) -> (res: String)
    ensures
        res == s,
;

#[cfg(all(feature = "alloc", not(verus_verify_core)))]
pub assume_specification[ <String as Clone>::clone_from ](dest: &mut String, source: &String)
    ensures
        final(dest)@ == source@,
;

#[cfg(all(feature = "alloc", not(verus_verify_core)))]
pub assume_specification[ <String as PartialEq>::eq ](s: &String, other: &String) -> (res: bool)
    ensures
        res == (s@ == other@),
;

#[cfg(all(feature = "alloc", not(verus_verify_core)))]
pub assume_specification[ String::new ]() -> (res: String)
    ensures
        res@ == Seq::<char>::empty(),
;

#[cfg(all(feature = "alloc", not(verus_verify_core)))]
pub assume_specification[ String::push ](s: &mut String, c: char)
    ensures
        final(s)@ == old(s)@.push(c),
;

#[cfg(all(feature = "alloc", not(verus_verify_core)))]
pub assume_specification[ String::pop ](s: &mut String) -> (res: Option<char>)
    ensures
        old(s)@.len() == 0 ==> res is None && final(s)@ == old(s)@,
        old(s)@.len() > 0 ==> res == Some(old(s)@.last()) && final(s)@ == old(s)@.drop_last(),
;

#[cfg(all(feature = "alloc", not(verus_verify_core)))]
pub assume_specification[ String::push_str ](s: &mut String, other: &str)
    ensures
        final(s)@ == old(s)@ + other@,
;

#[cfg(all(feature = "alloc", not(verus_verify_core)))]
pub assume_specification[ String::is_empty ](s: &String) -> (res: bool)
    ensures
        res == (s@.len() == 0),
    opens_invariants none
    no_unwind
;

#[cfg(all(feature = "alloc", not(verus_verify_core)))]
pub assume_specification[ String::clear ](s: &mut String)
    ensures
        final(s)@ == Seq::<char>::empty(),
;

#[cfg(all(feature = "alloc", not(verus_verify_core)))]
pub assume_specification[ <String as core::default::Default>::default ]() -> (r: String)
    ensures
        r@ == Seq::<char>::empty(),
;

#[cfg(all(feature = "alloc", not(verus_verify_core)))]
pub trait StringExecFnsIsAscii: Sized {
    fn is_ascii(&self) -> bool;
}

#[cfg(all(feature = "alloc", not(verus_verify_core)))]
impl StringExecFnsIsAscii for String {
    #[inline(always)]
    #[verifier::when_used_as_spec(string_is_ascii)]
    fn is_ascii(&self) -> (ret: bool)
        ensures
            ret == string_is_ascii(self),
    {
        self.as_str().is_ascii()
    }
}

#[cfg(all(feature = "alloc", not(verus_verify_core)))]
#[verifier::external]
pub trait StringExecFns: Sized {
    fn from_str<'a>(s: &'a str) -> String;

    fn append<'a, 'b>(&'a mut self, other: &'b str);

    fn concat<'b>(self, other: &'b str) -> String;
}

#[cfg(all(feature = "alloc", not(verus_verify_core)))]
impl StringExecFns for String {
    #[verifier::external_body]
    fn from_str<'a>(s: &'a str) -> (ret: String)
        ensures
            s@ == ret@,
    {
        s.to_string()
    }

    #[verifier::external_body]
    fn append<'a, 'b>(&'a mut self, other: &'b str)
        ensures
            final(self)@ == old(self)@ + other@,
    {
        *self += other;
    }

    #[verifier::external_body]
    fn concat<'b>(self, other: &'b str) -> (ret: String)
        ensures
            ret@ == self@ + other@,
    {
        self + other
    }
}

// The `chars` method of a `str` returns an iterator of type `Chars`,
// so we specify that type here.
#[verifier::external_type_specification]
#[verifier::external_body]
#[cfg(all(feature = "alloc", not(verus_verify_core)))]
pub struct ExChars<'a>(Chars<'a>);

// To allow reasoning about the "contents" of the string iterator, without using
// a prophecy, we need a function that gives us the underlying sequence of the original string.
#[cfg(feature = "alloc")]
pub uninterp spec fn into_iter_elts<'a>(i: Chars<'a>) -> Seq<char>;

#[cfg(feature = "alloc")]
pub assume_specification[ str::chars ](s: &str) -> (iter: Chars<'_>)
    ensures
        IteratorSpec::remaining(&iter) == s@,
        // Every `char` takes at least one byte, and `s.len()` (a `usize`) counts bytes.
        // This lets callers learn that the length fits in a `usize`
        // (needed, e.g., by `enumerate` and `position`)
        IteratorSpec::remaining(&iter).len() <= s.len(),
        IteratorSpec::decrease(&iter) is Some,
;

#[cfg(verus_keep_ghost)]
#[cfg(feature = "alloc")]
impl<'a> super::std_specs::iter::IteratorSpecImpl for Chars<'a> {
    open spec fn obeys_prophetic_iter_laws(&self) -> bool {
        true
    }

    uninterp spec fn remaining(&self) -> Seq<Self::Item>;

    #[verifier::prophetic]
    open spec fn produces(&self) -> Seq<bool> {
        Seq::new(IteratorSpec::remaining(self).len(), |i: int| true)
    }

    uninterp spec fn decrease(&self) -> Option<nat>;

    open spec fn peek(&self, index: int) -> Option<Self::Item> {
        if 0 <= index < into_iter_elts(*self).len() {
            Some(into_iter_elts(*self)[index])
        } else {
            None
        }
    }
}

// There are various types you can use to index into a `str` to get a
// slice, i.e., to implement `SliceIndex<str>`. Here we indicate, for
// any such type (e.g., `Range<usize>`), whether an index of that
// type is valid when applied to a given `&str`.
#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub open spec fn str_slice_in_bounds<R: RangeBoundsSpec<usize>>(range: &R, s: &str) -> bool {
    &&& slice_range_valid(range, s.spec_bytes().len())
    &&& is_char_boundary(s.spec_bytes(), slice_range_start(range))
    &&& is_char_boundary(s.spec_bytes(), slice_range_end(range, s.spec_bytes().len()))
}

// There are various types you can use to index into a `str` to get a
// slice, i.e., to implement `SliceIndex<str>`. Here we indicate, for
// any such type (e.g., `Range<usize>`), the semantics of immutably
// indexing a string.
#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub open spec fn str_slice_index_postcondition<R: RangeBoundsSpec<usize>>(
    range: &R,
    s: Seq<u8>,
    r: Seq<u8>,
) -> bool {
    r == s[slice_range_start(range)..slice_range_end(range, s.len())]
}

// There are various types you can use to index into a `str` to get a
// slice, i.e., to implement `SliceIndex<str>`. Here we indicate, for
// any such type (e.g., `Range<usize>`), the semantics of mutably
// indexing a string.
#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub open spec fn str_slice_index_mut_postcondition<R: RangeBoundsSpec<usize>>(
    range: &R,
    old_s: Seq<u8>,
    final_s: Seq<u8>,
    r: Seq<u8>,
    final_r: Seq<u8>,
) -> bool {
    let start = slice_range_start(range);
    let end = slice_range_end(range, old_s.len());
    &&& r == old_s[start..end]
    &&& final_s.len() == old_s.len()
    &&& final_s[..start] == old_s[..start]
    &&& final_s[start..end] == final_r
    &&& final_s[end..old_s.len()] == old_s[end..]
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
impl super::slice::SliceIndexSpecImpl<str> for (Bound<usize>, Bound<usize>) {
    open spec fn in_bounds(&self, s: &str) -> bool {
        str_slice_in_bounds(self, s)
    }

    open spec fn index_postcondition(&self, s: &str, r: &str) -> bool {
        str_slice_index_postcondition(self, s.spec_bytes(), r.spec_bytes())
    }

    open spec fn index_mut_postcondition(
        &self,
        old_slice: &str,
        final_slice: &str,
        immediate_output: &str,
        final_output: &str,
    ) -> bool {
        str_slice_index_mut_postcondition(
            self,
            old_slice.spec_bytes(),
            final_slice.spec_bytes(),
            immediate_output.spec_bytes(),
            final_output.spec_bytes(),
        )
    }
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub assume_specification[ <(Bound<usize>, Bound<usize>) as SliceIndex<str>>::get ](
    i: (Bound<usize>, Bound<usize>),
    s: &str,
) -> (r: Option<&str>)
;

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub assume_specification[ <(Bound<usize>, Bound<usize>) as SliceIndex<str>>::index ](
    i: (Bound<usize>, Bound<usize>),
    s: &str,
) -> (r: &str)
;

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub assume_specification[ <(Bound<usize>, Bound<usize>) as SliceIndex<str>>::get_mut ](
    i: (Bound<usize>, Bound<usize>),
    s: &mut str,
) -> (r: Option<&mut str>)
;

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub assume_specification[ <(Bound<usize>, Bound<usize>) as SliceIndex<str>>::index_mut ](
    i: (Bound<usize>, Bound<usize>),
    s: &mut str,
) -> (r: &mut str)
;

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
impl super::slice::SliceIndexSpecImpl<str> for Range<usize> {
    open spec fn in_bounds(&self, s: &str) -> bool {
        str_slice_in_bounds(self, s)
    }

    open spec fn index_postcondition(&self, s: &str, r: &str) -> bool {
        str_slice_index_postcondition(self, s.spec_bytes(), r.spec_bytes())
    }

    open spec fn index_mut_postcondition(
        &self,
        old_slice: &str,
        final_slice: &str,
        immediate_output: &str,
        final_output: &str,
    ) -> bool {
        str_slice_index_mut_postcondition(
            self,
            old_slice.spec_bytes(),
            final_slice.spec_bytes(),
            immediate_output.spec_bytes(),
            final_output.spec_bytes(),
        )
    }
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub assume_specification[ <Range<usize> as SliceIndex<str>>::get ](i: Range<usize>, s: &str) -> (r:
    Option<&<Range<usize> as SliceIndex<str>>::Output>)
;

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub assume_specification[ <Range<usize> as SliceIndex<str>>::index ](
    i: Range<usize>,
    s: &str,
) -> (r: &<Range<usize> as SliceIndex<str>>::Output)
;

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub assume_specification[ <Range<usize> as SliceIndex<str>>::get_mut ](
    i: Range<usize>,
    s: &mut str,
) -> (r: Option<&mut <Range<usize> as SliceIndex<str>>::Output>)
;

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub assume_specification[ <Range<usize> as SliceIndex<str>>::index_mut ](
    i: Range<usize>,
    s: &mut str,
) -> (r: &mut <Range<usize> as SliceIndex<str>>::Output)
;

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
impl super::slice::SliceIndexSpecImpl<str> for RangeFrom<usize> {
    open spec fn in_bounds(&self, s: &str) -> bool {
        str_slice_in_bounds(self, s)
    }

    open spec fn index_postcondition(&self, s: &str, r: &str) -> bool {
        str_slice_index_postcondition(self, s.spec_bytes(), r.spec_bytes())
    }

    open spec fn index_mut_postcondition(
        &self,
        old_slice: &str,
        final_slice: &str,
        immediate_output: &str,
        final_output: &str,
    ) -> bool {
        str_slice_index_mut_postcondition(
            self,
            old_slice.spec_bytes(),
            final_slice.spec_bytes(),
            immediate_output.spec_bytes(),
            final_output.spec_bytes(),
        )
    }
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub assume_specification[ <RangeFrom<usize> as SliceIndex<str>>::get ](
    i: RangeFrom<usize>,
    s: &str,
) -> (r: Option<&<RangeFrom<usize> as SliceIndex<str>>::Output>)
;

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub assume_specification[ <RangeFrom<usize> as SliceIndex<str>>::index ](
    i: RangeFrom<usize>,
    s: &str,
) -> (r: &<RangeFrom<usize> as SliceIndex<str>>::Output)
;

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub assume_specification[ <RangeFrom<usize> as SliceIndex<str>>::get_mut ](
    i: RangeFrom<usize>,
    s: &mut str,
) -> (r: Option<&mut <RangeFrom<usize> as SliceIndex<str>>::Output>)
;

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub assume_specification[ <RangeFrom<usize> as SliceIndex<str>>::index_mut ](
    i: RangeFrom<usize>,
    s: &mut str,
) -> (r: &mut <RangeFrom<usize> as SliceIndex<str>>::Output)
;

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
impl super::slice::SliceIndexSpecImpl<str> for RangeFull {
    open spec fn in_bounds(&self, s: &str) -> bool {
        str_slice_in_bounds(self, s)
    }

    open spec fn index_postcondition(&self, s: &str, r: &str) -> bool {
        str_slice_index_postcondition(self, s.spec_bytes(), r.spec_bytes())
    }

    open spec fn index_mut_postcondition(
        &self,
        old_slice: &str,
        final_slice: &str,
        immediate_output: &str,
        final_output: &str,
    ) -> bool {
        str_slice_index_mut_postcondition(
            self,
            old_slice.spec_bytes(),
            final_slice.spec_bytes(),
            immediate_output.spec_bytes(),
            final_output.spec_bytes(),
        )
    }
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub assume_specification[ <RangeFull as SliceIndex<str>>::get ](i: RangeFull, s: &str) -> (r:
    Option<&<RangeFull as SliceIndex<str>>::Output>)
;

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub assume_specification[ <RangeFull as SliceIndex<str>>::index ](i: RangeFull, s: &str) -> (r:
    &<RangeFull as SliceIndex<str>>::Output)
;

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub assume_specification[ <RangeFull as SliceIndex<str>>::get_mut ](
    i: RangeFull,
    s: &mut str,
) -> (r: Option<&mut <RangeFull as SliceIndex<str>>::Output>)
;

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub assume_specification[ <RangeFull as SliceIndex<str>>::index_mut ](
    i: RangeFull,
    s: &mut str,
) -> (r: &mut <RangeFull as SliceIndex<str>>::Output)
;

// Indexing with an empty range doesn't verify, since std doesn't say whether it
// panics. `get` still verifies and returns `None` or an empty string.
#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub uninterp spec fn spec_range_inclusive_unspecified_str_in_bounds(
    range: &RangeInclusive<usize>,
    s: &str,
) -> bool;

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
impl super::slice::SliceIndexSpecImpl<str> for RangeInclusive<usize> {
    open spec fn in_bounds(&self, s: &str) -> bool {
        if spec_range_inclusive_is_empty(self) {
            spec_range_inclusive_unspecified_str_in_bounds(self, s)
        } else {
            str_slice_in_bounds(self, s)
        }
    }

    open spec fn index_postcondition(&self, s: &str, r: &str) -> bool {
        if spec_range_inclusive_is_empty(self) {
            r.spec_bytes().len() == 0
        } else {
            str_slice_index_postcondition(self, s.spec_bytes(), r.spec_bytes())
        }
    }

    open spec fn index_mut_postcondition(
        &self,
        old_slice: &str,
        final_slice: &str,
        immediate_output: &str,
        final_output: &str,
    ) -> bool {
        if spec_range_inclusive_is_empty(self) {
            &&& immediate_output.spec_bytes().len() == 0
            &&& final_slice.spec_bytes() == old_slice.spec_bytes()
        } else {
            str_slice_index_mut_postcondition(
                self,
                old_slice.spec_bytes(),
                final_slice.spec_bytes(),
                immediate_output.spec_bytes(),
                final_output.spec_bytes(),
            )
        }
    }
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub assume_specification[ <RangeInclusive<usize> as SliceIndex<str>>::get ](
    i: RangeInclusive<usize>,
    s: &str,
) -> (r: Option<&<RangeInclusive<usize> as SliceIndex<str>>::Output>)
;

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub assume_specification[ <RangeInclusive<usize> as SliceIndex<str>>::index ](
    i: RangeInclusive<usize>,
    s: &str,
) -> (r: &<RangeInclusive<usize> as SliceIndex<str>>::Output)
;

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub assume_specification[ <RangeInclusive<usize> as SliceIndex<str>>::get_mut ](
    i: RangeInclusive<usize>,
    s: &mut str,
) -> (r: Option<&mut <RangeInclusive<usize> as SliceIndex<str>>::Output>)
;

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub assume_specification[ <RangeInclusive<usize> as SliceIndex<str>>::index_mut ](
    i: RangeInclusive<usize>,
    s: &mut str,
) -> (r: &mut <RangeInclusive<usize> as SliceIndex<str>>::Output)
;

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
impl super::slice::SliceIndexSpecImpl<str> for RangeTo<usize> {
    open spec fn in_bounds(&self, s: &str) -> bool {
        str_slice_in_bounds(self, s)
    }

    open spec fn index_postcondition(&self, s: &str, r: &str) -> bool {
        str_slice_index_postcondition(self, s.spec_bytes(), r.spec_bytes())
    }

    open spec fn index_mut_postcondition(
        &self,
        old_slice: &str,
        final_slice: &str,
        immediate_output: &str,
        final_output: &str,
    ) -> bool {
        str_slice_index_mut_postcondition(
            self,
            old_slice.spec_bytes(),
            final_slice.spec_bytes(),
            immediate_output.spec_bytes(),
            final_output.spec_bytes(),
        )
    }
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub assume_specification[ <RangeTo<usize> as SliceIndex<str>>::get ](
    i: RangeTo<usize>,
    s: &str,
) -> (r: Option<&<RangeTo<usize> as SliceIndex<str>>::Output>)
;

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub assume_specification[ <RangeTo<usize> as SliceIndex<str>>::index ](
    i: RangeTo<usize>,
    s: &str,
) -> (r: &<RangeTo<usize> as SliceIndex<str>>::Output)
;

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub assume_specification[ <RangeTo<usize> as SliceIndex<str>>::get_mut ](
    i: RangeTo<usize>,
    s: &mut str,
) -> (r: Option<&mut <RangeTo<usize> as SliceIndex<str>>::Output>)
;

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub assume_specification[ <RangeTo<usize> as SliceIndex<str>>::index_mut ](
    i: RangeTo<usize>,
    s: &mut str,
) -> (r: &mut <RangeTo<usize> as SliceIndex<str>>::Output)
;

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
impl super::slice::SliceIndexSpecImpl<str> for RangeToInclusive<usize> {
    open spec fn in_bounds(&self, s: &str) -> bool {
        str_slice_in_bounds(self, s)
    }

    open spec fn index_postcondition(&self, s: &str, r: &str) -> bool {
        str_slice_index_postcondition(self, s.spec_bytes(), r.spec_bytes())
    }

    open spec fn index_mut_postcondition(
        &self,
        old_slice: &str,
        final_slice: &str,
        immediate_output: &str,
        final_output: &str,
    ) -> bool {
        str_slice_index_mut_postcondition(
            self,
            old_slice.spec_bytes(),
            final_slice.spec_bytes(),
            immediate_output.spec_bytes(),
            final_output.spec_bytes(),
        )
    }
}

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub assume_specification[ <RangeToInclusive<usize> as SliceIndex<str>>::get ](
    i: RangeToInclusive<usize>,
    s: &str,
) -> (r: Option<&<RangeToInclusive<usize> as SliceIndex<str>>::Output>)
;

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub assume_specification[ <RangeToInclusive<usize> as SliceIndex<str>>::index ](
    i: RangeToInclusive<usize>,
    s: &str,
) -> (r: &<RangeToInclusive<usize> as SliceIndex<str>>::Output)
;

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub assume_specification[ <RangeToInclusive<usize> as SliceIndex<str>>::get_mut ](
    i: RangeToInclusive<usize>,
    s: &mut str,
) -> (r: Option<&mut <RangeToInclusive<usize> as SliceIndex<str>>::Output>)
;

#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub assume_specification[ <RangeToInclusive<usize> as SliceIndex<str>>::index_mut ](
    i: RangeToInclusive<usize>,
    s: &mut str,
) -> (r: &mut <RangeToInclusive<usize> as SliceIndex<str>>::Output)
;

// `<str as ops::Index<I>>::index(&self, index: I)` just invokes
// `index.index(self)`. So we likewise delegate determining the meaning
// of the string-index operation to that of the index type.
#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
impl<I: SliceIndexSpec<str>> super::std_specs::core::IndexSpecImpl<I> for str {
    open spec fn index_req(&self, index: &I) -> bool {
        index.in_bounds(self)
    }
}

pub use super::view::View;

} // verus!
