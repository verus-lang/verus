use crate::ast::{Idents, Path};
use crate::def::*;
use crate::sst_to_air::path_to_air_ident;
use air::ast::Ident;
use air::context::SmtEncoding;
use air::printer::{macro_push_node, str_to_node};
use air::{node, nodes, nodes_vec};
use sise::TreeNode as Node;

pub struct PreludeConfig {
    pub arch_word_bits: crate::ast::ArchWordBits,
    pub smt_encoding: SmtEncoding,
}

pub(crate) fn prelude_nodes(name_ctxt: &NameCtxt, config: PreludeConfig) -> Vec<Node> {
    #[allow(non_snake_case)]
    let FuelId = str_to_node(FUEL_ID);
    #[allow(non_snake_case)]
    let Fuel = str_to_node(FUEL_TYPE);
    let zero = str_to_node(ZERO);
    let succ = str_to_node(SUCC);
    let fuel_bool = str_to_node(FUEL_BOOL);
    let fuel_bool_default = str_to_node(FUEL_BOOL_DEFAULT);
    let fuel_defaults = str_to_node(FUEL_DEFAULTS);
    let u_hi = str_to_node(U_HI);
    let i_lo = str_to_node(I_LO);
    let i_hi = str_to_node(I_HI);
    let u_clip = str_to_node(U_CLIP);
    let i_clip = str_to_node(I_CLIP);
    let nat_clip = str_to_node(NAT_CLIP);
    let char_clip = str_to_node(CHAR_CLIP);
    let u_inv = str_to_node(U_INV);
    let i_inv = str_to_node(I_INV);
    let char_inv = str_to_node(CHAR_INV);
    let arch_size = str_to_node(ARCH_SIZE);
    #[allow(non_snake_case)]
    let Add = str_to_node(ADD);
    #[allow(non_snake_case)]
    let Sub = str_to_node(SUB);
    #[allow(non_snake_case)]
    let Mul = str_to_node(MUL);
    #[allow(non_snake_case)]
    let EucDiv = str_to_node(EUC_DIV);
    #[allow(non_snake_case)]
    let EucMod = str_to_node(EUC_MOD);
    #[allow(non_snake_case)]
    let RAdd = str_to_node(RADD);
    #[allow(non_snake_case)]
    let RSub = str_to_node(RSUB);
    #[allow(non_snake_case)]
    let RMul = str_to_node(RMUL);
    #[allow(non_snake_case)]
    let RDiv = str_to_node(RDIV);
    let check_decrease_height = str_to_node(CHECK_DECREASE_HEIGHT);
    let height = str_to_node(HEIGHT);
    let height_le = nodes!(_ partial-order 0);
    let height_lt = str_to_node(HEIGHT_LT);
    let height_rec_fun = str_to_node(HEIGHT_REC_FUN);
    let resolved = str_to_node(HAS_RESOLVED);
    let closure_req = str_to_node(CLOSURE_REQ);
    let closure_ens = str_to_node(CLOSURE_ENS);
    let closure_opens_invariants = str_to_node(CLOSURE_OPENS_INVARIANTS);
    let default_ens = str_to_node(DEFAULT_ENS);
    #[allow(non_snake_case)]
    let Poly = str_to_node(POLY);
    #[allow(non_snake_case)]
    let Height = str_to_node(T_HEIGHT);
    let height_axioms = match config.smt_encoding {
        SmtEncoding::Z3 => nodes_vec!(
        (axiom (forall ((x [Height]) (y [Height])) (!
            (= ([height_lt] x y) (and ([height_le] x y) (not (= x y))))
            :pattern (([height_lt] x y))
            :qid prelude_height_lt
            :skolemid skolem_prelude_height_lt
            )))),
        SmtEncoding::Cvc5 => nodes_vec!(
                    (declare-fun partial-order ([Height] [Height]) Bool)
                    (axiom (forall ((x [Height])) (!
                        (partial-order x x)
                        :pattern ((partial-order x x))
                        :qid prelude_partial_order_reflexive
                        :skolemid skolem_prelude_partial_order_reflexive)))
                    (axiom (forall ((x [Height]) (y [Height])) (!
                        (=> (and (partial-order x y) (partial-order y x)) (= x y))
                        :pattern ((partial-order x y) (partial-order y x))
                        :qid prelude_partial_order_antisymmetric
                        :skolemid skolem_prelude_partial_order_antisymmetric)))
                    (axiom (forall ((x [Height]) (y [Height]) (z [Height])) (!
                        (=> (and (partial-order x y) (partial-order y z)) (partial-order x z))
                        :pattern ((partial-order x y) (partial-order y z))
                        :qid prelude_partial_order_transitive
                        :skolemid skolem_prelude_partial_order_transitive)))
                    (axiom (forall ((x [Height]) (y [Height])) (!
                        (= ([height_lt] x y) (and (partial-order x y) (not (= x y))))
                        :pattern (([height_lt] x y))
                        :qid prelude_height_lt
                        :skolemid skolem_prelude_height_lt)))),
    };
    let box_int = str_to_node(BOX_INT);
    let box_bool = str_to_node(BOX_BOOL);
    let box_real = str_to_node(BOX_REAL);
    let box_fndef = str_to_node(BOX_FNDEF);
    let unbox_int = str_to_node(UNBOX_INT);
    let unbox_bool = str_to_node(UNBOX_BOOL);
    let unbox_real = str_to_node(UNBOX_REAL);
    let unbox_fndef = str_to_node(UNBOX_FNDEF);

    #[allow(non_snake_case)]
    let FnDef = str_to_node(FNDEF_TYPE);
    #[allow(non_snake_case)]
    let FnDefSingleton = str_to_node(FNDEF_SINGLETON);

    let char_lo_1 = str_to_node(&format!("{}", crate::unicode::CHAR_RANGE_1_MIN));
    let char_hi_1 = str_to_node(&format!("{}", crate::unicode::CHAR_RANGE_1_MAX));
    let char_lo_2 = str_to_node(&format!("{}", crate::unicode::CHAR_RANGE_2_MIN));
    let char_hi_2 = str_to_node(&format!("{}", crate::unicode::CHAR_RANGE_2_MAX));

    let typ = str_to_node(TYPE);
    let type_id_bool = str_to_node(TYPE_ID_BOOL);
    let type_id_real = str_to_node(TYPE_ID_REAL);
    let type_id_int = str_to_node(TYPE_ID_INT);
    let type_id_nat = str_to_node(TYPE_ID_NAT);
    let type_id_char = str_to_node(TYPE_ID_CHAR);
    let type_id_usize = str_to_node(TYPE_ID_USIZE);
    let type_id_isize = str_to_node(TYPE_ID_ISIZE);
    let type_id_uint = str_to_node(TYPE_ID_UINT);
    let type_id_sint = str_to_node(TYPE_ID_SINT);
    let type_id_float = str_to_node(TYPE_ID_FLOAT);
    let type_id_const_int = str_to_node(TYPE_ID_CONST_INT);
    let type_id_const_bool = str_to_node(TYPE_ID_CONST_BOOL);
    let sized = str_to_node(SIZED_BOUND);
    let decoration = str_to_node(DECORATION);
    let decorate_nil_sized = str_to_node(DECORATE_NIL_SIZED);
    let decorate_nil_slice = str_to_node(DECORATE_NIL_SLICE);
    let decorate_nil_dyn = str_to_node(DECORATE_NIL_DYN);
    let decorate_ref = str_to_node(DECORATE_REF);
    let decorate_box = str_to_node(DECORATE_BOX);
    let decorate_rc = str_to_node(DECORATE_RC);
    let decorate_arc = str_to_node(DECORATE_ARC);
    let decorate_ghost = str_to_node(DECORATE_GHOST);
    let decorate_tracked = str_to_node(DECORATE_TRACKED);
    let decorate_never = str_to_node(DECORATE_NEVER);
    let decorate_const_ptr = str_to_node(DECORATE_CONST_PTR);
    let decorate_auto_send = str_to_node(DECORATE_AUTO_SEND);
    let decorate_auto_sync = str_to_node(DECORATE_AUTO_SYNC);
    let decorate_auto_unpin = str_to_node(DECORATE_AUTO_UNPIN);
    let decorate_auto_unwind_safe = str_to_node(DECORATE_AUTO_UNWIND_SAFE);
    let decorate_auto_ref_unwind_safe = str_to_node(DECORATE_AUTO_REF_UNWIND_SAFE);
    let decorate_dst_inherit = str_to_node(DECORATE_DST_INHERIT);
    let has_type = str_to_node(HAS_TYPE);
    let as_type = str_to_node(AS_TYPE);
    let mk_fun = str_to_node(MK_FUN);
    let const_int = str_to_node(CONST_INT);
    let const_bool = str_to_node(CONST_BOOL);
    let ext_eq = str_to_node(EXT_EQ);

    let type_id_unit =
        str_to_node(&name_ctxt.prefix_type_id(&encode_dt_as_path(&crate::ast::Dt::Tuple(0))));

    let bit_xor = str_to_node(BIT_XOR);
    let bit_and = str_to_node(BIT_AND);
    let bit_or = str_to_node(BIT_OR);
    let bit_shr = str_to_node(BIT_SHR);
    let bit_shl = str_to_node(BIT_SHL);
    let bit_not = str_to_node(BIT_NOT);
    let singular_mod = str_to_node(SINGULAR_MOD);

    let type_id_array = str_to_node(TYPE_ID_ARRAY);
    let type_id_slice = str_to_node(TYPE_ID_SLICE);
    let type_id_strslice = str_to_node(TYPE_ID_STRSLICE);
    let type_id_ptr = str_to_node(TYPE_ID_PTR);
    let type_tag_sort = str_to_node(TYPE_TAG_SORT);
    let type_tag = str_to_node(TYPE_TAG);
    let val_tag = str_to_node(VAL_TAG);
    let dcr_tag = str_to_node(DCR_TAG);
    let type_id_typetag = str_to_node(TYPE_ID_TYPETAG);
    let box_typetag = str_to_node(BOX_TYPETAG);
    let unbox_typetag = str_to_node(UNBOX_TYPETAG);
    let tag_mk = str_to_node(TYPE_TAG_MK);
    let tag_id = str_to_node(TYPE_TAG_ID);
    let tag_app = str_to_node(TYPE_TAG_APP);
    let tag_fn = str_to_node(TYPE_TAG_FN);
    let tag_arg = str_to_node(TYPE_TAG_ARG);
    let type_id_global = str_to_node(TYPE_ID_GLOBAL);
    let type_id_mut_ref = str_to_node(TYPE_ID_MUT_REF);

    let mut_ref_current = str_to_node(MUT_REF_CURRENT);
    let mut_ref_future = str_to_node(MUT_REF_FUTURE);
    let mut_ref_update_current = str_to_node(MUT_REF_UPDATE_CURRENT);

    let mut prelude = nodes_vec!(
        // Fuel
        (declare-sort [FuelId] 0)
        (declare-sort [Fuel] 0)
        (declare-const [zero] [Fuel])
        (declare-fun [succ] ([Fuel]) [Fuel])
        (declare-fun [fuel_bool] ([FuelId]) Bool)
        (declare-fun [fuel_bool_default] ([FuelId]) Bool)
        (declare-const [fuel_defaults] Bool)
        (axiom (=> [fuel_defaults]
            (forall ((id [FuelId])) (!
                (= ([fuel_bool] id) ([fuel_bool_default] id))
                :pattern (([fuel_bool] id))
                :qid prelude_fuel_defaults
                :skolemid skolem_prelude_fuel_defaults
            ))
        ))

        // FnDef
        (declare-datatypes (([FnDef] 0)) ((([FnDefSingleton]))))

        // Polymorphism
        (declare-sort [Poly] 0)
        (declare-sort [Height] 0)
        (declare-fun [box_int] (Int) [Poly])
        (declare-fun [box_bool] (Bool) [Poly])
        (declare-fun [box_real] (Real) [Poly])
        (declare-fun [box_fndef] ([FnDef]) [Poly])
        (declare-fun [unbox_int] ([Poly]) Int)
        (declare-fun [unbox_bool] ([Poly]) Bool)
        (declare-fun [unbox_real] ([Poly]) Real)
        (declare-fun [unbox_fndef] ([Poly]) [FnDef])
        (declare-sort [typ] 0)
        (declare-const [type_id_typetag] [typ])
        (declare-const [type_id_bool] [typ])
        (declare-const [type_id_int] [typ])
        (declare-const [type_id_nat] [typ])
        (declare-const [type_id_real] [typ])
        (declare-const [type_id_char] [typ])
        (declare-const [type_id_usize] [typ])
        (declare-const [type_id_isize] [typ])
        (declare-const [type_id_unit] [typ])
        (declare-fun [type_id_uint] (Int) [typ])
        (declare-fun [type_id_sint] (Int) [typ])
        (declare-fun [type_id_float] (Int) [typ])
        (declare-fun [type_id_const_int] (Int) [typ])
        (declare-fun [type_id_const_bool] (Bool) [typ])

        // Type identity: a structural tag over type ids. A curried spine, so a
        // single sort with two constructors covers any constructor arity:
        //   Foo<a, b>  ~>  (tag%app (tag%app (tag%mk k) (tag a)) (tag b))
        (declare-datatypes (([type_tag_sort] 0))
            ((([tag_mk] ([tag_id] Int))
              ([tag_app] ([tag_fn] [type_tag_sort]) ([tag_arg] [type_tag_sort])))))
        (declare-fun [type_tag] ([typ]) [type_tag_sort])
        (declare-fun [box_typetag] ([type_tag_sort]) [Poly])
        (declare-fun [unbox_typetag] ([Poly]) [type_tag_sort])
        (declare-sort [decoration] 0)
        (declare-const [decorate_nil_sized] [decoration])
        (declare-const [decorate_nil_slice] [decoration])
        (declare-const [decorate_nil_dyn] [decoration])
        (declare-fun [decorate_dst_inherit] ([decoration]) [decoration])
        (declare-fun [decorate_ref] ([decoration]) [decoration])
        (declare-fun [decorate_box] ([decoration] [typ] [decoration]) [decoration])
        (declare-fun [decorate_rc] ([decoration] [typ] [decoration]) [decoration])
        (declare-fun [decorate_arc] ([decoration] [typ] [decoration]) [decoration])
        (declare-fun [decorate_ghost] ([decoration]) [decoration])
        (declare-fun [decorate_tracked] ([decoration]) [decoration])
        (declare-fun [decorate_never] ([decoration]) [decoration])
        (declare-fun [decorate_const_ptr] ([decoration]) [decoration])
        (declare-fun [decorate_auto_send] ([decoration]) [decoration])
        (declare-fun [decorate_auto_sync] ([decoration]) [decoration])
        (declare-fun [decorate_auto_unpin] ([decoration]) [decoration])
        (declare-fun [decorate_auto_unwind_safe] ([decoration]) [decoration])
        (declare-fun [decorate_auto_ref_unwind_safe] ([decoration]) [decoration])
        (declare-fun [dcr_tag] ([decoration]) [type_tag_sort])
        // The identity of the type a value actually has, given the value's
        // static type. A1 below ties it to [type_tag] wherever the static type
        // is sized; for a `dyn T` the per-trait axiom in traits.rs sends it to
        // the type erased into the value instead.
        (declare-fun [val_tag] ([decoration] [typ] [Poly]) [type_tag_sort])
        (declare-fun [type_id_array] ([decoration] [typ] [decoration] [typ]) [typ])
        (declare-fun [type_id_mut_ref] ([decoration] [typ]) [typ])
        (declare-fun [type_id_slice] ([decoration] [typ]) [typ])
        (declare-const [type_id_strslice] [typ])
        (declare-const [type_id_global] [typ])
        (declare-fun [type_id_ptr] ([decoration] [typ]) [typ])
        (declare-fun [has_type] ([Poly] [typ]) Bool)
        (declare-fun [sized] ([decoration]) Bool)
        (declare-fun [as_type] ([Poly] [typ]) [Poly])
        // Wrap the AIR lambda with the VIR SpecFn type so that the has_type axiom
        // can trigger on the right SpecFn type (this makes sure that
        // extensional equality is used with the correct spec_fn domain).
        (declare-fun [mk_fun] ([typ] Fun) Fun)
        (declare-fun [const_int] ([typ]) Int)
        (declare-fun [const_bool] ([typ]) Bool)
        (declare-fun [mut_ref_current] ([Poly]) [Poly])
        (declare-fun [mut_ref_future] ([Poly]) [Poly])
        (declare-fun [mut_ref_update_current] ([Poly] [Poly]) [Poly])

        (axiom (forall ((m [Poly]) (arg [Poly])) (!
            (=
                ([mut_ref_current] ([mut_ref_update_current] m arg))
                arg
            )
            :pattern (([mut_ref_update_current] m arg))
            :qid prelude_mut_ref_update_current_current
            :skolemid skolem_prelude_mut_ref_update_current_current
        )))
        (axiom (forall ((m [Poly]) (arg [Poly])) (!
            (=
                ([mut_ref_future] ([mut_ref_update_current] m arg))
                ([mut_ref_future] m)
            )
            :pattern (([mut_ref_update_current] m arg))
            :qid prelude_mut_ref_update_current_future
            :skolemid skolem_prelude_mut_ref_update_current_future
        )))
        (axiom (forall ((m [Poly]) (d [decoration]) (t [typ])) (!
            (=>
                (has_type m (MUTREF d t))
                (has_type ([mut_ref_current] m) t)
            )
            :pattern ((has_type m (MUTREF d t)) ([mut_ref_current] m))
            :qid prelude_mut_ref_current_has_type
            :skolemid skolem_prelude_mut_ref_current_has_type
        )))
        (axiom (forall ((m [Poly]) (d [decoration]) (t [typ])) (!
            (=>
                (has_type m (MUTREF d t))
                (has_type ([mut_ref_future] m) t)
            )
            :pattern ((has_type m (MUTREF d t)) ([mut_ref_future] m))
            :qid prelude_mut_ref_future_has_type
            :skolemid skolem_prelude_mut_ref_future_has_type
        )))
        (axiom (forall ((m [Poly]) (d [decoration]) (t [typ]) (arg [Poly])) (!
            (=>
                (and
                    (has_type m (MUTREF d t))
                    (has_type arg t)
                )
                (has_type ([mut_ref_update_current] m arg) (MUTREF d t))
            )
            :pattern ((has_type m (MUTREF d t)) ([mut_ref_update_current] m arg))
            :qid prelude_mut_ref_update_has_type
            :skolemid skolem_prelude_mut_ref_update_has_type
        )))

        // The sized-ness of a type is determined by its decoration.
        // Ref, Box, etc. are all sized.
        // For the "base" decorations, we can use either decorate_nil_sized (sized)
        // or decoration_nil_slice (unsized). For new DST types, add a new decoration_nil_X kind.
        //
        // A struct is usually decoration_nil (sized). However, some structs may have their
        // sizedness conditional on some other type (the last field of the type).
        // This is found on the sized_constraint field of a VIR Datatype. When this optional
        // value is present, we use `decorate_dst_inherit`.
        (axiom (forall ((d [decoration])) (!
            (=>
                ([sized] d)
                ([sized] ([decorate_dst_inherit] d))
            )
            :pattern (([sized] ([decorate_dst_inherit] d)))
            :qid prelude_sized_decorate_struct_inherit
            :skolemid skolem_prelude_sized_decorate_struct_inherit
        )))
        (axiom (forall ((d [decoration])) (!
            ([sized] ([decorate_ref] d))
            :pattern (([sized] ([decorate_ref] d)))
            :qid prelude_sized_decorate_ref
            :skolemid skolem_prelude_sized_decorate_ref
        )))
        (axiom (forall ((d [decoration]) (t [typ]) (d2 [decoration])) (!
            ([sized] ([decorate_box] d t d2))
            :pattern (([sized] ([decorate_box] d t d2)))
            :qid prelude_sized_decorate_box
            :skolemid skolem_prelude_sized_decorate_box
        )))
        (axiom (forall ((d [decoration]) (t [typ]) (d2 [decoration])) (!
            ([sized] ([decorate_rc] d t d2))
            :pattern (([sized] ([decorate_rc] d t d2)))
            :qid prelude_sized_decorate_rc
            :skolemid skolem_prelude_sized_decorate_rc
        )))
        (axiom (forall ((d [decoration]) (t [typ]) (d2 [decoration])) (!
            ([sized] ([decorate_arc] d t d2))
            :pattern (([sized] ([decorate_arc] d t d2)))
            :qid prelude_sized_decorate_arc
            :skolemid skolem_prelude_sized_decorate_arc
        )))
        (axiom (forall ((d [decoration])) (!
            ([sized] ([decorate_ghost] d))
            :pattern (([sized] ([decorate_ghost] d)))
            :qid prelude_sized_decorate_ghost
            :skolemid skolem_prelude_sized_decorate_ghost
        )))
        (axiom (forall ((d [decoration])) (!
            ([sized] ([decorate_tracked] d))
            :pattern (([sized] ([decorate_tracked] d)))
            :qid prelude_sized_decorate_tracked
            :skolemid skolem_prelude_sized_decorate_tracked
        )))
        (axiom (forall ((d [decoration])) (!
            ([sized] ([decorate_never] d))
            :pattern (([sized] ([decorate_never] d)))
            :qid prelude_sized_decorate_never
            :skolemid skolem_prelude_sized_decorate_never
        )))
        (axiom (forall ((d [decoration])) (!
            ([sized] ([decorate_const_ptr] d))
            :pattern (([sized] ([decorate_const_ptr] d)))
            :qid prelude_sized_decorate_const_ptr
            :skolemid skolem_prelude_sized_decorate_const_ptr
        )))
        (axiom ([sized] [decorate_nil_sized]))

        (axiom (forall ((i Int)) (!
            (= i ([const_int] ([type_id_const_int] i)))
            :pattern (([type_id_const_int] i))
            :qid prelude_type_id_const_int
            :skolemid skolem_prelude_type_id_const_int
        )))
        (axiom (forall ((b Bool)) (!
            (= b ([const_bool] ([type_id_const_bool] b)))
            :pattern (([type_id_const_bool] b))
            :qid prelude_type_id_const_bool
            :skolemid skolem_prelude_type_id_const_bool
        )))

        (axiom (= ([type_tag] [type_id_bool])  ([tag_mk] (- 1))))
        (axiom (= ([type_tag] [type_id_int])   ([tag_mk] (- 2))))
        (axiom (= ([type_tag] [type_id_nat])   ([tag_mk] (- 3))))
        (axiom (= ([type_tag] [type_id_real])  ([tag_mk] (- 4))))
        (axiom (= ([type_tag] [type_id_char])  ([tag_mk] (- 5))))
        (axiom (= ([type_tag] [type_id_usize]) ([tag_mk] (- 6))))
        (axiom (= ([type_tag] [type_id_isize]) ([tag_mk] (- 7))))
        (axiom (forall ((n Int)) (!
            (= ([type_tag] ([type_id_uint] n)) ([tag_app] ([tag_mk] (- 8)) ([tag_mk] n)))
            :pattern (([type_tag] ([type_id_uint] n)))
            :qid prelude_type_tag_uint
            :skolemid skolem_prelude_type_tag_uint
        )))
        (axiom (forall ((n Int)) (!
            (= ([type_tag] ([type_id_sint] n)) ([tag_app] ([tag_mk] (- 9)) ([tag_mk] n)))
            :pattern (([type_tag] ([type_id_sint] n)))
            :qid prelude_type_tag_sint
            :skolemid skolem_prelude_type_tag_sint
        )))
        (axiom (forall ((n Int)) (!
            (= ([type_tag] ([type_id_float] n)) ([tag_app] ([tag_mk] (- 10)) ([tag_mk] n)))
            :pattern (([type_tag] ([type_id_float] n)))
            :qid prelude_type_tag_float
            :skolemid skolem_prelude_type_tag_float
        )))
        (axiom (forall ((n Int)) (!
            (= ([type_tag] ([type_id_const_int] n)) ([tag_app] ([tag_mk] (- 11)) ([tag_mk] n)))
            :pattern (([type_tag] ([type_id_const_int] n)))
            :qid prelude_type_tag_const_int
            :skolemid skolem_prelude_type_tag_const_int
        )))
        (axiom (= ([type_tag] [type_id_typetag])   ([tag_mk] (- 20))))
        (axiom (forall ((x [type_tag_sort])) (!
            (= x ([unbox_typetag] ([box_typetag] x)))
            :pattern (([box_typetag] x))
            :qid prelude_unbox_box_typetag
            :skolemid skolem_prelude_unbox_box_typetag
        )))
        (axiom (forall ((x [Poly])) (!
            (=>
                ([has_type] x [type_id_typetag])
                (= x ([box_typetag] ([unbox_typetag] x)))
            )
            :pattern (([has_type] x [type_id_typetag]))
            :qid prelude_box_unbox_typetag
            :skolemid skolem_prelude_box_unbox_typetag
        )))
        (axiom (forall ((x [type_tag_sort])) (!
            ([has_type] ([box_typetag] x) [type_id_typetag])
            :pattern (([has_type] ([box_typetag] x) [type_id_typetag]))
            :qid prelude_has_type_typetag
            :skolemid skolem_prelude_has_type_typetag
        )))
        (axiom (= ([dcr_tag] [decorate_nil_sized]) ([tag_mk] (- 101))))
        (axiom (= ([dcr_tag] [decorate_nil_slice]) ([tag_mk] (- 102))))
        (axiom (= ([dcr_tag] [decorate_nil_dyn])   ([tag_mk] (- 103))))

        // A1: a sized value is its own type. The right-hand side is exactly what
        // `type_id::<T>()` lowers to, so for a sized static type the value-level
        // and type-level identities coincide -- a sized type admits no erasure.
        //
        // The guard is load-bearing: a `dyn` type's decoration is never sized
        // (nothing asserts [sized] of [decorate_nil_dyn]), so this never fires
        // on a trait object, where the answer is the erased type's identity and
        // not this one.
        (axiom (forall ((d [decoration]) (t [typ]) (x [Poly])) (!
            (=>
                ([sized] d)
                (= ([val_tag] d t x) ([tag_app] ([dcr_tag] d) ([type_tag] t)))
            )
            :pattern (([val_tag] d t x))
            :qid prelude_val_tag_sized
            :skolemid skolem_prelude_val_tag_sized
        )))
        (axiom (forall ((d [decoration])) (!
            (= ([dcr_tag] ([decorate_dst_inherit] d)) ([tag_app] ([tag_mk] (- 104)) ([dcr_tag] d)))
            :pattern (([dcr_tag] ([decorate_dst_inherit] d)))
            :qid prelude_dcr_tag_dst
            :skolemid skolem_prelude_dcr_tag_dst
        )))
        (axiom (forall ((d [decoration])) (!
            (= ([dcr_tag] ([decorate_ref] d)) ([tag_app] ([tag_mk] (- 105)) ([dcr_tag] d)))
            :pattern (([dcr_tag] ([decorate_ref] d)))
            :qid prelude_dcr_tag_ref
            :skolemid skolem_prelude_dcr_tag_ref
        )))
        (axiom (forall ((d [decoration])) (!
            (= ([dcr_tag] ([decorate_ghost] d)) ([tag_app] ([tag_mk] (- 106)) ([dcr_tag] d)))
            :pattern (([dcr_tag] ([decorate_ghost] d)))
            :qid prelude_dcr_tag_ghost
            :skolemid skolem_prelude_dcr_tag_ghost
        )))
        (axiom (forall ((d [decoration])) (!
            (= ([dcr_tag] ([decorate_tracked] d)) ([tag_app] ([tag_mk] (- 107)) ([dcr_tag] d)))
            :pattern (([dcr_tag] ([decorate_tracked] d)))
            :qid prelude_dcr_tag_tracked
            :skolemid skolem_prelude_dcr_tag_tracked
        )))
        (axiom (forall ((d [decoration])) (!
            (= ([dcr_tag] ([decorate_never] d)) ([tag_app] ([tag_mk] (- 108)) ([dcr_tag] d)))
            :pattern (([dcr_tag] ([decorate_never] d)))
            :qid prelude_dcr_tag_never
            :skolemid skolem_prelude_dcr_tag_never
        )))
        (axiom (forall ((d [decoration])) (!
            (= ([dcr_tag] ([decorate_const_ptr] d)) ([tag_app] ([tag_mk] (- 109)) ([dcr_tag] d)))
            :pattern (([dcr_tag] ([decorate_const_ptr] d)))
            :qid prelude_dcr_tag_const_ptr
            :skolemid skolem_prelude_dcr_tag_const_ptr
        )))
        (axiom (forall ((ad [decoration]) (at [typ]) (d [decoration])) (!
            (= ([dcr_tag] ([decorate_box] ad at d))
               ([tag_app]
                   ([tag_app] ([tag_mk] (- 110)) ([tag_app] ([dcr_tag] ad) ([type_tag] at)))
                   ([dcr_tag] d)))
            :pattern (([dcr_tag] ([decorate_box] ad at d)))
            :qid prelude_dcr_tag_box
            :skolemid skolem_prelude_dcr_tag_box
        )))
        (axiom (forall ((ad [decoration]) (at [typ]) (d [decoration])) (!
            (= ([dcr_tag] ([decorate_rc] ad at d))
               ([tag_app]
                   ([tag_app] ([tag_mk] (- 111)) ([tag_app] ([dcr_tag] ad) ([type_tag] at)))
                   ([dcr_tag] d)))
            :pattern (([dcr_tag] ([decorate_rc] ad at d)))
            :qid prelude_dcr_tag_rc
            :skolemid skolem_prelude_dcr_tag_rc
        )))
        (axiom (forall ((ad [decoration]) (at [typ]) (d [decoration])) (!
            (= ([dcr_tag] ([decorate_arc] ad at d))
               ([tag_app]
                   ([tag_app] ([tag_mk] (- 112)) ([tag_app] ([dcr_tag] ad) ([type_tag] at)))
                   ([dcr_tag] d)))
            :pattern (([dcr_tag] ([decorate_arc] ad at d)))
            :qid prelude_dcr_tag_arc
            :skolemid skolem_prelude_dcr_tag_arc
        )))
        (axiom (= ([type_tag] [type_id_strslice]) ([tag_mk] (- 12))))
        (axiom (= ([type_tag] [type_id_global])   ([tag_mk] (- 13))))
        (axiom (forall ((b Bool)) (!
            (= ([type_tag] ([type_id_const_bool] b))
               ([tag_app] ([tag_mk] (- 14)) ([tag_mk] (ite b 1 0))))
            :pattern (([type_tag] ([type_id_const_bool] b)))
            :qid prelude_type_tag_const_bool
            :skolemid skolem_prelude_type_tag_const_bool
        )))
        (axiom (forall ((d [decoration]) (t [typ])) (!
            (= ([type_tag] ([type_id_mut_ref] d t))
               ([tag_app] ([tag_mk] (- 15)) ([tag_app] ([dcr_tag] d) ([type_tag] t))))
            :pattern (([type_tag] ([type_id_mut_ref] d t)))
            :qid prelude_type_tag_mut_ref
            :skolemid skolem_prelude_type_tag_mut_ref
        )))
        (axiom (forall ((d [decoration]) (t [typ])) (!
            (= ([type_tag] ([type_id_slice] d t))
               ([tag_app] ([tag_mk] (- 16)) ([tag_app] ([dcr_tag] d) ([type_tag] t))))
            :pattern (([type_tag] ([type_id_slice] d t)))
            :qid prelude_type_tag_slice
            :skolemid skolem_prelude_type_tag_slice
        )))
        (axiom (forall ((d [decoration]) (t [typ])) (!
            (= ([type_tag] ([type_id_ptr] d t))
               ([tag_app] ([tag_mk] (- 17)) ([tag_app] ([dcr_tag] d) ([type_tag] t))))
            :pattern (([type_tag] ([type_id_ptr] d t)))
            :qid prelude_type_tag_ptr
            :skolemid skolem_prelude_type_tag_ptr
        )))
        (axiom (= ([type_tag] [type_id_unit]) ([tag_mk] (- 18))))
        (axiom (forall ((d1 [decoration]) (t [typ]) (d2 [decoration]) (n [typ])) (!
            (= ([type_tag] ([type_id_array] d1 t d2 n))
               ([tag_app]
                   ([tag_app] ([tag_mk] (- 19)) ([tag_app] ([dcr_tag] d1) ([type_tag] t)))
                   ([tag_app] ([dcr_tag] d2) ([type_tag] n))))
            :pattern (([type_tag] ([type_id_array] d1 t d2 n)))
            :qid prelude_type_tag_array
            :skolemid skolem_prelude_type_tag_array
        )))
        (axiom (forall ((b Bool)) (!
            ([has_type] ([box_bool] b) [type_id_bool])
            :pattern (([has_type] ([box_bool] b) [type_id_bool]))
            :qid prelude_has_type_bool
            :skolemid skolem_prelude_has_type_bool
        )))
        (axiom (forall ((r Real)) (!
            ([has_type] ([box_real] r) [type_id_real])
            :pattern (([has_type] ([box_real] r) [type_id_real]))
            :qid prelude_has_type_real
            :skolemid skolem_prelude_has_type_real
        )))
        (axiom (forall ((x [Poly]) (t [typ])) (!
            (and
                ([has_type] ([as_type] x t) t)
                (=>
                    ([has_type] x t)
                    (= x ([as_type] x t))
                )
            )
            :pattern (([as_type] x t))
            :qid prelude_as_type
            :skolemid skolem_prelude_as_type
        )))
        (axiom (forall ((x Bool)) (!
            (= x ([unbox_bool] ([box_bool] x)))
            :pattern (([box_bool] x))
            :qid prelude_unbox_box_bool
            :skolemid skolem_prelude_unbox_box_bool
        )))
        (axiom (forall ((x Int)) (!
            (= x ([unbox_int] ([box_int] x)))
            :pattern (([box_int] x))
            :qid prelude_unbox_box_int
            :skolemid skolem_prelude_unbox_box_int
        )))
        (axiom (forall ((x Real)) (!
            (= x ([unbox_real] ([box_real] x)))
            :pattern (([box_real] x))
            :qid prelude_unbox_box_real
            :skolemid skolem_prelude_unbox_box_real
        )))
        (axiom (forall ((x [Poly])) (!
            (=>
                ([has_type] x [type_id_bool])
                (= x ([box_bool] ([unbox_bool] x)))
            )
            :pattern (([has_type] x [type_id_bool]))
            :qid prelude_box_unbox_bool
            :skolemid skolem_prelude_box_unbox_bool
        )))
        (axiom (forall ((x [Poly])) (!
            (=>
                ([has_type] x [type_id_int])
                (= x ([box_int] ([unbox_int] x)))
            )
            :pattern (([has_type] x [type_id_int]))
            :qid prelude_box_unbox_int
            :skolemid skolem_prelude_box_unbox_int
        )))
        (axiom (forall ((x [Poly])) (!
            (=>
                ([has_type] x [type_id_nat])
                (= x ([box_int] ([unbox_int] x)))
            )
            :pattern (([has_type] x [type_id_nat]))
            :qid prelude_box_unbox_nat
            :skolemid skolem_prelude_box_unbox_nat
        )))
        (axiom (forall ((x [Poly])) (!
            (=>
                ([has_type] x [type_id_usize])
                (= x ([box_int] ([unbox_int] x)))
            )
            :pattern (([has_type] x [type_id_usize]))
            :qid prelude_box_unbox_usize
            :skolemid skolem_prelude_box_unbox_usize
        )))
        (axiom (forall ((x [Poly])) (!
            (=>
                ([has_type] x [type_id_isize])
                (= x ([box_int] ([unbox_int] x)))
            )
            :pattern (([has_type] x [type_id_isize]))
            :qid prelude_box_unbox_isize
            :skolemid skolem_prelude_box_unbox_isize
        )))
        (axiom (forall ((bits Int) (x [Poly])) (!
            (=>
                ([has_type] x ([type_id_uint] bits))
                (= x ([box_int] ([unbox_int] x)))
            )
            :pattern (([has_type] x ([type_id_uint] bits)))
            :qid prelude_box_unbox_uint
            :skolemid skolem_prelude_box_unbox_uint
        )))
        (axiom (forall ((bits Int) (x [Poly])) (!
            (=>
                ([has_type] x ([type_id_sint] bits))
                (= x ([box_int] ([unbox_int] x)))
            )
            :pattern (([has_type] x ([type_id_sint] bits)))
            :qid prelude_box_unbox_sint
            :skolemid skolem_prelude_box_unbox_sint
        )))
        (axiom (forall ((bits Int) (x [Poly])) (!
            (=>
                ([has_type] x ([type_id_float] bits))
                (= x ([box_int] ([unbox_int] x)))
            )
            :pattern (([has_type] x ([type_id_float] bits)))
            :qid prelude_box_unbox_float
            :skolemid skolem_prelude_box_unbox_float
        )))
        (axiom (forall ((x [Poly])) (!
            (=>
                ([has_type] x [type_id_char])
                (= x ([box_int] ([unbox_int] x)))
            )
            :pattern (([has_type] x [type_id_char]))
            :qid prelude_box_unbox_char
            :skolemid skolem_prelude_box_unbox_char
        )))
        (axiom (forall ((x [Poly])) (!
            (=>
                ([has_type] x [type_id_real])
                (= x ([box_real] ([unbox_real] x)))
            )
            :pattern (([has_type] x [type_id_real]))
            :qid prelude_box_unbox_real
            :skolemid skolem_prelude_box_unbox_real
        )))

        // Extensional equality
        (declare-fun [ext_eq] (Bool [typ] [Poly] [Poly]) Bool)
        (axiom (forall ((deep Bool) (t [typ]) (x [Poly]) (y [Poly])) (!
            (= (= x y) ([ext_eq] deep t x y))
            :pattern (([ext_eq] deep t x y))
            :qid prelude_ext_eq
            :skolemid skolem_prelude_ext_eq
        )))

        // Integers
        // TODO: make this more configurable via options or HeaderExpr directives
        (declare-const [arch_size] Int) // number of bits for usize/isize
        (axiom
            {
                match config.arch_word_bits {
                    crate::ast::ArchWordBits::Either32Or64 => nodes!(or (= [arch_size] 32) (= [arch_size] 64)),
                    crate::ast::ArchWordBits::Exactly(bits) => nodes!(= [arch_size] {str_to_node(&bits.to_string())}),
                }
            }
        )
        (declare-fun [u_hi] (Int) Int) // \
        (declare-fun [i_lo] (Int) Int) // - convert number of bits to integer ranges
        (declare-fun [i_hi] (Int) Int) // /
        (axiom (= ([u_hi] 8) {str_to_node(&0x100u16.to_string())}))
        (axiom (= ([u_hi] 16) {str_to_node(&0x10000u32.to_string())}))
        (axiom (= ([u_hi] 32) {str_to_node(&0x100000000u64.to_string())}))
        (axiom (= ([u_hi] 64) {str_to_node(&0x10000000000000000u128.to_string())}))
        (axiom (= ([u_hi] 128) (+ 1 {str_to_node(&0xffffffffffffffffffffffffffffffffu128.to_string())})))
        (axiom (= ([i_lo] 8) (- {str_to_node(&0x80u8.to_string())})))
        (axiom (= ([i_lo] 16) (- {str_to_node(&0x8000u16.to_string())})))
        (axiom (= ([i_lo] 32) (- {str_to_node(&0x80000000u32.to_string())})))
        (axiom (= ([i_lo] 64) (- {str_to_node(&0x8000000000000000u64.to_string())})))
        (axiom (= ([i_lo] 128) (- {str_to_node(&0x80000000000000000000000000000000u128.to_string())})))
        (axiom (= ([i_hi] 8) {str_to_node(&0x80u8.to_string())}))
        (axiom (= ([i_hi] 16) {str_to_node(&0x8000u16.to_string())}))
        (axiom (= ([i_hi] 32) {str_to_node(&0x80000000u32.to_string())}))
        (axiom (= ([i_hi] 64) {str_to_node(&0x8000000000000000u64.to_string())}))
        (axiom (= ([i_hi] 128) {str_to_node(&0x80000000000000000000000000000000u128.to_string())}))
        // clip functions f(num_bits, value)
        (declare-fun [nat_clip] (Int) Int)
        (declare-fun [u_clip] (Int Int) Int)
        (declare-fun [i_clip] (Int Int) Int)
        (declare-fun [char_clip] (Int) Int)
        (axiom (forall ((i Int)) (!
            (and
                (<= 0 ([nat_clip] i))
                (=> (<= 0 i) (= i ([nat_clip] i)))
            )
            :pattern (([nat_clip] i))
            :qid prelude_nat_clip
            :skolemid skolem_prelude_nat_clip
        )))
        (axiom (forall ((bits Int) (i Int)) (!
            (and
                (<= 0 ([u_clip] bits i))
                (< ([u_clip] bits i) ([u_hi] bits))
                (=> (and (<= 0 i) (< i ([u_hi] bits)))
                    (= i ([u_clip] bits i))
                )
            )
            :pattern (([u_clip] bits i))
            :qid prelude_u_clip
            :skolemid skolem_prelude_u_clip
        )))
        (axiom (forall ((bits Int) (i Int)) (!
            (and
                (<= ([i_lo] bits) ([i_clip] bits i))
                (< ([i_clip] bits i) ([i_hi] bits))
                (=> (and (<= ([i_lo] bits) i) (< i ([i_hi] bits)))
                    (= i ([i_clip] bits i))
                )
            )
            :pattern (([i_clip] bits i))
            :qid prelude_i_clip
            :skolemid skolem_prelude_i_clip
        )))
        (axiom (forall ((i Int)) (!
            (and
                (or
                    (and (<= [char_lo_1] ([char_clip] i)) (<= ([char_clip] i) [char_hi_1]))
                    (and (<= [char_lo_2] ([char_clip] i)) (<= ([char_clip] i) [char_hi_2]))
                )
                (=>
                    (or
                        (and (<= [char_lo_1] i) (<= i [char_hi_1]))
                        (and (<= [char_lo_2] i) (<= i [char_hi_2]))
                    )
                    (= i ([char_clip] i))
                )
            )
            :pattern (([char_clip] i))
            :qid prelude_char_clip
            :skolemid skolem_prelude_char_clip
        )))

        // type invariants inv(num_bits, value)
        (declare-fun [u_inv] (Int Int) Bool)
        (declare-fun [i_inv] (Int Int) Bool)
        (declare-fun [char_inv] (Int) Bool)
        (axiom (forall ((bits Int) (i Int)) (!
            (= ([u_inv] bits i)
                (and (<= 0 i) (< i ([u_hi] bits))
            ))
            :pattern (([u_inv] bits i))
            :qid prelude_u_inv
            :skolemid skolem_prelude_u_inv
        )))
        (axiom (forall ((bits Int) (i Int)) (!
            (= ([i_inv] bits i)
                (and (<= ([i_lo] bits) i) (< i ([i_hi] bits))
            ))
            :pattern (([i_inv] bits i))
            :qid prelude_i_inv
            :skolemid skolem_prelude_i_inv
        )))
        (axiom (forall ((i Int)) (!
            (= ([char_inv] i)
                (or
                    (and (<= [char_lo_1] i) (<= i [char_hi_1]))
                    (and (<= [char_lo_2] i) (<= i [char_hi_2]))
                )
            )
            :pattern (([char_inv] i))
            :qid prelude_char_inv
            :skolemid skolem_prelude_char_inv
        )))
        (axiom (forall ((x Int)) (!
            ([has_type] ([box_int] x) [type_id_int])
            :pattern (([has_type] ([box_int] x) [type_id_int]))
            :qid prelude_has_type_int
            :skolemid skolem_prelude_has_type_int
        )))
        (axiom (forall ((x Int)) (!
            (=>
                (<= 0 x)
                ([has_type] ([box_int] x) [type_id_nat])
            )
            :pattern (([has_type] ([box_int] x) [type_id_nat]))
            :qid prelude_has_type_nat
            :skolemid skolem_prelude_has_type_nat
        )))
        (axiom (forall ((x Int)) (!
            (=>
                ([u_inv] [arch_size] x)
                ([has_type] ([box_int] x) [type_id_usize])
            )
            :pattern (([has_type] ([box_int] x) [type_id_usize]))
            :qid prelude_has_type_usize
            :skolemid skolem_prelude_has_type_usize
        )))
        (axiom (forall ((x Int)) (!
            (=>
                ([i_inv] [arch_size] x)
                ([has_type] ([box_int] x) [type_id_isize])
            )
            :pattern (([has_type] ([box_int] x) [type_id_isize]))
            :qid prelude_has_type_isize
            :skolemid skolem_prelude_has_type_isize
        )))
        (axiom (forall ((bits Int) (x Int)) (!
            (=>
                ([u_inv] bits x)
                ([has_type] ([box_int] x) ([type_id_uint] bits))
            )
            :pattern (([has_type] ([box_int] x) ([type_id_uint] bits)))
            :qid prelude_has_type_uint
            :skolemid skolem_prelude_has_type_uint
        )))
        (axiom (forall ((bits Int) (x Int)) (!
            (=>
                ([i_inv] bits x)
                ([has_type] ([box_int] x) ([type_id_sint] bits))
            )
            :pattern (([has_type] ([box_int] x) ([type_id_sint] bits)))
            :qid prelude_has_type_sint
            :skolemid skolem_prelude_has_type_sint
        )))
        (axiom (forall ((bits Int) (x Int)) (!
            (=>
                ([u_inv] bits x)
                ([has_type] ([box_int] x) ([type_id_float] bits))
            )
            :pattern (([has_type] ([box_int] x) ([type_id_float] bits)))
            :qid prelude_has_type_float
            :skolemid skolem_prelude_has_type_float
        )))
        (axiom (forall ((x Int)) (!
            (=>
                ([char_inv] x)
                ([has_type] ([box_int] x) [type_id_char])
            )
            :pattern (([has_type] ([box_int] x) [type_id_char]))
            :qid prelude_has_type_char
            :skolemid skolem_prelude_has_type_char
        )))
        (axiom (forall ((x [Poly])) (!
            (=>
                ([has_type] x [type_id_nat])
                (<= 0 ([unbox_int] x))
            )
            :pattern (([has_type] x [type_id_nat]))
            :qid prelude_unbox_int
            :skolemid skolem_prelude_unbox_int
        )))
        (axiom (forall ((x [Poly])) (!
            (=>
                ([has_type] x [type_id_usize])
                ([u_inv] [arch_size] ([unbox_int] x))
            )
            :pattern (([has_type] x [type_id_usize]))
            :qid prelude_unbox_usize
            :skolemid skolem_prelude_unbox_usize
        )))
        (axiom (forall ((x [Poly])) (!
            (=>
                ([has_type] x [type_id_char])
                ([char_inv] ([unbox_int] x))
            )
            :pattern (([has_type] x [type_id_char]))
            :qid prelude_unbox_char
            :skolemid skolem_prelude_unbox_char
        )))
        (axiom (forall ((x [Poly])) (!
            (=>
                ([has_type] x [type_id_isize])
                ([i_inv] [arch_size] ([unbox_int] x))
            )
            :pattern (([has_type] x [type_id_isize]))
            :qid prelude_unbox_isize
            :skolemid skolem_prelude_unbox_isize
        )))
        (axiom (forall ((bits Int) (x [Poly])) (!
            (=>
                ([has_type] x ([type_id_uint] bits))
                ([u_inv] bits ([unbox_int] x))
            )
            :pattern (([has_type] x ([type_id_uint] bits)))
            :qid prelude_unbox_uint
            :skolemid skolem_prelude_unbox_uint
        )))
        (axiom (forall ((bits Int) (x [Poly])) (!
            (=>
                ([has_type] x ([type_id_sint] bits))
                ([i_inv] bits ([unbox_int] x))
            )
            :pattern (([has_type] x ([type_id_sint] bits)))
            :qid prelude_unbox_sint
            :skolemid skolem_prelude_unbox_sint
        )))
        (axiom (forall ((bits Int) (x [Poly])) (!
            (=>
                ([has_type] x ([type_id_float] bits))
                ([u_inv] bits ([unbox_int] x))
            )
            :pattern (([has_type] x ([type_id_float] bits)))
            :qid prelude_unbox_float
            :skolemid skolem_prelude_unbox_float
        )))

        // With smt.arith.nl=false, Z3 sometimes fails to prove obvious formulas
        // that happen to contain *, div, or mod (e.g. failing to prove P ==> P).
        // So wrap nonlinear occurrences of *, div, mod in a function for better stability:
        (declare-fun [Add] (Int Int) Int)
        (declare-fun [Sub] (Int Int) Int)
        (declare-fun [Mul] (Int Int) Int)
        (declare-fun [EucDiv] (Int Int) Int)
        (declare-fun [EucMod] (Int Int) Int)
        (declare-fun [RAdd] (Real Real) Real)
        (declare-fun [RSub] (Real Real) Real)
        (declare-fun [RMul] (Real Real) Real)
        (declare-fun [RDiv] (Real Real) Real)
        (axiom (forall ((x Int) (y Int)) (!
            (= ([Add] x y) (+ x y))
            :pattern (([Add] x y))
            :qid prelude_add
            :skolemid skolem_prelude_add
        )))
        (axiom (forall ((x Int) (y Int)) (!
            (= ([Sub] x y) (- x y))
            :pattern (([Sub] x y))
            :qid prelude_sub
            :skolemid skolem_prelude_sub
        )))
        (axiom (forall ((x Int) (y Int)) (!
            (= ([Mul] x y) (* x y))
            :pattern (([Mul] x y))
            :qid prelude_mul
            :skolemid skolem_prelude_mul
        )))
        (axiom (forall ((x Int) (y Int)) (!
            (= ([EucDiv] x y) (div x y))
            :pattern (([EucDiv] x y))
            :qid prelude_eucdiv
            :skolemid skolem_prelude_eucdiv
        )))
        (axiom (forall ((x Int) (y Int)) (!
            (= ([EucMod] x y) (mod x y))
            :pattern (([EucMod] x y))
            :qid prelude_eucmod
            :skolemid skolem_prelude_eucmod
        )))
        (axiom (forall ((x Real) (y Real)) (!
            (= ([RAdd] x y) (+ x y))
            :pattern (([RAdd] x y))
            :qid prelude_radd
            :skolemid skolem_prelude_radd
        )))
        (axiom (forall ((x Real) (y Real)) (!
            (= ([RSub] x y) (- x y))
            :pattern (([RSub] x y))
            :qid prelude_rsub
            :skolemid skolem_prelude_rsub
        )))
        (axiom (forall ((x Real) (y Real)) (!
            (= ([RMul] x y) (* x y))
            :pattern (([RMul] x y))
            :qid prelude_rmul
            :skolemid skolem_prelude_rmul
        )))
        (axiom (forall ((x Real) (y Real)) (!
            (= ([RDiv] x y) (/ x y))
            :pattern (([RDiv] x y))
            :qid prelude_rdiv
            :skolemid skolem_prelude_rdiv
        )))

        // These axioms are important to make sure that the nonlinear operations
        // commute with casting-to-ints
        // (e.g., (a * b) as int == (a as int) * (b as int))
        // where applicable.
        //
        // Without these, there can be really unintuitive proof failures.
        //
        // Right now I'm intending these to be the minimal necessary to achieve
        // the above goal - for anything more specific, the user can use the
        // nonlinear_arith solver.

        // Axiom to ensure multiplication of nats are in-bounds
        (axiom (forall ((x Int) (y Int)) (!
            (=>
              (and (<= 0 x) (<= 0 y))
              (<= 0 ([Mul] x y))
            )
            :pattern (([Mul] x y))
            :qid prelude_mul_nats
            :skolemid skolem_prelude_mul_nats
        )))

        // Axiom to ensure division of unsigned types are in-bounds
        // By saying that (x / y) <= x, we can ensure that if x fits in an n-bit integer
        // for any n, then (x / y) also fits in an n-bit integer.
        // Axiom only applies for y != 0
        (axiom (forall ((x Int) (y Int)) (!
            (=>
              (and (<= 0 x) (< 0 y))
              (and
                (<= 0 ([EucDiv] x y))
                (<= ([EucDiv] x y) x)
              )
            )
            :pattern (([EucDiv] x y))
            :qid prelude_div_unsigned_in_bounds
            :skolemid skolem_prelude_div_unsigned_in_bounds
        )))

        // Axiom to ensure modulo of unsigned types are in-bounds
        (axiom (forall ((x Int) (y Int)) (!
            (=>
              (and (<= 0 x) (< 0 y))
              (and
                (<= 0 ([EucMod] x y))
                (< ([EucMod] x y) y)
              )
            )
            :pattern (([EucMod] x y))
            :qid prelude_mod_unsigned_in_bounds
            :skolemid skolem_prelude_mod_unsigned_in_bounds
        )))

        // uninterpreted integer versions for bitvector Ops.
        // These all apply on unbounded ints (an unbounded int can be written
        // as infinite binary string; negative integers have 1s going infinitely to the left).
        //
        // For XOR, AND, OR, SHR, and signed-NOT,
        // the unbounded int versions are identical
        // to the finite-width versions (axioms for these are below).
        //
        // For SHL and unsigned-NOT, we can add a clip around the unbounded-function to
        // get the finite-width operation.
        //
        // Note: BitShr/BitShl are underspecified if second argument is negative

        (declare-fun [bit_xor] ([Poly] [Poly]) Int)
        (declare-fun [bit_and] ([Poly] [Poly]) Int)
        (declare-fun [bit_or]  ([Poly] [Poly]) Int)
        (declare-fun [bit_shr] ([Poly] [Poly]) Int)
        (declare-fun [bit_shl] ([Poly] [Poly]) Int)
        (declare-fun [bit_not] ([Poly]) Int)

        // On unbounded ints, NOT is exactly -x - 1
        (axiom (forall ((x [Poly])) (!
            (= ([bit_not] x) (- (- 0 ([unbox_int] x)) 1))
            :pattern (([bit_not] x))
            :qid prelude_bit_not
            :skolemid skolem_prelude_bit_not
        )))

        // bounds on bit-ops

        // For XOR, AND, and OR:
        // If the two arguments fit in uN/iN, then the output fits in uN/iN
        (axiom (forall ((x [Poly]) (y [Poly]) (bits Int)) (!
            (=>
              (and ([u_inv] bits ([unbox_int] x)) ([u_inv] bits ([unbox_int] y)))
              ([u_inv] bits ([bit_xor] x y))
            )
            :pattern (([u_clip] bits ([bit_xor] x y)))
            :qid prelude_bit_xor_u_inv
            :skolemid skolem_prelude_bit_xor_u_inv
        )))
        (axiom (forall ((x [Poly]) (y [Poly]) (bits Int)) (!
            (=>
              (and ([i_inv] bits ([unbox_int] x)) ([i_inv] bits ([unbox_int] y)))
              ([i_inv] bits ([bit_xor] x y))
            )
            :pattern (([i_clip] bits ([bit_xor] x y)))
            :qid prelude_bit_xor_i_inv
            :skolemid skolem_prelude_bit_xor_i_inv
        )))
        (axiom (forall ((x [Poly]) (y [Poly]) (bits Int)) (!
            (=>
              (and ([u_inv] bits ([unbox_int] x)) ([u_inv] bits ([unbox_int] y)))
              ([u_inv] bits ([bit_or] x y))
            )
            :pattern (([u_clip] bits ([bit_or] x y)))
            :qid prelude_bit_or_u_inv
            :skolemid skolem_prelude_bit_or_u_inv
        )))
        (axiom (forall ((x [Poly]) (y [Poly]) (bits Int)) (!
            (=>
              (and ([i_inv] bits ([unbox_int] x)) ([i_inv] bits ([unbox_int] y)))
              ([i_inv] bits ([bit_or] x y))
            )
            :pattern (([i_clip] bits ([bit_or] x y)))
            :qid prelude_bit_or_i_inv
            :skolemid skolem_prelude_bit_or_i_inv
        )))
        (axiom (forall ((x [Poly]) (y [Poly]) (bits Int)) (!
            (=>
              (and ([u_inv] bits ([unbox_int] x)) ([u_inv] bits ([unbox_int] y)))
              ([u_inv] bits ([bit_and] x y))
            )
            :pattern (([u_clip] bits ([bit_and] x y)))
            :qid prelude_bit_and_u_inv
            :skolemid skolem_prelude_bit_and_u_inv
        )))
        (axiom (forall ((x [Poly]) (y [Poly]) (bits Int)) (!
            (=>
              (and ([i_inv] bits ([unbox_int] x)) ([i_inv] bits ([unbox_int] y)))
              ([i_inv] bits ([bit_and] x y))
            )
            :pattern (([i_clip] bits ([bit_and] x y)))
            :qid prelude_bit_and_i_inv
            :skolemid skolem_prelude_bit_and_i_inv
        )))

        // For shr, if the *first* argument fits in uN/iN,
        // and the second arg is >= 0, then the output fits in uN/iN
        (axiom (forall ((x [Poly]) (y [Poly]) (bits Int)) (!
            (=>
              (and ([u_inv] bits ([unbox_int] x)) (<= 0 ([unbox_int] y)))
              ([u_inv] bits ([bit_shr] x y))
            )
            :pattern (([u_clip] bits ([bit_shr] x y)))
            :qid prelude_bit_shr_u_inv
            :skolemid skolem_prelude_bit_shr_u_inv
        )))
        (axiom (forall ((x [Poly]) (y [Poly]) (bits Int)) (!
            (=>
              (and ([i_inv] bits ([unbox_int] x)) (<= 0 ([unbox_int] y)))
              ([i_inv] bits ([bit_shr] x y))
            )
            :pattern (([i_clip] bits ([bit_shr] x y)))
            :qid prelude_bit_shr_i_inv
            :skolemid skolem_prelude_bit_shr_i_inv
        )))

        // Nothing for shl

        (declare-fun [singular_mod] (Int Int) Int)
        (axiom (forall ((x Int) (y Int)) (!
            (=>
                (not (= y 0))
                (= ([EucMod] x y) ([singular_mod] x y)
            ))
            :pattern (([singular_mod] x y))
            :qid prelude_singularmod
            :skolemid skolem_prelude_singularmod
        )))

        (declare-fun [resolved] ([decoration] [typ] [Poly]) Bool)

        // closure-related

        // Each takes 2 type params:
        //
        //  - Closure type (e.g., anonymous closure type)
        //  - Closure Param type (as tuple type)
        //
        // And 2-3 value params:
        //
        //  - the closure
        //  - param value (as tuple)
        //  - ret value (for closure_ens only)
        //
        // Also for the closure type param, we exclude the decoration.
        // This is useful because it's pretty easy to write code that instantiates
        // type parameters with either `F` or `&F` (where F: Fn(...))
        // So we need to be able to handle both.

        (declare-fun [closure_req] (/*[decoration] skipped */ [typ] [decoration] [typ] [Poly] [Poly]) Bool)
        (declare-fun [closure_ens] (/*[decoration] skipped */ [typ] [decoration] [typ] [Poly] [Poly] [Poly]) Bool)
        (declare-fun [closure_opens_invariants] (/*[decoration] skipped */ [typ] [decoration] [typ] [decoration] [typ] [Poly] [Poly]) Poly)
        (declare-fun [default_ens] (/*[decoration] skipped */ [typ] [decoration] [typ] [Poly] [Poly] [Poly]) Bool)

        // Decreases
        (declare-fun [height] ([Poly]) [Height])
        (declare-fun [height_lt] ([Height] [Height]) Bool)
        (declare-fun [height_rec_fun] ([Poly]) [Poly])
        (declare-fun [check_decrease_height] ([Poly] [Poly] Bool) Bool)
        (axiom (forall ((cur [Poly]) (prev [Poly]) (otherwise Bool)) (!
            (= ([check_decrease_height] cur prev otherwise)
                (or
                    ([height_lt] ([height] cur) ([height] prev))
                    (and (= ([height] cur) ([height] prev)) otherwise)
                )
            )
            :pattern (([check_decrease_height] cur prev otherwise))
            :qid prelude_check_decrease_height
            :skolemid skolem_prelude_check_decrease_height
        )))
        (axiom (forall ((cur Int) (prev Int)) (!
            (= ([height_lt] ([height] ([box_int] cur)) ([height] ([box_int] prev)))
                (and (<= 0 cur) (< cur prev))
            )
            :pattern (([height_lt] ([height] ([box_int] cur)) ([height] ([box_int] prev))))
            :qid prelude_check_decrease_int_height
            :skolemid skolem_prelude_check_decrease_int_height
        )))
    );
    prelude.extend(height_axioms);
    prelude
}

pub(crate) fn array_functions(box_array: &str) -> Vec<Node> {
    let box_array = str_to_node(box_array);
    let array_new = str_to_node(ARRAY_NEW);
    let array_index = str_to_node(ARRAY_INDEX);
    let typ = str_to_node(TYPE);
    let decoration = str_to_node(DECORATION);
    let has_type = str_to_node(HAS_TYPE);
    let type_id_array = str_to_node(TYPE_ID_ARRAY);
    let type_id_int = str_to_node(TYPE_ID_INT);
    let type_id_const_int = str_to_node(TYPE_ID_CONST_INT);
    #[allow(non_snake_case)]
    let Poly = str_to_node(POLY);
    let prelude_axiom_array_index = str_to_node(&prelude_axiom_name("array_index"));

    nodes_vec!(
        // array literals
        (declare-fun [array_new] ([decoration] [typ] Int Fun) [Poly])
        (declare-fun [array_index] ([decoration] [typ] [decoration] [typ] Fun Poly) [Poly])
        (axiom (forall ((Tdcr [decoration]) (T [typ]) (N Int) (Fn Fun)) (!
            (= ([array_new] Tdcr T N Fn) ([box_array] Fn))
            :pattern (([array_new] Tdcr T N Fn))
            :qid prelude_array_new
            :skolemid skolem_prelude_array_new
        )))
        (axiom
            (forall ((Tdcr [decoration]) (T [typ]) (N Int) (Fn Fun)) (!
                (=>
                    (forall ((i Int)) (!
                        (=> (and (<= 0 i) (< i N))
                            ([has_type] (apply [Poly] Fn i) T)
                        )
                        :pattern (([has_type] (apply [Poly] Fn i) T))
                        :qid prelude_has_type_array_elts
                        :skolemid skolem_prelude_has_type_array_elts
                    ))
                    ([has_type] ([array_new] Tdcr T N Fn) ([type_id_array] Tdcr T $ ([type_id_const_int] N)))
                )
                :pattern (([array_new] Tdcr T N Fn))
                :qid prelude_has_type_array_new
                :skolemid skolem_prelude_has_type_array_new
            ))
        )
        // REVIEW: the Nd decoration on array_index is currently needed when array_index is used
        // as a trigger, but it might be better to omit decorations from const generics entirely.
        (axiom (forall ((Tdcr [decoration]) (T [typ]) (Nd [decoration]) (Ndcr [decoration]) (N [typ]) (Fn Fun) (i Poly)) (!
            (=>
                (and
                    ([has_type] ([box_array] Fn) ([type_id_array] Tdcr T Ndcr N))
                    ([has_type] i [type_id_int])
                )
                ([has_type] ([array_index] Tdcr T Nd N Fn i) T)
            )
            :pattern (([array_index] Tdcr T Nd N Fn i) ([has_type] ([box_array] Fn) ([type_id_array] Tdcr T Ndcr N)))
            :qid prelude_has_type_array_index
            :skolemid skolem_prelude_has_type_array_index
        )))
        // AIR declares axioms about the array in terms of (apply [Poly] Fn i),
        // which is hard for vstd axioms to trigger on.
        // Rewrite as ([array_index] ...), which vstd can more easily trigger on.
        // (Note that there's no axiom in the reverse direction converting array_index to apply,
        // because that would create a matching loop on i via I and %I.)
        (axiom (!
            (forall ((Tdcr [decoration]) (T [typ]) (N Int) (Fn Fun) (i Int)) (!
            (= ([array_index] Tdcr T $ ([type_id_const_int] N) Fn (I i)) (apply [Poly] Fn i))
            :pattern (([array_new] Tdcr T N Fn) (apply [Poly] Fn i))
            :qid prelude_array_index_trigger
            :skolemid skolem_prelude_array_index_trigger
            ))
            :named
            [prelude_axiom_array_index]
        ))
    )
}

pub(crate) fn strslice_functions(strslice_name: &str) -> Vec<Node> {
    let strslice = str_to_node(strslice_name);
    let strslice_len = str_to_node(STRSLICE_LEN);
    let strslice_get_char = str_to_node(STRSLICE_GET_CHAR);
    let new_strlit = str_to_node(STRSLICE_NEW_STRLIT);
    let from_strlit = str_to_node(STRSLICE_FROM_STRLIT);
    nodes_vec!(
        // Strings
        (declare-fun [strslice_len] ([strslice]) Int)
        (declare-fun [strslice_get_char] ([strslice] Int) Int)
        (declare-fun [new_strlit] (Int) [strslice])
        (declare-fun [from_strlit] ([strslice]) Int)

        // String literals
        (axiom (forall ((x Int)) (!
            (= ([from_strlit] ([new_strlit] x)) x)
            :pattern (([new_strlit] x))
            :qid prelude_strlit_injective
            :skolemid skolem_prelude_strlit_injective
        )))
    )
}

pub(crate) fn bytestr_functions(box_array: &str) -> Vec<Node> {
    let new_bytelit = str_to_node(BYTESTR_NEW_BYTELIT);
    let from_bytelit_hash = str_to_node(BYTESTR_FROM_BYTELIT_HASH);
    let box_array = str_to_node(box_array);
    let has_type = str_to_node(HAS_TYPE);
    let type_id_array = str_to_node(TYPE_ID_ARRAY);
    let type_id_uint = str_to_node(TYPE_ID_UINT);
    let type_id_const_int = str_to_node(TYPE_ID_CONST_INT);

    nodes_vec!(
        //Byte Strings
        (declare-fun [new_bytelit] (Int Int) Fun)
        (declare-fun [from_bytelit_hash] (Fun) Int)

        (axiom (forall ((h Int) (n Int)) (!
            (= ([from_bytelit_hash] ([new_bytelit] h n)) h)
            :pattern (([new_bytelit] h n))
            :qid prelude_bytelit_hash
            :skolemid skolem_prelude_bytelit_hash
        )))

        (axiom (forall ((h Int) (n Int)) (!
            ([has_type]
                ([box_array] ([new_bytelit] h n))
                ([type_id_array] $ ([type_id_uint] 8) $ ([type_id_const_int] n))
            )
            :pattern (([new_bytelit] h n))
            :qid prelude_bytelit_has_type
            :skolemid skolem_prelude_bytelit_has_type
        )))
    )
}

pub(crate) fn pointee_metadata_prelude(name_ctxt: &NameCtxt) -> Vec<Node> {
    let typ = str_to_node(TYPE);
    let decoration = str_to_node(DECORATION);
    let sized = str_to_node(SIZED_BOUND);

    let decorate_nil_sized = str_to_node(DECORATE_NIL_SIZED);
    let decorate_nil_slice = str_to_node(DECORATE_NIL_SLICE);
    let decorate_dst_inherit = str_to_node(DECORATE_DST_INHERIT);

    let project_pointee_metadata = str_to_node(PROJECT_POINTEE_METADATA);
    let project_pointee_metadata_decoration = str_to_node(PROJECT_POINTEE_METADATA_DECORATION);

    let type_id_usize = str_to_node(TYPE_ID_USIZE);
    let type_id_unit =
        str_to_node(&name_ctxt.prefix_type_id(&encode_dt_as_path(&crate::ast::Dt::Tuple(0))));

    nodes_vec!(
        (declare-fun [project_pointee_metadata] ([decoration]) [typ])
        (declare-fun [project_pointee_metadata_decoration] ([decoration]) [decoration])

        // The <T as Pointee>::Metadata projection type is special. Like Sized-ness, it depends
        // only on the decoration.

        // For Sized types: Metadata = ()
        (axiom (forall ((d [decoration])) (!
            (=>
                ([sized] d)
                (=
                  ([project_pointee_metadata] d)
                  [type_id_unit]
                )
            )
            :pattern (([project_pointee_metadata] d))
            :qid prelude_project_pointee_metadata_sized
            :skolemid skolem_prelude_project_pointee_metadata_sized
        )))
        (axiom (forall ((d [decoration])) (!
            (=>
                ([sized] d)
                (=
                  ([project_pointee_metadata_decoration] d)
                  [decorate_nil_sized]
                )
            )
            :pattern (([project_pointee_metadata_decoration] d))
            :qid prelude_project_pointee_metadata_decoration_sized
            :skolemid skolem_prelude_project_pointee_metadata_decoration_sized
        )))
        // For slice and str types: Metadata = usize
        (axiom (=
            ([project_pointee_metadata] [decorate_nil_slice])
            [type_id_usize]
        ))
        (axiom (=
            ([project_pointee_metadata_decoration] [decorate_nil_slice])
            [decorate_nil_sized]
        ))
        // For dst structs: Metadata is inherited same as the Sized trait
        (axiom (forall ((d [decoration])) (!
            (=
                ([project_pointee_metadata] ([decorate_dst_inherit] d))
                ([project_pointee_metadata] d)
            )
            :pattern (([project_pointee_metadata] ([decorate_dst_inherit] d)))
            :qid prelude_project_pointee_metadata_decorate_struct_inherit
            :skolemid skolem_prelude_project_pointee_metadata_decorate_struct_inherit
        )))
        (axiom (forall ((d [decoration])) (!
            (=
                ([project_pointee_metadata_decoration] ([decorate_dst_inherit] d))
                ([project_pointee_metadata_decoration] d)
            )
            :pattern (([project_pointee_metadata_decoration] ([decorate_dst_inherit] d)))
            :qid prelude_project_pointee_metadata_decoration_decorate_struct_inherit
            :skolemid skolem_prelude_project_pointee_metadata_decoration_decorate_struct_inherit
        )))

    )
}

pub(crate) fn ieee_float_prelude() -> Vec<Node> {
    let typ = str_to_node(TYPE);
    let ieee_float_cast = str_to_node(IEEE_FLOAT_CAST);
    let ieee_float_neg = str_to_node(IEEE_FLOAT_NEG);
    let ieee_float_floor = str_to_node(IEEE_FLOAT_FLOOR);
    let ieee_float_ceil = str_to_node(IEEE_FLOAT_CEIL);
    let ieee_float_round = str_to_node(IEEE_FLOAT_ROUND);
    let ieee_float_round_ties_even = str_to_node(IEEE_FLOAT_ROUND_TIES_EVEN);
    let ieee_float_trunc = str_to_node(IEEE_FLOAT_TRUNC);
    let ieee_float_is_normal = str_to_node(IEEE_FLOAT_IS_NORMAL);
    let ieee_float_is_subnormal = str_to_node(IEEE_FLOAT_IS_SUBNORMAL);
    let ieee_float_is_zero = str_to_node(IEEE_FLOAT_IS_ZERO);
    let ieee_float_is_infinite = str_to_node(IEEE_FLOAT_IS_INFINITE);
    let ieee_float_is_nan = str_to_node(IEEE_FLOAT_IS_NAN);
    let ieee_float_is_negative = str_to_node(IEEE_FLOAT_IS_NEGATIVE);
    let ieee_float_is_positive = str_to_node(IEEE_FLOAT_IS_POSITIVE);
    let ieee_float_add = str_to_node(IEEE_FLOAT_ADD);
    let ieee_float_sub = str_to_node(IEEE_FLOAT_SUB);
    let ieee_float_mul = str_to_node(IEEE_FLOAT_MUL);
    let ieee_float_div = str_to_node(IEEE_FLOAT_DIV);
    let ieee_float_eq = str_to_node(IEEE_FLOAT_EQ);
    let ieee_float_le = str_to_node(IEEE_FLOAT_LE);
    let ieee_float_ge = str_to_node(IEEE_FLOAT_GE);
    let ieee_float_lt = str_to_node(IEEE_FLOAT_LT);
    let ieee_float_gt = str_to_node(IEEE_FLOAT_GT);

    // Floats are encoded as Int bit patterns. Each operation also takes its operand's float type,
    // to distinguish values that have same bits but are of different float type (32 vs. 64).
    nodes_vec!(
        (declare-fun [ieee_float_cast] ([typ] [typ] Poly) Poly)
        (declare-fun [ieee_float_neg] ([typ] Int) Int)
        (declare-fun [ieee_float_floor] ([typ] Int) Int)
        (declare-fun [ieee_float_ceil] ([typ] Int) Int)
        (declare-fun [ieee_float_round] ([typ] Int) Int)
        (declare-fun [ieee_float_round_ties_even] ([typ] Int) Int)
        (declare-fun [ieee_float_trunc] ([typ] Int) Int)
        (declare-fun [ieee_float_is_normal] ([typ] Int) Bool)
        (declare-fun [ieee_float_is_subnormal] ([typ] Int) Bool)
        (declare-fun [ieee_float_is_zero] ([typ] Int) Bool)
        (declare-fun [ieee_float_is_infinite] ([typ] Int) Bool)
        (declare-fun [ieee_float_is_nan] ([typ] Int) Bool)
        (declare-fun [ieee_float_is_negative] ([typ] Int) Bool)
        (declare-fun [ieee_float_is_positive] ([typ] Int) Bool)
        (declare-fun [ieee_float_add] ([typ] Int Int) Int)
        (declare-fun [ieee_float_sub] ([typ] Int Int) Int)
        (declare-fun [ieee_float_mul] ([typ] Int Int) Int)
        (declare-fun [ieee_float_div] ([typ] Int Int) Int)
        (declare-fun [ieee_float_eq] ([typ] Int Int) Bool)
        (declare-fun [ieee_float_le] ([typ] Int Int) Bool)
        (declare-fun [ieee_float_ge] ([typ] Int Int) Bool)
        (declare-fun [ieee_float_lt] ([typ] Int Int) Bool)
        (declare-fun [ieee_float_gt] ([typ] Int Int) Bool)
    )
}

fn datatype_height_axiom(
    name_ctxt: &NameCtxt,
    typ_name1: &Path,
    typ_name2: &Option<Path>,
    is_variant_ident: &Ident,
    tparams: &Idents,
    field: &Ident,
    recursive_function_field: bool,
) -> Node {
    let height = str_to_node(HEIGHT);
    let height_lt = str_to_node(HEIGHT_LT);
    let height_rec_fun = str_to_node(HEIGHT_REC_FUN);
    let qid = str_to_node(format!("prelude_datatype_height_{}", field).as_str());
    let skolem_id = str_to_node(format!("skolem_prelude_datatype_height_{}", field).as_str());
    let field = str_to_node(field.as_str());
    let is_variant = str_to_node(is_variant_ident.as_str());
    let typ1 = str_to_node(path_to_air_ident(&name_ctxt, typ_name1).as_str());
    let box_t1 = str_to_node(name_ctxt.prefix_box(typ_name1).as_str());
    let mut forall_params: Vec<Node> = Vec::new();
    let mut field_x: Vec<Node> = Vec::new();
    field_x.push(field);
    for typ_param in tparams.iter() {
        for (x, t) in crate::def::suffix_typ_param_ids_types(&typ_param) {
            use crate::ast_util::LowerUniqueVar;
            let x = str_to_node(&x.lower());
            let t = str_to_node(t);
            forall_params.push(node!(([x][t])));
            field_x.push(x);
        }
    }
    forall_params.push(node!((x[typ1])));
    field_x.push(node!(x));
    let forall_params = Node::List(forall_params);
    let field_x = Node::List(field_x);
    let field_of_x = match typ_name2 {
        Some(typ2) => {
            let box_t2 = str_to_node(name_ctxt.prefix_box(&typ2).as_str());
            node!(([box_t2][field_x]))
        }
        // for a field with generic type, [field]'s return type is already "Poly"
        None => field_x,
    };
    let field_of_x =
        if recursive_function_field { node!(([height_rec_fun][field_of_x])) } else { field_of_x };
    node!(
        (axiom (forall [forall_params] (!
            (=>
                ([is_variant] x)
                ([height_lt]
                    ([height] [field_of_x])
                    ([height] ([box_t1] x))
                )
            )
            :pattern (([height] [field_of_x]))
            :qid [qid]
            :skolemid [skolem_id]
        )))
    )
}

pub(crate) fn datatype_height_axioms(
    name_ctxt: &NameCtxt,
    typ_name1: &Path,
    typ_name2: &Option<Path>,
    is_variant_ident: &Ident,
    tparams: &Idents,
    field: &Ident,
    recursive_function_field: bool,
) -> Vec<Node> {
    let axiom1 = datatype_height_axiom(
        name_ctxt,
        typ_name1,
        typ_name2,
        is_variant_ident,
        tparams,
        field,
        false,
    );
    if recursive_function_field {
        let axiom2 = datatype_height_axiom(
            name_ctxt,
            typ_name1,
            typ_name2,
            is_variant_ident,
            tparams,
            field,
            true,
        );
        vec![axiom1, axiom2]
    } else {
        vec![axiom1]
    }
}

pub(crate) fn fndef_axioms(name_ctxt: &NameCtxt, func: &crate::ast::Function) -> Node {
    #[allow(non_snake_case)]
    let FnDef = str_to_node(FNDEF_TYPE);
    let type_id_fndef_str = name_ctxt.prefix_fndef_type_id(&func.x.name);
    let type_id_fndef = str_to_node(&type_id_fndef_str);
    let qid = str_to_node(format!("prelude_has_type_fndef_{}", type_id_fndef_str).as_str());
    let skolem_id =
        str_to_node(format!("skolem_prelude_has_type_fndef_{}", type_id_fndef_str).as_str());
    let has_type = str_to_node(HAS_TYPE);
    let box_fndef = str_to_node(BOX_FNDEF);

    let mut forall_params: Vec<Node> = Vec::new();
    forall_params.push(node!((x[FnDef])));

    let mut type_id_call: Vec<Node> = Vec::new();
    type_id_call.push(node!([type_id_fndef]));

    let tparams = &func.x.typ_params;
    for typ_param in tparams.iter() {
        for (x, t) in crate::def::suffix_typ_param_ids_types(&typ_param) {
            use crate::ast_util::LowerUniqueVar;
            let x = str_to_node(&x.lower());
            let t = str_to_node(t);
            forall_params.push(node!(([x][t])));
            type_id_call.push(x);
        }
    }

    let forall_params = Node::List(forall_params);
    let type_id_call =
        if type_id_call.len() == 1 { type_id_call[0].clone() } else { Node::List(type_id_call) };

    node!(
        (axiom (forall [forall_params] (!
            ([has_type] ([box_fndef] x) [type_id_call])
            :pattern (([has_type] ([box_fndef] x) [type_id_call]))
            :qid [qid]
            :skolemid [skolem_id]
        )))
    )
}
