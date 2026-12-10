# Operational lifting: §9.1 with one joint realization condition

> Historical working record. For the current paper and its zero-axiom Lean audit, see the [verification guide](../../docs/VERIFY.md).

**Lean module:** `Foundation/OperationalLifting.lean`. The preferred entry point is `Foundation.OperationalLifting.Raw.operational_from_disjoint`. Apply `BooleanCascade.Operational.conditional_probability` to its result for the one normalized probability coordinate and the laws of §9.2.

## Domain and reduction

On observed inputs, existence and uniqueness of a scalar operation follow exactly from equal-input/equal-output substitution (`BooleanCascade.realised_operation_iff)). Specify an operational extension of conjunction to the closed scalar square, with monotone sections whose ranges are dense in their target intervals. The eventual constant absorbing case has a singleton target. A Boolean readout implements top, positive refined-context meet, and disjoint join with its coherent rational marks and closed downward-closed domain. No global associativity, zero, identity, strictness, numerical multiplication, or Boolean inclusion monotonicity is supplied as a field.

There is only **one** joint realization condition: the first reading comes from a positive refining event (Z) in (C), and the two subsequent readings come from disjoint (A,B) in the same context (Cwedge Z). These triples are jointly dense wherever their last two coordinates can be joined. No separate three-way meet realization condition is used.

1. In the cut coordinate, the pair ((0,0)) can join. Density at ((z,0,0)) shows the first (positive) readings are dense. Testing conjunction with top on this collection and applying section continuity proves the right unit everywhere.
2. Boolean distributivity on those same nested disjoint triples extends to the admissible scalar domain by continuity and closedness of the join graph.
3. In the additive cut coordinate, every fixed-left conjunction distributes over partial addition. It is linear by monotone Cauchy; the right unit makes its coefficient the first argument. The resulting product determines associativity, both units and absorbers, and strictness away from the absorbing sections.
4. The rational join also proves preservation of Boolean inclusion: if (ale b), split (b=asqcup(b\setminus a)). The second term's calibrated contribution is nonnegative. Thus no monotone-event field is needed.

This still does not extract a scalar extension or joint realizations from separate marginal density or from bare MU. `BooleanCascade.marginally_dense_pairs_do_not_determine_continuous_law` checks an exact obstruction. A stipulated full-scalar extension, valid rational refinements and locally calibrated sections are facts of this domain, not additional foundational postulates.

## Checked map

| Obligation | Lean declaration |
|---|---|
| C1 scalar substitution on genuinely observed data | `BooleanCascade.realised_operation_iff` |
| C2 strict growth in positive sections | `Raw.product_on_cut`, `Raw.strict_sections` |
| C3 exact refinement and disjoint-sum graph | `ProbabilityExtensions.PartialJoin.graph_iff` |
| C4 observed and lifted distributivity | `Raw.distribute_at_realised`, `Raw.distribute_of_dense` |
| C4 right unit from the same disjoint data | `Raw.dense_letters_of_disjoint`, `Raw.right_unit_of_disjoint` |
| C4 remaining scalar identities | `Raw.operational_from_disjoint` (association, left unit and right absorption from calibrated product; `IntervalProduct.Law.left_zero` gives the other absorber) |
| C4 empty event, inclusion, null joints | `Raw.read_bot`, `Raw.event_mono`, `Raw.null_joint` |
| C5 continuity | `Raw.continuous_op` by §9.3 |
| §9.2 actual conditional probability | `(R.operational_from_disjoint joint).conditional_probability` |

The direct association check `Raw.assoc_at_realised` and `Raw.assoc_of_dense` remains available as an *independent* alternate route, but it and its stronger nested-meet hypothesis are not used by the preferred entry point. The old `Raw.operational` spelling is retained as a compatibility wrapper.

## Suggested working §9.1 replacement

In D2 remove “preserving Boolean inclusion.” In D3 remove the separate sentence requiring density of triples of successive nested meets. Preserve the joint condition only for disjoint alternatives after one positive refinement.

Proof: “Factor the observed operations through their scalar inputs. The monotone dense sections give continuity. Boolean distributivity, first on simultaneously realised disjoint alternatives in a refined context, extends by joint density to the closed admissible domain. Taking the limiting alternatives both zero shows that the positive refining readings are dense. Conjunction with the certain event gives the right unit there, hence everywhere. The rational subdivisions give the additive cut; in that coordinate a fixed-left conjunction is additive on allowed sums. Monotone Cauchy and the right unit make that operation multiplication. This gives associativity, both endpoint laws, and strict increase for a positive other factor. Boolean inclusion is preserved because a larger event differs by a disjoint event of nonnegative calibrated value.”

**Replay:** `cd lean; lake build +Foundation.BooleanCascade`; then `lake env lean -DwarningAsError=true Foundation/OperationalLifting.lean`. Fourteen named audits; no custom axiom or placeholder.
