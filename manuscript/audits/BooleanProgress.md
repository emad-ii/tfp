# One Boolean probability theorem, and the exact remaining premise

> Historical working record. For the current paper and its zero-axiom Lean audit, see the [verification guide](../../docs/VERIFY.md).

**Module:** `Foundation/BooleanCascade.lean` in the working supplement.

**Main endpoint:** `Foundation.BooleanCascade.Operational.conditional_probability`. It starts with the original strict associative conjunction, the unregraduated conditional readout, the original partial disjoint-sum operation and its rational refinements. No numerical product or numerical sum is assumed for the input scale. It invokes §9.5 to construct the first coordinate, conjugates the same partial disjoint graph without changing admissible pairs, then invokes §9.6 to obtain the final coordinate. It returns one continuous increasing order isomorphism; conditional multiplication on positive events; inclusion–exclusion; complementation; zero joint mass on null events; and uniqueness of the continuous normalized disjoint-additive scale. The next context is the actual Boolean meet (Cwedge A), not an unrelated parameter.

## What follows from which local information

- **D2 on realised tuples:** `realised_operation_iff` checks the exact biconditional. Equal readings are interchangeable exactly when the raw outputs are constant on the fibre of the recorded inputs. On their image, the descended operation is unique. This does not define an operation on an unobserved tuple.
- **Distributivity from Boolean structure on the realised domain:** `Readout.distributivity_at_realised` applies meet to the refining event and the two disjoint events, then applies the Boolean distributive identity and the observed disjoint-join readout. The two disjoint inputs lie in the *same refined context*.
- **Extension to the scalar domain:** `Readout.distributivity_of_joint_realisation` and `Readout.withJointRealisation` derive scalar distributivity, including endpoints, from the closure of jointly realised nested triples. One may supply that joint operational realisation instead of stipulating scalar distributivity separately.
- **Why the original wording is insufficient for this proof:** density of individual realised ranges does not give joint closure. `marginally_dense_pairs_do_not_determine_continuous_law` gives an exact witness: both coordinates of the rational diagonal contain every rational; the coordinate projections are continuous and agree there, but disagree at ((0,1)). This is an obstruction to the lifting argument, not a countermodel to a fully specified Boolean domain. Likewise D2 alone does not imply strict growth; the proof requires the nondegenerate fidelity stated in §9.5 for the original conjunction.
- **Associativity boundary:** the Boolean identity first applies to genuinely nested observations at their linked contexts. The `Readout` input exposes the associative continuous extension through `IntervalProduct.Law`; obtaining that entire interface from informal D1–D3 alone is not proved. Any assertion the bare MU existential gives those hypotheses is still false.

## Suggested exact scope

“On the specified closed scalar interval, the readout has a strictly increasing associative conjunction in each nondegenerate argument and a continuous partial disjoint union with coherent rational refinements. Scalar distributivity follows when the jointly realised nested disjoint inputs are dense in the admissible domain. The resulting probability coordinate is unique under normalization; conditional multiplication concerns positive refining events.”

**Ledger:** §9.1 remains partial as printed; `realised_operation_iff` and the joint-realisation results close the stated substitution/distributivity subclaims. §9.2 may be Checked on the explicit operational interface above; leave Partial if the paper still claims the result verbatim for unspecified D1–D3. §§9.5–9.6 are used as written in the currently clarified interval/graph forms.

**Replay:** from `lean/`, `lake build +Foundation.ProbabilityExtensions` then `lake env lean -DwarningAsError=true Foundation/BooleanCascade.lean`. No custom axioms, placeholders, or extra hypotheses at the MU root.
