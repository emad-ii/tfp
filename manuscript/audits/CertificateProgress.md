# §11.2: Certificate for the complete reference-indexed answer

> Historical working record. For the current paper and its zero-axiom Lean audit, see the [verification guide](../../docs/VERIFY.md).

**Lean module:** `Foundation/CompletionCertificate.lean`. The score is optional on the feasible domain, with an admitted score ordered in an arbitrary linear order. Missing or excluded scores are **not** admitted ties. This is a theorem about an explicitly named optimization problem; it supplies no extra foundational premise and does not determine which references a problem permits.

## Four mutually exclusive outcomes

Each permitted reference has exactly one of these statuses (`Problem.unique_phase`), and the report keeps the reference attached to the result:

1. **Attained:** retain *every* attaining state, together with its score. `Problem.point_iff` is the precise characterization by all feasible competitors carrying an admitted score.
2. **Infeasible:** the initial constraint set is empty.
3. **No admitted candidate:** the constraints have a feasible state, but every feasible state lacks an admitted score. `Problem.nonfinite_iff` characterizes this. With ordinary real KL minimization on its supported domain this means “no finite candidate.”
4. **Unattained:** admitted scores exist but none is minimal. Retain the strict lower cut ({ell : ell < v	ext{ for every attained score }v}), as well as the strict improvement certificate that every admitted score has a smaller one. `Problem.unattained_iff` and `Problem.no_minimum_iff` check both directions.

At an unattained reference, the strict cut is the ordinary set of lower bounds; `strictCut_empty_iff` detects exactly unbounded descent in an order with no bottom. If the cost order has a concrete bounded infimum, `cut_records_sInf` gives the entire interval through that infimum; for complete extended-real orders boundedness is automatic. This does not fabricate a real sentinel for an unbounded problem or turn an empty feasible set into an ordinary nonattained infimum.

## Changes of cost coordinate

`Problem.report_regrade` checks arbitrary independent, reference-by-reference order isomorphisms. The attaining states and classification remain unchanged; attained scores and the full unattained cut are transported by the isomorphism. In particular `constant_shift_minima_and_cut` covers adding a separate real constant for each reference.

`fromExtended_infinite_iff` adapts explicit extended-real scores by excluding (+infty) from admissible scores. It does not arbitrarily exclude (-infty): if the chosen optimization declares it an admitted value, it can be its bottom score. For a strictly finite-only objective use real-valued admitted scores and map either excluded infinity to the missing-score branch.

`finiteKL_complete_iff` connects the generic report exactly to the existing finite dominated KL completion. `finiteKL_reference_scale` proves that positive rescaling of each reference is the score/cut translation (-log a_r). Thus the **states and status** are unchanged; numerical boundary coordinates shift. This specializes the abstract transport to the actual finite epistemology cost.

## Release-scope note

For arbitrary measures, the same report applies once the feasible class, permitted references and well-defined costs have been specified. This is not a theorem that the Radon–Nikodym expression exists or is integrable for every improper reference. The manuscript can say “both the attained family and the kind of boundary are fixed by the specified completion problem”; a reference measure's analytical propriety remains separate.

**Replay:** `cd lean; lake env lean -DwarningAsError=true Foundation/CompletionCertificate.lean`. All thirteen audited endpoints compile. Only `propext`, `Classical.choice`, and `Quot.sound` occur; no custom axiom or admitted proof.
