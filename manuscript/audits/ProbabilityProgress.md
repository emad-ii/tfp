# From rational subdivisions to probability, exact accounting and prior reports

> Historical working record. For the current paper and its zero-axiom Lean audit, see the [verification guide](../../docs/VERIFY.md).

**Scope.** This continuation addresses §§8–11 of the working MU revision. MU is the same single existential assertion. The laws below classify the named objects *given their local domains*. Neither Boolean/scalar/realisation structure, an exact accounting law, nor the task of choosing least departure follows as a new premise from bare existence of consistent inference.

## Claim ledger

| Claim | Status | Exact theorem / remaining gap |
|---|---|---|
| §8.1 four laws | Partial | The subclaims now have more direct compiled statements, but the scope is a collection of independently specified domain classifications. The theorem must not state a derivation of the domain structures from bare MU. The quantitative laws with all boundary cases are not certified by the bundle. |
| §9.1 calculus | Partial | Dependent descent in `Method.invariant_iff_unique_descent` gives scalar substitution once D2 is stated as fibre constancy. `PartialJoin.graph_iff` verifies joint extension from coherent rational refinements instead of assuming irrational additivity. The printed proof skates over C2: order fidelity of inputs and dependence on them do not by themselves imply output strictness, as `monotone_faithful_inputs_can_coalesce` shows. To claim C2, state nondegenerate strict retention of the relevant sections in the domain, or give a genuine comparison/cancellation proof. The counterexample is to that isolated implication, not to the complete, properly constrained Boolean domain. |
| §9.2 probability | Partial in the full printed scope; exact calibrated domain now proved | `ProductReadout.prob_product`, `prob_union`, `prob_complement`, `null_joint` verify the exact three formulas once the product coordinate (9.5), lawful disjoint join (9.6), and readout are supplied. This returns the ordinary positive-probability conditional; at zero probability the joint is zero, not a prediction for the conditional after a null event. A general derivation of this interface from the informal D1–D3 is not supplied. `Probability.BooleanReadout.probability_representation` also gives the abstract dense common-refinement route without first assuming the product scale. |
| §9.3 continuity | Checked as already stated | Existing `Probability.continuous_of_operational_richness` and `joint_continuity`. Marginal density alone does not guarantee joint richness; existing `Probability.dense_marginals_not_joint` checks this exactly. |
| §9.4 Cauchy | Checked | Existing `Probability.monotone_cauchy_positive`; interval version `unit_cauchy` is reused directly. |
| §9.5 conjunction | Checked on the explicit corrected nondegenerate closed interval | Existing `IntervalProduct.Law.real_interval_product`; no replacement or weakening. |
| §9.6 disjoint addition | Checked for the precise interval/partial-graph form spelled out below | `PartialJoin.graph_iff` gives exact agreement on the entire valid graph, `domain_iff` checks both directions of the valid pair test, `calibration_mul` gives compatibility with the already regraded product, and `additive_representation` gives existence, uniqueness and the (x^m), (m>0) conclusion. If the prose keeps only dense marginal ranges without the stated admissibility and refinement compatibility, it is weaker than the formal input: mark partial until clarified. |
| §10.2 exact information accounting | Partial original; conditional finite form checked | `Information.Accounting` takes self-zero, strict positivity off diagonal, product-swap invariance and exact final-state weighted chain on dominated finite laws. `accounting_determines_kl`, `Accounting.product_add`, `Accounting.contraction`, and `Accounting.continuousOn_interior` check the resulting classification. `renyi_not_weighted_accounting` shows common flat/hierarchical representation and product additivity do not imply *arithmetic* weighted decomposition. |
| §11.1 least-assuming completion | Partial original; exact named finite question checked | `completion_iff_no_cheaper` determines membership in the least-departure answer exactly; `no_attainment_iff` certifies every no-minimizer case. A reference alone does not replace the feasible-state question with minimum departure. For arbitrary reference measures the RN calculus, integrability and attainment are outside this module. |
| §11.2 prior completion | Partial in full measure/groupoid scope; finite report checked | Existing `Information.priorAnswer_scale` proves separate positive rescalings leave both components unchanged. `prior_point_iff` proves an exact singleton criterion, and `prior_report_map` transports attained pairs and nonattainment under supplied cost-order-preserving equivalent descriptions. No open-ended theorem classifying all sigma-finite improper references is claimed. |

## §9.6 minimal transparent manuscript interface

Use the existing order-dense marked rationals as equal subdivisions; *their* labels carry arithmetic. In the multiplication coordinate, take the partial disjoint sum to be continuous on its closed, downward-closed admissible pairs. State that for marked inputs precisely the pairs whose rational labels sum to at most one are admissible, and that such a join agrees with the rational part at that sum (common-refinement coherence). The registered rational marks calibrate the endpoints.

1. The lower cut induces a homeomorphic order isomorphism on the whole closed interval.
2. If an admissible pair's calibrated sum exceeded one, two marked rationals below it would exceed one already, contradicting admissibility and downward closure.
3. Pull back the graph of ordinary allowable addition. The rational triples are dense there **jointly**, including its top face; the graph of the original partial join is closed. Thus every regraded additive triple comes from the partial join, and (2) proves the reverse.
4. For fixed (z), distributivity makes (T_z(r)=h(zh^{-1}(r))) monotone and additive on ([0,1]). The existing one-dimensional Cauchy result gives (T_z(r)=h(z)r). The existing multiplicative calibration theorem gives (h(x)=x^m), (m>0). This is not assumed in the cut.

Do not describe the admissible domain as the literal coordinate triangle before this regraduation. It is the triangle in the *resulting* additive coordinates.

## §10.2 forensic countermodel

For (Phi(Q,P)=sum q_i^2/p_i), (logPhi) is a faithful divergence on finite laws with positive reference; (Phi=1+sum(q_i-p_i)^2/p_i). It is unchanged by common refinement, multiplicative on independent products (so the log adds), and represents the same joint transition in flat and hierarchical coordinates. Its hierarchical term is (logigl(sum_x q_x^2Phi_x/p_xigr)), not the arithmetic average of log branch scores. With uniform shared marginals, choose one uniform final row and one ((1/4,3/4)) final row, both with uniform references. The joint value is (log(9/8)), whereas the arithmetic final-state-weighted formula would give (	frac12log(5/4)): squaring the exponentials would require (81/64=80/64). Lean tests the exact arithmetic of this countermodel. Exact weighted accounting is a structural condition to establish or stipulate explicitly. It is not mere equivalence of presentations.

## Reproduce

`cd lean; lake env lean -DwarningAsError=true Foundation/ProbabilityExtensions.lean`. Define summaries from exact declarations; do not infer coverage from the success of a broader build.
