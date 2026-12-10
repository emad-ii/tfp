# Intelligent Epistemology: which answer do the grounds determine?

**MU: consistent inference is possible.** This is the paper's only proposed foundational commitment. In a specified practice a valid identity inference from consistent grounds witnesses it. Lean does not select a logic, dataset, channel, or reference from an existential witness.

Start with the revised PDF, then open **lean/Foundation.lean**. Its introductory commentary leads from the existential witness to complete answers, the axiomatic method, and the finite quantitative cascade. **lean/PaperMap.lean** follows all 87 numbered mathematical claims in manuscript order. Go to a declaration to see its actual local hypotheses. The paragraph after Theorem 2.1 links to the shared MU core and the three restricted, axiom-free operations; the full Lean analysis has its separately audited standard dependencies. **CLAIMS.md** says exactly which part each proves. **CORRECTIONS.md** explains where the earlier manuscript was stronger than the mathematics. The original archival publication has not been altered.

Two worthwhile stops: §9 derives strictness for active conjunctions from Boolean distribution and the order on rational subdivisions. §17.2 checks the posterior itself, with its marginal likelihood in the denominator, and proves concentration at the true observable distribution. Neither result introduces a hidden choice of probability or observed data at the foundation. For §9 the final proof uses one joint realization condition, not two, and proves rather than assumes that inclusion preserves order.

The package uses Lean 4.34.1 and the mathlib commit recorded in lean/lake-manifest.json. Fetch/build the pinned dependencies if they are not already installed. Then run:

    cd lean
    lake build Foundation
    lake env lean -DwarningAsError=true StrictAudit.lean
    lake env lean -DwarningAsError=true PaperMap.lean

The strict audit checks transitive dependencies of project theorems, definitions, and opaque declarations. It rejects custom axioms and placeholder dependencies. The paper map prints signatures, not just theorem counts. The repo-level `python3 verify.py --kernel` also compares fresh signatures with the reviewed receipt and locks all 87 statement bodies and their ordered targets. Scope is the numbered mathematics of the *revised* manuscript. Examples, historical commentary and philosophical interpretation do not acquire theorem status by being printed next to a formal proof.

For the shortest dependency route and its counterexamples, see **FIRST PRINCIPLES.md**. It distinguishes an assumption deleted by a proof, a supplied condition with a checked rival when weakened, and a condition not yet shown indispensable.

The separately checked Gettier witnesses in `lean/Foundation/KnowledgeWitness.lean` formalize the finite route counterexample without choosing a definition of knowledge. See the claim ledger for the boundary.

### Whole-paper stress-test revision

The revised paper keeps all 87 numbered results and their original Lean map.
Theorem 13.3 states its objective explicitly, and Theorem 21.6 states the
positive-probability discrete case checked in Lean. `lean/CompanionMap.lean`
separately lists 13 checked endpoints for finite
restriction, reference invariance, testimony calibration and route safety.
The audit in `audits/ControlledDiscoveryReview.md` records the counterexamples,
minimal prose fixes and the blind First Principle comparison.
