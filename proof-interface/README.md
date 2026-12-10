> Historical material for the dated release. The current paper uses the [finite Lean verification](../docs/VERIFY.md).

# Read the proof from its statements

A complete report is unique as a report. Its contents may be empty, a single point or a family.

| Start here | What you will see |
| --- | --- |
| [Seven expanded statements](Statements.lean) | Consistent inference, denial, descent, the full report, counting-reference entropy and the marked attribution example. No project definitions in the statements. |
| [One finite quantitative cascade](ProbabilityBridge.lean) | The raw ambient readout earns its product law and unique normalized coordinate, then is restricted to a finite partition and reused for relative entropy, maximum entropy and revision. Neither a product readout nor a separate associativity law is supplied to this entry point. The same file checks the unique accounting coefficient for a fixed accounting operation. |
| [Paper map](../manuscript/lean/PaperMap.lean) | All 87 numbered mathematical results in paper order. |
| [Dependency inventory](DECLARATIONS.md) | The direct project symbols in each elaborated statement. |
| [Stress tests](STRESS-TEST.md) | What fails when load-bearing conditions are removed. |

## Replay

With the pinned Lean 4.34.1 and Mathlib available, run from the repository root:

    python3 verify.py --kernel
    python3 proof-interface/audit.py --negative-controls

The two routes are complementary. The dated paper checks its 87 numbered results; the expanded reader interface is an additional entry point. The added Lean files declare theorems, not new mathematical definitions or axioms.

The full library still uses ordinary definitions, including a consequence relation, its complete report, finite laws and accounting. The [inventory](DECLARATIONS.md) counts 79 of 206 mapped declarations with no direct project symbol in their types and 127 with at least one. A project symbol can be a transparent predicate or a structure projection. It is not an axiom. The separate strict audit checks 1,190 local theorem declarations and 501 compiled definitions or opaque declarations on this revision, including generated declarations.

## Comparison with Anthropic

[Anthropic's Fermat repository](https://github.com/anthropics/fermats-last-theorem#the-statement) gives the headline statement a stock mathematical vocabulary, separates its proof path from its implementations, and keeps definitions visible. It also reports a Comparator replay and an independent nanoda check. The [formal-math collection](https://github.com/anthropics/formal-math) likewise distinguishes statements and solutions. This revision adopts the readable statement boundary and explicit dependency check. It does not claim a second kernel, Comparator parity, or the absence of definitions throughout the original library.
