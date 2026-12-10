/-
Intelligent Epistemology · Lean companion
Start with MU: consistent inference is possible. Then follow the numbered
manuscript in PaperMap.lean, from the identity witness in §2 onwards.
-/

import Foundation.MU
import Foundation.SingleProposition
import Foundation.MUOperations
import Foundation.KnowledgeWitness
import Foundation.ReliabilityAnchor
import Foundation.RouteTransfer
import Foundation.FinitePartition
import Foundation.ReferenceInvarianceControl

import Foundation.Probability
import Foundation.InformationCharacterization
import Foundation.KLEnvelope
import Foundation.MaxEnt
import Foundation.Jeffrey
import Foundation.InformationGeometry
import Foundation.ReferenceGeometry
import Foundation.MaxwellGrid
import Foundation.EpistemologyAudit
import Foundation.EpistemologyAgreement
import Foundation.Determination
import Foundation.ConditionalCost
import Foundation.BranchCostTilt
import Foundation.FinitePinsker
import Foundation.ChannelBayes
import Foundation.Alternation
import Foundation.AlternationOrder
import Foundation.ExactUnderdetermination
import Foundation.PosteriorSampling
import Foundation.PosteriorExponentialBound
import Foundation.PosteriorFiniteLikelihood
import Foundation.IntervalProduct
import Foundation.MURootAudit
import Foundation.Existence
import Foundation.Method
import Foundation.Countermodels
import Foundation.EmpiricalFrequencies
import Foundation.PosteriorKLSupport
import Foundation.PosteriorLikelihoodIdentity
import Foundation.PosteriorObservedSupport
import Foundation.PosteriorLikelihoodGap
import Foundation.PosteriorPinskerGap
import Foundation.PosteriorActualNumerator
import Foundation.PosteriorDenominator
import Foundation.PosteriorPriorIntegration
import Foundation.PosteriorConclusion
import Foundation.MethodExtensions
import Foundation.DecisionExtensions
import Foundation.ObservationalDecision
import Foundation.ConstraintAndReference
import Foundation.ChannelExtensions
import Foundation.IntervalReference
import Foundation.BooleanCascade
import Foundation.ProbabilityExtensions
import Foundation.ProjectionExtensions
import Foundation.GeneralProjection
import Foundation.ReferenceFamilies
import Foundation.PriorReference
import Foundation.OperationalLifting
import Foundation.QuantitativeCascade
import Foundation.CompletionCertificate
import Foundation.StrictProjection
import Foundation.AccountingDeletion

/-! # Intelligent Epistemology: read the determination from one starting point

**MU: consistent inference is possible.** `Foundation.Root.Consequence.MU`
is an existence statement. `Root.Consequence.mu_of_reflexive` exhibits it
in a reflexive practice with a consistent premise. The witness is not a
choice of language, reference probability, measurement, or utility.

**§2: one proposition, three restricted operations.**
`SingleProposition.bare_mu_adds_no_strength` checks what follows from the
existential alone. `muPropext` transports a report across equivalent tests;
`MUQuot.sound` preserves a result constant on the fibres of the readout.
`MUClassical.choice_finds_witness` verifies search with a decidable test
and a qualifying candidate on the list. These proofs do not use the
unrestricted Lean axioms; the broader analysis still uses the standard library.

* Fully report what the question determines: `Method.Problem.unique_full_report`.
  A point is determined exactly on a nonempty singleton: `MURootAudit.point_iff`.
  In a specified calculus, `Method.RuleBook.least_closure` is the axiomatic method.
* For calibrated finite plausibilities and information comparisons, see
  `OperationalLifting.Raw.operational_from_disjoint` and `Information.accounting_determines_kl`.
  `QuantitativeCascade.quantitative_cascade` carries the same finite law through
  initial completion and later revision. `GeneralProjection.exponential_family`
  identifies a positive attained optimizer with finitely many integrable moments.
* With a sampling model, `PosteriorConclusion.exponential_posterior_ae`
  gives the concentration rate; `PosteriorConclusion.finite_identifiable_posterior_ae`
  gives the mass of the true hypothesis. A symmetry of an unbounded reference
  is not a prior: `ConstraintAndReference.no_scale_probability`.
* With utilities and a signal, `DecisionExtensions.signal_value` compares
  optimal actions before and after observing it. None of these branch-specific
  inputs is a second foundational postulate, or a consequence of bare existence.

The numbered manuscript crosswalk is in CLAIMS.md. StrictAudit.lean checks
every reachable project theorem, not just the named examples above. -/
