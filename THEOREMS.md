# Guide to the formalization

The numbers follow the December 2026 manuscript. Each link opens a
declaration in the `Rates` namespace. To inspect the full hypotheses
of a theorem, import `Rates` and use, for example, `#print Rates.Realizes`
and `#check Rates.degree`.

| Paper | Result | Lean declarations |
|---|---|---|
| 2.1 | Transit times, clipping and uniform halving | [`estimate_iff_clipped`](Rates/ForcedTransit.lean#L97) · [`estimate_iff_time`](Rates/ForcedTransit.lean#L107) · [`ges_iff_halving`](Rates/ForcedTransit.lean#L174) · [`estimate_counter`](Rates/CheckChains.lean#L257) |
| 2.2 | Threshold test and exponential transient | [`gain_of_threshold`](Rates/ForcedThreshold.lean#L72) · [`gain_exp_of_threshold`](Rates/ForcedThreshold.lean#L83) |
| 2.3 | Characterization of ISS | [`iss_iff`](Rates/ForcedMinorant.lean#L179) |
| 2.4 | Bounded inputs and integer equilibria | [`GES.bounded_input`](Rates/Forced.lean#L60) · [`GES.iss_iff_integer_equilibria`](Rates/Forced.lean#L91) |
| 2.5 | Sector inequality, linear gain and prefactor one | [`linear_gain_iff`](Rates/ForcedLinear.lean#L70) · [`linear_gain_iff_estimate`](Rates/ForcedLinear.lean#L108) · [`Sector.forced_bound`](Rates/ForcedLinear.lean#L54) |
| 2.6 | Four index sets | [`IndexSets.finite_complete`](Rates/IndexSets.lean#L77) · [`IndexSets.infinite_complete`](Rates/IndexSets.lean#L85) · [`IndexSets.columns_complete`](Rates/IndexSets.lean#L101) · [`IndexSets.computable_complete`](Rates/IndexSets.lean#L116) |
| 3.1 | Encoding a relation by real zeros and a column label | [`encode_relation`](Rates/Encoding.lean#L41) · [`Encodes.derivative_bound`](Rates/EncodingConsequences.lean#L24) · [`Encodes.bounded_columns`](Rates/EncodingConsequences.lean#L40) · [`Encodes.inverse`](Rates/EncodingConsequences.lean#L105) |
| 4.1 | Long crossing intervals and the finite cases | [`estimate_one`](Rates/Slow.lean#L70) · [`finite_estimate`](Rates/Slow.lean#L122) · [`long_crossing`](Rates/Slow.lean#L235) |
| 4.2 | GES and the two restricted existence problems | [`ges_complete`](Rates/ClassifyRate.lean#L54) · [`prefactor_one_complete`](Rates/ClassifyRate.lean#L58) · [`rate_one_complete`](Rates/ClassifyRate.lean#L73) |
| 4.3 | Forward completeness | [`forward_complete`](Rates/Forward.lean#L13) |
| 4.4 | Verification at a fixed prefactor | [`verify_complete`](Rates/ClassifyRate.lean#L133) · [`Estimate.rate_le_one`](Rates/ClassifyRate.lean#L149) |
| 4.5 | Extracting rational constants | [`extract_ges_iff`](Rates/Extract.lean#L129) · [`extract_promises_iff`](Rates/Extract.lean#L133) · [`no_partrec_extractor`](Rates/Extract.lean#L149) · [`extract_computableIn_iff`](Rates/OracleConsequences.lean#L14) |
| 5.1 | Controlling transit times | [`fast_transit`](Rates/Fast.lean#L314) · [`cutoff_spec`](Rates/EffectiveConstants.lean#L35) · [`effective_transit`](Rates/EffectiveConstants.lean#L57) |
| 5.2 | Column tests, finite lists and constant inputs | [`Encodes.column_family`](Rates/FastColumn.lean#L130) · [`ColumnEvidence.inverse`](Rates/ColumnInverse.lean#L7) · [`ColumnEvidence.equilibria`](Rates/FastGain.lean#L55) |
| 5.3 | ISS under a nominal exponential estimate | [`iss_complete`](Rates/ClassifyForcing.lean#L115) · [`unit_gain`](Rates/FastGain.lean#L48) |
| 5.4 | Existence of a linear gain given a quadratic gain | [`linear_complete`](Rates/ClassifyForcing.lean#L122) |
| 6.1 | Effective tail modulus and computable gains | [`ComputesGain.tail`](Rates/TypeTwo.lean#L61) · [`ComputesTail.realize`](Rates/TypeTwo.lean#L98) · [`computable_gain_iff`](Rates/TypeTwo.lean#L133) · [`uniform_gain`](Rates/Degree.lean#L162) |
| 6.2 | Least oracle degree of a gain | [`degree`](Rates/Degree.lean#L143) · [`Realizes.iff_computableIn`](Rates/OracleConsequences.lean#L8) · [`no_majorant`](Rates/ClassifyGains.lean#L35) |
| 6.3 | Existence of a computable gain | [`computable_gain_complete`](Rates/ClassifyGains.lean#L9) |
| 7.1 | A derivative bound on either side | [`Estimate.one_sided_gain`](Rates/FastDerivative.lean#L136) |
| 7.2 | Entire fields of at most linear growth | [`growth_iss_complete`](Rates/ClassifyGrowth.lean#L53) · [`growth_linear_complete`](Rates/ClassifyGrowth.lean#L60) · [`growth_degree`](Rates/ClassifyGains.lean#L17) · [`growth_computable_gain_complete`](Rates/ClassifyGains.lean#L27) |
| 7.3 | GES under a global Lipschitz bound and a common ISS estimate | [`log_complete`](Rates/ClassifyLog.lean#L57) · [`LogPromises.gain`](Rates/ClassifyLog.lean#L36) |
| 8 | Two examples with one sine | [`OneSine.examples`](Rates/FastExamples.lean#L126) |

## What a completeness theorem says

[Language.lean](Rates/Language.lean) defines the grammar and the meaning of
`Complete C D P`. A valid input is a finite expression in the prescribed
ring whose value at zero vanishes. [EffectiveConstants.lean](Rates/EffectiveConstants.lean)
checks the latter test by exact arithmetic. The upper bound gives a
predicate on natural-number codes in class `C` that agrees with `P` on
all valid inputs. The lower bound gives one formula with a natural
parameter. For every source predicate in `C`, the parameter can be
chosen computably and all output fields satisfy `D`, for either answer.
`FixedHard.hard` converts that statement to ordinary computable many-one
reductions on expression codes.

The scalar input grammar for the five decision problems allows
integer polynomials in $x$, $\sin(x^j)$ and $\sin(x\sin(x^j))$ with
$j\ge 1$. [Ring.lean](Rates/Ring.lean) checks specialization and
growth bounds. [Language.lean](Rates/Language.lean) compiles this
family into the input grammar. The section 7 extensions use their own
grammars in [FastSyntaxCodes.lean](Rates/FastSyntaxCodes.lean) and
[ForcedLogSyntax.lean](Rates/ForcedLogSyntax.lean).

[Undecidable.lean](Rates/Undecidable.lean) rules out a deciding program
even if it may diverge on inputs outside the promise. The last part of
[IndexSets.lean](Rates/IndexSets.lean) gives the one-sided tests and
impossibility statements from the introduction. In particular,
`no_iss_to_ges` rules out a translator which halts on every promised
ISS instance and returns an equivalent GES instance.

## Dynamics and representations

[Basic.lean](Rates/Basic.lean) defines `Estimate` using trajectories
on the nonnegative time axis. The forced equations in
[ForcedDefs.lean](Rates/ForcedDefs.lean) subtract the integral of the input
from the state. [ForcedAC.lean](Rates/ForcedAC.lean) proves the equivalence
to locally absolutely continuous solutions satisfying the equation almost
everywhere. Quantifying over all essential upper bounds gives the same
estimate as using the essential supremum. [ForcedExist.lean](Rates/ForcedExist.lean)
covers local existence and continuation.

[TypeTwo.lean](Rates/TypeTwo.lean) requires a single algorithm to
turn any valid rational name of a nonnegative real into a name of
the gain value. Precision $n$ means absolute error at most $2^{-n}$.
The transient need only exist. [Oracle.lean](Rates/Oracle.lean) uses
an indexed family of oracles to express uniformity. The index is
abstract. An algorithm can use it only through the oracle answers.
[StandardOracle.lean](Rates/StandardOracle.lean) proves the equivalence
with Mathlib's `ComputableIn` for a single natural-valued oracle.
[OracleConsequences.lean](Rates/OracleConsequences.lean) states both
degree results using that predicate.

## Where the proofs differ

- **Testing a crossing time.** [Chains.lean](Rates/Chains.lean) assigns
  a rational duration to each edge of a finite rational partition.
  A strict inequality on the whole edge certifies a lower bound for
  its crossing time. The approximation theorem and the singularity
  at any non-inward point show that these certificates detect every
  failed estimate. [CheckChains.lean](Rates/CheckChains.lean) implements
  the enumeration. The same idea gives the forward-completeness test
  in [ForwardUpper.lean](Rates/ForwardUpper.lean).
- **Short crossings.** [Fast.lean](Rates/Fast.lean) bounds a primitive
  of the excess crossing time by adding a small arctangent correction
  to the logarithm. [FastTail.lean](Rates/FastTail.lean) treats the growth
  extension. These estimates replace the paper’s summation over
  quarter-periods.
- **Computing a gain.** [ForcedPolygon.lean](Rates/ForcedPolygon.lean)
  builds the gain from the identity and sums of increasing piecewise
  linear functions. At a positive rational input, one sum has an
  exactly summable geometric tail and the other has finite support.
  [ForcedInterpolation.lean](Rates/ForcedInterpolation.lean) proves the
  rational evaluation formula. [ForcedEffective.lean](Rates/ForcedEffective.lean)
  supplies the thresholds and the procedure for real inputs.
- **Index sets.** [Hierarchy.lean](Rates/Hierarchy.lean) gives a direct
  diagonal reduction for computability of a c.e. set. A candidate
  decider's first negative answer in its own column can force that
  entry into the set. [IndexSets.lean](Rates/IndexSets.lean) proves
  the upper bound using the verified gain construction.

The three open questions in section 8 are outside the theorem list.
[FastExamples.lean](Rates/FastExamples.lean) checks the two single-sine
examples that motivate them.
