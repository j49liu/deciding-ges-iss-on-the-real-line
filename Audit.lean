import Rates

#print axioms OAI.SingleFold.main
#print axioms Rates.origin_decidable
#print axioms Rates.Restricted.codes
#print axioms Rates.Domain.entire
#print axioms Rates.forced_iff_caratheodory
#print axioms Rates.forcedEstimate_iff_norm
#print axioms Rates.exists_local_forced
#print axioms Rates.continue_forced
#print axioms Rates.ForcedEstimate.on_interval
#print axioms Rates.estimate_iff_clipped
#print axioms Rates.estimate_iff_time
#print axioms Rates.estimate_iff_chains
#print axioms Rates.ges_iff_halving
#print axioms Rates.estimate_counter
#print axioms Rates.Gain.hold
#print axioms Rates.gain_of_threshold
#print axioms Rates.gain_exp_of_threshold
#print axioms Rates.iss_iff
#print axioms Rates.GES.bounded_input
#print axioms Rates.GES.iss_iff_integer_equilibria
#print axioms Rates.Sector.forced_bound
#print axioms Rates.linear_gain_iff
#print axioms Rates.linear_gain_iff_estimate
#print axioms Rates.IndexSets.finite_complete
#print axioms Rates.IndexSets.infinite_complete
#print axioms Rates.IndexSets.columns_complete
#print axioms Rates.IndexSets.computable_complete
#print axioms Rates.encode_relation
#print axioms Rates.Encodes.derivative_bound
#print axioms Rates.Encodes.bounded_columns
#print axioms Rates.Encodes.inverse
#print axioms Rates.Slow.finite_estimate
#print axioms Rates.Slow.long_crossing
#print axioms Rates.ges_complete
#print axioms Rates.prefactor_one_complete
#print axioms Rates.rate_one_complete
#print axioms Rates.forward_complete
#print axioms Rates.verify_complete
#print axioms Rates.Estimate.rate_le_one
#print axioms Rates.extract_ges_iff
#print axioms Rates.extract_promises_iff
#print axioms Rates.no_partrec_extractor
#print axioms Rates.fast_transit
#print axioms Rates.effective_transit
#print axioms Rates.Encodes.column_family
#print axioms Rates.ColumnEvidence.inverse
#print axioms Rates.ColumnEvidence.equilibria
#print axioms Rates.unit_gain
#print axioms Rates.Encodes.linear_family
#print axioms Rates.iss_complete
#print axioms Rates.linear_complete
#print axioms Rates.gain_interpolation
#print axioms Rates.delta_search
#print axioms Rates.TypeTwo.integer
#print axioms Rates.ComputesGain.tail
#print axioms Rates.ComputesTail.realize
#print axioms Rates.uniform_gain
#print axioms Rates.computable_gain_iff
#print axioms Rates.degree
#print axioms Rates.Realizes.iff_oracle
#print axioms Rates.Realizes.iff_computableIn
#print axioms Rates.algorithm_iff
#print axioms Rates.extract_computableIn_iff
#print axioms Rates.no_majorant
#print axioms Rates.computable_gain_complete
#print axioms Rates.Estimate.one_sided_gain
#print axioms Rates.growth_iss_complete
#print axioms Rates.growth_linear_complete
#print axioms Rates.growth_degree
#print axioms Rates.growth_computable_gain_complete
#print axioms Rates.log_complete
#print axioms Rates.LogPromises.gain
#print axioms Rates.OneSine.examples
#print axioms Rates.verification_undecidable
#print axioms Rates.ges_undecidable
#print axioms Rates.forward_undecidable
#print axioms Rates.iss_undecidable
#print axioms Rates.linear_gain_undecidable
#print axioms Rates.computable_gain_undecidable
#print axioms Rates.iss_not_sigmaTwo
#print axioms Rates.verification_ce
#print axioms Rates.ges_neither_ce
#print axioms Rates.iss_neither_ce
#print axioms Rates.linear_neither_ce
#print axioms Rates.computable_gain_neither_ce
#print axioms Rates.no_iss_to_ges

/- Cover private lemmas and auxiliaries as well as the named results. -/
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Scalar).isPrefixOf mod || (`Rates).isPrefixOf mod do continue
    modules := modules + 1
    for name in data.constNames do
      let deps ← collectAxioms name
      for dep in deps do
        unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
          throwError "Unexpected axiom {dep} in {name} from {mod}"
      declarations := declarations + 1
  logInfo m!"Checked {declarations} declarations in {modules} local modules"
