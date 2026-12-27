#!/usr/bin/env bash
# Stability certificates for 132 through 135. Run after lake build LeanTheory.
set -euo pipefail
mode=${1:-}
if [[ $mode == --slow || $mode == --center ]]; then set -- --tiles; fi
src=$(cd "$(dirname "$0")" && pwd)
cd "$src/../../../.."
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
lake build --try-cache TauCeti.Analysis.Normed.Module.Convex
if [[ $mode == --center ]]; then lake build --try-cache TauCeti.Dynamics.Flow.Variational; fi
path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$path"
modules="ConvexFlow NineRates NineCapture NineCorner NineCone NineBody NineGauge NineLift NineStep NineProject NineBase"
modules+=" SuccessRates SuccessCorner SuccessCost SuccessCone SuccessBody SuccessGauge SuccessLift SuccessMix SuccessStep SuccessProject"
modules+=" ChemicalRates ChemicalCost ChemicalCone ChemicalStep ChemicalPair ChemicalBase NineSecant NineGlobal NineKernel NineEquilibrium NineClosed NineOrder ChemicalGlobal ChemicalTotals ChemicalNorm ChemicalLoss ChemicalBound ChemicalExamples"
modules+=" RegulatorRates RegulatorCone RegulatorBase RegulatorGlobal RegulatorTotals RegulatorCombined RegulatorReserve"
modules+=" OutputRoot OutputBalance OutputConstruct OutputExact OutputRange OutputMono OutputFormula OutputEndpoint"
modules+=" NucleotideRates NucleotideBounds NucleotideCone NucleotidePotential NucleotideBody NucleotideGauge NucleotideProject NucleotideStep NucleotidePair NucleotideBase NucleotideGlobal NucleotideExamples NucleotideSharp"
for module in $modules; do
  lean -R "$src" -o "$out/$module.olean" "$src/$module.lean" | tee "$out/$module.log"
done
for name in bounds floor_le top_lift cone corner_step single_step pair_step Config.base_safe Config.global rate_order decay via_totals via_closed totals Config.regulator Config.shift_safe stable_with_loss decay_with_loss beyond_cutoff cutoff_le all_growth sample_growth sample_closed; do
  grep -Fxq "'GlobalEnvZ.Chemical.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out"/*.log
done
for name in rates Test.cone Config.base_safe rate_order decay totals sample_growth combined sample_combined growth_reserve demand_anti sample_reserve; do
  grep -Fxq "'GlobalEnvZ.Regulator.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out"/*.log
done
for name in root accounting construct realize exact_test fractions Realizes.antitone Realizes.inverse endpoint ceiling; do
  grep -Fxq "'GlobalEnvZ.Output.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out"/*.log
done
for name in Order.all_capture Order.free_slack bounds geometry Test.cone potential Potential.increment Potential.pair Potential.top Shape.body Shape.bind_output Shape.mix Shape.safe corner_step single_step pair_step Config.base_safe all_capture rate_order decay totals sample_global gain_bound rapid; do
  grep -Fxq "'GlobalEnvZ.Nucleotide.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out"/*.log
done

# Recover the sparse signed coefficients from notes 138 through 141. Only the generated
# Lean proofs are trusted. Keep the working directory on the pinned toolchain.
if [[ ${1:-} == --affine || ${1:-} == --dual || ${1:-} == --face || ${1:-} == --tiles ]]; then
  python3 -B "$src/../computations/emit_capture.py" "$out"
  python3 -B "$src/../computations/emit_equal.py" "$out"
  python3 -B "$src/../computations/emit_delivery.py" "$out"
  python3 -B "$src/../computations/emit_moving.py" "$out"
  for module in AffineHull AffineTerms AffineCheck AffineCapture AffineOperators CaptureColumns CaptureFamily0 CaptureFamily1 CaptureFamily2 AffineMiddle AffineGlobal AnyWitness EqualTarget EqualWeak EqualStrong EqualRates EqualOperators EqualGlobal DeliveryRule DeliveryCase{0..4} DeliveryField DeliverySlow DeliveryPull DeliveryHigh DeliveryBound DeliveryGlobal MovingData MovingGenerated MovingHull MovingBounds MovingStep MovingSafe MovingGlobal TransferReturn; do
    dir="$src"
    if [[ "$module" == Capture* || "$module" == EqualWeak || "$module" == EqualStrong || "$module" == DeliveryCase* || "$module" == MovingGenerated ]]; then dir="$out"; fi
    lean -j2 -DwarningAsError=true -R "$dir" -o "$out/$module.olean" "$dir/$module.lean" | tee "$out/$module.log"
  done
  for name in Family0.complete Family1.complete Family2.complete covers all_speeds Equal.Weak.cert Equal.Strong.cert Equal.supports Equal.totals Equal.all_speeds Delivery.Case{0..4}.complete Delivery.global Delivery.all_capture Moving.Generated.complete Moving.Frame.contains Moving.Frame.safe Moving.every_transfer Equal.return_supports Equal.return_totals Equal.fast_exit; do
    grep -Fxq "'GlobalEnvZ.Priced.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out"/*.log
  done
fi

# Note 142 uses polar bodies of rational row hulls.
if [[ ${1:-} == --dual || ${1:-} == --face || ${1:-} == --tiles ]]; then
  python3 -B "$src/../computations/emit_dual.py" "$out"
  for module in DualRule DualBody DualStep DualBox DualClosed DualUpper DualSmall DualMiddle DualGlobal DualOutput; do
    dir="$src"
    case "$module" in DualUpper|DualSmall|DualMiddle) dir="$out" ;; esac
    lean -j2 -DwarningAsError=true -R "$dir" -o "$out/$module.olean" "$dir/$module.lean" | tee "$out/$module.log"
  done
  for name in body safe box closed_of_square Upper.complete Small.complete Middle.complete square closed_transfer closed_output; do
    grep -Fxq "'GlobalEnvZ.Priced.Dual.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out"/*.log
  done
fi

# Output-dependent row hulls and the complementary fixed column hull.
if [[ ${1:-} == --face || ${1:-} == --tiles ]]; then
  python3 -B "$src/../computations/emit_face.py" "$out"
  python3 -B "$src/../computations/emit_tile.py" "$out"
  for module in FaceData FaceTest FaceStep FaceBox FaceScale FaceReturn FaceExit TileData TileStep TileBox FaceUpper FaceLower FaceFar FaceNear FaceProduct FaceProductBox FaceRegions FaceMerge FaceQuarter; do
    dir="$src"
    case "$module" in FaceUpper|FaceLower|FaceFar|FaceNear|FaceProduct) dir="$out" ;; esac
    lean -j2 -DwarningAsError=true -R "$dir" -o "$out/$module.olean" "$dir/$module.lean" | tee "$out/$module.log"
  done
  for name in contains safe box Core.swap Core.supports_scaled totals one_rate tilePoint tileBox {Upper,Lower,Far,Near,Product}.complete product both slow_high quarter quarter_totals quarter_exit; do
    grep -Fxq "'GlobalEnvZ.Priced.Face.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out"/*.log
  done
fi

if [[ ${1:-} == --tiles ]]; then
  options=(--tiles)
  if [[ $mode == --center ]]; then options=(); fi
  python3 -B "$src/../computations/emit_prisms.py" "$out" "${options[@]}"
  for module in FacePrism FaceUnion FaceExtend FaceDose FaceTile{1..7} FaceBand2 FaceTiles FaceWindow FaceAxis FaceAxisRegion FaceShift FaceGrowth FaceGap; do
    dir="$src"
    case "$module" in FaceTile[1-7]|FaceBand2) dir="$out" ;; esac
    lean -j2 -DwarningAsError=true -R "$dir" -o "$out/$module.olean" "$dir/$module.lean" | tee "$out/$module.log"
  done
  for name in prism tilePrism Region.merge extend minimum_dose two_doses Tile{1..7}.complete Band2.complete low_output slow_window slow_exit axis_safe first_axis fourth_axis fifth_axis slow_axis growing slow_growth_exit loss_bound growth_global one_fiftieth slow_gap gap; do
    grep -Fxq "'GlobalEnvZ.Priced.Face.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out"/*.log
  done
fi

# Combine the two growth regimes. Requires the local proof from verify_blocks.py.
if [[ $mode == --slow || $mode == --center ]]; then
  blocksrc="$src/../../2026-12-19-growth-stability/computations"
  blocks=".lake/growth-blocks/$(PYTHONPATH="$blocksrc" python3 -B -c 'import verify_blocks as v; print(v.build_key())')"
  export LEAN_PATH="$out:$blocks:$path"
  python3 -B "$src/../computations/emit_area.py" "$out"
  for module in AreaData AreaOperators AreaGenerated AreaBody AreaWedge AreaFlow AreaSystem AreaPeak AreaTangent AreaTube AreaInward AreaScore AreaSpeed AreaUniform AreaContact AreaOrbit AreaBasin AreaGlobal RobustLocal RobustLimit AreaMargin AreaChain AreaEnvelope AreaSupply AreaNormalized AreaSlow AreaAll DoseShape AreaDose AreaPhysical AreaCut AreaGain AreaAbundance Diameter WidthPeak WidthDrift WidthLift WidthCore WidthGlobal ExchangePeak ExchangeBounds ExchangeLift ExchangeCore ExchangeGlobal RadiiFaces RadiiGap RadiiLift RadiiCore RadiiGlobal RadiiComparison RadiiShift RadiiAugment RadiiCancel RadiiSupply RadiiExcess RadiiSerial RadiiLink RadiiPathway RadiiTurnover RadiiInput RadiiUpstream RadiiBranches RadiiComplex RadiiRelease RadiiCapture RadiiContrast RadiiFive RadiiFiveGap RadiiFiveGlobal RadiiBlend RadiiBlendGlobal RadiiBlendSupply RadiiBlendBounds RadiiProductive RadiiFastATP RadiiFastPeak RadiiFastGlobal RadiiFastRatio RadiiFastFamily; do
    dir="$src"
    case "$module" in AreaOperators|AreaGenerated) dir="$out" ;; esac
    lean -j2 -DwarningAsError=true -R "$dir" -o "$out/$module.olean" "$dir/$module.lean" | tee "$out/$module.log"
  done
  for name in Bound.singleton Bound.all_totals exchange equal_binding release separation; do
    grep -Fxq "'GlobalEnvZ.Exchange.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out"/*.log
  done
  for name in Test.singleton Test.global dilution weighted geometric Radii.Shift.singleton Radii.input_all Radii.input_excess Radii.readout Radii.association Radii.Shift.global Radii.adjusted Radii.cancellation Radii.fast_removal Radii.bottleneck Radii.separation Radii.Test.singleton Radii.abundance_frame Radii.excess Radii.effective_excess Radii.thirty_five Radii.delivery_le Radii.Frame.inlet_bound Radii.Frame.face Radii.Frame.no_pair Radii.Test.feedback_gap Radii.Test.global Radii.criterion Radii.all_totals Radii.input_loss Radii.safe_of_load Radii.supply_guard Radii.Frame.rows Radii.stock_row Radii.link Radii.serial_frame Radii.guarded Radii.pathway Radii.one_slow Radii.combined Radii.serial_le Radii.retained Radii.Shift.gap Radii.supply_peak Radii.free Radii.donor Radii.reserve Radii.load_equiv Radii.turnover Radii.serial_flux Radii.balanced_frame Radii.input_test Radii.upstream Radii.Frame.singleton_of_gap Radii.Frame.complex_bound Radii.Frame.feedback Radii.release Radii.capture Radii.free_release Radii.Frame.feedback_at Radii.capture_at Radii.capture_association Radii.stock_peak Radii.five_gap Radii.five_global Radii.sum_global Radii.blend_gap Radii.blend_global Radii.turnover_global Radii.turnover_balance Radii.turnover_input Radii.capture_input Radii.capture_ratio Radii.turnover_bounds Radii.supply_sum Radii.exchange_sum Radii.contrast_peak Radii.mixed_peak Radii.mixed_global Radii.productive Radii.productive_input Radii.productive_ratio Radii.catalytic_sum Radii.weighted_global Radii.input_dilution Radii.fast_atp Radii.fast_peak Radii.fast_global Radii.implied_occupancy Radii.order_free Radii.exit_ratio Radii.productive_unordered Radii.diluted_unordered Radii.fast_family; do
    grep -Fxq "'GlobalEnvZ.Width.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out"/*.log
  done
  grep -Fxq "'GlobalEnvZ.Robust.compact_radius' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/RobustLimit.log"
  for name in no_peak Chain.exclude Chain.envelope Support.slow_peak slow_global all_growth slow_delivery Across.titration physical Support.gain gain_global abundant high_dose; do
    grep -Fxq "'GlobalEnvZ.Area.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out"/*.log
  done
fi

if [[ $mode == --center ]]; then
  for module in FaceBand1 FaceBand3 FaceBands FaceGlobal AreaCenter AreaSeries AreaSpan AreaCutoff AreaMinimal AreaVisits FlatBox FlatBounds FlatOutput TotalBox TotalBounds TotalOutput FlatLimit FlatSignal FlatRun CrossRows CrossPeak CrossOrder CrossContact CrossBalance CrossSides CrossJoint CrossSamples CrossDwell CrossDetector NetRows NetChain NetPeak NetLate NetCriterion ResidenceCredit ResidenceRates ResidenceOrdering ResidenceFamily ResidenceExample ResidenceMargin ResidenceAllowance ResidenceGrowth ResidenceRapid ResidenceCrowded ResidenceFraction ResidenceIndependent ResidenceOrderingFree ResidenceFreeExample ResidenceOdds ResidenceFlux ResidenceRelease ResidenceReleaseFamily ResidenceReleaseOutside ResidencePanels ResidencePanelFit ResidencePanelDelay ResidencePanelGlobal ResidencePanelExample ResidencePanelCurve ResidencePanelRank ResidenceSerial ResidenceSerialRange ResidenceSerialSwap ResidenceSerialExact ResidenceSerialTest ResidenceSerialSharp ResidenceSerialCompare ResidenceSerialExample ResidenceLoad ResidenceLoadShare ResidenceLoadBand ResidenceLoadKinetic ResidenceLoadFamily ResidenceLoadOutside ResidenceTwinGain ResidenceTwin ResidenceTwinRates ResidenceTwinPools ResidenceTwinFamily ResidenceWeightedPeak ResidenceWeighted ResidenceWeightedRates ResidenceWeightedRelease ResidenceWeightedFamily ResidenceWeightedOutside ResidenceWeightedGap ResidenceWeightedShift ResidenceWeightedScale ResidenceWeightedShiftGlobal ResidenceWeightedSimultaneous ResidenceWeightedLimit ResidenceWeightedSeparation ResidenceExchangeCost ResidenceExchange ResidenceExchangeWidth ResidenceStockBudget ResidenceExchangeBand ResidenceExchangeScale ResidenceExchangeSimple ResidenceExchangePool ResidenceExchangeExample ResidenceDemand ResidenceDemandPool ResidenceDemandBand ResidenceDemandExample ResidenceInventory ResidenceInventoryStock ResidenceInventoryLower ResidenceInventoryPrediction ResidenceInventoryFamily ResidenceInventoryOutput FlatGrid AreaReturn AreaTransient VariationFlow VariationInterior VariationBox VariationCycle VariationApprox VariationGain VariationUniform VariationMatrix VariationSingular VariationLimit VariationChain VariationNormal VariationLast VariationWeight VariationDual VariationTranspose VariationCochain VariationTransport VariationAdjoint VariationPair VariationMass VariationRestriction VariationClass VariationTime VariationSamples VariationForward VariationBack VariationAllTime VariationEntire VariationLift VariationCritical VariationFixed VariationPhase VariationQuotient VariationArea VariationPeak VariationAreaTest VariationSeparate VariationSphere VariationSection VariationAreaMeasure VariationScale VariationMoments VariationAverage VariationQuadratic VariationMeasure VariationWindow VariationTemporal VariationCarry VariationSupport VariationFull VariationRigidity VariationVisible VariationBinding VariationAreaTime VariationAreaWindow VariationAreaShift VariationAreaSupport VariationAreaBase VariationPool VariationRead VariationTiming VariationReporter VariationLocal VariationAreaCover VariationReach VariationInputTest VariationTransfer VariationMaximum VariationForm VariationGauge VariationRise VariationGrowth VariationChannel VariationDetect VariationRelease VariationSigned VariationColumns VariationRemoval VariationSlowSign VariationBlend VariationSlowRows VariationSlowGrowth VariationBoth VariationTransferTest NetArea NetCirculation NetIntegral NetStorage NetGlobal NetWindow NetWindowRate NetExact NetDual NetProbability NetFailure NetRegression NetError NetFibre NetOverlap NetMoment NetLinear NetChainNorm NetGain NetBounds NetBinding NetCost NetQuadratic NetExample NetStill NetTriangle NetJoint NetPivots NetShared NetBarrier NetCapacity NetTrapezoid NetLimited NetReserve NetDonor NetDonorRow NetDonorGlobal NetBindingTime NetBindingCap NetBindingReserve NetBindingGlobal NetBindingScale NetBindingLimit NetBindingRay NetBindingExample NetMatched NetMatchedGlobal NetMatchedDonor NetMatchedRay NetProfile NetProfileExample NetProfileBox NetProfileRates NetProfileChemical NetProfileBalance NetProfileRow NetProfileGlobal NetProfileRealize NetProfileOpen NetProfileMargin NetProfileNeighborhood NetProfileScale NetProfileCone NetProfileLimit NetProfilePhysical NetProfileObstruction NetCoupled NetCoupledRay NetCoupledRow NetCoupledGlobal NetCoupledEdge NetCoupledFit NetCoupledShift NetCoupledTube NetCoupledCont NetCoupledGap NetCoupledAround NetCoupledRegion NetCoupledEndpoints NetCoupledFlow NetCoupledScale NetCoupledCone NetCube NetCubeGap0 NetCubeGap1 NetCubeGap2 NetCubeGap3 NetCubeGap4 NetCubeGap5 NetCubeGap6 NetCubeGap7 NetCubeAffine NetCubeLines NetCubeRegion NetCubeShift NetCubeCont NetCubeAround NetCubeMotion NetCubeRow NetCubeGlobal NetCubeExcess NetCubeExcessGap0 NetCubeExcessGap1 NetCubeExcessGap2 NetCubeExcessGap3 NetCubeExcessGap4 NetCubeExcessGap5 NetCubeExcessGap6 NetCubeExcessGap7 NetCubeExcessAffine NetCubeExcessRegion NetCubeExcessCont NetCubeExcessAround NetCubeExcessRaise NetCubeExcessMix NetCubeExcessRule NetCubeExcessLift NetCubeExcessRow NetCubeExcessFast NetCubeExcessFlat NetCubeExcessLow NetCubeExcessSmall NetCubeExcessCone NetCubeExcessRatio NetFast NetFastGlobal NetFastOutside NetFixed NetMid NetFixedBox NetThreshold NetSlow NetSlowRow NetAllTransfer NetAssociation NetEliminate NetCorners NetKinetics NetAllowance NetDissipation NetBothStorage NetIndependent NetRegime NetBudget NetRatio NetRaw NetResidual NetDrive NetWidth NetRemainder NetPanel NetNormal NetPetite NetSpare NetZone NetWhole NetCells NetPhysical; do
    dir="$src"
    case "$module" in FaceBand[13]) dir="$out" ;; esac
    lean -j2 -DwarningAsError=true -R "$dir" -o "$out/$module.olean" "$dir/$module.lean" | tee "$out/$module.log"
  done
  for name in Priced.Face.{Band1.complete,Band3.complete,fiftieth,effective_exit} Area.{center,center_global,center_radius,open_series,series_radius,center_series,uniform_span,lower_cutoff,width_above,exchange_above,last_failure,boundary_core,recurrent,last_obstruction,uniform_visits,sampled_recurrence,long_transients} Crossing.{algebra,rows,highest,order,contact,Weights.balance,one_side,flux_side,joint,hit,samples,dwell,crossings,detector,Net.{shift,comparison,dominates,late_flux,criterion,spend,blocks,circulation,obstruction,global_of_storage,smooth_window,window_rate,lie,exact_test,zero_charge,dual,failure,orthogonal,squared_error,unexplained,opposite,overlap,cs,moment,sensor_rows,solve,bounds,chemical,cost,quadratic,HighOccupancy.example_global,still,weak_quadratic,triangle,joint_on,joint,vertex,Shared.outside,Shared.shared_global,barrier,capacity,limited,Limited.outside,Limited.limited_global,reserve,reserved,donor_nonneg,donor_row,donor_on,donor_global,load_row,binding_time,cost_small,loaded_complex,binding_reserve,reserve_gain,binding_bounds,binding_donor,binding_triangle,scale_steady,scale_cap,scale_vertex,binding_ray,Retry.example_ray,Retry.excluded,matched_steady,matched_vertex,matched_global,Shared.all_exits,removal_vertex,removal_donor,matched_ray,Retry.two_parameters,Profile.verified,Profile.corners,Profile.interpolate,Profile.rates,Profile.adp_row,Profile.atp_row,Profile.charges,Profile.mismatch,Profile.balance,Profile.row,Profile.stable,Profile.sample_global,Profile.realize,Profile.open_pivots,Profile.open_check,Profile.margin,Profile.nearby,Profile.neighborhood,Profile.scale_check,Profile.scale_test,Profile.cone,Profile.free_rates,Profile.price_limit,Profile.test_limit,Profile.fast_realized,Profile.atom_rows,Profile.atom_balance,Profile.atom_integral,Profile.physical_limit,Profile.flat_witness,Coupled.all_corners,Coupled.row,Coupled.independent,Coupled.stable,Coupled.Wide.right_null,Coupled.Wide.left_null,Coupled.Wide.matched,Coupled.Wide.at_sample,Coupled.Wide.quotient,Coupled.Wide.tube,Coupled.Wide.cont,Coupled.Wide.special,Coupled.Wide.nearby,Coupled.Wide.all_corners,Coupled.Wide.translate,Coupled.Wide.row,Coupled.Wide.fast,Coupled.Wide.cone,Cube.alongL,Cube.alongD,Cube.alongI,Cube.alongN,Cube.inside,Cube.quotient,Cube.cont,Cube.special,Cube.nearby,Cube.adjust_flow,Cube.scale_motion,Cube.row,Cube.fast,Cube.cone,Cube.Excess.fixedD,Cube.Excess.inside,Cube.Excess.cont,Cube.Excess.nearby,Cube.Excess.motion_raise,Cube.Excess.rule,Cube.Excess.lift,Cube.Excess.row,Cube.Excess.fast,Cube.Excess.Flat.open_check,Cube.Excess.Flat.margin,Cube.Excess.Flat.scale_check,Cube.Excess.Flat.scale_test,Cube.Excess.Flat.interpolate,Cube.Excess.low_test,Cube.Excess.low_row,Cube.Excess.small,Cube.Excess.certificate,Cube.Excess.cone,Cube.Excess.explicit_ray,Cube.Excess.realize_ratio,Fast.interpolate,Fast.fast_global,Fast.unbounded,Fixed.range,Fixed.moderate,Fixed.check,Fixed.threshold,Fixed.slow_box,Fixed.slow_row,Fixed.all_transfer,Both.limits,Both.eliminate,Both.corners,Both.kinetics,Both.allowance,Both.dissipation,Both.storage,Both.stimulated,Both.independent,Wide.effective_of_separate,Wide.regime,Wide.supply_of_band,Wide.budget,Wide.ratio,Wide.raw,Wide.residual,Wide.drive,Wide.width,Wide.remainder,Wide.vertices,Wide.panel,Wide.profile,Wide.normal,Wide.petite,Wide.margin,Wide.coupling,Wide.spare,Wide.zone,Wide.whole,Wide.cells,Wide.throughput,Wide.abundance,Wide.slow_phosphorylation,Wide.upstream,Wide.prediction,Wide.physical}} Residence.{credit,combined,ordering,simple,separates,balances,family,example_order,unbounded,stimulated_share,allowance,stimulated,stimulated_exit,rapid_example,outside_scaled,crowded_example,crowded_outside,fraction_bound,interpolate,independent,phosphorylation,bottleneck,three_rates,excess_example,outside_time,odds_family,odds_unbounded,observed,supply_floor,flux_budget,release_flux,step_delay,half_stock,release_family,release_outside,release_unbounded,z_gap,panel_rows,panel_line,fit_rows,panel_mass,identify,delay_bound,measured_delay,panel_global,sample_valid,sample_test,curved,curve_identity,pool_contrast,affine_pool,fixed_rank,span_identity,span_range,span_reading,swap_rates,swap_steady,realize_time,panel_same,exact_time,lower_time,sharp_delay,serial_data,serial_delay,serial_global,serial_compare,serial_dominates,serialSample_valid,serialSample_test,load_cost,load_potential,load_share,load_global,load_band,load_rows,load_absolute,load_kinetic,load_abundance,large_family,large_outside,twin_gain,twin_global,twin_width,twin_bound,twin_rates,twin_pools,twin_thirteen,twin_load,twin_family,twin_fraction,weighted_peak,weighted_budget,weighted_global,weighted_ratios,weighted_rates,productive_bound,weighted_thirteen,weighted_release,small_limits,weighted_balances,high_supply,weighted_family,weighted_gap,weighted_unbounded,shift_steady,shift_ceiling,shift_factors,shift_release,shift_global,shift_fast,shift_witness,simultaneous,separation,exchange_cost,exchange_link,exchange_bound,exchange_budget,exchange_width,exchange_band,exchange_scale,exchange_simple,exchange_pool,exchange_example,stock_budget,stock_band,stock_scale,demand_free,demand_stock,demand_pool,demand_test,demand_band,demand_example,inventory,inventory_stock,inventory_global,trial_lower,inventory_prediction,production_trial,production_output} Flat.{constant,output_limit,slow_output,recurring_signal,samples,late_samples,regular_grid,noisy_grid,total_output_limit,total_slow_output,total_recurring_signal,total_late_samples,total_regular_grid,total_noisy_grid} Total.constant Variation.{positive,Model.linearized,Model.no_period,Model.smooth_residual,Model.no_root,Model.approximate,Model.unstable_closing,small_gain,compact_approx,Model.uniform_matrix,Model.nearly_singular,exact_chain,Model.bounded_chain,Model.normal,last_normal,weights,dual_small,sum_small,Model.near_dual,Model.cochain,Model.adjoint,last_pair,Model.move_totals,Model.restriction,Model.class_tangent,last_class,Model.pull_add,Model.sampled,Model.pull_bound,Model.push_deriv,Model.pull_deriv,Model.pull_orthogonal,Model.whole,last_entire,Model.stays,Model.compact_hull,Model.stationary,fixed_obstruction,global_of_test,Model.phase_samples,Model.phase_bound,Model.phase_nonzero,transverse,Model.peak_on,Model.peak,area_critical,global_of_area_test,average,probability,Projection.compact,Projection.linear_mass,Projection.unit_mem,Transverse.{member,common,gradient_mem,moments,global_of_cover,simultaneous,window_deriv,shift,base_eq,moving,pooled,hidden_zero,timing,detected,local_positive,full,global_of_readouts},Projection.common,Projection.rate_eq,Projection.quadratic,has_projection,last_measure,Model.window_deriv,Projection.simultaneous,Projection.weight_scale,Projection.shift,Projection.base_eq,last_full,Projection.rigidity,global_of_nonnegative,Projection.propagate,Binding.jac,Binding.columns,Binding.either_input,Binding.visible,global_of_binding,Binding.actions,Binding.rows,Binding.dissipate,Projection.shift_form,Binding.rise,Binding.increase,Binding.transfer_positive,Binding.transfer_detected,Binding.channel_positive,Binding.Removal.{basic,half,balance,increase,trouble,signed_bound,blend_bound,slow_rows,slow_balance,slow_increase,extends_cases,admissible_mono,separation,removal_positive,detected},last_channels,global_of_channel,last_transfer,global_of_transfer}; do
    grep -Fxq "'GlobalEnvZ.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out"/*.log
  done
fi
