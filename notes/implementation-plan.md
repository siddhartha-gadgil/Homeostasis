# Theory development and verification plan

## Publication priorities and next research directions

[**N-020 — detailed research directions and decision criteria**](N-020-publication-directions.md)

1. Review the [biology paper](papers/envz-robustness.pdf) and [stability paper](papers/envz-stability.pdf) for submission. [Sources, Lean proof guide and verification record](papers/README.md). Preserve the [full reference note](envz-growth.tex).
2. Reserve stability from observations for the joint PlasmaLean case study for ITP 2027 and/or Annals of Formalized Mathematics.
3. Generalize the threshold exponents and optimal dose law, develop stability certificates from measurements, and investigate low-copy stochastic growth and division.
4. The unrestricted global stability search is paused. Revisit it with a new mechanism or a concrete counterexample candidate.

## 0. Current status

[Critical relaxation](reasoning/2026-12-19-global-convergence/182_critical.md) gives all-rate convergence on and below the undiluted threshold and sharp aggregate decay at equality.
[Output tail](reasoning/2026-12-19-global-convergence/183_output.md) proves the same reciprocal order for free OmpR-P.
[Critical band](reasoning/2026-12-19-global-convergence/184_critical_global.md) gives global asymptotic stability throughout the small-dilution crossover for arbitrary positive kinetics.
[Subcritical extension](reasoning/2026-12-19-global-convergence/185_subcritical.md) gives one small-dilution cutoff valid down to arbitrarily low positive regulator abundance.
[Two pool distances](reasoning/2026-12-19-global-convergence/186_pool_distance.md) yields an all-growth scarcity regime and a flux-based global stability test.
[Sensor cuts](reasoning/2026-12-19-global-convergence/187_sensor_cuts.md) gives an explicit sensor scarcity cutoff uniform over regulator abundance and dilution.
[Uniform binding](reasoning/2026-12-19-global-convergence/188_copy_projection.md) removes the transfer association bound near threshold for scarce sensor and slow growth.
[Centered supply](reasoning/2026-12-19-global-convergence/189_centered_supply.md) proves a linear dilution bound independent of regulator total and transfer kinetics.
[Uniform sensor theorem](reasoning/2026-12-19-global-convergence/191_uniform_sensor.md) closes the intermediate region for every positive transfer association, regulator total and growth rate.
[Either abundance axis](reasoning/2026-12-19-global-convergence/193_either_axis.md) gives a common cutoff on the smaller protein total, plus quantitative feedback and rapid growth tests.
[Exponential relaxation](reasoning/2026-12-19-global-convergence/195_tent_decay.md) gives a uniform time estimate for abundant free pools using the [sensor comparison](reasoning/2026-12-19-global-convergence/194_tents.md).
[Removal kinetics](reasoning/2026-12-19-global-convergence/196_removal.md) gives a fourth route to global stability with measured pools, independent of delivery kinetics.
[ADP occupancy](reasoning/2026-12-19-global-convergence/198_occupancy.md) gives global stability even when both ADP exchange rates become small at positive growth.
[Rapid ADP return](reasoning/2026-12-19-global-convergence/199_return.md) covers high ADP occupancy using a free-regulator floor and four linear inequalities.
[Slow and zero growth](reasoning/2026-12-19-global-convergence/200_slow_growth.md) removes the supply condition by using a preliminary pool estimate.
[Catalytic damping](reasoning/2026-12-19-global-convergence/201_damping.md) gives a global theorem using a free ADP measurement and catalytic flux.
[Joint dissipation](reasoning/2026-12-19-global-convergence/202_joint.md) removes the catalytic flux comparison from the free ADP occupancy theorem.
[Transfer share](reasoning/2026-12-19-global-convergence/203_share.md) removes the sensor occupancy measurement, leaving two kinetic inequalities.
[Turnover and transfer](reasoning/2026-12-19-global-convergence/204_allocation.md) gives a growth-independent kinetic alternative at arbitrary occupancy.
[Cycle times](reasoning/2026-12-19-global-convergence/205_cycle.md) replace the competition bound and cover a fixed-total family down to arbitrarily slow ADP capture.
[ADP stock and turnover](reasoning/2026-12-19-global-convergence/206_stock_cycle.md) remove transfer and ADP capture measurements from a growth-independent comparison.
[Equilibrium substrate](reasoning/2026-12-19-global-convergence/207_peak.md) replaces the whole regulator pool in the binding comparison and yields an ordering test.
[Steady fluxes](reasoning/2026-12-19-global-convergence/208_flux.md) give a stability test covering a dilution-dominated example.
[Removal occupancy](reasoning/2026-12-19-global-convergence/209_complex.md) gives separate weights and an independent two-parameter limit.
[Two binding steps](reasoning/2026-12-19-global-convergence/210_capture.md) give a global theorem without a phosphorylation or protein ratio assumption.
[Transfer saturation](reasoning/2026-12-19-global-convergence/211_saturation.md) gives two stability criteria independent of sensor abundance.
[Filtered removal](reasoning/2026-12-19-global-convergence/212_lift.md) gives a two-rate stability test uniform in sensor abundance with no further kinetic comparisons.
[ADP release](reasoning/2026-12-19-global-convergence/213_release.md) removes the separate OmpR-P association ceiling under a release condition.
[Rate separation](reasoning/2026-12-19-global-convergence/214_separation.md) gives a symmetric stability test and necessary conditions for failure at small binding product.
[Two-stage response](reasoning/2026-12-19-global-convergence/215_response.md) permits maximal removal association three times growth in a uniform two-rate test.
[Nucleotide cancellation](reasoning/2026-12-19-global-convergence/216_transit.md) permits unrestricted ADP binding and includes a test independent of both ADP rates.
[A single association rate](reasoning/2026-12-19-global-convergence/217_tilt.md) suffices when 64 k R ≤ m, with arbitrary positive sensor abundance and other kinetics.
[Fast dissociation](reasoning/2026-12-19-global-convergence/218_exit.md) suffices uniformly over all eight kinetic rates outside the removal branch.
[Small protein totals](reasoning/2026-12-19-global-convergence/219_small.md) give a common concentration bound for every positive growth rate and arbitrary relative abundance.
[Finite observations](reasoning/2026-12-19-global-convergence/220_windows.md) certify global stability from two closed traces and the measured pool ranges.
[Transfer feedback](reasoning/2026-12-19-global-convergence/221_fraction.md) permits competition odds 8/5 with a removal exit rate of 35 times growth at the 35-fold abundance scale.
[Absolute phosphorylated pools](reasoning/2026-12-19-global-convergence/222_scaled.md) permit arbitrarily small phosphorylation fractions with a sufficient pool per sensor.
[Closed output](reasoning/2026-12-19-global-convergence/223_output.md) gives a concentration-only test under explicit cross-condition assumptions.
[Paired equilibria](reasoning/2026-12-19-global-convergence/224_paired.md) identify every rate and give a stability test from a subset of the concentrations.
[Sparse removal](reasoning/2026-12-19-global-convergence/225_sparse.md) allows slow chemical exit at low conditional complex occupancy.
[Two growing equilibria](reasoning/2026-12-19-global-convergence/226_growing.md) give a stability test without a closed reference or nucleotide occupancy readings.
[Low occupancy](reasoning/2026-12-19-global-convergence/227_exit_free.md) gives global stability without a chemical exit bound by treating both sides of a growth threshold.
[Cumulative ADP control](reasoning/2026-12-19-global-convergence/228_energy.md) extends the exit-independent theorem to one complex in 17 ADP-loaded sensors.
[Slow chemical exit](reasoning/2026-12-19-global-convergence/229_branch.md) requires no nucleotide competition test at low removal occupancy.
[Catalysis and dissociation](reasoning/2026-12-19-global-convergence/230_catalysis.md) separates the two chemical exits using a piecewise linear norm.
[Transfer fraction](reasoning/2026-12-19-global-convergence/231_flux.md) uses two growing equilibria to test a flux condition.
[Free EnvZ](reasoning/2026-12-19-global-convergence/232_free.md) gives a stability test without separating free and ADP-bound EnvZ.
[Free fraction](reasoning/2026-12-19-global-convergence/233_reserve.md) uses a transfer filter to replace the separate complex measurement.
[Supply near replacement](reasoning/2026-12-19-global-convergence/234_capacity.md) uses only bulk pools and an ATP branch rate comparison.
[ATP occupancy](reasoning/2026-12-19-global-convergence/235_atp.md) counts free and ATP-bound EnvZ together in a 90% replacement test.
[Donor speed](reasoning/2026-12-19-global-convergence/236_lag.md) gives a 92% supply criterion with unrestricted nucleotide order and no lower phosphorylation cutoff.
[Supply excess](reasoning/2026-12-19-global-convergence/237_excess.md) compares unused capacity with both regulator pools and treats arbitrary ratios of totals.
[ADP residence](reasoning/2026-12-19-global-convergence/238_recycle.md) replaces capacity by actual production per available sensor under a nucleotide exit ordering.
[Reaction occupancy](reasoning/2026-12-19-global-convergence/239_occupancy.md) uses a one-sided regulator bound and controls donor peaks even with fast catalysis.
[Catalytic damping](reasoning/2026-12-19-global-convergence/240_damping.md) compares removal with dilution of free OmpR and permits arbitrary ratios to OmpR-P dilution across output levels.
[Joint output and removal control](reasoning/2026-12-19-global-convergence/241_joint.md) permits arbitrarily slow positive growth at fixed rates and a nonvanishing phosphorylated fraction.
[Relative donor errors](reasoning/2026-12-19-global-convergence/242_relative.md) allow either ordering of nucleotide exit rates and an unbounded donor-to-complex ratio.
[ADP release](reasoning/2026-12-19-global-convergence/243_release.md) removes the peak occupancy hypothesis and gives alternative comparisons between chemical exit rates.
[Concentration-only theorem](reasoning/2026-12-19-global-convergence/244_twin.md) uses two phosphate maxima to dispense with all explicit rate and flux hypotheses.
[Donor comparison](reasoning/2026-12-19-global-convergence/245_donor.md) permits arbitrarily large removal complex relative to free plus ATP-bound EnvZ.
[Exact transfer gain](reasoning/2026-12-19-global-convergence/246_cascade.md) relaxes the donor comparison sixfold to 20U≤S.
[Matched balances](reasoning/2026-12-19-global-convergence/247_mixed.md) allow unbounded donor relative to free plus ATP-bound sensor at high ADP occupancy and strong competition.
[Single sensor fraction](reasoning/2026-12-19-global-convergence/248_tight.md) allows every productive competition ratio and donor split at sufficiently high ADP occupancy.
[Return comparison](reasoning/2026-12-19-global-convergence/249_passage.md) bounds sensor deviations independently of competition and permits E≤1.01a.
[Joint sensor budget](reasoning/2026-12-19-global-convergence/250_near.md) proves global stability at ADP occupancy at least 50/53 in the stimulated range.
[Free sensor supply](reasoning/2026-12-19-global-convergence/251_supply.md) separates donor and ADP displacements without imposing a minimum ADP fraction.
[ATP residence](reasoning/2026-12-19-global-convergence/252_residence.md) allows simultaneous vanishing of free and ADP-bound EnvZ relative to donor.
[Matched removal](reasoning/2026-12-19-global-convergence/253_matched.md) removes the ADP exchange rates from the kinetic comparisons.
[Joint cancellation](reasoning/2026-12-19-global-convergence/254_balanced.md) removes donor restrictions for fast ADP release and strong competition.
[Coupled tracking](reasoning/2026-12-19-global-convergence/255_coupled.md) removes the competition condition at fast ADP release.
[Catalytic comparison](reasoning/2026-12-19-global-convergence/256_catalytic.md) replaces total ATP exit by productive exit in the release test.
[Effective ATP throughput](reasoning/2026-12-19-global-convergence/257_cycle_release.md) permits arbitrarily fast productive ATP exit relative to ADP release.
[Mixed and balanced peaks](reasoning/2026-12-19-global-convergence/258_cross_peak.md) bound free sensor on complete trajectories without a release test.
[Joint filter energy](reasoning/2026-12-19-global-convergence/259_filter_energy.md) gives a weighted donor bound for every rate ordering.
[Release below throughput](reasoning/2026-12-19-global-convergence/260_throughput.md) proves global stability under 16h≤a and 3f≤4A+m.
[Effective transfer](reasoning/2026-12-19-global-convergence/261_donor_exit.md) permits unbounded ATP throughput relative to release at n≥4 and 3g≤4A.
[Transfer without a competition test](reasoning/2026-12-19-global-convergence/262_return.md) gives the rate alternative J≤A under the removal test.
[Fast production and transfer](reasoning/2026-12-19-global-convergence/263_competition.md) reduces the remaining tests to 5nE≤R and 16h≤a.
[Dilution discount](reasoning/2026-12-19-global-convergence/264_weighted.md) retains the exact weight and reaches n=35 at R=35E.
[Combined residence times](reasoning/2026-12-19-global-convergence/265_series.md) permits unbounded competition at 8w≤9(A+m) and 16h≤a.
[Signed regulator feedback](reasoning/2026-12-19-global-convergence/266_signed.md) controls ADP variation even above the combined turnover ceiling.
[Scarce ADP-bound sensor](reasoning/2026-12-19-global-convergence/267_scarce.md) closes the high-competition feedback for 5a≤E, 100h≤a and na≥100E.
[Arbitrary sensor partition](reasoning/2026-12-19-global-convergence/268_partition.md) treats high competition via a combined kinetic test.
[All competition ratios](reasoning/2026-12-19-global-convergence/269_band.md) reduces the additional conditions in the stimulated band to 400h≤a.
[One percent removal occupancy](reasoning/2026-12-19-global-convergence/270_one_percent.md) improves the all-competition test to 100h≤a.
[Reweighted removal](reasoning/2026-12-19-global-convergence/271_reweighted.md) improves the stimulated-band condition to 50h≤a.
[Free donor at the mixed peak](reasoning/2026-12-19-global-convergence/272_local_donor.md) allows 40h≤a or 12kR≤Q.
[Large excursions](reasoning/2026-12-19-global-convergence/273_excursions.md) extends the stimulated-band theorem to 25h≤a or 7.5kR≤Q.
[Free donor and transfer complex](reasoning/2026-12-19-global-convergence/274_free_contrast.md) proves stimulated-band stability for 16h≤a or 4.8kR≤Q without other rate comparisons.

Project: **Homeostasis** — mathematical homeostasis in biochemical reaction networks: chemical
reaction network theory (CRNT), absolute concentration robustness (ACR), infinitesimal
homeostasis, robust perfect adaptation (RPA), persistence and stability of deterministic
mass-action ODEs `ẋ = Γ v(x)` on `ℝ_{>0}^n`, and stochastic counterparts (CME on `ℤ_{≥0}^n`).
Spatial models are excluded in the initial phase.

As of 2026-11-27 (seeded from the user's prompt):

- **Verified (compiled and audited):** the reaction-network syntax kernel (N-001,
  `LeanTheory.Kernel.Network`): deficiency, linkage classes, weak reversibility, terminal
  complexes, `deficiency_nonneg`, species-relabelling invariance, with fixtures in
  `LeanTheory.Sanity.CRNNetwork`. Mass-action kinetics (N-002, `LeanTheory.Kernel.MassAction`):
  field, steady states, conservation laws, trajectories stay in their compatibility class, forward
  invariance of the positive orthant; fixtures in `LeanTheory.Sanity.CRNMassAction` (including the
  ACR value `x_A = k₁/k₀` of the toy network). Homeostasis predicates (N-003,
  `LeanTheory.Kernel.Homeostasis`): ACR (vacuous / nonvacuous / nontrivial), infinitesimal
  homeostasis, perfect adaptation, adaptation error, with the compiled implication map and
  separating examples in `LeanTheory.Sanity.CRNHomeostasis`. First case study (N-016,
  deterministic): antithetic integral feedback gives perfect adaptation to `μ/θ` for any plant
  (`IsAntitheticController.hasPerfectAdaptation`), with an explicit motif, and dilution breaks it
  (`LeanTheory.Design.AntitheticMotif`). CME algebraic layer (N-013, `LeanTheory.Kernel.CME`):
  propensities, generator, closed/absorbing sets, stationary distributions; Poisson law for
  `∅ ⇌ A`; extinction combinatorics of the toy ACR network; stochastic antithetic mean set-point
  `m = κ_μ/κ_θ` (`IsAntitheticController.stationary_mean`, ergodicity as a hypothesis).
  First structural theorem (G-2(a), N-007): the Golubitsky–Stewart criterion — infinitesimal
  homeostasis ⇔ `det H = 0` (`Homeostasis.infinitesimalHomeostasis_iff_det`), also for mass-action
  networks. Certificate pipeline (G-3, N-011): four polynomial certificate formats with
  soundness and accepted/rejected fixtures; cofactor certificates ⇒ ACR; an untrusted sympy oracle
  emitting Lean (`scripts/oracles/crn_cofactor.py`, two generated certificates checked).
  Stochastic certificates (N-014): Foster–Lyapunov drift `𝒜V ≤ −cV + b` ⇒ stationary moment bound
  `E_π V ≤ b/c`; SOS-certified drift; sharp on the Poisson law of `∅ ⇌ A`. Finite-state Markov
  layer (Q-8): uniformization, absorption theorem, and **stochastic extinction of the toy ACR
  network** on every level set (`Sanity.acrNet_extinction`, discrete-time uniformized chain).
  Stability contract: Jacobian of the mass-action field (proved derivative), Hurwitz and
  class-relative Hurwitz, linear stability, `HasRPALinear`; Lyapunov-equation certificates
  (format 6) and Routh–Hurwitz for 3×3 matrices (format 7). **The antithetic motif satisfies RPA
  with linear stability for all positive parameters, over all `γ > 0`**
  (`Design.aifNet_hasRPALinear`). Linearization principle (Lyapunov form): certificate ⇒ local
  exponential stability of the nonlinear ODE (`lyapunov_local_exp_stable`); the motif is locally
  exponentially stable at unit rates (`Design.aifNet_locallyExpStable_one`) and, with unit
  `μ, θ, η, a`, **for every `γ > 0` — RPA with nonlinear local exponential stability for the whole
  family** (`Design.aifNet_rpa_locallyExpStable`, polynomial Lyapunov + SOS certificate).
  **Converse Lyapunov theorem** (`converse_lyapunov`) and the **principle of linearized
  stability** (`hurwitz_local_exp_stable`): Hurwitz Jacobian ⇒ local exponential stability. The
  antithetic motif has RPA with nonlinear local stability **for all positive parameters**
  (`Design.aifNet_rpa_locallyExpStable_all`). **Class-relative stability** for conservative
  networks (`ReactionNetwork.classLocallyExpStable`): class-relative linear stability ⇒ local
  exponential stability within the compatibility class; the toy ACR network's steady states are
  stable in their classes (`Sanity.acrNet_classStable`). **EnvZ/OmpR** (N-008): nontrivial ACR in
  OmpR-P with the source's value for all positive rates, explicit steady states, `δ = 1`
  (`Design.envz_hasACRNontrivial`, `envz_deficiency`); its steady state at unit rates is locally
  exponentially stable within its compatibility class (`Design.envz_classStable_unit`). The audited template library
  (commit `14f742d`) supplies generic certificate checkers (`LeanTheory/Certificates/*`:
  rational intervals, polynomial intervals, contraction / radii polynomial, `eval_cert`,
  `kernel_fact`) usable by G-3.
- **Seeded:** 4 goals, 10 questions, 19 notes (below); source and assumption ledger in
  [`sources-and-assumptions.md`](sources-and-assumptions.md). Every sourced claim there is
  recalled, with locators TBD — none has been checked against its source.
- **Main barriers:** kernel representation choices (Q-6) gate almost everything; no
  continuous-time Markov chain theory in Mathlib/TauCeti (Q-8); the dilution question (Q-3) is
  now specified by balanced synthesis and effective OmpR total (N-009).
- **Ready now:** N-019 exploration, finite-state CTMC absorption (N-015, Q-8), N-008 once the source network is transcribed, N-011
  formats 1–2 (polynomial certificate checkers, template-only), and source-reading tasks for
  N-006/N-008/N-015 when the user supplies PDFs.

## 1. Goal registry

Several goals may coexist. Goals may be independent or support other goals.

| ID | Goal and success criterion | Supports / supported by | Status | Evidence needed |
| --- | --- | --- | --- | --- |
| `G-1` | **Auditable CRN kernel.** Lean definitions of reaction networks, stoichiometric subspace, compatibility classes, linkage classes, weak reversibility, deficiency (N-001); mass-action field, steady states, conservation laws, dilution variant (N-002); homeostasis predicates ACR / infinitesimal homeostasis / RPA / approximate adaptation (N-003); CME propensities and generator (N-013). Success: all compile axiom-free; every law has the triad plus the five `U-SW` classes (N-004); a strict audit with no open kernel finding | supports G-2, G-3, G-4 | open | compiled declarations + N-004 sanity suite + audit record |
| `G-2` | **Structural theorems, machine-checked.** At least: (a) determinant formula for infinitesimal homeostasis (N-007); (b) Shinar–Feinberg ACR theorem (N-006); (c) Deficiency Zero Theorem with local stability (N-005); stretch: persistence criteria (N-012), RPA topology (N-018). Success: each as a named compiled theorem whose hypotheses match the source statement, recorded in the ledger | supported by G-1; supports G-4 | active ((a) determinant formula and (b) Shinar–Feinberg done; (c) Deficiency Zero Theorem done: Horn existence, Birch, uniqueness, local stability; stretch: siphon persistence criterion done) | compiled theorems; source-fidelity check per theorem |
| `G-3` | **Untrusted oracle + small verifier pipeline.** Exact certificate formats and Lean soundness theorems for: coefficient-sign/injectivity, ideal-membership cofactors, SOS (`LDLᵀ` over `ℚ`), Positivstellensatz refutations (N-011), validated root enclosures (template), siphon covers (N-012), Foster–Lyapunov drift and moment bounds (N-014). Success: each format has a soundness theorem, an accepted and a rejected fixture, and one end-to-end use from an external oracle on a G-4 network | supported by G-1; supports G-2 (case checks), G-4 | active (formats 1–4 compiled; cofactor oracle end-to-end) | compiled soundness theorems + fixtures + one documented oracle run per format |
| `G-4` | **Machine-checked case studies**, separating exact idealized homeostasis from quantitative approximate bounds: EnvZ/OmpR (and IDHKP/IDH) ACR (N-008) and under dilution (N-009); 2-site / `n`-site phosphorylation (N-010); antithetic integral feedback, deterministic and stochastic-mean (N-016); stochastic extinction in ACR networks (N-015). Success: per network a compiled model transcribed from a cited source, plus compiled theorems, each labelled *exact-idealized* or *approximate-bound* with explicit parameter domain | supported by G-1, G-2, G-3 | active (antithetic motif done; EnvZ/OmpR ACR done) | compiled theorems; transcription check against source; assumption ledger entries |

## 2. Question registry

Questions may be primary research outputs or auxiliary prerequisites.

| ID | Question | Needed by | Status | Current best answer / barrier |
| --- | --- | --- | --- | --- |
| `Q-1` | Necessary and sufficient graphical/algebraic conditions for ACR when `δ ≥ 2` or with several conservation laws | G-2; N-019 | open (research) | Deficiency-one sufficient condition `C-SF` **compiled** (`hasACR_of_deficiency_one`); hypothesis necessity shown by the phosphatase variant. **Beyond δ = 1**: ACR is inherited by stoichiometrically independent unions, whose deficiencies add (`hasACR_union_of_deficiency_one`); linkage-class form on a given network: a part `P` with `S_P ∩ S_{P^c} = 0` and `δ_P ≤ 1` containing the nonterminal pair (`hasACR_of_partDeficiency`); δ = 2 example `Sanity.uNet_hasACRNontrivial`, `uNet_hasACR_direct`. Ideal-membership certificates give a checkable sufficient condition (N-019) |
| `Q-2` | For `n`-site phosphorylation (`n ≥ 3`): certify the boundary between monostability and multistationarity; prove global stability in the monostable regime (2-site: boundary certified on the slice `E_tot = F_tot` at the witness rates) | G-4; N-010, N-017 | open (research) | **2-site multistationarity compiled** with an exact rational witness (`Design.two_multistationary`), and the 2-site system is persistent for all rates (`two_persistent`); monostability certificates hard (X-7); `n ≥ 3` open |
| `Q-3` | Sharp, uniform bounds `|dX_o*/dI| ≤ C(μ)` for ACR networks (EnvZ/OmpR) under dilution | G-4; N-009 | verified for balanced Fig. 2D | Effective OmpR total I. Uniform on compact positive parameter sets in each regime. Slope tends to ½ at threshold and is O(μ) on compact intervals above |
| `Q-4` | Which deterministic homeostatic networks avoid stochastic extinction and keep stationary homeostasis under the CME at low copy numbers? | G-4; N-015, N-016 | open (research) | `F-acr` exhibits extinction (elementary). Antithetic feedback gives stationary-mean RPA under ergodicity (sourced) |
| `Q-5` | How to unify siphon analysis, toric Lyapunov functions and Foster–Lyapunov drift into reusable Lean certificate templates? | G-3; N-011, N-012, N-014, N-017 | active | Common shape realized for polynomial formats (N-011): exact rational data + identity checked by `ring` + one soundness theorem + bridge to a CRN statement + oracle emitting Lean. Siphon and drift formats still to follow it |
| `Q-6` | Kernel representation: how are species, complexes and reactions encoded (types vs finsets; self-loops; duplicate reactions; isolated complexes), and how are concrete deficiencies computed without `decide`? | G-1; N-001, N-002, N-013 and everything downstream | **answered** (2026-11-27) | Type-parametrized `ReactionNetwork ι C R`; no self-loops or isolated complexes; duplicates allowed; labelling certificate for `ℓ`, multiples lemma for rank 1 (general rank certificate open). See N-001 |
| `Q-7` | Precise quantifier structure of ACR, infinitesimal homeostasis, RPA and approximate adaptation, and the proved implication map between them; what is "the input" (rate parameter vs conserved total)? | G-1; N-003, N-007, N-009, N-018 | **answered at the equilibrium level** (2026-11-27) | ACR: fixed `k`, robustness across compatibility classes; GS/RPA: input-parametrized family `F I`; stability kept as a separate (not yet defined) contract. Implication map compiled (N-003) |
| `Q-8` | Semantics of the CME in Lean: generator-level vs process-level statements; non-explosion; meaning of stochastic persistence and stationary homeostasis | G-1, G-3; N-013, N-014, N-015, N-016 | partly answered | Generator level compiled (N-013). Finite closed state sets compiled: rate matrix, uniformized chain (laws `μ Pⁿ`), absorption theorem, finite stationarity ⇒ generator stationarity. Open: continuous-time semigroup `e^{tQ}`, infinite state spaces (non-explosion), path space |
| `Q-9` | Forward invariance of `ℝ_{>0}^n` for mass-action trajectories and existence/blow-up of solutions — what minimal ODE infrastructure is needed? | G-1; N-002, N-012 | mostly answered | Forward invariance compiled for global and finite-horizon trajectories (`isPos`, `MassActionTrajectoryOn.isPos`); blow-up handled by the finite-horizon law (F-2). Existence of solutions (Picard–Lindelöf) not formalized |
| `Q-10` | Source fidelity: exact hypotheses and locators of `C-DZT`, `C-SF`, `C-GS`, `C-AL`, `C-BGK`, `C-AEJ`, `C-WS`, `C-CFMW`, and exact reaction lists of the case-study networks | all G-2/G-4 notes | partly answered | `S-SF10` main paper read (institutional copy, git-ignored): theorem verbatim, EnvZ–OmpR Figs. 2B/2D, IDHKP–IDH Fig. 3; N-008 model confirmed as Fig. 2D. SOM and other sources still needed |
| `Q-11` | Parametric local stability for the source's larger models: is the restricted Jacobian of EnvZ–OmpR (Figs. 2B, 2D; `5 × 5`, `6 × 6`) Hurwitz at every positive steady state for all rates, and how to certify it in Lean? | N-008, G-4; N-010 | partly answered | `5 × 5` Routh–Hurwitz compiled (format 8, Schwarz-form proof); Fig. 2B proved at unit rates for **every** steady state. General rates (2026-12-01, flux-cone coordinates, exact sympy): Fig. 2B is stable at every steady state for all rates — coefficients and `Δ₂` (523 terms), `Δ₄` (211 335 terms) all positive; Lean needs a kernel sparse-polynomial certificate. Fig. 2D is now [proved for all positive rates](papers/README.md) by the four-corner certificate, including nonnegative growth. A piecewise kernel certificate for the 2B `Δ₄` is infeasible at the measured kernel speed (≈4·10³ steps/s, ≈4 KB/step); a compound-matrix or Lyapunov certificate would need a cleverer basis (2026-12-02). Fig. 2D at unit rates, every steady state: done (degree-6 criterion, `envz_classStable_unit_all`). IDHKP–IDH (`3 × 3`) done for all rates |

## 3. Note registry and dependency graph

| ID | Note | Addresses | Depends on | Difficulty | Status / Lean readiness | Next action |
| --- | --- | --- | --- | --- | --- | --- |
| `N-001` | [kernel/N-001-network-syntax](kernel/N-001-network-syntax.md) | G-1, Q-6 | — | moderate | **verified** (core: `LeanTheory.Kernel.Network`) | Optional: `δ = dim(ker Y ∩ im ∂)`; general rank certificate |
| `N-002` | [kernel/N-002-mass-action-ode](kernel/N-002-mass-action-ode.md) | G-1, Q-6, Q-7, Q-9 | N-001 | moderate | **verified** (core + finite-horizon law + Jacobian) | Optional: dilution = augmented network; existence of solutions |
| `N-003` | [kernel/N-003-homeostasis-notions](kernel/N-003-homeostasis-notions.md) | G-1, Q-7 | N-002, N-004 | moderate | **verified** (equilibrium predicates + linear-stability contract `Kernel/Stability`) | ACR ⇏ linear stability example; linearization principle |
| `N-004` | [kernel/N-004-sanity-suite](kernel/N-004-sanity-suite.md) | G-1 | N-001, N-002, N-003, N-013 | routine–moderate | network part verified (`LeanTheory.Sanity.CRNNetwork`); grows with the kernel | Write fixtures alongside N-001/N-002 |
| `N-005` | [deterministic/N-005-deficiency-zero](deterministic/N-005-deficiency-zero.md) | G-2 | N-001, N-002 | hard | **verified** (no steady state unless weakly reversible; complex balance; Horn existence, Birch, exactly one steady state in every class (`deficiencyZeroTheorem`); linear and local exponential stability in the class) | Periodic orbits (optional); global stability is N-017 |
| `N-006` | [deterministic/N-006-shinar-feinberg-acr](deterministic/N-006-shinar-feinberg-acr.md) | G-2, G-4, Q-1 | N-001–N-003 | hard | **verified** (`hasACR_of_deficiency_one`, self-contained proof; applied to Figs. 2B, 2D, 3; hypothesis necessity via the phosphatase variant) | Generalizations (Q-1, N-019): several conservation laws, higher deficiency |
| `N-007` | [deterministic/N-007-infinitesimal-homeostasis](deterministic/N-007-infinitesimal-homeostasis.md) | G-2, Q-3, Q-7 | (a) Mathlib only; (b) N-003 | moderate | **verified** (`LeanTheory.Theory.Homeostasis.DeterminantFormula`) | Optional: IFT branch existence; block factorization `C-GSF` |
| `N-008` | [cases/N-008-envz-ompr](cases/N-008-envz-ompr.md) | G-4, G-2 | N-002, N-003, N-011 (or N-006) | moderate | **verified** (all positive rates: ACR value, nontrivial ACR, steady-state family, `δ = 1`; class stability at unit rates; Fig. 2B ATP model and IDHKP–IDH Fig. 3 likewise verified, `δ = 1`; IDHKP–IDH class stability for all rates and all positive steady states; Figs. 2B and 2D class stability at unit rates for every positive steady state, via 5×5 / 6×6 Routh–Hurwitz) | Parametric class stability (Q-11); dilution (Q-3). [Fig. 2D all-rate local stability](papers/README.md) verified in Lean for closed and growing systems. [Partial global results](reasoning/2026-12-19-global-convergence/README.md) |
| `N-009` | [cases/N-009-dilution-bounds](cases/N-009-dilution-bounds.md) | Q-3, G-4 | N-008, N-007, N-002, N-011 | research | Phases I–IV verified | See N-009 for domains and scope. [Fig. 2D all-rate local stability](papers/README.md) verified in Lean for closed and growing systems. [Partial global results](reasoning/2026-12-19-global-convergence/README.md) |
| `N-010` | [cases/N-010-multisite-phosphorylation](cases/N-010-multisite-phosphorylation.md) | Q-2, G-4, G-3 | N-002, N-003, N-011, N-012, N-017 | moderate–research | **active**: futile cycle persistent; 2-site multistationarity (exact witness), persistence, `δ = 2`, **bistability** with an **exact count** (exactly three positive steady states in the class: two class-stable, one unstable) compiled; **certified monostable region** on the slice `E_tot = F_tot` (exactly one, class-stable, for `σ < 3 + 3c/2`; exactly three beyond, two class-stable and one unstable); **monostable for unequal totals** when one enzyme total is at least twice the other, and this **ratio 2 is sharp** (`two_monostable_iff`); **at most three** steady states in every class (`two_totals_atMostThree`); a **stability criterion** for every steady state — Hurwitz **iff** `K > 0` — giving stability throughout the monostable region; in every three-state class the **middle state is unstable** and the outer two stable; **monostable for `S_tot ≤ 3 + (3/2)·min(E_tot, F_tot)`**, all enzyme totals | General-rate monostability (needs degree theory; sign-vector injectivity fails); closed form of the `S_tot` threshold; `n ≥ 3` |
| `N-011` | [certificates/N-011-polynomial-certificates](certificates/N-011-polynomial-certificates.md) | G-3, Q-5, Q-2 | Mathlib, template certificates | moderate | **verified** (formats 1–4, CRN bridge, cofactor oracle) | Injectivity / Jacobian-sign format; SOS oracle |
| `N-012` | [deterministic/N-012-persistence](deterministic/N-012-persistence.md) | G-2, Q-5 | N-001, N-002 | hard | **verified**: siphon criterion (ω-limit zero sets are siphons; covered siphons ⇒ uniform persistence); siphon certificates (format 9); futile cycle persistent; the source's ACR networks fail the criterion (uncovered siphons, boundary equilibria) | Endotactic persistence; trajectory-level non-persistence in low-total classes |
| `N-013` | [stochastic/N-013-cme-kernel](stochastic/N-013-cme-kernel.md) | G-1, Q-8 | N-001 | moderate | **verified** (algebraic layer: `LeanTheory.Kernel.CME`) | Prove `IsStationaryDistribution ⇒ IsGenStationaryFor` for finite support; process layer (Q-8) |
| `N-014` | [stochastic/N-014-foster-lyapunov](stochastic/N-014-foster-lyapunov.md) | G-3, Q-4, Q-5, Q-8 | N-013, N-011 | moderate–hard | **verified** at generator level (drift certificate, moment bound) | Process-level consequences (Q-8); drift oracle | Drift checker; moment bound from generator stationarity |
| `N-015` | [stochastic/N-015-stochastic-extinction](stochastic/N-015-stochastic-extinction.md) | Q-4, G-4 | N-013, N-006, finite-CTMC theory | routine–research | **verified** for `F-acr` in the uniformized chain | Continuous-time version (uniformization identity); read `S-AEJ14`; Q-4 exploration |
| `N-016` | [stochastic/N-016-antithetic-feedback](stochastic/N-016-antithetic-feedback.md) | G-4, Q-3, Q-4 | N-002, N-003, N-013, N-014 | routine (exact parts) | **verified** (deterministic RPA with linear stability for all parameters; stochastic mean at generator level) | Quantify dilution error (Q-3); stochastic ergodicity | Formalize after N-002/N-013 |
| `N-017` | [deterministic/N-017-global-stability](deterministic/N-017-global-stability.md) | G-2, Q-2, Q-5 | N-005, N-012 | research | exploratory; blocked | Check publication status of `S-CRA15` |
| `N-018` | [deterministic/N-018-rpa-topology](deterministic/N-018-rpa-topology.md) | G-2, Q-7 | N-003, N-007 | moderate–hard | exploratory; **Lean prerequisites verified**, source reading ready | Read `S-AL18`; compare with `C-GSF` |
| `N-019` | [deterministic/N-019-acr-higher-deficiency](deterministic/N-019-acr-higher-deficiency.md) | Q-1, G-2 | N-006, N-003 | research | active: cofactor condition **compiled**; **independent unions** and the **linkage-class form** compiled (ACR inherited, deficiencies add; `hasACR_of_partDeficiency` with the part-deficiency count; coupled δ = 2 example, also proved directly) | Non-independent parts; complex-linear invariants |
| `N-020` | [Publication and research directions](N-020-publication-directions.md) | G-2, G-3, G-4, Q-3, Q-11 | N-008, N-009, N-013, N-015, N-018 | research | exploratory | Review two manuscripts, reserve observation case study for PlasmaLean |

A dependency is established only when its required output is a compiled Lean declaration. A note
may explore a conditional dependency, but the edge and all downstream status must remain marked
unverified.

Dependency graph (edges `A → B`: B needs A):

```text
N-001 ─┬→ N-002 ─┬→ N-003 ─┬→ N-006 ─┬→ N-008 ─→ N-009
       │         │         │         ├→ N-015
       │         │         │         └→ N-019
       │         │         ├→ N-007b ─→ N-009, N-018
       │         │         ├→ N-016
       │         │         └→ N-010
       │         ├→ N-005 ─→ N-017 ←─ N-012
       │         └→ N-012
       └→ N-013 ─┬→ N-014 ─→ N-016, N-015
                 └→ N-015
N-007a (Mathlib only) ─→ N-007b
N-011 (template only) ─→ N-008, N-009, N-010, N-014, N-019
N-004 runs alongside N-001, N-002, N-003, N-013
```

## 4. Strict audit status

The canonical first command is `start`. Record the audit before new theory builds on the checkout.

| Audit | Value |
| --- | --- |
| Audited commit | `14f742d` (Initial commit), full startup audit 2026-11-27. Incremental audits 2026-11-27 of EnvZ class stability (`Design/EnvZStability.lean`; no findings), of class-relative stability (`Theory/CRN/ClassStability.lean`, `Sanity/CRNClassStability.lean`; no findings), of converse Lyapunov part 2 (`Theory/CRN/ConverseLyapunovPD.lean`, additions to `Design/AntitheticStability.lean`; no findings), of the converse-Lyapunov unit (`Theory/CRN/ConverseLyapunov.lean`; no findings), of family-wide motif stability (additions to `Design/AntitheticStability.lean`, oracle `scripts/oracles/motif_lyapunov.py`; no findings), of the linearization unit (`Theory/CRN/Linearization.lean`, additions to `Design/AntitheticStability.lean`, `Sanity/CRNStability.lean`; scope limit recorded: full-space certificates only, regression `isoNet_no_lyapunov`), of parametric motif stability (`Certificates/RouthHurwitz.lean`, `Design/AntitheticStability.lean`; no findings), of the stability contract (`Kernel/Stability.lean`, `Certificates/LyapunovCert.lean`, `Sanity/CRNStability.lean`, `Sanity/CRNBlowUp.lean`, refactored `Kernel/MassAction.lean`; F-2 and F-8 resolved), of the finite-chain layer (`Theory/Markov/FiniteChain.lean`, `Theory/CRN/FiniteCME.lean`, `Sanity/CRNExtinction.lean`; no findings), of N-014 (`Theory/CRN/FosterLyapunov.lean`, `Sanity/FosterLyapunov.lean`; F-7 resolved), of N-011 (`Certificates/PolyCert.lean`, `Bridge/CRNCertificates.lean`, `Sanity/PolyCert.lean`, `Certificates/Generated/*`; no findings), of N-007 (`Theory/Homeostasis/DeterminantFormula.lean`, `Sanity/DeterminantFormula.lean`; no findings), of N-013 (`Kernel/CME.lean`, `Sanity/CRNCME.lean`, `Theory/CRN/AntitheticCME.lean`; findings F-5, F-6 resolved), of N-016 (`Theory/CRN/AntitheticFeedback.lean`, `Design/AntitheticMotif.lean`; no findings), of the N-003 kernel (`Kernel/Homeostasis.lean`, `Sanity/CRNHomeostasis.lean`; findings F-3, F-4 resolved), of the N-002 kernel (`Kernel/MassAction.lean`, `Sanity/CRNMassAction.lean`; every declaration reviewed; finding F-2) and of the N-001 kernel (`LeanTheory/Kernel/Network.lean`, `LeanTheory/Sanity/CRNNetwork.lean`) on top of `ce30608`: every declaration reviewed, no findings |
| Scope | Full startup audit of the template checkout; no domain-specific code exists yet |
| Kernel coverage | CRN kernel: every declaration in `Kernel/Network.lean` reviewed (definitions match `S-FEI19` conventions as recalled; `deficiency` uses `Nat.card C`, junk value for infinite `C`, all theorems assume `Finite C`; terminal = lies in a terminal strong linkage class). Template: every kernel declaration reviewed: `LeanTheory/Kernel/Example.lean` (`OscParams`, `energy`, `OscillatorLaw`, `energy_nonneg`, `hasDerivAt_energy`, `energy_conserved`, `potential_le_energy`). No homeostasis kernel exists |
| Commands run | `scripts/setup.sh --no-build` (elan/Lean 4.36.0 already present; Mathlib cache decompressed, nothing downloaded) — OK. `lake build` — OK, 6528 jobs, no errors. `lake env lean scripts/check_axioms.lean` — passed for 5924 `LeanTheory` declarations, only `propext`/`Classical.choice`/`Quot.sound`. Repository grep for `axiom`/`sorry`/`admit`/`native_decide`: matches only in task-server string templates and docstrings, and Bool-valued `decide` inside computable checkers (no `decide` tactic proofs) |
| Open findings | `F-8` (resolved, stability): plain Hurwitz stability never holds for networks with a conservation law (Jacobian has eigenvalue 0) → class-relative `IsHurwitzOn J S` in `IsLinearlyStable`; regression `isoNet_jacobian_not_isHurwitz`. `F-2` **resolved**: finite-horizon law `MassActionTrajectoryOn`, regression `blowUp_trajectoryOn`. `F-7` (resolved, N-014): a sanity theorem had the trivially true statement `κ₀/κ₁ ≤ κ₀/κ₁`; replaced by `bd_poisson_attains_bound`, which states the hypotheses and the attained mean. `F-5` (resolved, N-013): the pointwise stationary CME accepts `π = 0` → `IsStationaryDistribution` (nonnegative, mass 1), regression `isStationary_zero`. `F-6` (resolved, hygiene): 32 CRN declarations lacked docstrings → added. `F-3` (resolved, N-003): ACR holds trivially when the positive steady state is unique (`bdNet_hasACRNonvacuous`) → added `HasACRNontrivial`; headline ACR claims must use it. `F-4` (resolved, N-003): perfect adaptation over an empty input set was vacuous → `U.Nonempty` added to `HasPerfectAdaptation`, regression `not_hasPerfectAdaptation_empty`. `F-2` (resolved 2026-11-27): `MassActionTrajectory` presupposes a solution on all of `[0, ∞)`; finite-horizon variant added. Earlier: Info: (i) `amplitude_bound` is trivially true at `k = 0` (gives `0 ≤ 2E`); acceptable, scope noted. (ii) `theory_loop.lean`/`theory_server.lean` import `LeanTheory.Elaborate` at top level and load full `LeanTheory` via `importModules`; `LeanTheoryMeta` reaches them through `LeanTheory` — consistent with the template convention. (iii) Inherited Theory tracks (Fields, KAM, Stability) are unrelated to homeostasis; keep or prune when the domain is seeded |
| Missing sanity checks | CRN network kernel: special (`isoNet`, `bdNet`), degenerate (`emptyNet`), corner (zero complex; nonvanishing reaction vectors), symmetry (species relabelling), negative cases for weak reversibility/terminality (`abNet`, `acrNet`) — done; complex relabelling invariance and a deficiency-two fixture still to add. Example law has the triad (`free_velocity_const`, `instOscillatorLawCos`, `not_oscillatorLaw_exp`) plus risk-specific checks (time-shift, linearity in `Bridge/Example`; accepted/rejected certificate fixtures). Every future homeostasis law will need its own triad and adversarial checks |

Previous code is in scope. A full startup audit inventories and red-teams every kernel declaration,
then traces findings into dependent results. After a kernel or foundational change, update the
audited commit only after rechecking affected code. Unresolved kernel findings block dependent
items from verified status.

## 5. Corrections and assumption ledger

Full ledger (sources, model assumptions, sourced claims, user ideas):
[`sources-and-assumptions.md`](sources-and-assumptions.md). Corrections to loose starting claims:

| ID | Loose claim | Precise replacement |
| --- | --- | --- |
| `X-1` | "Deficiency zero certifies global stability" | The DZT gives a unique positive equilibrium per class with **local** asymptotic stability (weakly reversible case). Global stability is the GAC (`S-CRA15`, preprint) — a separate dependency (N-017) |
| `X-2` | "ACR network ⇒ homeostatic output" | ACR is a statement about the set of positive steady states; it is vacuous without one (`F-ab`), and implies neither stability nor convergence. Headline claims use `HasACRNonvacuous` plus separate stability results |
| `X-3` | "`det H = 0` gives homeostasis / RPA" | `det H = 0` at a hyperbolic equilibrium gives a zero derivative at one input value (infinitesimal homeostasis), not RPA over an input range; it needs `det J ≠ 0` and an input entering one node with nonzero `f_{ι,I}` |
| `X-4` | "ACR carries over to small copy numbers" | Deterministic ACR does not imply anything about the CME; for `F-acr` (and the class in `S-AEJ14`) the CME is absorbed at the boundary. Stochastic mass action uses falling factorials, not powers |
| `X-5` | "Antithetic feedback gives RPA" | It gives stationary-**mean** RPA of the output assuming ergodicity and finite moments (`S-BGK16`); these are hypotheses. With dilution of controller species the exact identity fails (source to be supplied) |
| `X-6` | "Drift `𝒜^* V ≤ −cV + b`" | The drift condition applies the generator `𝒜` to the test function `V`; its conclusions (non-explosion, positive recurrence) also need irreducibility and a finite/petite exceptional set. Moment bounds from generator stationarity need integrability hypotheses |
| `X-7` | "A Positivstellensatz / SOS certificate rules out multistationarity" | Psatz certifies emptiness of a specified semialgebraic set; for multistationarity this set must encode two distinct positive steady states in one compatibility class, over the stated parameter region. SOS cannot directly express the `ln`-based complex-balanced Lyapunov function |
| `X-8` | "Deficiency `δ = m − ℓ − s`" (representation-free) | Depends on conventions: no self-loops, complexes counted once, `s = dim span{ζ_r}`. Isolated complexes change `m` and `ℓ` equally. Fixed in N-001 |
| `X-9` | "Persistence" | Distinguish persistence (`liminf x_i > 0`), permanence (uniform bounds), and absence of boundary equilibria; siphon conditions address the first for conservative networks |
| `X-10` | "Add dilution `−μ x_i` to EnvZ/OmpR and bound `dx_o*/dI`" | With dilution on all species and no synthesis, all totals decay to 0. The diluted model needs synthesis terms, and the input `I` (synthesis rate, signal-dependent rate constant, or effective total) must be chosen before Q-3 is well posed |

## 6. Theory tracks and model ladder

| Track | Notes | Verified frontier | First useful deliverable |
| --- | --- | --- | --- |
| T1 Kernel | N-001–N-004, N-013 | none | network syntax + deficiency with fixtures `F-iso`, `F-acr`, `F-ab` |
| T2 Structural deterministic theory | N-005, N-006, N-007, N-012, N-017, N-018, N-019 | none | N-007a determinant formula (Mathlib only) |
| T3 Certificates (G-3) | N-011, N-014 (+ N-012 siphon cover, template contraction checkers) | template checkers only | coefficient-sign + cofactor identity checkers with fixtures |
| T4 Case studies (G-4) | N-008, N-009, N-010, N-015, N-016 | none | antithetic deterministic set-point theorem; `F-acr` extinction combinatorics |

Model ladder (each arrow needs a proved reduction or an explicit error envelope; none exists yet):

1. idealized mass-action ODE (exact ACR / RPA) →
2. mass action + dilution and synthesis (approximate adaptation, Q-3) →
3. reduced Michaelis–Menten / Hill models (`A-MM`; QSSA error envelope required, not assumed) →
4. CME generator-level statements (moments, absorbing sets) →
5. CME process-level statements (finite state spaces first; then non-explosion via N-014).

## 7. Work selection

Interactive mode: after each work unit report status and ask the user to choose a ready note, a
goal/question or a topic for discussion. Record user ideas and sources in the affected notes
(`add notes`/`modify notes` for a discussion, `update notes from ...` for files or URLs); changes to
implemented notes become separate code patch notes.

Autonomous mode (`keep working`): choose the highest-value ready note, preferring work that
unblocks several dependants, closes a validity gap, tests a risky conjecture or produces a reusable
theorem. Continue across work units without waiting for a choice; stop for a genuine user decision,
missing authorization or absence of useful ready work.

Current priority order (provisional, 2026-11-27):

1. **Q-11, general rates** — a sparse kernel certificate for very large polynomial identities
   (Fig. 2B at general rates: `Δ₃` has 18 160 positive terms; `D₄` not yet expanded), or a
   structural argument.
2. **Antithetic motif with dilution** (N-009/Q-3 analogue): quantify the set-point error, now with a
   stable baseline.
3. **Q-10 source reading** — Shinar–Feinberg SOM (N-006/N-008), Golubitsky–Stewart (conventions of
   N-007, block factorization), Anderson–Enciso–Johnston (N-015). Needs the PDFs or permission to
   fetch them.
4. **N-009 / Q-3 balanced dilution** — abundance trade-off and uniqueness proved for Fig. 2D. Threshold law proved. Joint loss law and identification limits verified. ATP and IDHKP results and the power-law criterion verified.
5. **Continuous-time CME laws** — the uniformization identity `e^{tQ} = Σ Poisson(Λt)ₙ Pⁿ`, turning
   the discrete-time absorption theorem into a statement about the CTMC.

## 8. Running a work unit

1. Resolve the selected `G-*`, `Q-*`, `N-*` or discussion topic to one coherent task.
2. Check dependency evidence and read the relevant notes, sources and compiled declarations.
3. Perform literature study, discovery, proof, counterexample search, computation, formalization or
   certification as appropriate to readiness.
4. Compile and strictly audit Lean output. For foundational changes, include existing affected
   code and add risk-specific or regression sanity checks. Do not promote an output to verified on
   informal evidence or on compilation alone.
5. Update the note graph, registries, barriers and this progress log.
6. Report verified and unverified outcomes separately and identify ready next work.

## 9. Definition of done

For a research note: claims and evidence are classified, dependencies and barriers are current,
outputs are recorded, and the next readiness-changing action is explicit.

For a verified result: declarations compile with docstrings and sanity theorems, zero warnings,
the axiom audit passes, semantic audit findings are resolved, entry points are registered, and the
note gives an honest scope statement. Kernel laws have the sanity triad plus risk-specific checks.

For a goal: all required contracts hold for compatible witnesses and models, and every claimed
dependency is backed by the recorded level of evidence. A formal theorem alone does not validate
the physical model.

## 10. Evidence gates

| Goal | Same-witness contracts | Evidence required |
| --- | --- | --- |
| G-1 | each kernel predicate with its sanity suite | compiled declarations, N-004 checks, strict audit |
| G-2 | theorem hypotheses = source hypotheses | compiled theorem + source-fidelity record (Q-10) |
| G-3 | certificate data ↔ soundness theorem ↔ semantic statement | compiled soundness, accepted/rejected fixtures, oracle output kept outside the trusted path |
| G-4 | one model instance (same `k`, totals, input) for existence, homeostasis and stability claims | compiled theorems on a model transcribed from a cited source; exact vs approximate label; parameter domain |

## 11. Progress log

2026-12-29 — Completed the two [manuscripts and proof guide](papers/README.md), including uniform assay and boundary limit proofs. Recorded the joint formalization case study and follow-up questions in N-020. The unrestricted search remains paused.

- **2026-11-27 — startup audit** of template commit `14f742d`: build and axiom audit pass; see §4.
- **2026-11-27 — seeding.** Created G-1…G-4, Q-1…Q-10, N-001…N-019 (notes under `notes/kernel`,
  `notes/deterministic`, `notes/certificates`, `notes/stochastic`, `notes/cases`), the source and
  assumption ledger, corrections X-1…X-10. No Lean code written; nothing verified. Library
  reconnaissance: Mathlib has the implicit function theorem, Cramer's rule/adjugate, `MvPolynomial`,
  Picard–Lindelöf, ω-limits; TauCeti has discrete-time Markov kernels, Lyapunov convergence for
  flows on compact spaces, quiver strongly connected components. Neither has reaction networks,
  siphons, SOS/Positivstellensatz or continuous-time Markov chains.

- **2026-11-27 — N-001 (work unit).** Q-6 answered. New `LeanTheory/Kernel/Network.lean` (network
  syntax, reaction vectors, stoichiometric subspace, rank, linkage classes, weak reversibility,
  terminal complexes, deficiency; `deficiency_nonneg`, `IsWeaklyReversible.isTerminal`,
  `numLinkageClasses_eq_of_labelling`, `rank_eq_one_of_multiples`, `deficiency_relabelSpecies`)
  and `LeanTheory/Sanity/CRNNetwork.lean` (fixtures `isoNet`, `bdNet`, `acrNet` with `δ = 1` and
  the structural hypotheses of N-006, `abNet`, `emptyNet`). `lake build` OK (no warnings), axiom
  audit passed for 6055 declarations. N-002 and N-013 now ready.

- **2026-11-27 — N-002 (work unit).** New `LeanTheory/Kernel/MassAction.lean` (monomials, rates,
  mass-action field, steady states, compatibility classes, conservation laws, dilution field,
  trajectory law; `sub_mem_stoichSubspace`, `dotProduct_eq`, `isPos` forward invariance,
  time-rescaling invariance of steady states) and `LeanTheory/Sanity/CRNMassAction.lean`. Build
  clean, axiom audit passed for 6121 declarations. Finding F-2 recorded. N-003 now ready.

- **2026-11-27 — N-003 (work unit).** Q-7 answered at the equilibrium level. New
  `LeanTheory/Kernel/Homeostasis.lean` (ACR vacuous/nonvacuous/nontrivial, infinitesimal
  homeostasis, perfect adaptation, adaptation error, input families on rate constants; implication
  map) and `LeanTheory/Sanity/CRNHomeostasis.lean` (separating examples). Audit findings F-3
  (trivial ACR) and F-4 (empty input set) found and fixed with regression checks. Build clean, axiom
  audit passed for 6159 declarations. Stability contract still undefined.

- **2026-11-27 — N-016 deterministic (work unit).** New `LeanTheory/Theory/CRN/AntitheticFeedback.lean`
  (structural antithetic condition; integral action `w · f = k_μ − k_θ x_L`; set-point at every
  steady state; perfect adaptation for inputs not touching `μ, θ`) and
  `LeanTheory/Design/AntitheticMotif.lean` (motif with one-species plant, explicit steady state,
  perfect adaptation over all `γ > 0`; no actuation ⇒ no steady state; dilution breaks the
  set-point). Build clean, axiom audit passed for 6195 declarations. G-4 now active.

- **2026-11-27 — N-013 (work unit).** New `LeanTheory/Kernel/CME.lean` (propensities with falling
  factorials, jumps, generator, steps/reachability/closed sets, conservation, absorbing boundary,
  master equation, stationary distributions, generator stationarity), `LeanTheory/Sanity/CRNCME.lean`
  (Poisson stationary distribution of `∅ ⇌ A`, absorbing boundary of `F-acr` reached from every state,
  closed conservation level sets) and `LeanTheory/Theory/CRN/AntitheticCME.lean` (stochastic integral
  action and mean set-point; corollary for the motif). Findings F-5 (zero solves the stationary CME)
  and F-6 (missing docstrings) fixed. Build clean, axiom audit passed for 6260 declarations.

- **2026-11-27 — N-007 (work unit).** New `LeanTheory/Theory/Homeostasis/DeterminantFormula.lean`
  (Cramer solved form, homeostasis matrix, linearized equilibrium equation along a branch,
  `X_o' det J = −c adj(J)_{oi}`, infinitesimal homeostasis ⇔ `det H = 0`, CRN instantiation) and
  `LeanTheory/Sanity/DeterminantFormula.lean` (linear systems; cascade not homeostatic; incoherent
  feedforward loop homeostatic by cancellation). Build clean, axiom audit passed for 6313
  declarations. G-2(a) achieved conditionally on a differentiable branch.

- **2026-11-27 — N-011 (work unit).** Design decision: polynomial identities checked by `ring`
  at the use site. New `LeanTheory/Certificates/PolyCert.lean` (formats: nonnegative coefficients,
  cofactors, SOS, Positivstellensatz), `LeanTheory/Bridge/CRNCertificates.lean` (cofactor ⇒ ACR;
  positive combination ⇒ no positive steady state), `LeanTheory/Sanity/PolyCert.lean` (accepted and
  rejected fixture per format), oracle `scripts/oracles/crn_cofactor.py` with specs and two generated,
  Lean-checked certificates. Build clean, axiom audit passed for 6361 declarations. G-3 active.

- **2026-11-27 — N-014 (work unit).** New `LeanTheory/Theory/CRN/FosterLyapunov.lean` (drift
  predicate, stationary moment bound, drift certificate format 5) and
  `LeanTheory/Sanity/FosterLyapunov.lean` (`∅ ⇌ A`: exact generators of `n`, `n²`; linear and
  SOS-certified quadratic drifts; rejected drift; Poisson mean and generator stationarity; sharpness;
  second-moment envelope). Finding F-7 fixed. Build clean, axiom audit passed for 6383 declarations.

- **2026-11-27 — Finite-state CTMC layer (work unit, Q-8 / N-015).** New
  `LeanTheory/Theory/Markov/FiniteChain.lean` (rate and stochastic matrices, uniformization,
  closed sets, outside mass, absorption theorem with geometric decay),
  `LeanTheory/Theory/CRN/FiniteCME.lean` (generator matrix on a finite closed state set,
  uniformized CME chain, reachability ⇒ positive paths, CME absorption theorem, `πQ = 0` ⇒
  generator stationarity) and `LeanTheory/Sanity/CRNExtinction.lean` (toy ACR network: level sets
  closed, `(N, 0)` absorbing and reachable, extinction from every initial law). Build clean, axiom
  audit passed for 6457 declarations.

- **2026-11-27 — Stability contract (work unit, N-002/N-003).** `Kernel/MassAction.lean` refactored:
  local lemmas `sub_mem_stoichSubspace_of_local`, `isPos_of_local`, finite-horizon law
  `MassActionTrajectoryOn` (F-2 resolved; regression `Sanity/CRNBlowUp.lean`). New
  `Kernel/Stability.lean` (mass-action Jacobian with derivative proof, `IsHurwitz`,
  `isHurwitz_iff_det`, `IsHurwitzOn`, `IsLinearlyStable`, `HasRPALinear`),
  `Certificates/LyapunovCert.lean` (Lyapunov criterion, `LᵀDL` positivity, format 6) and
  `Sanity/CRNStability.lean` (accepted/rejected Hurwitz fixtures; `A ⇌ B` never Hurwitz but stable
  on its class — finding F-8; motif linearly stable at unit rates and `HasRPALinear` at `γ = 1`).
  Build clean, axiom audit passed for 6518 declarations.

- **2026-11-27 — Parametric motif stability (work unit).** New `LeanTheory/Certificates/RouthHurwitz.lean`
  (Routh–Hurwitz for cubics by an elementary real/imaginary-part argument; characteristic polynomial
  of 3×3 matrices; format 7) and `LeanTheory/Design/AntitheticStability.lean` (motif Jacobian;
  Hurwitz at every positive steady state for all positive parameters; `HasRPALinear` over all
  `γ > 0`). Rejected fixture `routh_boundary_root`. Build clean, axiom audit passed for 6528
  declarations.

- **2026-11-27 — Linearization principle (work unit).** New `LeanTheory/Theory/CRN/Linearization.lean`:
  coercivity and bounds of quadratic forms (compactness of the unit sphere), derivative of `eᵀPe`
  along curves, and `lyapunov_local_exp_stable` (Lyapunov certificate + differentiability at the
  equilibrium ⇒ local exponential stability, via a first-exit-time argument); real `LᵀDL`
  positivity; mass-action corollary; singular-Jacobian obstruction. Motif locally exponentially
  stable at unit rates. Build clean, axiom audit passed for 6554 declarations.

- **2026-11-27 — Family-wide motif stability (work unit).** Oracle `scripts/oracles/motif_lyapunov.py`
  (symbolic Lyapunov matrix, scaled to polynomial `P̃(γ)`, `LDLᵀ` pivots). In
  `Design/AntitheticStability.lean`: `motif_lyapunov_identity`, polynomial SOS identity
  `motif_quad_sos`, `motif_quad_pos`, `aifNet_locallyExpStable` (all `γ > 0`) and
  `aifNet_rpa_locallyExpStable` (perfect adaptation + uniqueness + local exponential stability).
  Build clean, axiom audit passed for 6568 declarations.

- **2026-11-27 — Converse Lyapunov, part 1 (work unit).** New `LeanTheory/Theory/CRN/ConverseLyapunov.lean`:
  Lyapunov operator, polynomial intertwining, `det q(A) ≠ 0` for disjoint spectra (factorization of
  the characteristic polynomial over `ℂ`), `lyapOp_injective` for Hurwitz `J`, and
  `exists_lyapunov_solution` (existence, uniqueness, symmetry, nonsingularity). Positive
  definiteness deferred (homotopy argument). Build clean, axiom audit passed for 6581 declarations.

- **2026-11-27 — Converse Lyapunov, part 2 (work unit).** New `LeanTheory/Theory/CRN/ConverseLyapunovPD.lean`:
  homotopy `(1−t)J − tI` stays Hurwitz; semidefinite-kernel lemma; Lyapunov operator as a
  continuous linear map on `ι → ι → ℝ` (affine in `t`, a unit for Hurwitz `J`); continuity of the
  solution via `NormedRing.inverse_continuousAt`; `converse_lyapunov`; `hurwitz_local_exp_stable`;
  mass-action corollary. Motif: nonlinear local stability for all positive parameters. Build clean,
  axiom audit passed for 6616 declarations.

- **2026-11-27 — Class-relative stability (work unit).** New `LeanTheory/Theory/CRN/ClassStability.lean`
  (rectangular complexification, `isHurwitz_restrict`, `class_local_exp_stable` via reduction to
  coordinates on `S`, mass-action Jacobian maps into `S`, `classLocallyExpStable_of_restrict`,
  `classLocallyExpStable`) and `LeanTheory/Sanity/CRNClassStability.lean` (`A ⇌ B`; toy ACR network
  stable within its classes). Build clean, axiom audit passed for 6641 declarations.

- **2026-11-27 — Source retrieval (Q-10, N-008).** Shinar–Feinberg 2010 and its SOM are paywalled
  (HTTP 403). The EnvZ/OmpR network was transcribed verbatim from the open LaTeX source of
  Cappelletti–Gupta–Khammash (arXiv:1910.05531v1), which attributes it to Shinar–Feinberg 2010
  and Shinar et al. 2007; a discrepancy in that source (`ℓ = 2` vs `ℓ = 3`) is recorded. The
  cofactor oracle reproduced the source's ACR value (`35/198` at sample rates) and Lean checked the
  certificate (`Generated/EnvZOmpRGen.lean`). The oracle emitter now wraps long lines.

- **2026-11-27 — N-008 (work unit).** New `LeanTheory/Design/EnvZOmpR.lean`: network, ODE,
  general-rate ACR via a constant-cofactor polynomial identity (symbolic oracle), explicit positive
  steady states, nontrivial ACR, linkage classes (3), rank (6, via independence + conservation-law
  kernel) and deficiency (1). Build clean, axiom audit passed for 6688 declarations.

- **2026-11-27 — Primary source (Q-10).** The user supplied Shinar–Feinberg 2010 (institutional access,
  `iisc-sources/`, added to `.gitignore`). Verified: N-008's network is Fig. 2D; theorem statement
  recorded verbatim; Fig. 2B and Fig. 3 networks transcribed into the notes.

- **2026-11-27 — EnvZ class stability (work unit).** New `LeanTheory/Design/EnvZStability.lean`:
  Jacobian at the unit-rate steady state, coordinates on `S`, integer restricted Jacobian, rounded
  integer Lyapunov certificate with exact `LDLᵀ` factors, `envz_classStable_unit`. Build clean
  (≈ 4.5 min for this module), axiom audit passed for 6747 declarations.

- **2026-11-27 — Fig. 2B and IDHKP–IDH (work unit, N-008).** New
  `LeanTheory/Design/EnvZOmpRATP.lean` (Shinar–Feinberg Fig. 2B, ATP cofactor) and
  `LeanTheory/Design/IDHKP.lean` (Fig. 3): networks, ODEs, general-rate ACR values via
  constant-cofactor identities (`atp_steady_Yp`, `idh_steady_I`), explicit positive steady-state
  families, nontrivial ACR, `ℓ`, `s` and `δ = 1` matching the source. Build clean, axiom audit
  passed.

- **2026-11-27 — Website and slides.** `docs/index.html` (project site with an interactive
  explorer of the formalized networks), `docs/Homeostasis.html` (reveal.js deck), `docs/crn-sim.js`
  (in-browser RK4 integration of the kernel's mass-action field and Gillespie runs of the CME).
  The template's page moved to `docs/LeanTheory.html`. Site and slides are updated with each stage.

- **2026-11-27 — IDHKP–IDH class stability (work unit, N-008).** New
  `LeanTheory/Design/IDHKPStability.lean`: for all positive rates and every positive steady
  state, local exponential stability within the compatibility class (`idh_classStable`), via a
  symbolic Routh–Hurwitz certificate (`idhR_isHurwitz`). Fast Jacobian via per-reaction tables
  (≈ 7 s). Build clean, axiom audit passed for 6824 declarations.

- **2026-11-27 — Fig. 2B class stability (work unit, N-008).** New
  `LeanTheory/Design/EnvZOmpRATPStability.lean`: Jacobian for all rates and states via
  per-reaction tables, `atp_classStable_unit` via an integer Lyapunov certificate with exact `LDLᵀ`
  factors. Parametric version recorded as Q-11 with numerical evidence. Site and slides reframed
  around the research program (goals, open questions) at the user's request. Build clean, axiom
  audit passed for 6876 declarations.

- **2026-11-27 — 5 × 5 Routh–Hurwitz (work unit, N-011, N-008, Q-11).** New
  `LeanTheory/Certificates/RouthHurwitz5.lean` (format 8: Schwarz-form proof, Hurwitz-determinant
  form, matrix form, accepted/rejected fixtures). Applied in `Design/EnvZOmpRATPStability`:
  `atp_classStable_unit_all`, every positive steady state at unit rates. Build clean, axiom audit
  passed for 6991 declarations.

- **2026-11-27 — 6 × 6 Routh–Hurwitz and Fig. 2D (work unit, N-011, N-008, Q-11).** New
  `Certificates/RouthHurwitz6.lean` (degree-6 Schwarz form, Hurwitz determinants, matrix form,
  fixtures) and `Design/EnvZStabilityAll.lean` (`envz_jacobian` for all rates;
  `envz_classStable_unit_all`: every unit-rate steady state of Fig. 2D is class-stable). Build
  clean, axiom audit passed for 7194 declarations.

- **2026-11-27 — Phosphatase variant (work unit, N-008, N-006).** New
  `Design/EnvZOmpRPhosphatase.lean`: the source's variant with a separate phosphatase has
  deficiency one but no ACR in Yp for all positive rates (`phos_not_hasACR`), every Yp value
  attained (`phos_Yp_surjective`). Simulation added to the site and slides. Build clean, axiom
  audit passed for 7222 declarations.

- **2026-11-27 — Shinar–Feinberg theorem (work unit, N-006, G-2(b)).** New
  `Theory/CRN/ShinarFeinberg.lean`: Laplacian factorization of the field, kernel of the
  Laplacian vanishes on nonterminal complexes, `dim(Im ∂ ∩ ker Y) ≤ δ`, and
  `hasACR_of_deficiency_one` for all positive rates; `Design/ShinarFeinbergApplications.lean`
  reproves ACR for Figs. 2B, 2D and 3 from the theorem. Build clean, axiom audit passed for 7249
  declarations.

- **2026-11-27 — Deficiency Zero Theorem (work unit, N-005, G-2(c)).** New
  `Theory/CRN/DeficiencyZero.lean` (parts (i)–(iv): no positive steady state without weak
  reversibility, complex balance, uniqueness per class via Horn–Jackson, linear stability on `S`
  and local exponential stability in the class; general `exists_coordinates`) and
  `Sanity/CRNDeficiencyZero.lean`. Existence (Birch) open. Two deficiency slides added to the
  deck (user-supplied). Build clean, axiom audit passed for 7301 declarations.

- **2026-11-27 — Birch's theorem (work unit, N-005).** New `Theory/CRN/Birch.lean`: Birch via
  the dual convex problem on `S^⊥`; complex balance spreads along `ln x* + S^⊥`; existence and
  uniqueness of a positive steady state in every positive class for complex-balanced systems and
  for deficiency zero given one steady state. Build clean, axiom audit passed for 7320
  declarations.

- **2026-11-27 — Horn's theorem; the Deficiency Zero Theorem completed (work unit, N-005).** New
  `Theory/CRN/Horn.lean`: positive kernel vector of the Laplacian for weakly reversible networks
  (sign constancy on linkage classes + non-injectivity on each class), the log equation at
  `δ = 0` via `dim(ker Y ∩ ker(class sums)) ≤ δ`, a positive complex-balanced state, and
  `deficiencyZeroTheorem`. Build clean, axiom audit passed for 7340 declarations.

- **2026-11-27 — ACR beyond deficiency one (work unit, N-019, Q-1).** New
  `Theory/CRN/Union.lean` (union of networks; field and stoichiometric subspace; steady states
  split under `S₀ ⊓ S₁ = ⊥`; ACR inherited; deficiencies add) and `Sanity/CRNUnion.lean` (a coupled
  deficiency-two network with nontrivial ACR). Build clean, axiom audit passed for 7385
  declarations.

- **2026-11-28 — Linkage-class form of Shinar–Feinberg (work unit, N-019, Q-1).** New
  `Theory/CRN/LinkageClassACR.lean`: masked Laplacian on a part `P`, part stoichiometry,
  part-deficiency count via spanning-forest generators, `hasACR_of_partDeficiency`, Shinar–Feinberg
  recovered; applied directly to the δ = 2 example. Build clean, axiom audit passed for 7409
  declarations.

- **2026-11-28 — Persistence via siphons (work unit, N-012).** New
  `Theory/CRN/Persistence.lean` (siphons, invariant faces, Angeli–De Leenheer–Sontag without
  ω-limit invariance, siphon criterion ⇒ ω-limit positivity and uniform persistence, boundedness
  from positive conservation laws) and `Sanity/CRNPersistence.lean` (`A ⇌ B` persistent; toy ACR
  siphon `{B}` uncovered). Build clean, axiom audit passed for 7439 declarations.

- **2026-11-28 — Siphon certificates (work unit, N-012, N-011, N-010, N-008).** New
  `Certificates/SiphonCert.lean` (format 9, soundness, persistence corollary),
  `Design/FutileCycle.lean` (one-site futile cycle persistent for all rates, generated
  certificate), `Design/ACRBoundary.lean` (uncovered siphons, boundary steady states and total
  thresholds for Figs. 2B, 2D, 3), oracle `scripts/oracles/siphon_cert.py`. Build clean, axiom
  audit passed for 7479 declarations.

- **2026-11-28 — Two-site phosphorylation (work unit, N-010, Q-2).** New
  `Design/TwoSitePhosphorylation.lean`: network, field, exact rational multistationarity witness
  (`two_multistationary`), persistence via a generated siphon certificate (`two_persistent`),
  deficiency 2. Build clean, axiom audit passed for 7518 declarations.

- **2026-11-28 — Bistability of two-site phosphorylation (work unit, N-010, Q-2).** New
  `Design/TwoSiteBistability.lean`: Jacobian, coordinates (the stoichiometric subspace is the
  kernel of the totals), both rational witness states locally exponentially stable within the
  class (degree-6 Routh–Hurwitz on exact matrices), a symmetric middle steady state
  `s* = (3 + √297)/18` in the same class with a positive real eigenvalue (IVT on the
  characteristic polynomial; every symmetric state with `s > 1` is unstable), `two_bistable`.
  Build clean, axiom audit passed for 7609 declarations.

- **2026-11-28 — Exact steady-state count (work unit, N-010, Q-2).** In
  `Design/TwoSiteBistability.lean`: `two_class_cases` (the enzyme-total difference factors as
  `(E − F)(F − S₀E)`), `two_class_steady` (exactly three positive steady states in the class),
  `two_class_trichotomy` (each is stable or the unstable middle state). Build clean, axiom audit
  passed for 7613 declarations.

- **2026-11-28 — Certified monostable region (work unit, N-010, Q-2).** New
  `Design/TwoSiteMonostable.lean`: at the witness rates, every class with `E_tot = F_tot = c`,
  `S_tot = σ` is classified — exactly one positive steady state for `σ ≤ 3 + 3c/2`, locally
  exponentially stable in its class for `σ < 3 + 3c/2` (symmetric branch Hurwitz for `s < 1`, Hurwitz
  determinants with positive coefficients); exactly three for `σ > 3 + 3c/2`, the symmetric one
  unstable. Oracle: general-rate Jacobian condition `K₁a₂b₁ ≥ K₂a₁b₂`, `K₁(a₂ + b₁) ≥ K₂(a₁ + b₂)`;
  the sign-vector injectivity test fails (barrier). Build clean, axiom audit passed for 7888
  declarations.

- **2026-11-28 — Outer-state stability (work unit, N-010, Q-2).** New
  `Design/TwoSiteOuterStability.lean`: on the slice `E_tot = F_tot = c` beyond the threshold the two
  asymmetric states are locally exponentially stable within their class for all `(c, σ)`
  (`r`-scaled restricted Jacobian `twoSB`, degree-6 Routh–Hurwitz with positive-coefficient Hurwitz
  determinants, `isHurwitz_of_smul`); `two_slice_bistable`. Build clean, axiom audit passed for
  8147 declarations.

- **2026-11-28 — Unequal enzyme totals (work unit, N-010, Q-2).** New
  `Design/TwoSiteUnequal.lean`: reduction of steady states to a quartic in `r = E/F` (feasibility
  relation, cofactor identity), uniqueness of the feasible root when `F_tot ≥ 2E_tot` via a cross
  certificate `H` (175 positive coefficients after substitution), existence by the IVT, and the
  kinase–phosphatase symmetry; `two_totals_existsUnique`. Build clean, axiom audit passed for 8286
  declarations.

- **2026-11-28 — The enzyme ratio 2 is sharp (work unit, N-010, Q-2).** New
  `Design/TwoSiteRatio.lean`: feasible roots of the quartic give steady states
  (`twoStateOf_totals`); for `E_tot < F_tot < 2E_tot`, `Q(ρ₁) > 0` and a negative value past `ρ₁`
  give three steady states (IVT with a Cauchy bound), for all large `S_tot` and monotonically in
  `S_tot`; `two_monostable_iff`: monostable for every substrate total iff one enzyme total is at
  least twice the other. Build clean, axiom audit passed for 8304 declarations.

- **2026-11-28 — At most three steady states (work unit, N-010, Q-2).** New
  `Design/TwoSiteCount.lean`: a quartic has at most four roots (`quartic_five_roots`, via Mathlib
  polynomial roots); states with equal ratio `E/F` coincide when `E_tot ≠ F_tot`; the quartic's
  root in the infeasible gap gives the fifth root; `two_totals_atMostThree` for all totals and
  `two_totals_exactly_three` beyond the threshold. Build clean, axiom audit passed for 8311
  declarations.

- **2026-11-28 — Stability for unequal totals (work unit, N-010, Q-2).** New
  `Design/TwoSiteStability.lean`: restricted Jacobian at every steady state in coordinates
  `(S₀, r, F)`; Hurwitz determinants with positive coefficients (up to 1054 terms, split into
  parts), constant coefficient `144F²K`; `K > 0` ⇒ local exponential stability in the class
  (`two_totals_classStable_of_K`); `K > 0` in the monostable region (`two_totals_classStable`).
  Build clean, axiom audit passed for 9347 declarations.

- **2026-11-28 — Instability when `K ≤ 0` (work unit, N-010, Q-2).** New
  `Design/TwoSiteInstability.lean`: real characteristic polynomial of `twoRS`, IVT on `[0, 1 − a₆]`
  (`twoRS_not_isHurwitz`), `twoRS_isHurwitz_iff`, `two_totals_isHurwitz_iff`: at every positive
  steady state the restricted Jacobian is Hurwitz iff `K > 0`. Build clean, axiom audit passed for
  9351 declarations.

- **2026-11-28 — Middle state unstable (work unit, N-010, Q-2).** New
  `Design/TwoSiteMiddle.lean`: slope identity `G·K = (r + 1)·Q′`, Vieta for a quartic with four
  distinct roots (via Mathlib's vanishing-polynomial lemma), root positions from the sign of
  `Q(E_tot/F_tot)`; `two_totals_middle_unstable` (and the mirror `'` by the swap): in a class with
  three steady states ordered by `E/F`, outer stable, middle unstable. Build clean, axiom audit
  passed for 9368 declarations.

- **2026-11-29 — Below the threshold (work unit, N-010, Q-2).** New
  `Design/TwoSiteBelow.lean`: for comparable unequal totals, at most one feasible root below
  `E_tot/F_tot` (139-term certificate) and none past `ρ₁` for `S_tot ≤ 3 + 3E_tot/2` (26-term
  certificate); `two_totals_monostable_small`: exactly one steady state whenever
  `S_tot ≤ 3 + (3/2)·min(E_tot, F_tot)`, for all enzyme totals. Build clean, axiom audit passed for
  9493 declarations.

- **2026-12-01 — Q-11 investigation (N-008).** Flux-cone parametrization of all steady states at all
  rates; exact symbolic Liénard–Chipart data: ATP `Δ₄` 211 335 positive terms (stable for all rates,
  not compiled), ADP `Δ₅` 17 756 325 terms with 48 negative. Cheap certificate routes (diagonal
  dominance, diagonal stability of `Z·diag(v)·Yᵀ`) fail numerically. No Lean change.

- **2026-12-02 — Q-11 piecewise `Δ₄` certificate assessed (N-008).** No factor of `Δ₄`; 3 418
  `h`-groups. Kernel throughput measured at about 4·10³ steps/s and 4 KB/step, so a piecewise kernel
  check of the 2B `Δ₄` would take tens of hours. A Lyapunov matrix `diag(c·h)` and second-compound
  diagonal dominance both fail numerically. No Lean change.

## 12. Implementation and workstation log

‹Technical notes: certificate formats, build time and memory, refactors and workstation runs. Keep
these distinct from mathematical evidence. See `workstation/REVIEWED.md`.›

### Global convergence formalization, 21 December 2026

[Note 180](reasoning/2026-12-19-global-convergence/180_rare_phase.md)
equation (3) is checked in LeanTheory.Design.EnvZPhase. Theorems
LeanTheory.CRN.Design.Phase.frequency and dissipation cover all real
frequencies and include zero inverse release rate. The module builds
and both axiom checks give only the three standard foundations.
Next derive the averaged inequality from skew symmetry, then address
perturbation, compactness and nonlinear estimates. Earlier informal
global results, including notes 175–179, also require Lean proofs.

LeanTheory.Design.EnvZAverage builds. Phase.projected checks the
exact averaged estimate on a finite signal span, with only the standard
axioms. The ambient derivative is assumed linear and skew on this span.
Outstanding steps include construction on invariant measures and errors
in the four linear rows.

LeanTheory.Design.EnvZResidual and LeanTheory.Design.EnvZPerturbation
build. Phase.perturbation and Phase.recover use only standard axioms.
The uniform relative residual estimate for note 180 (1) is proved on
finite signal spans. Still needed are the skew derivative on invariant
averages, identification of residuals and coefficient bounds, the limit
argument, fixed-input branch estimate (2), and nonlinear estimates.

LeanTheory.Design.EnvZInvariant builds. Phase.invariant_span and
Phase.observable_bound use only standard axioms. The latter proves
note 180 (1) for continuous signals on a compact measured space from
pointwise derivative and relative error hypotheses. Verify the residuals
for the actual EnvZ equations next. Existence of the invariant measure
and convergence to the limiting configuration are separate tasks.

LeanTheory.Design.EnvZTangent builds. Phase.nearby_estimate checks
the coefficient neighborhood step of (1) with standard axioms. The
bridge to the mass-action field and proof of entry into the neighborhood
are separate.

LeanTheory.Design.EnvZFlow builds. Phase.flow_estimate (standard axioms)
derives (1) from the full balanced eight-species field on prescribed totals
in a coefficient neighborhood, using Phase.velocity_tangent and
Phase.signal_derivatives. Remaining steps include entry into this
neighborhood, invariant measure existence and nonlinear estimates.

LeanTheory.Theory.Stability.FlowMeasure and LeanTheory.Design.EnvZStationary
build. LeanTheory.FlowMeasure.invariant_probability and Phase.strict_flow
use only standard axioms. This includes invariant probability existence and
positive input energy without a steady state. Still open in Lean are
the construction and localization of the compact flow and the upper bound
contradicting (1).

LeanTheory.Design.EnvZLog builds. Phase.removal_identity, capped_lipschitz
and capped_sign have standard axioms only. This covers note 180 equation
(5), the global finite difference bound used in (6), and the discarded
tail sign. It does not yet establish (2), (4) or (6).

LeanTheory.Design.EnvZEnergy builds. Phase.weighted_flow has only standard
axioms. It replaces both differentiations in (4) with a single weighted
inequality, also controlling a'/(ka). Deduction of uniform constants from
the grouped estimates, (2) and (6) remains to be checked.

### Verification checkpoint after the weighted inequality

The full LeanTheory build and scripts/check_axioms.lean passed for
10,164 project declarations on 21 December 2026. The audit includes
explicit entry points for the new frequency, invariant flow, stationary
and energy theorems. The remaining proof obligations for note 180 are

1. Derive uniform constants in (4) from Phase.weighted_flow and
   Phase.flow_estimate, using the two velocity conservation laws.
2. Establish (2) for the stationary branch, including uniform Lipschitz
   bounds. Check the integration by parts for functions of X and the
   L² estimate (6) using Phase.capped_lipschitz.
3. Combine the small upper bound from Phase.removal_identity and
   Phase.capped_sign with Phase.strict_flow.
4. Construct and localize the compact limiting flows, and formalize
   the earlier regimes used to reach the remaining corner. The full
   global objective also includes the parameter ranges beyond note 180.

Phase.secant_uniform, pool_tracking and cap_tracking build with standard
axioms in EnvZSecant and EnvZTracking. The end of note 180 records
the replacement for the stationary-branch construction. Pointwise
tracking bounds now hold before integrating. The Lipschitz integration
step and uniform estimates from the energy inequalities remain.

Phase.tracked_pairing and Phase.nonlinear in EnvZPairing and EnvZUpper
check invariant integration of the Lipschitz approximants and the split
caps estimate for note 180. Next control the majorant by the five signal
energies and the weighted derivative cost.

### Compact-flow exclusion checked in Lean

Phase.compact_exclusion in LeanTheory.Design.EnvZExclusion builds with
standard axioms. This supersedes the remaining upper-bound and stationary
branch tasks above. The full lower and upper estimates from the localized
eight-species compact flow are now verified. Next prove localization,
construct the compact flow from failure of convergence, and check the
preceding regimes in the global argument. See the last section of note 180.

### Limit trajectories and steady accumulation

LeanTheory.LimitPaths.forward and Phase.steady_cluster (EnvZCluster)
derive steady accumulation from a single nonnegative forward trajectory
on prescribed totals with its tail in the coefficient neighborhood and
X near a positive limit. The complete library builds and scripts/check_axioms.lean
passes for 10,283 declarations. Remaining steps include excluding excursions
from a steady accumulation point, localization, and the other regimes.

### Finite-interval phase estimate

SkewCompression.compress and Phase.window_margin (EnvZWindow) prove
the five-signal estimate with explicit quadratic endpoint corrections
under a Gram boundary identity. Next instantiate the identity on
trajectories and control the storage, logarithm and tracking boundary
terms in the nonlinear estimate. See note 180.

Phase.window_bound gives the integrated estimate with small pointwise
residuals and the physical output correction under the L² boundary
identity. The complete build and axiom audit pass (10,303 declarations).

### Physical windows and nonlinear traces

EnvZOccupation proves Phase.occupation_estimate for single paths on
prescribed totals. EnvZBoundary verifies both nonlinear balances with
exact endpoint terms. EnvZTracePairing proves Phase.tracked_window
with a uniform endpoint cost. The build and axiom audit pass for 10,321
declarations. Next combine these estimates as in EnvZUpper and EnvZBudget,
then prove decay of the velocities and convergence. See note 180.

### Uniform integrated velocity bound

EnvZWindowUpper proves Phase.window_energy on physical windows in
the rare-capture neighborhood with a release cap. The build and
axiom audit pass for 10,327 declarations. Next justify eventual
bounds, velocity decay and convergence for a forward trajectory.

### Rare-capture convergence

Phase.rare_convergence in EnvZConvergence proves convergence to the unique
positive equilibrium for a single nonnegative trajectory on prescribed
totals eventually remaining in the limiting coefficient neighborhood
with X near X₀>0, including m=0. LimitDecay and EnvZTail establish the
compactness and decay steps. Full build and axiom audit pass for 10,342
declarations. Next prove entry from rate and total conditions, and address
the remaining regimes. See note 180.

### Sensor response for measured pools

EnvZSensorDisk checks the scalar passage and sector inequalities
in note 175, including the gain 1.011. The full build and axiom audit
pass for 10,358 declarations. Next verify the return formulas and
resolvent column bound, then close the feedback estimates in 175–176.

### Two-input frequency estimate

EnvZReturn, EnvZColumn, EnvZSensorGain and EnvZSensorInputs verify the
two simultaneous frequency gains and the exact physical deviation
equations of note 175. The static projection handles m=ω=0 explicitly.
The full build and axiom audit pass for 10,509 declarations. Next
lift the estimate to integrated signals and close the substrate loop.

### Finite-window gain in the measured-pool argument

Sensor.physical_gain in EnvZSensorWindow now proves the integrated
two-input bound with any gain c>1.011 and an additive constant uniform
in duration, including m=0. The complete build and axiom audit pass
for 10,548 declarations. Next formalize the scalar pool identity and
bounds in note 175 and the feedback estimates in notes 175–176.

### Measured free-pool displacement

Sensor.measured_pools verifies the two displacement bounds at every
cluster point under R≥30E, 20–30% total phosphorylation and α≤6/5.
The proof includes the Poisson potential, a closed boundary barrier
and the extrema on complete limiting trajectories. Full build and
axiom audit pass for 10,606 declarations. Remaining work includes
the finite-window substrate feedback bound and numerical closure.

### Time-domain substrate feedback

LeanTheory.SharedInput.feedback and Sensor.physical_feedback prove
the joint input estimate of note 176 on finite intervals, including
the occupancy correction. Full build and axiom audit pass for 10,652
declarations. Next assemble the centered sensor form bounds and prove
the scalar numerical closure and convergence.

### Global convergence under the scalar sensor test

Sensor.gain_convergence in EnvZGainConvergence proves convergence
for all nonnegative prescribed-total forward solutions with the
closed boundary exception under a strict scalar gain test, without
a tail assumption. EnvZCentered and EnvZSmallGain assemble the
estimates. Build and axiom audit pass for 10,671 declarations.
Next check that the abundance and kinetic tradeoff in 176 imply the test.

### Prescribed-total convergence under the competition tradeoff

EnvZMeasured proves Sensor.measured_convergence for the inequalities
in 176, including zero dilution and its stationary exception. The exact
polynomial certificates are in EnvZTradeoff. Both pass the axiom audit.
The next extension is to remove the prescribed-total condition at
positive dilution. The two totals relax exponentially to their targets.

### Relaxation and the two limit sets

EnvZRelaxation proves exponential relaxation, compactness, and
Sensor.measured_return from arbitrary initial totals at positive
dilution. Every limit point lies on an entire orbit in the limit set
which converges to the equilibrium forward and has it as a backward
cluster point. The topological step, Sensor.past_return, applies to
any continuous finite-dimensional field on a compact set with forward
attraction. Next retain endpoint dependence in the energy estimate
to exclude a nonconstant excursion. Audit passes for 10,690 declarations.

### Full global convergence under the measured tradeoff

Sensor.measured_global and Sensor.gain_relaxed include every nonnegative
forward solution at positive dilution, with arbitrary initial totals.
See 176 for the topological argument and continuous endpoint estimate.
The audit passes for 10,695 declarations. The zero-dilution assumptions
are unchanged. Existence from every initial datum and convergence outside
the sufficient tests are separate questions.

### Initial-value version

Forward.nonnegative and Forward.continuation yield Sensor.initial_value
without the gain test. Sensor.measured_initial proves existence, forward
uniqueness, nonnegativity and convergence from a prescribed starting state.
The audit passes for 10,704 declarations.

### Global asymptotic stability under the measured inequalities

Sensor.measured_uniform and measured_stable in EnvZUniform add uniform
attraction on compact subsets of the basin and Lyapunov stability.
FamilyLimit and gain_core treat compact invariant sets, see 176.
Build and axiom audit pass for 10,717 declarations. Unrestricted rates
and totals outside the sufficient hypotheses remain open.

EnvZComparisons formalizes the conditional half-life and competition
comparisons in 176. The build and axiom audit pass for 10,721 declarations.

### Turnover tests without a direct growth comparison

EnvZEdgeGain removes the dilution penalty on the physical association
input. EnvZTurnover and the sharper range of L give two additional
criteria in 181, one independent of the ADP capture rate. The entire
global asymptotic stability theorem accepts these. Build and axiom
audit passed for 10,738 declarations.

EnvZTurnoverExample proves unbounded_competition at fixed growth, totals
and equilibrium phosphorylation. The full build and audit passed for
10,769 declarations. The additional tests still use an upper bound
on transfer turnover relative to removal, or the older growth test.
