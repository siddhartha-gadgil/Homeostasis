# 498. Slow autophosphorylation without low ATP occupancy

**Theorem** ([low_flux](lean/NetSlowCoreBoundaryWindowLowInputBranch.lean)).
Fix positive totals E,R and the eight positive rates other than
ATP capture C, ATP dissociation D and autophosphorylation F.
There are q,ρ > 0 such that for every positive C,D,F with

    Q = CF/(D+F) ≤ q,    min(C,F)/(D+F) ≤ ρ

and every dilution m ≥ 0 the positive equilibrium is globally
asymptotically stable. Attraction is uniform on compact sets of
admissible starts at fixed parameters. At positive growth all
nonnegative starts qualify. At zero growth fix the totals and
exclude the absorbing corner.

**Corollary** ([slow_phosphorylation](lean/NetSlowCoreBoundaryWindowLowInputBranch.lean)).
For arbitrary positive fixed remaining rates, sufficiently small
positive F suffices at all dilution rates. The same theorem contains
slow ATP capture and fast ATP dissociation from 497. In the F limit
ATP-bound EnvZ can remain abundant. Slowing autophosphorylation
reduces phosphate delivery even in this case. Q measures the
phosphorylation flux per unit free EnvZ at zero-growth equilibrium.

**Prescribed output** ([prescribed_flux](lean/NetSlowCoreBoundaryWindowLowInputBranch.lean)).
For any closed interval inside (0,R), one pair q,ρ works throughout
it when K = AQ(N+O)/(BOy) for target y. This sets the undiluted
output and permits any positive sensor total. The more general
branch_cutoff allows arbitrary bounded positive K with Y under a
fixed ceiling below R. Neither uniform relaxation times nor a
measured kinetic regime are implied.

## Proof changes from 497

The [balance identity](lean/NetSlowCoreBoundaryWindowLowInputRow.lean)
has ATP coefficient 0 ≤ g ≤ F/(D+F), since its growing coefficient
is bounded by γ = F/(D+F+m). At the ATP deviation peak,
(D+F)T ≤ CM and T ≤ M. Hence gT ≤ min(C,F)M/(D+F).
Likewise (1−τ)t ≤ min(C,F)E/(D+F) in the [store](lean/NetSlowCoreBoundaryWindowLowInputStock.lean).
These estimates replace the two former requirements on C/(D+F).
The remaining small flux bounds still concern Q.

To finish, let Z be the maximum of |Δ(a+h)|. The [coupled peak argument](lean/NetSlowCoreBoundaryWindowLowInputRigid.lean)
uses sensor conservation in the ATP row at an absolute peak, giving

    (C+D+F+m)T ≤ C(Z+2ηM).

The peak of Δ(a+h) gives

    (A+B+m)Z ≤ AH + B(T+2ηM).

Thus AZ ≤ AH + 4BηM. Choose 100ηB ≤ A when selecting η.
Then H ≤ M/20 gives Z ≤ M/10, T ≤ M/8 and |Δa| ≤ M/5.
Conservation bounds all deviations by M/2. The resulting
[smallness conditions](lean/NetSlowCoreBoundaryWindowLowInputLimit.lean)
are uniform over the indicated C,D,F.
