# 195. Exponential relaxation when both free regulator pools are abundant

This closes the feedback step in [194](194_tents.md). Fix positive
kinetics, dilution m, totals E,R and a positive equilibrium. Take the
potential l of note 175, with rate λ. Define

    B = (2 + l.a + max(0,(O+λ)/K−1)) E,
    T = log((R+B)/B)/m,    K=N+O.

If min(r*,y*) ≥ 1024 B, all nonnegative starts converge, with
Lyapunov stability and uniform attraction on compact sets. For starts
with the prescribed totals, after elapsed time t ≥ T we have

    ‖x(t)−x*‖∞ ≤ 2 B U exp(−(m/256)(t−T)).

U can be chosen as the maximum of 1 and E/cap(S) over nontrivial cuts
of the six sensor states, cap(S)=F(w(S))/(64E) in notation 194.
A sufficient test replaces B in the hypothesis by
(2+α+ν/K)E with α=CF/(B₀(D+F)), B₀ the rate indexed 1,
ν=CFJ/((C+D+F)J+CF). This test ensures existence of the potential.
The gain here is a quantitative time guarantee independent of initial
sensor partition. U depends on equilibrium composition. The required
free pools are far larger than a total regulator to sensor ratio of 30
allows, so this does not establish a relaxation time at that ratio.

## Lean proof

All files are in LeanTheory/Design, namespace Critical.Tent.

* EnvZTentDecay. Controlled means d(S) ≤ D cap(S) on every cut.
  Singletons and complements yield |dᵢ| ≤ D wᵢ. At equality for a
  proper cut, note 194 gives a separating slope with margin D/128
  on both sides. If both exposures are at most D/256 in relative
  units, the residual reaction fluxes point inward. The reset to
  free EnvZ across the cut contributes at most
  −m(D/128) min(w(S),E−w(S)) ≤ −m d(S)/128.
* EnvZTentPotential. Write z=ΔW, W=y−L and M=L+c+h.
  Both |ΔL| and |ΔM| are bounded by B and, under Controlled, by BD.
  For the second bound compare the nonnegative sensor vectors d+Dw
  and Dw. When |z| dominates these two changes, zz' ≤ −m z².
  In the tube Controlled and |z| ≤ BD, once |z| ≤ B, both free
  regulator displacements are bounded by 2B min(1,D). The sensor
  binding factors are at most 1+D times equilibrium, giving the
  required exposure bounds.
* EnvZTentEnvelope and EnvZTentPath. A finite maximum argument
  handles ties and identically zero cuts. After entry, the tube
  contracts exponentially at rate m/256.
* EnvZTentGlobal. Initially |z| ≤ R+B, giving entry by T. Theorems
  exponential, tent_global and abundant_global give the stated results.
  Applying the path estimate arbitrarily far back on a complete
  compact trajectory forces a singleton. The existing compactness
  theorem then covers off-class starts without a quantitative rate.
