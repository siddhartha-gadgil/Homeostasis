# 205. Residence times replace the nucleotide competition bound

## Theorem

Assume positive rates, m≥0, E>0, a positive equilibrium with the
prescribed totals, R≥35E and f=(y*+h*)/R in [1/5,3/10]. Keep the
notation of [204](204_allocation.md) and put

    K=N+O,   H=k fR,   T=1/ν=(C+D+F)/(CF)+1/J,
    W(r)=(J+I)/(J b r),   Wlo=W((1−f)R),   Whi=W((1−f)R−E),
    P=HO/(AK),   S=(K+H)/(AK).

Choose nonnegative G and c with 1≤2/α+c. Assume

    m(fR+E)/E ≤ N   or   1 ≤ N(T+Wlo)+K G,
    c(S+P Whi) + P T + G ≤ 2T.

Then the equilibrium is globally asymptotically stable with uniform
attraction on compact sets of admissible starts.
See [cycle_global and capture_independent](../../../LeanTheory/Design/EnvZCycleGlobal.lean).

In particular take c=1 and the second exit inequality. Both tests are
independent of ADP capture B and growth m. Neither needs the free pools
or sensor occupancy. T represents the time cost of phosphorylation and
transfer in the ideal limit of immediate substrate capture, W adds
waiting for OmpR with retries. S is the time scale of the ADP branch
including reversible sequestration at substrate fR, P is dimensionless.
ADP release A still enters, and the phosphorylation interval remains
an equilibrium hypothesis. This does not assert that changing B leaves
the output unchanged. In the other direction c=0 and G=0 recover the
load case of 203 when α≤2, using P≤2 if required by this numerical test.
The previous tests stand independently.

## Proof

Write H₀=ky*, S₀,P₀ for the corresponding values and W₀=W(r*).
Then H₀≤H, Wlo≤W₀≤Whi and S₀,P₀ satisfy the same test with W₀.
The time comparison implies P₀≤2. If α≤2, existence of the potential
follows from y*≥6E. Otherwise P₀≤α gives the required sign directly.
With β=1/α, a₀=l.a and λ=l.rate the equations give

    1+l.p−λ/J=λW₀,   λ(T+W₀)+βa₀=1,   a₀=P₀+λS₀.

Thus λ(T+W₀)≤1. Either exit test implies e=max(0,(λ−N)/K)≤λG.
Multiply a₀+e+2λW₀ by D₀=T+W₀+βS₀, using

    a₀ D₀=P₀(T+W₀)+S₀,   λ D₀=1−βP₀.

After subtracting 2D₀ the result is bounded above by

    (1−2β)(S₀+P₀W₀) + P₀T + (1−βP₀)G − 2T ≤ 0.

See [accounting and time_bound](../../../LeanTheory/Design/EnvZCycleBalance.lean).
Apply [share_of_width](../../../LeanTheory/Design/EnvZShareBudget.lean)
and [share_global](../../../LeanTheory/Design/EnvZShareGlobal.lean) as in 204.

## An entire interval at fixed totals

Set E=m=1, R=35 and

    rates=(10,B,116,1,376/15,160/11,1,14,22/7,20,1),   0<B≤6.

Here Bα≥100. All other rates and both totals remain fixed. The proof
uses no phosphorylation hypothesis on this family. Indeed
14c*=y*+2h*, (376/15)t*=15c*+p*, z*=7t*/30 for free sensor z*.
The enzyme total gives y*+h*≤8.1. If y*+h*<7 then r*≥27,
h*≤a*, 11a*+h*≤6z* and 27p*≤1.1c*. Together with the three balances
these imply the enzyme total is less than one. Thus y*+h*≥7.
The numerical inequalities hold throughout with c=1, G=0.
At B=6 the α≤2, turnover, removal, stock, fastCycle and variable-weight
return tests fail. See capture_range, capture_test, fixed_family and
capture_separation in [EnvZCycleFamily](../../../LeanTheory/Design/EnvZCycleFamily.lean).
This is a synthetic witness. The theorem excludes B=0 and does not
supply a uniform convergence time over the parameter interval.
