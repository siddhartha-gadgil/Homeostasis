# 198. Global stability with small ADP occupancy

This closes the argument of [197](197_stock.md).
Take positive kinetics and dilution m>0, sensor total E>0, regulator
total R≥30E and a positive equilibrium with f=(y*+h*)/R in [1/5,3/10].
Use B for ADP capture and k for OmpR-P association. Put

    K=N+O, Q=K+m, W=Q+kR,
    σ=BW/((B+m)W+AQ), Z=min(1,2σ) E,
    α=CF/(B(D+F)), ν=CFJ/((C+D+F)J+CF),
    d₀=m(fR+E)/E, d=min(d₀,ν), w=(O+d)/K,
    U=min(α,(d+k fR w)/A)+max(0,w−1).

If E+UZ≤11R/150 the system is globally asymptotically stable for all
nonnegative starts, with uniform attraction on compact sets.
[EnvZStockGlobal](../../../LeanTheory/Design/EnvZStockGlobal.lean),
stock_test_global. The effective weight Z can be small when capture is
slow compared with growth, even when ADP release is slow as well. This
is a sufficient condition, without a claim of in vivo calibration.

## Lean proof

* The equilibrium itself is a compact core. Hence a*+h*≤Z. If α is
  the smaller term then α(a*+h*)≤11R/150−E≤y*, sufficient for
  occupied_potential in EnvZPotential. Otherwise ky*O/K≤Aα directly.
  As in [196](196_removal.md) and [181](181_turnover.md), λ≤d. Hence
  l.a+l.extra≤U.
* Write V=l.a+l.extra. Use width P=E+VZ. On each compact core and
  at equilibrium −E≤L≤VZ by stock_range and the ordinary simplex
  bound. This supplies the extremum estimate in pool_core_width.
* The key integral estimate in EnvZWeightedNorm is width_norms.
  When Z=E the usual centering works. Otherwise center the coefficients
  of L at −1/2 and those of M at zero. Their absolute deviations are
  bounded by 1/2 and 1 respectively plus V on just a,h. Thus with T
  the common relative norm bound, the extra cost is at most
  V(a*+h*)T≤VZT/2. This gives PT/2 and (P+E)T/2 for the two norms.
* measured_numbers at zero interpolation supplies an admissible width
  of 11R/150 or larger. The endpoint estimate uses the new norm bound.
  In gain_core_width, gain_tail gives convergence of every lifted
  orbit using the bounds on the whole core. The previous past return
  and no_excursion argument forces the core to be a singleton. Apply
  global_of_attractor for starts with arbitrary totals.

## A simple sufficient pair and a strict extension

[EnvZStockExample](../../../LeanTheory/Design/EnvZStockExample.lean),
slow_capture. It suffices that

    d₀ ≤ N,     5B(d₀+k fR) ≤ 3Am.

Indeed σ≤B/m and w≤1, so UZ≤6E/5. Neither ATP rates nor transfer
kinetics occur in these two comparisons. The fraction is still a
condition on the whole system.

For 0<u≤1/10000, m=E=1, R=30, f=1/5, put

    z=2/5−2u²,
    (a,z,t,p,r,c,y,h)=(u²,z,1/5,1/5,119/5,1/5,6−u²,u²),
    (A,B,C,D,F)=(u,(u+2)u²/z,(34/5+50u²)/z,1,32+250u²),
    (b,I,J)=(F/(119/5),1,30+250u²),
    (k,N,O)=(61/(6−u²),10,50).

slowADP_balances and slowADP_strict verify the equilibrium, the new
test and failure of all four previous measured-pool tests. This is a
family of kinetic models. Multiple rates vary simultaneously.
