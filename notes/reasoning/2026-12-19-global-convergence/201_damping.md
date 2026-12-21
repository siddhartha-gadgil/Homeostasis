# 201. Catalytic removal as damping

## Measured-pool theorem

Assume positive rates, E>0, m≥0 and a positive equilibrium with prescribed totals.
Write f=(y*+h*)/R, α=CF/[B(D+F)] in the usual kinetic notation.
Assume

    R≥35E,  1/5≤f≤3/10,  α≤2,  d₀=m(fR+E)/E≤N,
    a*≥E/2,  Oh*≥my*.

Then global asymptotic stability and compact-uniform attraction hold on
the admissible starts of [200](200_slow_growth.md). See
[measured](../../../LeanTheory/Design/EnvZSectorMeasured.lean).
The last two tests compare the free EnvZ–ADP stock with all sensor
and catalytic removal with loss of free OmpR-P by dilution.
They are extra hypotheses. Neither the measured abundance ratio nor
the phosphorylated fraction establishes them. At zero growth the two
conditions involving growth are automatic. No return time bound is needed.

## General criterion and proof

Write X,L,M for deviations of the potential observables W,L,M.
Let σ=a/a*, I=σΔy, A₁=(σ−1)Δy, P=−Δp Δr/p*, Z=M+P.
Then the two sensor inputs are I/y* and (I+M−L−A₁+P)/r*.
Set u=k(O+λ)a*/(N+O), v=λp*/r*. The filter reads

    X'=−(m+v)X−uI−vZ,    I=σ(X+L).

Here use D₁≥E/a*, j with D₁v²≤2(m+v)uj². Completing squares using
0≤σ≤D₁ gives

    uI² ≤ u D₁² L² + u j² Z² − D₁ (X²)'.

This retains the sign of the varying removal term even if free sensor
vanishes. Integrate on a finite window. See
[dissipate, window, root](../../../LeanTheory/Design/EnvZSectorEnergy.lean).

Use B₁≥(1+l.a+l.extra)E, 0≤ρ≤1, y*+E≤ρR and U=B₁+ρE.
On each compact core the pool bounds give |Δy|≤U, |Δr|≤B₁+E.
For T bounding each relative sensor deviation in L² on the window,
centering gives bounds B₁T/2, (B₁+E)T/2, ET/2 for L,M,M−L.
The errors A₁,P cost UT,(B₁+E)T. Thus ‖I‖≤qT+√(D₁/u)|X(start)| if

    q≥0,   q²≥(D₁ B₁/2)²+(3j(B₁+E)/2)².

For any c>1.011 require

    c [q/y* + (q+E/2+U+B₁+E)/r*] < 1.

The sensor gain now yields a continuous endpoint energy bound vanishing
at the equilibrium pair. See [endpoint](../../../LeanTheory/Design/EnvZSectorLoop.lean).
On a compact core the bound forces each forward cluster path to have
zero sensor deviations. Reconstruction yields forward convergence.
Past recurrence to the equilibrium and the same bound then exclude
any nonconstant excursion. Apply class_global. See
[sector_global](../../../LeanTheory/Design/EnvZSectorGlobal.lean).

For the stated theorem take B₁=3E, ρ=1/3, D₁=2, j=1/4, q=3.36E,
c=1.012. Indeed λ≤d₀≤N, λE≤mR/3, p*≤E/2, r*≥2R/3, so v≤m/4.
Complex balance k a* y*=(N+O+m)h* and Oh*≥my* give u≥m.
Finally y*≥6.5E and r*≥24E give the strict inequality.

## Strict extension of the union with earlier tests

At m=E=1, R=35, take rates in index order

    (14,76,144,1,142,1420/279,1,140,54/23,10,70)
    x*=(1/2,1/10,1/10,1/10,279/10,1/10,69/10,1/10).

The theorem applies at f=1/5. The α≤6/5, turnover, removal, stock,
fastCycle and variable-weight return tests fail. The return width would
require speed at least 35, inconsistent with the free and ATP inequalities
at any floor. See balances and separation in EnvZSectorMeasured.
This is an exact mathematical witness, not a fit to a cell.
