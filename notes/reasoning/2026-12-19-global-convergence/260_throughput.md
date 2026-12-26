# Release below effective ATP throughput

Use [254](254_balanced.md) notation and the same stimulated range.
Assume positive rates, growth m and totals E,R, with R≥35E and
0.24R≤P≤0.30R at the positive equilibrium. Set f=FC/(C+D+F+m).

**Theorem.** Global asymptotic stability, including attraction
uniform on compact sets of nonnegative starts, follows from

    16h ≤ a,    3f ≤ 4A+m.

The first test follows from 16k(0.30R)≤Q. Unlike [257](257_cycle_release.md)
the theorem permits ADP release slower than effective ATP throughput,
and allows one seventeenth of the combined ADP stock to be in the
removal complex. The comparison is between first-order rates,
since f=Ft/(z+t). These are sufficient conditions on the model.
The abundance and output hypotheses have separate experimental
motivation. The two additional inequalities need testing.

## Proof

Use 230 when α≤2 or O≤15m. Otherwise n≥1.7 by 255.
By Qh=kay and y≥0.236R, kR≤0.265Q. Denote by X,H,Y,C₀,T,V
the peak absolute displacements of ADP stock, removal complex,
donor, transfer complex, ATP-bound sensor and total output.
Write d₀=max(X,E(V+C₀)/r). Assume d₀>0. By [259](259_filter_energy.md)
we have Y≤2d₀ and C₀,T≤3d₀. In particular EV≤0.76Rd₀.

First take A≤D+F. Put S=z+t and L=A+m.
By nBz=Ft=fS and 2Bz≤(F+m)t,

    0.75nBz ≤ LS,    1.5Bz ≤ LS.

Hence 2.5a≤E and 0.75na≤E. At a removal peak for b>0,

    bH ≤ 0.265[max(0,b(X−H))+baV/R].

At b=1 this gives H≤0.28d₀. By the nucleotide comparison
LS(X−H)≤Bz(Y−X), so X<d₀ and n(X−H)≤2.67d₀. At b=n
we have nH≤0.265(2.67+1.02)d₀. The contrast estimate in
257 gives |γΔt−nΔ(a+h)|≤4d₀.

If A≥D+F and n≥7 use (1+n)a≤E and (1+n)(X−H)≤2Y.
Thus (1+n)H≤0.265(6+0.76)d₀, X<d₀ and H≤0.28d₀.
The contrast now costs at most T+nH≤Y+(1+n)H≤4.1d₀.
In both cases the balanced peak comparison in 254 yields
V≤18.2d₀+2δH and so

    E(V+C₀) ≤ (21.2E+0.56δE)d₀ < rd₀,

contradicting the radius definition.

For A≥D+F and n≤7 use d₀=max(H,E(V+C₀)/r) instead, as in 255.
Here Y≤3d₀, C₀≤4d₀. The free output ceiling y(x)≤cR gives
(1+n)H≤0.265(6c+0.76)d₀. If n≤3.6 take c=0.511 using
y(x)≤P+(2+n+δ)E, giving H≤0.38d₀. Otherwise take c=0.61
and H≤0.26d₀. The balanced correction excluding δH costs
at most 7.02d₀ and 7.18d₀ respectively. Thus E(V+C₀) is at most
(22.04E+0.76δE)d₀ or (22.36E+0.52δE)d₀. Both are strictly
less than rd₀ by δE≤E+(E+0.30R)/15. This again excludes positive
radius. At zero radius the removal peak vanishes and reconstruction
finishes the proof.

## Lean

* [Peak bounds](../../../LeanTheory/Design/EnvZDrivenThroughput.lean)
* [throughput_global, throughput_test and throughput_example](../../../LeanTheory/Design/EnvZDrivenThroughputGlobal.lean)

The example has E=m=1, R=35, P=9.45, A=75, f=100, F=200,
a=0.2 and h=0.0125. Both conditions of 257 fail. This is a model
example with chosen rates.
