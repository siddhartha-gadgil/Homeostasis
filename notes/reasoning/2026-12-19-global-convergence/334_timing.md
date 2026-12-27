# 334. Exactly what steady states reveal about phosphate delivery time

Assume the three positive steady states and contrasts of [333](333_panels.md)
at common positive kinetics and growth m. Write o=O/m, H=Aa/m and use
the reconstructed a and p. At the first state put

    B₀ = P+oh,  j = c/B₀,  d = (E−a−h−p−c)/(B₀+p+c),  g(u)=u+u²/4.

These quantities separate transfer from ATP processing. Indeed Jc=mB₀,
Ft=m(B₀+p+c), so j=m/J and d=m(z+t)/(Ft). The time in the stability
proof is T=(C+D+F)/(CF)+1/J. Its ATP part in growth units is
u=m(C+D+F)/(CF).

**Theorem (exact range).** The possible values of u consistent with
the three readings are exactly

    0 < u < d < g(u).

Every interior value is realized by a single choice of rates preserving
the readings at *all* original positive equilibria at that growth rate,
even when both protein totals vary. This describes a kinetic ambiguity
that collecting further equilibria of this kind cannot resolve.

**Proof.** From Cz=(D+F+m)t,

    d = m(C+D+F+m)/(CF) = u + m²/(CF).

Since (C+D+F)²>4CF, the upper inequality follows. Conversely choose
an allowed u and put r₀=√(d−u), so 0<2r₀<u. Replace only four rates,

    C′=F′=m/r₀,   D′=m(u−2r₀)/r₀²,   B′=B(d−m/F)/(d−r₀).

In each original equilibrium take z′=(d−r₀)Ft/m, t′=r₀ Ft/m.
These preserve z+t, Bz and Ft, and enforce C′z′=(D′+F′+m)t′.
All eight balances hold and the new ATP time is u. In particular,
the lower and upper limits are both strict. The construction works
at one common growth rate. It makes no assertion about transient
measurements or changing growth.

**Theorem (sharp timing test).** Given s>0, put q=1/s−j. Then
msT≥1 for every compatible set of rates precisely when

    q ≤ 0   or   g(q) ≤ d.

Indeed msT≥1 means u≥q. If q>0 and g(q)>d, the open interval
contains some u<q by continuity and the exact range theorem. Lean
proves sufficiency from one matching triple and necessity even when
all original positive readings must be preserved.

**Global stability.** In the band R≥35E and 0.24R≤P≤0.30R at the
first setting, require in addition

    s ≤ o,    s(a+h)+oh ≤ H.

Then [332](332_release_flux.md) with M=ms gives global asymptotic
stability from all nonnegative starts and uniform attraction on
compact sets. Sharpness concerns the timing inequality only. The
stability conditions remain sufficient. The separate occupancy
alternative of 333 is unchanged.

The timing test always passes with the old s=D₀. Indeed for
Z=z+t, f=B₀+p+c we have q=(Z+c)/(Z+f)−c/B₀ < Z/(Z+f).
For q>0 this gives g(q)<g(Z/(Z+f))<Z/f=d. Smaller s can succeed.

**Strict example.** In the example of 333 replace A=50 and B=52/7
by A=46 and B=48/7, adjusting the two auxiliary OmpR totals to retain
the three free outputs. The first state is unchanged, m=E=1, R=35,
P=9, a=h=1/20 and p=c=1/10. Now H=23/10, o=20 and the release
comparison requires s≤13. The old D₀=109/8 fails, as does 16h≤a.
At s=13 we have j=1/100, d=7/102 and g(1/13−1/100)<7/102.
This is an exact synthetic example with no noise tolerance claimed.

## Lean

All declarations are in GlobalEnvZ.Residence.

- [Definitions](lean/ResidenceSerial.lean) and [span_reading, span_range](lean/ResidenceSerialRange.lean)
- [swap_rates, swap_steady](lean/ResidenceSerialSwap.lean) and [exact_time](lean/ResidenceSerialExact.lean)
- [serial_delay, serial_global](lean/ResidenceSerialTest.lean) and [sharp_delay](lean/ResidenceSerialSharp.lean)
- [serial_dominates](lean/ResidenceSerialCompare.lean) and [serialSample_test](lean/ResidenceSerialExample.lean)
