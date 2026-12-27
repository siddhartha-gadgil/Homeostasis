# 340. Predicting pooled phosphorylation and global stability from rates

Use positive rates, positive growth m, E>0 and R≥35E. Write K=N+O,
P=y+h and use b,I,J for transfer association, dissociation and catalysis,
k for removal association. The paper writes U for I and I for R.

**Theorem.** In model units m=E=1 and R=35 take C=F=J=28 and D=1.
For any remaining positive rates satisfying

    B≥3.3,    K≥1.2,    I+29≤3b,    A≥40B(1+8.4k),

the positive equilibrium satisfies 8.4≤P<8.91. It is globally
asymptotically stable from every nonnegative start, with attraction
uniform on compact sets. See [production_output](lean/ResidenceInventoryOutput.lean).

This predicts 24 to less than 25.46 percent pooled phosphorylation
without assuming its measurement. Both association rates and both
chemical exit rates of the removal complex may be arbitrarily large,
subject to the displayed comparisons. In particular a larger k can
require faster ADP release. The numerical family is constructed.
Abundance and stimulation measurements motivate the output range
but do not establish the kinetic assumptions. In contrast to
[318](318_turnover_band.md), B is large compared to dilution and ADP
release is fast. This result concerns steady output and convergence,
without a bound on relaxation time or transient overshoot.

## General comparison

At a proposed lower target L define

    c₀=mL/J,    p₀=(I+J+m)c₀/[b(R−L−c₀)],
    t₀=((J+m)c₀+mp₀)/F,    z₀=(D+F+m)t₀/C,
    S(L)=c₀+p₀+t₀+z₀,    V(L)=E−c₀−p₀−t₀.

If P≥L, then Jc=mP+Oh gives c>c₀, hence 0<r<R−L−c₀.
The transfer, phosphorylation and ATP balances successively give
p>p₀, t>t₀ and z>z₀. In particular S(L)<E. This also excludes
P≥U whenever R−U≤c₀(U) or S(U)≥E. Evaluate the latter only for
positive remaining free regulator. See [inventory](lean/ResidenceInventory.lean).

With X=a+h we have X+z≤V(L), hence

    X/(X+z) ≤ 1−z₀/V(L) = (E−S(L))/V(L).

This accounts for the sensor required in three other states before
bounding the ADP stock. If 0.24R≤L≤P<0.30R, take any d with

    E−S(L) ≤ d V(L),   d α E ≤ 1.2 R/35,   d E ≤ (1.2 R/35)KT

using α and T of [338](338_exchange.md). Apply the scaled stock
estimate of [339](339_demand.md) with g=1.2 R/(35E).
See [inventory_stock and inventory_global](lean/ResidenceInventoryStock.lean).

## Certifying the lower target

Put W=K+m, Y=W+kL. Choose H,u bounding h and X/z if P<L.
The equilibrium balances of [337](337_weighted_pools.md) allow

    H[(B+m)Y+AW] ≥ kLBE,    u(AW+mY) ≥ BY.

Choose comparison values c',p',t',z' satisfying

    Jc' ≥ mL+OH,   R−L−c'>0,   p'≥0,
    b(R−L−c')p' ≥ (I+J+m)c',   Ft' ≥ (J+m)c'+mp',
    Cz' ≥ (D+F+m)t',   c'+p'+t'+(1+u)z' ≤ E.

If P<L then c<c', r>R−L−c', p≤p', t≤t', z≤z' and X≤uz'.
Adding contradicts the sensor total. Thus P≥L. See
[trial_lower](lean/ResidenceInventoryLower.lean) and
[inventory_prediction](lean/ResidenceInventoryPrediction.lean).

For the theorem use L=8.4, H=0.025/(K+1), u=0.04,
(c',p',t',z')=(0.301,0.0344,0.313,0.3354), d=0.145.
The [trial](lean/ResidenceInventoryFamily.lean) uses I+29≤3b.
Even setting p₀ to zero in the lower inventory gives S(8.91)>1.
It also gives the required stock bound at 8.4, since increasing p₀
decreases V and increases z₀. Here α=784/(29B) and T=85/784.
