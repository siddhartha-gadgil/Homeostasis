# 233. No complex measurement when most sensor is free

Use positive rates and growth m, positive targets and equilibrium
notation as in [232](232_free.md). Write P=y+h and α=CF/[B(D+F)].

**Theorem.** The positive equilibrium is globally asymptotically stable
from all nonnegative starts with compact-uniform attraction if

    R≥35E,   0.24R≤P≤0.30R,    z≥0.95E,
    α≤20  or  OE≤0.30mP.

The free sensor fraction replaces both a separate complex measurement
and the conditional occupancy test. The criterion is independent of
the regulator to sensor ratio above the minimum, for fixed fractions
and α≤20. Free EnvZ here is specifically the unliganded state of the
model. A 95% fraction is a strong additional assumption. No assertion
that it occurs in vivo is intended. The last alternative bounds the
maximum catalytic removal rate of the entire sensor pool against
dilution of phosphorylated regulator.

## Transfer filter

On a compact core take absolute peaks of deviations X,H,V,U,T as in
232 and Z for free sensor, C₀ for the transfer complex c. Put
L=br+I+J+m with I transfer dissociation, g=Jbr/L and W=E(V+C₀)/r.
The stationary transfer balances give (m+g)(p+c)=Ft.
In the following equations Δ denotes displacement from equilibrium.

    (∂+L)JΔc = JbrΔ(p+c) + Jb p(t)Δr,
    (∂+m)Δ(p+c) = FΔt − JΔc.

The first error has modulus ≤LgW. Since 4Jbr≤L², the quarter estimate
[track](../../../LeanTheory/Design/EnvZFilterPair.lean) gives

    JC₀ ≤ g(U+W),
    |JΔc−gΔ(p+c)| ≤ gW+(FT+JC₀+mU)/4.

At a donor peak (m+g)U≤FT+gW+(FT+JC₀+mU)/4, so
3(m+g)U≤5(FT+gW). Use T≤tZ/z from the ATP row to obtain

    C₀≤U+W,    3U≤5((p+c)Z/z+W).

See [transit_filter and transit_split](../../../LeanTheory/Design/EnvZDrivenTransit.lean).
The donor bound keeps the stationary residence fractions in the estimate.

## Closing the return

If OE≥0.30mP and α≤20, use 225 with γ=θ=1/20 since a+h≤E/20,
z≥19E/20 and (y+E)m/20≤OE/5. Otherwise suppose OE≤0.30mP.
As in 232 put w=(q+O)/m. Then zw≤P+E+OE/m≤1.425P.
Thus Ew≤1.5P≤0.675r since 2R≤3r. Also E≤0.043r.
The flat comparison V≤wH gives W≤0.675H+0.043C₀.

Use 19(a+h)≤z and Bz=(A+m)a+mh to get 19B≤A+m.
Conservation, the ATP row and stock_release give

    Z≤X+T+U,    19T≤Z,    19(X−H)≤2U.

Together with (p+c)/z≤1/19 and the transfer filter inequalities these
give U≤1.75H by linear elimination. Thus (A+m)X−AH≤3.5BH.
As in 232 substitute Bz to get z(X−H)≤3.5aH. At the complex peak

    (N+O+m)zH ≤ k(3.5R+zw)aH.

Since 3.5R+zw<19y and 19h≤z, the steady complex balance forces H=0.
See [reserve_global](../../../LeanTheory/Design/EnvZDrivenReserve.lean).

## Example

[reserve_family](../../../LeanTheory/Design/EnvZDrivenReserveFamily.lean)
checks all R≥35 at m=E=1 with fixed sensor split
(a,z,t,p,c,h)=(0.005,0.95,0.005,0.005,0.005,0.03), P=0.27R,
10<α≤20 and N=O=0.001. The conditional occupancy is 6/7.
Both concentration tests of 232 fail. Rates vary with R.
