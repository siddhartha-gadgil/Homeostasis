# One phosphate delivery condition at 35-fold OmpR excess

Use 323–324 notation. Define

    G = CF/(C+D+F+m),    H = GJ/(G+J+m).

**Theorem.** For positive kinetic rates, totals and growth m, assume

    R ≥ 35E,   A ≤ 0.1m,   B ≤ 0.21m,   O ≤ 10m,   H ≤ 1.8m.

Then the positive equilibrium is globally asymptotically stable for all
nonnegative starts, uniformly attracting compact sets at fixed parameters.

Both associations and both complex dissociation rates are arbitrary.
Since H ≤ min(C,F,J), any one of slow ATP capture, autophosphorylation
or transfer catalysis suffices for the last bound. Even C,F,J all
equal to 6m work at every D since G ≤ 3m then H ≤ 1.8m. The proof
tracks the time taken by successive steps and dilution. H is a rate
in the bound, not a measured steady flux. This extends 324 and does
not imply a specific phosphorylation fraction or joint experimental
calibration of these inequalities. See pathway, one_slow and combined
in RadiiPathway.

## Changes to 323 and 324

In both all-totals tests replace P by max(H,JO/(J+m)), and replace F
by G in the choice of d, the simpler bottleneck test and the general
abundance test of 324. These are weakenings since G ≤ min(C,F).
For the six radii use

    Z = [C(M+1)+D(M+d)]/(C+D+m),   M+d,   W,   M,   L+1,   L.

Here Z≤M+1 and W is the third radius as before unless specified.
At an upper endpoint of node 1 its drift is at most
[C(M+1−Z)+D(M+d−Z)]s=mZs. Equality forces node 4 to its upper
endpoint, and equality there would force node 3, whose bound is
strict. Equality at node 2 still forces node 1. The node 2 inequality
F(Z−M−d)≤m(M+d) is equivalent to G(1−d)≤m(M+d). The smaller first
radius only helps the stock and cancellation bounds. See RadiiFaces,
RadiiGlobal, RadiiComparison, RadiiCancel.

Use the other exact expansion of the transfer binding flux throughout
these tests, so that row 3 uses br and bp* (current free OmpR and
equilibrium free phosphorylated EnvZ). For f≥G/m, on a compact core

    r ≥ R−fE,    (1+f)p* ≤ fE.

At a peak of ATP-bound EnvZ T, FT=G(z+T)≤fmE. At a maximum of
p+c+y+h its derivative is FT−Oh−m(p+c+y+h), so the first
bound follows. At equilibrium m p*≤FT*=G(z*+T*)≤fm(E−p*).
These replace the two reserve bounds of 324 (RadiiSupply). Row 3
now has upper bound b[r d+p*(L−M)]s there when W=M.

## Allowing slow transfer as well

Take M=2.23, f=G/m, τ=m/J, d=(f−M)/(1+f). For L=O/m≥M use
the seventh node of 324 and W=M(1+τ). The inequality for node 4
is now exact, J(W−M)=mM, and 2[A(A+B)+BmM]≤m².

At a peak of y+h, m(y+h)≤JE, hence R−r≤(1+1/τ)E. Moreover

    f ≤ 1.8[1+(1+f)τ],
    min(f,1+1/τ) ≤ 2.1+9τ.

The first is the H hypothesis. For τ≤5/18 the first implies the
second by multiplying out (2.1+9τ)(1−1.8τ)≥1.8(1+τ).
For τ≥5/18 use 1+1/τ. Thus r≥(32.9−9τ)E (RadiiSerial).
Consequently

    (1+f)(W−M−d) ≥ (43/180)f,    (L−W)E ≤ (43/180)r.

For the first substitute d and use the first f inequality. The second
follows from L≤10 and the new reserve. Together with the p* bound
these imply r(M+d−W)+p*(L−W)≤0, immediately if L≤W. Thus the
third upper drift is nonpositive, as required (RadiiLink).

For L≤M use P≤Mm. If P≤O+m apply cancellation. Otherwise
P=H≤1.8m and Q≤0.8m, so the first all-totals test applies.
