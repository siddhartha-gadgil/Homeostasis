# A global stability criterion using only the upstream reactions

Use physical rates and the notation of 325. Let

    U = CF/(D+F+m),   G = CF/(C+D+F+m),   H = GJ/(G+J+m).

At equilibrium U is the autophosphorylation flux per free EnvZ,
and G is the same flux per free plus ATP-bound EnvZ. All rates,
totals and growth m are positive. Global stability includes all
nonnegative starts and uniform attraction of compact sets.

**Theorem.** Global stability holds for every pair of protein totals if

    2[A(A+B)+max(BG,(A+m)U)] ≤ m².

For example A≤0.1m, B≤0.21m and U≤0.42m suffice. This test uses
only the first five rates. Both associations, both complex dissociations,
transfer catalysis and removal catalysis are independently arbitrary.
See RadiiUpstream.upstream and RadiiBranches.input_all (all declarations
in GlobalEnvZ.Width.Radii). The biological point is that the rate of
delivery of new phosphate can itself limit removal turnover even when
the catalytic capacity of the phosphatase is unknown.

## A modification shared by the two theorems

In 324–325 write L for the radius of node 6. When O≥mL and L≥M,
set q=mL/O and use radius L+q for node 5. At an upper endpoint
of node 5 its drift is bounded by

    [k y*(1−q)−Nq]s,

since the term with coefficient ka is nonpositive. This is strictly
less than m(L+q)s if

    O h* < mL(a*+h*).                                      (1)

Indeed (N+O+m)h*=ka*y*. At node 6 the upper bound Oqs=mLs
is unchanged, with equality forcing node 5 to the top. In the seventh
node calculation it suffices that

    (m+2(A+B))L ≤ (O/A)(m+A−2BM),

which follows from the old margin 2[A(A+B)+BmM]≤m² and L≤O/m.
For O≤mL keep q=1 and the old analysis. See RadiiFaces.Frame.face,
RadiiInput.safe_of_load and RadiiShift.Shift.upper.

## Proof of the upstream theorem

Choose mM=max(G,(A+m)U/B). If O≤mM, then P≤mM and P≤O+m,
since H≤G≤U≤m/2. Apply cancellation in 324 with the rates of 325.
If O≥mM choose L=M, W=M, δ=0 and use the first radius Z of 325.
The second drift bound holds because G≤mM. At equilibrium

    O h* < F T* = U z*,    B z* = (A+m)a*+m h* ≤ (A+m)(a*+h*).

The strict loss follows by summing the p,c,y,h balances. These
comparisons give (1). The remaining bounds follow as in cancellation.
See RadiiInput.input_loss, supply_guard and RadiiUpstream.balanced_frame.

## Strengthening and interpreting the 35-fold theorem of 325

**Theorem.** Keep R≥35E, A≤0.1m, B≤0.21m and H≤1.8m. Replace
O≤10m by

    O h* ≤ 10m(a*+h*).

It suffices that O≤10m or kE≤50m/9. Alternatively 0.2m≤B and
U≤1.8m guarantee both the H and removal bounds. This last test again
leaves all six downstream rates free. See RadiiTurnover.turnover,
RadiiBranches.association and input_excess.

For O>10m take L=min(O/m,10.05). With q as above (1) holds.
All bounds of 325 still work since
(10.05−W)≤(43/180)(32.9−9τ) for τ=m/J and W=2.23(1+τ).
The alternative involving U follows from the same two equilibrium
balances as in the upstream theorem, since 1.8·1.1≤10·0.2.

**Output bound.** For every positive equilibrium

    O h* + m(y*+h*) = Jc* ≤ HE.

Indeed (J+m)c*≤FT*≤G(E−c*). Thus the 35-fold test forces
(y*+h*)/R < 9/175, about 5.14 percent. In particular kE≤50m/9
implies ky*≤10m, sufficient by the h balance. See serial_flux
in RadiiTurnover and readout in RadiiBranches. This distinguishes
a low-output regime from the stimulated 24–30 percent range.
The 35-fold delivery theorem cannot cover the stimulated data.
None of these sufficient rate inequalities is jointly calibrated.
