# 349. No upper bound on free phosphorylated EnvZ

**Theorem.** At positive growth, for all compatible positive kinetics,
global asymptotic stability holds at every positive multiple of

    (1,2,5,B,597,3,199,1),     B ≥ 10,

in order (a,z,t,P,r,c,y,h). More generally, there is a single ε>0
such that any profile within ε of the B=10 profile in sup norm can
have its free phosphorylated donor P increased by an arbitrary
nonnegative amount and then all concentrations multiplied by any
positive factor. All the resulting equilibria are globally asymptotically
stable. Attraction is uniform on compact sets of nonnegative starts
at each fixed parameter choice. See [cone, explicit_ray and the
sufficient checks](lean/NetCubeExcessCone.lean).

**Significance.** At the displayed profiles, E/R=(B+12)/800 covers
every sensor-to-regulator ratio at least 22/800. Pooled regulator
phosphorylation stays at 25 percent and the free phosphorylated donor
fraction B/(B+12) approaches one. [Positive realization](lean/NetCubeExcessRatio.lean)
works for every such ratio and arbitrary positive m,A,D,I,N,O.
Transfer association and autophosphorylation compensate as B changes,
with ATP capture adjusted as well. The model therefore allows the same
output and global stability both in regulator excess and in sensor excess.
An abundance ratio by itself cannot identify these profiles. This is
a constructed family, not a prediction for sensor overexpression at fixed
kinetics. The other seven relative concentrations have no numerical
tolerance here.

## Proof via the two endpoints of donor loading

Use the notation of [348](348_profile_only.md). Start with a nearby
reference profile p, free donor P, and write B≥P for the increased
level. Work after undoing the common concentration scale. The new
total EnvZ need never enter the six deviation equations. At fixed m,O
the only changes to the normalized rows are

    r' → r' P/B,     F → F + m(B−P)/t.

The first substitution stays within the original regulator triangle.
Use this reduced free concentration in both endpoint tests. Write
ρ=m(B−P)/(t(F+m)) and θ=1/(1+ρ). The altered normalized velocities
of Y,U, after multiplication by θ, are convex combinations with
weights θ and 1−θ of the reference rows and the following rows

    (F+m)[(t/z)(X−Y)+d(U−Y)],    (F+m)(Y−U).

This identity uses F(Y−U)+JC−mU=(F+m)(Y−U)+JC−mY.
See [motion_raise](lean/NetCubeExcessRaise.lean).

For O≥80m retain the reference quadratic storage of 348 with weight
θ. With weight 1−θ retain its X term, omit the Y,U rows and columns
and replace its C,H,W block. In the normalized derivative the new
block before left multiplication by diag(1−i,1−n,1) is

    [ e       0       g ]
    [ 0       f       j ]
    [ (1−i)g  (1−n)j  w ].

Interpolate (e,f,g,j,w) at l between

    (0.222,0.403,0.003234,−0.000908,0.003474),
    (0.2515,0.42,0.000582,−0.000289,0.001396).

The second endpoint of the derivative test uses this block, the
reference Y,U **multipliers** and the two replacement velocities above.
Those multipliers arise from the first storage because its weight θ
has already been absorbed into the two velocities. The other three
rows of the second storage do not involve Y,U. Consequently the
actual dissipation is the exact convex combination of the endpoint
tests. See [rule](lean/NetCubeExcessRule.lean), [lift](lean/NetCubeExcessLift.lean)
and [the physical row](lean/NetCubeExcessRow.lean).

For this extra test, separate affinity survives. The [96 extra checks](lean/NetCubeExcessGap0.lean)
in NetCubeExcessGap0 through Gap7 are strictly positive at the center
after subtracting m W²/10⁸, with a 10⁻¹¹ margin on the unit sphere.
No singular correction is needed at this endpoint. Use the same tube
lemma and [interpolation](lean/NetCubeExcessRegion.lean) as in 348.

For O≤80m take [343](343_profile.md) with the coefficients on Y²,U²
multiplied by θ. The corresponding second test replaces the two rows
as above and leaves the other terms of the five-variable form unchanged.
[The 24 additional pivot checks](lean/NetCubeExcessFlat.lean) are strict
at the center and persist nearby. [Interpolation](lean/NetCubeExcessLow.lean)
and the stationary contradiction finish the proof. The four finite
test families apply to other reference profiles whenever they pass.
