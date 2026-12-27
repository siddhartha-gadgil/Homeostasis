# 351. Variable complex occupancy at fixed totals and pooled phosphorylation

**Theorem.** The conclusion of [350](350_all_totals.md) holds for **every**
0 < s ≤ min(E/22,R/800). In species order (a,z,t,P,r,c,y,h) use

    (s,2s,5s,E−12s,3R/4−3s,3s,R/4−s,s).

For any positive m and any compatible positive kinetics, this equilibrium
is globally asymptotically stable, with attraction uniform on compact sets
of nonnegative initial states at fixed parameters. The rates A,D,I,N,O
can be prescribed independently as in 350. See [all_scales and
realize](lean/NetRatioCubeLoadTotals.lean).

At fixed totals, the total regulator in complexes c+h=4s ranges over
(0,min(2E/11,R/200)]. The free donor fraction 1−12s/E approaches one
as s decreases to zero. The same pooled output fraction 1/4 can therefore
accompany very different sensor partitions even under global stability.
Free phosphorylated regulator y=R/4−s changes. Six kinetic constants
are set by balance and can vary along the family. No conclusion on
uniform relaxation as s tends to zero follows.

## Combining the two extensions

Set L=R/(800s) and B=E/s−12. In units of s the regulator scale L≥1
and donor level B≥10 now vary independently. Use the six rows of 350,
replacing r by 10r/B (still in the same triangle) and F by F+a(F+m),
where a=m(B−10)/(5(F+m)). See [scale](lean/NetRatioCubeLoadScale.lean).
Only rows Y and U change after the r substitution. Call the resulting
operator D+aT, so T has only the rows

    (F+m)[(5/2)(X−Y)+d(U−Y)],    (F+m)(Y−U).

Write D∞ for D with rows Y,U replaced by those of T. Let Q be the
multiplier of 350. Construct S with the same X row, zero Y and U rows,
and no cross terms between the first three and last three coordinates.
Let Q∞ be S with rows Y,U restored from Q. Then identically

    ((Q+aS)v)ᵀ(D+aT)v = (Qv)ᵀDv + a(Q∞v)ᵀD∞v.

The normalized multiplier (Q+aS)/(1+a) preserves the required symmetry
in physical coordinates. Hence the same dissipation follows from the
two endpoint estimates. Q∞ alone need not represent a symmetric form.

For O≤80M take S equal to Q with the two indicated rows zeroed.
[48 pivot checks](lean/NetRatioCubeLimitLow.lean) for D∞ suffice with
the same mixed term bound, giving [the estimate](lean/NetRatioCubeLoadLow.lean).
For O≥80M the final block of S in the normalized rows is

    [ e           0           g ]
    [ 0           f           j ]
    [ z(1−i)g     z(1−n)j     w ],    z=1/L.

Interpolate (e,f,g,j,w) linearly in ℓ between the two rational rows in
[tail](lean/NetRatioCubeLimit.lean). The same 288 vertices as in 350
give strict square certificates at D∞, including the previously singular
vertex. The [interpolation](lean/NetRatioCubeLimitInside.lean),
[identity](lean/NetRatioCubeLoadRule.lean) and
[symmetry](lean/NetRatioCubeLoadLift.lean) give the high-rate bound.
Stationary averaging [concludes the proof](lean/NetRatioCubeLoadGlobal.lean).
