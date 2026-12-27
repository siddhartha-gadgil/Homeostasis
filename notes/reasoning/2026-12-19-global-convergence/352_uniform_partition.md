# 352. A common open interval of outputs at all protein totals

**Theorem.** There exists δ>0 such that, for every q with |q−1/4|<δ,
all E,R,m>0 and every 0<s≤min(E/22,R/800), the profile

    (s,2s,5s,E−12s,R(1−q)−3s,3s,Rq−s,s)

in order (a,z,t,P,r,c,y,h) is positive with totals E,R, pooled output
(y+h)/R=q and complex abundance c+h=4s. It is globally asymptotically
stable for every compatible positive rate vector, uniformly attracting
compact sets of nonnegative starts at fixed parameters. Arbitrary
positive A,D,I,N,O may be specified and the other rates recovered from
the steady balances. See [Supports and outputs](lean/NetPartitionOutput.lean).

**Stronger profile statement.** Write p=(a,z,t,P,r,c,y,h). A single
ε>0 works for every p within ε in sup norm of (1,2,5,10,597,3,199,1),
every L≥1, B≥P, and s>0. For all positive growth and positive rates,
global asymptotic stability follows whenever the following profile is steady

    s (a,z,t,B,L(r+c)−c,c,L(y+h)−h,h).

See [cone](lean/NetPartitionGlobal.lean). For the first statement set
r=800(1−q)−3, y=800q−1, hold the other reference entries fixed, and
take L=R/(800s), B=E/s−12.

The interval of outputs and the interval of complex occupancies in
[351](351_variable_partition.md) vary independently. The result also
allows perturbing the other normalized sensor levels independently.
There is no numerical width here. This does not certify any particular
experimental range, common relaxation time or response to abundance
changes with rates fixed.

## Proof

Use the six deviations of [350](350_all_totals.md), divide the last by
L, and set M=mL. Put J=(Oh+M(y+h))/c and F=(Oh+M(y+h)+m(P+c))/t.
Normalize the C,H rows by multiplying the previous dissociation factors
by 1−c/(L(r+c)) and 1−h/(L(y+h)), respectively. Use the current
regulator triangle with free levels divided by sL and the current free
unphosphorylated level additionally multiplied by P/B. Multiply rows
Y,U by τ=(F+m)/(F+m+m(B−P)/t). This yields exactly the
[normalized operator](lean/NetPartition.lean) by
[change_units](lean/NetPartitionConvert.lean). Its Y,U rows alone depend
on τ. Its coefficients are affine in (m,M,O) for fixed normalized rates.

For O≤80M the diagonal proof of 351 uses C,H multipliers
((r+c)/c)J/(J+m), 40((y+h)/h)M/(O+m). The mixed CW term cancels
and the HW estimate stays unchanged. All 96 endpoint pivot tests pass
even after subtracting one from the Y diagonal at the center.
[Continuity](lean/NetPartitionOpen.lean) and [interpolation](lean/NetPartitionRange.lean)
give the common neighborhood.

For O≥80M use the seed of 350. At τ=1 the singular vertex
(m,M,O)=(0,0,1) with all regulator free and phosphorylated has right
null vector ν=(X(p),Y(p),U(p),c,h,−r−c). Adapt the left vector of 348
by replacing r,y in its C,H numerators by r+c,y+h. As before add d
times the Y entry to the U entry. [Retune](lean/NetPartitionMatrix.lean)
the last column and row to map ν to this vector η. Interpolate the
last row with the diagonal row having final coefficient η₅/ν₅ (indices
start at zero), with weights 1/L and 1−1/L. The fit survives, so
[translation by ν](lean/NetPartitionEdge.lean) reduces the singular
test to W=0.

At τ=0 use the second endpoint of 351 with the adjusted Y,U multipliers.
At the center both losses [agree exactly](lean/NetPartitionCenter.lean)
with the previous ones. The 576 strict margins, adding W² at the
singular tests, persist by [compactness on the unit sphere](lean/NetPartitionTube.lean)
and [finite intersection](lean/NetPartitionBoxes.lean). The loss is
separately affine in the release parameters, 1/L and τ since the
Y,U multiplier rows are unchanged between donor endpoints.
[Interpolation](lean/NetPartitionMix.lean) and [symmetry after restoring
physical coordinates](lean/NetPartitionSym.lean) give the bound needed
for stationary averaging. Intersect both neighborhoods with positivity.
