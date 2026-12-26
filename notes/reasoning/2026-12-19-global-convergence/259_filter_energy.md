# Joint energy for two parallel filters

Use [247](247_mixed.md) notation for the two filters controlling
the donor pool. Assume positive growth and kinetics. On any compact
complete core take X,Y,T,C₀ to be peak absolute displacements of
ADP stock, donor, ATP-bound sensor and transfer complex. Suppose
p(x)≤p₀ and |r(x)−r|≤V everywhere. Put W=p₀V/r. Then

    (m+g+f)Y ≤ 2(gW+fX),
    g=Jbr/(br+I+J+m),    f=FC/(C+D+F+m).

In particular if X,W≤D₀ then Y≤2D₀ and T,C₀≤3D₀. The old
bounds were 3D₀ and 4D₀. The estimate holds at every relative
abundance and does not require rapid equilibration of either
complex. It keeps the small weight on regulator forcing when
phosphorylated donor accumulates because transfer is slow.

## Proof

Write u for donor displacement, v=JΔc, w=−FΔt,
L=br+I+J+m and K=C+D+F+m. Write H=m+g+f, B=gW, C₁=fX.
Then

    u'=−mu−v−w,
    |v'+L(v−gu)|≤LB,   |w'+K(w−fu)|≤KC₁,
    L≥4g, K≥4f.

As in 247, |v|≤gY+B and |w|≤fY+C₁. Define z to be v−gu
minus its projection onto [−B,B], and t to be w−fu minus
its projection onto [−C₁,C₁]. Thus |z|,|t|≤Y+|u| after
division by g,f respectively. Maximize

    H u² + z²/g + t²/f.

At the maximum one may replace the squared distance to the
interval by its affine lower support, with slope twice the signed
distance. Along the common trajectory the derivative gives

    (Hu−z−t)u' + zv'/g + tw'/f = 0.

The last two terms are at most −4z² and −4t². Put A=H|u|,
D₂=|z|+|t|. Using |u'+Hu+z+t|≤B+C₁ gives

    A²+D₂² ≤ (A+D₂)(B+C₁),

since 4(z²+t²)−(z+t)²≥D₂². Thus A+D₂≤2(B+C₁).
The energy dominates HY² at its maximum, so

    H(Y²−u²) ≤ D₂(Y+|u|).

This yields HY≤A+D₂, including the trivial case Y=0.
The complex bounds follow from the individual filters as in 247.

See [excess_gain](../../../LeanTheory/Design/EnvZDrivenFilterEnergy.lean)
for the general comparison and [energy_gain and energy_stock](../../../LeanTheory/Design/EnvZDrivenEnergyGain.lean)
for the EnvZ application. Closing the sensor and output feedback
for all rates remains open.
