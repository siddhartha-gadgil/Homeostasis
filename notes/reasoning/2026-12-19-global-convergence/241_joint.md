# 241. A growth-independent comparison and fixed kinetics at slow growth

Use positive rates, totals and growth m, and a positive equilibrium.
Write S=z+t, U=p+c, P=y+h, X=a+h, E=X+S+U, R=r+c+P,
α=CF/[B(D+F)], β=O/(N+O), Q=N+O+m. In this note k is the
association rate of ADP-bound sensor with free OmpR-P.

**Theorem.** Global asymptotic stability and compact-uniform attraction
from every nonnegative start follow from

    R≥35E,     P≤0.30R,     A≤D+F,
    3U≤h,      20h≤S,       8Rh≤aP,
    W≤1.8a,    αW≤0.29R.

One may take W=E or W=E B(Q+kR)/[(B+m)(Q+kR)+AQ].
With W=E there is no explicit growth comparison. The steady
concentrations still depend on m. The abundance and phosphorylation
ranges have separate experimental motivations. The occupancy and
kinetic comparisons remain additional assumptions. In particular,
the test with W=E asks that at least five ninths of the sensor
is ADP-bound outside the removal complex. At R=35E this test
allows α up to 10.15. This is an alternative to [240](240_damping.md).

## A lower bound for free OmpR

On any compact complete core X(t)≤W by conservation or adp_stock.
Use the phosphate potential from [217](217_tilt.md),

    D₀ = P+U+Ft/(D+F)−αX−βh,
    D₀' = (Aα−kβy)a−mD₀.

Take a maximum v of D₀ on the core. Use stars for equilibrium.
For any x on the core R−r(x)≤D₀(v)+αX(x)+E.
If D₀(v)≤P*+E this is at most P*+2E+0.29R.
Otherwise y(v)≥y* since D₀(v)≤y(v)+E. The two stationary
identities give a*D₀(v)≤a(v)D₀*. In particular D₀*>0 and
D₀(v)≤1.8D₀*. Thus R−r(x)≤1.8(P*+E)+E since
D₀*+αa*≤P*+E. Both bounds give r(x)≥r*/2.

## Close both errors together

Suppress stars on steady values. Write X₀,Y,V,C₀,H for absolute
peaks of displacements of X,U,P,c,h. Take B₀=max(H,hV/P).
As in [239](239_occupancy.md), q=U/S≤1/60 and the free donor
is bounded by 2U+2q(X₀+Y). Use min(V+C₀,r/2) for the free
regulator error. Since 100U≤r, P≤r/2 and 3U≤h the resulting
transfer error W₀ satisfies

    W₀ ≤ B₀/3 + 0.02 C₀ + (X₀+Y)/60.
    C₀ ≤ Y+W₀,    3Y ≤ 5[q(X₀+Y)+W₀].

If Y>B₀ then X₀≤Y by the nucleotide inequality. The three
comparisons contradict Y>B₀. Hence Y≤B₀ and also X₀≤B₀.
Apply the compensated balance of 240 with B₀ replacing H on
the right. For b=βka and f=Ft/S this gives

    (m+b)V ≤ (2f+2βkR+2m+4b) B₀.

The coefficient times h is strictly smaller than (m+b)P by
the same pool estimates as 240. If H>0 then hV<PB₀ so B₀=H.
At the complex peak X₀≤H implies PH≤hV, a contradiction.
Thus H=0 and all driven errors vanish.

## A fixed slow-growth interval

Take E=1, R=35 and in index order

    (0.25,0.75,6,1,5,50,1,1000,0.18,1,100).

For every 0<m≤0.001 the same eleven rates give global stability,
8.9≤P≤9.6 and Oh≥0.9. In particular Oh/(mP) exceeds any
prescribed bound for a sufficiently small positive m, without
changing chemical rates or sending the output to zero.

Indeed 3z=a+4m(a+h), 6z=(6+m)t, 5t=100h+m(P+U)
give h≤0.017a. The complex balance gives y≤9.55, hence r≥24.
At steady state c≤0.005t and p≤c. Now z≤0.335a gives a≥0.58.
The same balances give 0.016a≤h and y≥8.9. These estimates
verify all hypotheses with W=E. This is a constructed example,
with no claim of an in vivo rate calibration or a result at m=0.

## Lean

* [potential_cap and potential_floor](../../../LeanTheory/Design/EnvZDrivenPotential.lean)
* [joint_stock and joint_global](../../../LeanTheory/Design/EnvZDrivenJoint.lean)
* [brake_radius](../../../LeanTheory/Design/EnvZDrivenBrake.lean)
* [joint_pools, joint_total and joint_fraction](../../../LeanTheory/Design/EnvZDrivenJointPools.lean)
* [joint_range, joint_fixed and joint_dominance](../../../LeanTheory/Design/EnvZDrivenJointFixed.lean)
