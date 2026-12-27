# Either catalytic step can replace the nucleotide competition test

Keep the positive kinetics, m≥0, E>0, positive equilibrium with prescribed
totals, R≥35E and 0.24≤f=(y+h)/R≤0.30 of [306](306_stimulated.md).
Set H=k fR and K=N+O. Here k binds free OmpR-P to ADP-bound sensor.

**Theorem.** Take M equal to either autophosphorylation F or catalytic
phosphate transfer J. Either row suffices for global asymptotic stability
with compact-uniform attraction on the admissible domain of [200](200_slow_growth.md).

* M≤N, H≤A and M+H≤2A.
* M≤K and M+2H≤A.

For instance F≤N, F≤A and H≤A suffice. A is ADP release, N is dissociation
without hydrolysis and O is catalytic removal. The second row permits
arbitrarily slow dissociation at fixed total exit rate. No ATP or ADP
binding comparison, transfer association, transfer dissociation, sensor
occupancy or explicit dilution threshold enters. Both chemical steps
are required for each phosphate delivered, so either one limits turnover.
The unmeasured rates still affect f. These inequalities are conditional,
and the protein comparisons come from separate experiments.

**Proof.** More generally take M>0 with MT≥1, using the delivery time T
of 306. Set P=HO/(AK), S=(K+H)/(AK), e(r)=max(0,(r−N)/K). It suffices that

    P≤1,    P+MS+e(M)≤2.1.

Indeed P+MS=(M+H(O+M)/K)/A, bounded by 2 in the first row and 1 in the
second. The corresponding exit penalties are 0 and at most 1. Both F
and J meet the time condition. For P≤1 the potential exists by [205](205_cycle.md)
using the competition split at 1. Write r for its rate, w=rW and z for
its ADP coefficient plus e(r). Time accounting gives rT+w≤1 and
z≤P+rS+e(r) by y≤fR. Thus r≤M(1−w). Convexity gives Me(r)≤re(M),
so z≤1+1.1r/M≤2.1−1.1w.

The transfer bound of [203](203_share.md) gives v≤w(m+u)/2. Keeping
the denominator yields

    4v/(m+u+v) ≤ 4w/(2+w) ≤ 0.3+1.1w ≤ 2.4−z.

The middle inequality follows by completing the square in
11w²−15w+6. Apply the scaled endpoints and sucrose certificates of
[222](222_scaled.md) at scale E. See [fraction_bound and interpolate](lean/ResidenceFraction.lean),
[independent](lean/ResidenceIndependent.lean) and
[bottleneck and three_rates](lean/ResidenceOrderingFree.lean).

**Scope.** [ResidenceFreeExample](lean/ResidenceFreeExample.lean) checks
an exact equilibrium with m=E=1, R=35, f=9/35, α>500 and 16h>a.
It fails the turnover and removal tests of 181 and 196 and the time
test of 205 for every allowed c,G. This compares specific criteria.
[ResidenceOdds](lean/ResidenceOdds.lean) keeps m,E,R,f fixed at the
same values and gives αu>0.4 for every 0<u<0.01. Its state is

    (2u,5u,10/11,1/11−9u,26−u,u,9−u,u).

Here A=F=N=10 and H=85.5/(9−u)≤10. Several other rates vary with u.
These are synthetic examples. All five files are in check_chemical.sh --center.
