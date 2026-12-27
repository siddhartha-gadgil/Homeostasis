# A two-pool criterion at arbitrary rates

Let $S$ be the maximum positive mass of deviations from equilibrium
in $(a+h,z,t,p+c)$ over a nonempty compact invariant core and $D$
the corresponding maximum in $(r,c,y,h)$. Each sum of deviations
is zero. Thus each coordinate deviation is bounded in absolute value
by its pool maximum. At a maximizing point freeze the indicator of
the positive coordinates. Its linear functional has a local maximum
along the orbit, so its derivative vanishes even when individual
deviations are zero. Transfers proportional to a source deviation
make nonpositive contributions. See [AreaCut](lean/AreaCut.lean).

[AreaGain](lean/AreaGain.lean) proves
$$mS\le (A+J)D,\qquad mD\le (br_*+ly_*)S.$$
For the second estimate expand $pr-p_*r_*=p\delta r+
r_*\delta(p+c)-r_*\delta c$. The last term is an additional return
from complex to free regulator. Likewise for $ay$.
If $(A+J)(br_*+ly_*)<m^2$, every core is a singleton.

[AreaAbundance](lean/AreaAbundance.lean) derives global stability
and an explicit test independent of $b,l$. Set
$$Z=mE/(B+C+m),\quad P=(FCZ/(D+F+m)-(J+m)R)/m,
\quad H=(BZ-mR)/(A+m).$$
The steady equations give $p_*\ge P$, $a_*\ge H$.
It suffices that
$$2(A+J)(I+J+m)R<m^2P,\qquad
2(A+J)(N+O+m)R<m^2H.$$
Indeed the two complex balances bound $br_*p_*$ and $ly_*a_*$
by their respective exit rates times $R$. For fixed positive growth,
rates and regulator total, both inequalities eventually hold as
sensor increases. This covers the high-dose end of a titration
even with unequal first-order kinetics. The cutoff deteriorates at
slow growth and makes no prediction about physiological abundance.
