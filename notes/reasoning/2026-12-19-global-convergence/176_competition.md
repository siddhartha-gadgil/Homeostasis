# One kinetic tradeoff for moderate phosphorylation

**Theorem.** In [175](175_measured.md) retain the positive equilibrium,
$R/E\ge30$ and $1/5\le x=(y_*+h_*)/R\le3/10$. Replace both kinetic
comparisons by the single sufficient condition
\[
        \alpha+9\delta\le6/5,\qquad
 \alpha=\frac{CF}{B(D+F)},\qquad \delta=\frac m{N+O}.
\]
Then there is global convergence with the same closed exception.
This includes $\alpha\le1$ at $N+O\ge45m$, allowing productive
ATP capture to be as likely as ADP binding in the closed competition.
At $\alpha\le1/2$ it suffices that $N+O\ge(90/7)m$.
The number $\delta$ is the ratio of the mean chemical residence
time of the removal complex to the growth time $1/m$.
The tradeoff is a sufficient test, without an assertion of a threshold
for instability. The experimental caveats of 175 still apply.

## Occupancy and a common input

Keep the notation and proof of 175 through (1), replacing
$B_0$ throughout by
\[
 B_0=(1+\alpha)e+\rho\delta,\quad e=1/30,\quad \rho=x+e,\qquad
 B_1=B_0+e,\quad A_0=B_0+\rho e.
\]
The proof that $\lambda\ge0$ still works since $y_*\ge5E>\alpha E$.
Put $t=h_*/E\in[0,1]$, $Y=1/(x-et)$, $P=1/(1-\rho)$. Thus
$R/y_*\le Y$ and $R/r_*\le P$. The same occupation t that can
reduce free output limits $p_*\le(1-t)E$, so the gain of
$v/(s+u+v)$ satisfies
\[
 \left|\frac{v}{s+u+v}\right|
 \le \frac{(1-t)\rho}{1-\rho t}
 \le j:=\rho[1-(1-\rho)t].
\]
Indeed $v=\lambda p_*/r_*\le m(1-t)\rho/(1-\rho)$ and the last
inequality takes the tangent of the concave fraction at zero.
For $m=0$ use $v=0$ directly.

For the common input $\eta_a$ in the two equations before (2) of
175, the squared gains sum to at most one:
\[
 \frac{|s+v|^2+u^2}{|s+u+v|^2}\le1.
\]
By the spectral theorem the sum of the two squared output norms
from this input alone is at most $\|\eta_a\|^2$. Apply
Cauchy-Schwarz with the weights $(1+\delta)Y,P$, and use the
triangle inequality for the other terms exactly as in 175.
The closing bound with the actual $1+\delta$ now gives
$T\le H T$, where
\[
 H=1.011\left((1+\delta)Y(B_0/2+j(e/2+B_1))
       +P(3B_1/2+e/2)+(1+\delta)\sqrt{Y^2+P^2}\,A_0\right).
\]
Here we increased the second weight in the square root by
$1+\delta$.

## Four exact checks

For fixed x and $\delta$ take $\alpha=6/5-9\delta$ by monotonicity.
At fixed x view H as a function of Y. The product $jY$ is affine
in Y since $etY=xY-1$, and the Euclidean norm is convex. Thus
it suffices to check $t=0,1$. At fixed t, H is convex in x. The
first term is a polynomial in $x-et$ with nonnegative coefficients
divided by $x-et$. The second is affine divided by $1-x-e$ with
positive remainder at $1-e$. In the last term both $A_0Y,A_0P$
are positive convex by the same divisions. Their Euclidean norm
is convex by monotonicity in the positive quadrant. Thus only
$x=1/5,3/10$ remain.

At each corner bound $\sqrt{Y^2+P^2}$ by the indicated rational
number (square to check). Write h for H with that replacement,
a quadratic in $\delta\in[0,d]$ for $d=2/15$. The table gives
upper bounds rounded up for its three Bernstein coefficients.

|x|t|norm bound|$h(0)$|$2h(d/2)-(h(0)+h(d))/2$|$h(d)$|
|---|---|---|---|---|---|
|1/5|0|5.16734|0.98754|0.98935|0.98059|
|1/5|1|6.14015|0.99964|0.99942|0.98786|
|3/10|0|3.65529|0.84210|0.89988|0.96152|
|3/10|1|4.03888|0.80370|0.85870|0.91748|

The quadratic at $\delta=zd$ is the weighted average with
weights $(1-z)^2,2z(1-z),z^2$. Hence $H<1$ and 175 concludes.
See the [rational checks](computations/verify_competition.py).

## Lean verification of finite-window substrate feedback

LeanTheory.SharedInput.feedback replaces the second spectral argument
by a scalar energy identity. Write D=m+u+v and normalize u,v by D.
In this paragraph W,L,M denote deviations, A,P the two multiplicative
errors, and G=(u/D)(L+A)+(v/D)(M+P). Then W'=-D(W+G), so
the integral of (2W+G)²−G² equals twice the decrement of W² divided
by D. Thus ||2W+G|| ≤ ||G||+2B with B=sup|W|/√D.

For any such pair in a real Hilbert space, a rank-one contraction Q
maps G to within 2B of 2W+G. Set F=(I−Q)/2. Then ||W+FG||≤B
and ||x−tFx||²+||tFx||²≤||x||² for 0≤t≤1. Split the two outputs
W+L+A and W+M+P using this same F and charge the pair of contributions
of A jointly. The construction can depend on the interval. No derivative
of the multiplicative errors or separate frequency calculation is needed.

EnvZFeedback and EnvZFeedbackInputs check the scalar identity, the
occupancy correction and the full physical bound Sensor.physical_feedback.
The two weights are any upper bounds for (1+δ)/y* and 1/r*, with
N any upper bound on their Euclidean length. The fixed endpoint cost
is the sum of the weights times B. Still to verify are the centered
linear-form estimates, the scalar closure and the final convergence step.

## Global convergence from the scalar gain test

Sensor.gain_convergence in EnvZGainConvergence now proves the full
dynamical implication of a strict scalar test. Take the potential l
constructed in note 175, a positive reference equilibrium x on the
prescribed totals E,R and 0≤ρ<1 with x₆+E≤ρR. Put j=share(ρ,x₇/E).
Choose a≥(1+m/K)/x₆, b≥1/x₄, N≥sqrt(a²+b²), and
B≥(1+α+λ/K)E. Write U=B+ρE, V=B+E. If

    1.011 [a(B/2+j(E/2+V)) + b((B+E)/2+V+E/2) + N U] < 1

then every nonnegative forward solution on prescribed totals tends to
x, excluding only the stationary fully phosphorylated start at m=0.
The test permits actual dimensional concentrations and can be checked
without knowing the trajectory. There is no tail hypothesis.

Strict slack allows simultaneous slight increases in the sensor gain
and both free-pool bounds. A compact observation set satisfying those
enlarged bounds contains a tail by pool_cluster. EnvZCentered uses
the zero sum to center L,M and their difference. EnvZSmallGain combines
the two finite-window bounds into T ≤ c H T + constant by using the
largest relative endpoint charge across the six coordinates. This
bounds the integrated square of every sensor deviation independently
of duration. Through every cluster point there is a complete solution
with all sensor coordinates fixed at their equilibrium values. The
removal-complex derivative then fixes free OmpR-P and the regulator
total fixes free OmpR. No local stability result is required.

## Lean closure on prescribed totals

Sensor.measured_convergence in EnvZMeasured proves the implication
for every nonnegative forward solution on the prescribed totals.
EnvZTradeoff uses exact Bernstein expansions on the unit square.
Set z = 10(x − 1/5) and w = 15δ/2. A bilinear chord in z,t bounds
the Euclidean norm of (x − t/30, 1 − ρ) from above, as certified by
expanding the difference of squares. Take α at its allowed maximum
6/5 − 9δ in the width. After clearing both positive free-pool
denominators the resulting slack is affine in t. At each endpoint,
a positive Bernstein expansion in z,w of bidegree (4,2) certifies
strict positivity. The rational constants and all polynomial identities
are checked in Lean. No sampling or floating point estimates are assumed.

## Arbitrary starting totals at positive dilution

Sensor.measured_global in EnvZMeasured and Sensor.gain_relaxed in
EnvZExcursion remove the restriction on starting totals when m > 0.
They quantify over all nonnegative forward solutions. No new rate
assumption enters. The following steps are all checked in Lean.

* Sensor.relaxation and relaxed_box put the omega-limit set S on the
  prescribed totals. Sensor.pool_cluster_box applies the pool bounds
  there. The full orbit through any point of S stays in S.
* Forward attraction on the prescribed totals implies that this orbit
  converges to x. By Sensor.past_return its alpha-limit set also contains
  x. Indeed, reverse time, extract a complete limit trajectory, reverse
  again and apply forward attraction within the closed alpha-limit set.
* Sensor.endpoint_gain controls the square-integral norm of each sensor
  deviation on [s,t] by a continuous function of the two endpoints that
  vanishes at (x,x). Retain the endpoint evaluations in the compression
  and reflection bounds and sum absolute relative errors over the six
  coordinates. The old uniform bound follows by compactness.
* Sensor.no_excursion sends s and t along returning sequences in opposite
  time directions. The energy on every fixed subinterval must vanish.
  Sensor.reconstruct fixes the remaining coordinates, so S is a singleton.

The proof does not assume Lyapunov stability or forward attraction from
off-target totals. The closed case keeps the original hypotheses.

## Initial data

Sensor.measured_initial now starts from a nonnegative concentration
vector. Sensor.initial_value proves global existence, nonnegativity
and uniqueness on future times independently of the three inequalities.
Forward.nonnegative minimizes exponentially weighted concentrations on
a finite interval. At a negative minimum, clipping the vector to the
orthant changes the field by at most the Lipschitz constant times the
absolute minimum concentration there. An exponential weight with a
strictly larger decay rate makes the derivative positive, contradicting
minimality even at the right endpoint. Sensor.finite_totals bounds both
totals and therefore every coordinate. Forward.continuation uses uniform
local existence on that box and uniqueness to glue finite solutions.

## Uniform attraction and Lyapunov stability

Sensor.measured_uniform gives one settling time for any fixed tolerance
and compact set of admissible starts. Sensor.measured_stable gives
Lyapunov stability on the orthant at positive growth and relative
to the conserved class at zero growth. Combined with measured_initial
this proves global asymptotic stability on the stated domain.

LimitPaths.family_lift lets the initial state vary as time tends to
infinity. The joint omega-limit set is compact by Sensor.common_box.
Every point lies on a complete orbit in that set, by Arzelà–Ascoli
and convergence of the derivatives on compact time intervals.
The totals converge uniformly. At zero growth compactness of the
starting set and the upper barrier for W exclude the boundary
uniformly. Sensor.pool_core and gain_core show any such compact
invariant set is contained in the equilibrium singleton. This proves
uniform attraction. Apply it on a small closed ball intersected with
the admissible class, and use Grönwall on the remaining finite time
interval. The settling time need not be uniform in the reaction rates,
dilution or distance to the excluded boundary.

## Comparing the rates to experimental time scales

EnvZComparisons solves the first-step equation in competition_odds.
The stochastic interpretation assumes this equation. In half_life,
the increasing quantity exp(Ot)(y+h) in the closed model bounds the
catalytic rate O below by log(2)/s when a positive phosphorylated pool
halves by time s. Theorem time_pairs gives the tradeoff from either
of the two doubling-time comparisons in the paper, conditional on the
same catalytic rate in both settings. Theorem kinetic_pairs gives the
rate comparisons directly. The experimental premises remain external.
