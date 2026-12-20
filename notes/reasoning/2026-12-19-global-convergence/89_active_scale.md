# Slow autophosphorylation without abundance or association bounds

Fix compact positive ranges for the eight first-order constants
$A,B,C,D,I,J,N,O$ in the [physical model](04_execution_trace.md).
There exists $\delta>0$ such that
\[
                         0<F<\delta
\]
gives global convergence for **all positive b,k,E,R and all
$m\ge0$**. As in 04, at positive growth use arbitrary nonnegative
starts. At zero growth prescribe the totals, with convergence to
the boundary at and below the closed threshold and to the positive
equilibrium above it except for the stationary boundary start.

This removes the last association bound in [88](88_transfer_records.md).
Making autophosphorylation slow suffices even if concentrations and
both association constants are allowed to increase without bound.
The proof gives a qualitative sufficient condition in this model.
It does not determine a physiological cutoff.

## Local scale on the past

Take a sequence of failures with $F\to0$ and $E=1$ as in 88.
By that result we need only consider $k\to\infty$. Keep the notation
of 87 and 88. In particular $P=p+c$, $u=y+h$, $g=br,v=bp,w=ka,q=ky$.
Introduce the active sensor pool
\[
                 Z=1-P=a+h+z+t,\qquad Z'=Jc+mP-Ft .
\]
Translate **any** times on the supports of [36](36_transverse.md)
to zero and put $l=Z(0)>0$. Use hats for concentrations divided by
l. For each fixed $T>0$,
\[
 \widehat Z(s)\le e^{FT}\quad(-T\le s\le0),\qquad
 \int_{-T}^0(J\widehat c+m\widehat P)\le 1+FT e^{FT}.
                                                               \tag{1}
\]
The shifted weight in [87](87_slow_autophosphorylation.md) gives
$q\le K(F+kZ)$. Pass to subsequential limits of $l,kl$ and $kl/F$
in the extended half-line.

If $kl/F$ stays bounded then $q,w=O_T(F)$ on each such interval.
In all other cases we claim
\[
      \widehat Z\to1,\quad
      (\widehat a,\widehat z,\widehat t)\to\pi,\quad
      \widehat h\to0                                           \tag{2}
\]
uniformly on compact past intervals including zero, for the
stationary fractions $\pi$ of the nucleotide chain with resets to free sensor at the limiting dilution rate.
If in addition $kl$ has positive or infinite limit then
$\widehat y\to0$ there as well.

### Compactness at the active scale

Assume $kl/F\to\infty$, so $\widehat u$ is bounded on compact past
intervals by the shifted weight. Throughout this argument pass to
further subsequences as needed. We first show $\widehat c$ stays
bounded and identify its limiting equation. Write $W=R-u$.

If l stays bounded below, compactness of $\widehat c$ follows as
in 88 when b diverges, since P,W have bounded derivatives and
$c-\min(P,W)\to0$. For bounded b and finite limiting R take the
ordinary limiting c equation. For $R\to\infty$ consider $bR$.
At a finite limit the association term in the c equation tends
to $(\lim bR)p$ in unscaled variables since $r=R-O(1)$.
At an infinite limit $p\to0$ by comparison in
$p'=Ft+Ic-(br+m)p$, so $c=P$ in the limit. All these passages
give locally uniform limits after extraction.

Suppose now $l\to0$. Then $P\to1$ on compact past intervals and
$m/l$ is bounded by (1). If $R/l$ stays bounded then
$\widehat c\le R/l$, $p\to1$, and
\[
 \widehat c'=bp(\widehat W-\widehat c)-(I+J+m)\widehat c .
\]
At finite limiting b take this equation to the limit. At infinite
b use $\widehat c-\widehat W\to0$ by scalar comparison, since
$\widehat W'=-J\widehat c+O\widehat h+m\widehat u$ is bounded
(here O is the catalytic rate).

For $R/l\to\infty$ we have
\[
                             bR=O(l).                          \tag{3}
\]
Indeed choose a time in $[-1,0]$ with $c=O(l)$ by (1). Integrate
the c equation from $-2$ to that time to get $\int bpr=O(l)$.
On all but a vanishing part of $[-2,-1]$, $c\le\min(1,R)/4$
by (1), and $u=O(l)$ throughout. Thus $p\ge1/2,r\ge R/2$
there, proving (3). Now $c'\le bR-(I+J)c$ on the whole trajectory,
so $c=O(l)$ by comparison. Consequently $p\to1,r/R\to1$ on
compact past intervals and the limiting equation for $\widehat c$
has constant input $\lim bR/l$ and loss $I+J$.

In every case $\widehat c$ has a locally uniform limit and
$\widehat Z,\widehat u,\widehat{a+h},\widehat z,\widehat t$
have bounded derivatives on compact past intervals by their
equations. For $\widehat h$ the association constant in the
rescaled equation is $kl$. At a finite limit take the ordinary
equation. At an infinite limit use
\[
             \widehat h-\min(\widehat{a+h},\widehat u)\to0
\]
by the same scalar gap estimate as in 88. For local bounds use
a slightly longer past interval, since $e'\le K-kl\,e^2$ gives
$e\le \sqrt{K/(kl)}+1/(kl\,s)$ after elapsed time $s>0$.
This proves the required compactness.

### Rigidity of the limiting past

In the limiting equations (1) gives integrability of $\widehat c$
over the entire past. For $l\to0$, $m/l\to0$ by (1) applied for
every T since $P\to1$. For positive limiting l and positive
limiting m, boundedness and $P'=-Jc-mP$ force $P=0$, then
$u'=-Oh-mu$ forces $u=0$. The nucleotide stationary distribution
in this last case would include dilution and a free sensor source.
We treat this case separately below. For now assume $m\to0$.

In the limit $\widehat Z'=J\widehat c$ and
$\widehat u'=J\widehat c-O\widehat h$. Hence both pools have
past limits and $\widehat h$ is integrable there. All limiting
pools are bounded on the whole past by (1) and the shifted bound.
The limiting complexes tend to zero in the past by uniform
continuity. Indeed the above limiting equations have bounded
derivatives or express the complexes by minima of Lipschitz
pools. For the constant-input equation after (3), integrability
and nonnegativity force both the input and the solution to vanish
by integration from the past. For finite limiting b and $l\to0$
with bounded $R/l$ the right side is bounded as well.

If $kl$ has positive or infinite limit, $\widehat u$ has past
limit zero. Otherwise a further translated past limit would have
$\widehat h=0$ and positive $\widehat y$, forcing $\widehat a=0$
by the limiting h equation or minimum rule. Then $\widehat z$
and $\widehat t$ vanish by the nucleotide equations, contradicting
$\widehat y\le K(\widehat Z+F/(kl))$ in the limit.
If $kl\to0$, the limiting h equation instead gives
$\widehat h=0$ identically, so $\widehat u$ is nondecreasing.

For $l\to0$ and bounded $R/l$, the limiting transfer equation
with positive b, including the minimum rule at infinity, requires
$\widehat W=0$ at the past end since $\widehat c\to0$ and
$p\to1$. Thus $\widehat u$ already starts at the entire regulator
total in scaled units. If $kl\to0$ monotonicity keeps it there,
and otherwise that total is zero. Either way $\widehat c=0$.
For limiting b zero the homogeneous equation gives the same
conclusion. The case (3) was handled above.

For positive limiting l we have $kl\to\infty$ and $u\to0$ at
the past end. If R has finite positive limit and limiting b is
positive or infinite, the transfer equation or minimum rule
forces P to start at zero, hence stay zero by monotonicity.
If R tends to zero or b tends to zero with R bounded, c vanishes
directly. For unbounded R the limiting linear equation with
positive input coefficient on p or the identity $c=P$ again
forces P to start at zero. A zero input coefficient gives
$c=0$ directly.

Thus in all cases at zero limiting dilution $\widehat c=0$,
$\widehat Z=1$, and $\widehat h=0$ by the past limit of
$\widehat u$ or the homogeneous h equation. The bounded past
solution of the nucleotide chain at total one is $\pi$, proving
(2). In the previously separated case of positive limiting
dilution, replace $\pi$ in (2) by the stationary distribution of
the same chain with additional resets to free sensor at rate m.
All its entries are positive. In either case the assertion about
$\widehat y$ follows from the zero past limit and monotonic loss
of $\widehat u$ when $kl$ does not tend to zero.


## A uniform bound even for a fast fifth row

The preceding alternatives have two consequences. First
\[
                     \sup q/(1+w)=o(1) .                       \tag{4}
\]
Indeed at an arbitrary translated time use either $kl=O(F)$,
$kl\to0$, or the positive lower bound on $\widehat a$ and
$\widehat y\to0$. Second, at any chosen endpoints, after taking
subsequences either

* $w\to\infty$ uniformly on every fixed past interval, or
* w is bounded and $q\to0$ uniformly there, with $q(0)\le
  K(F+w(0))$.

For the second assertion use $q\le K(F+kZ)$ and (2) when
$kl/F\to\infty$ with $kl$ bounded. The bound on w on each fixed
past interval can be taken independent of its length for late
members by (1).

Use the six tangent rows of [88](88_transfer_records.md).
Call the comparison system the one with the two feedback
coefficients $F,q$ set to zero, retaining $H_F$ and the actual
time-dependent $g,v,w$. On intervals of length at most one the
true and comparison propagators differ by $o(1)$ in operator
norm, uniformly. To see this omit the common dilution. The
comparison core on rows 3 through 6 is substochastic, and x and
$t_1$ have bounded linear coefficients. In row 5 an extra input
$q a_1$ incurs an error at most
\[
 \sup|a_1|\,\sup q/(1+w)
       \int_s^t e^{-\int_r^t(N+w)}(1+w(r))\,dr
 \le K\sup|a_1|\,\sup q/(1+w)
\]
when solved with rows 4,6 prescribed. For clarity, the resulting
error in the whole core is small too. In the difference equations
row 5 is bounded by the running maximum error of rows 4,6 plus
this small term and $F\sup|t_1|$. Row 3 is bounded by the same
running maximum plus $F\sup|t_1|$ by scalar comparison. Rows
4,6 have bounded coefficients, so Gronwall bounds the whole error
by $o(1)$ times the supremum of the true state. The same holds
for the two fast rows. Absorption gives the asserted bound.
This also proves closeness of exterior squares on any fixed
interval by concatenation and boundedness.

Take weighted area records as in 88. The mixed and fast
determinants still obey the uniform estimate there. Indeed
on the comparison system their homogeneous propagator decays
uniformly exponentially by the tensor and trace argument of 88,
including the bounded triangular input from mixed to fast.
Choose a fixed duration giving norm less than $1/4$ for this
block. The true weighted propagator on that duration has block
norm less than $1/2$ by the preceding comparison, and bounded
input block from the six core determinants. Iteration and the
fixed-interval bounds give the estimate. Thus the normalized
first records exist exactly as in 88, with all areas uniformly
bounded on their growing past intervals.

## A fast fifth row cannot retain a record

Suppose $w\to\infty$ on each fixed interval before the record.
For the comparison core omit dilution. On any three-unit interval
with $w\ge1$, its matrix contracts areas uniformly over g,v.
Here is a direct proof. Add a zero absorbing row to make all
rows stochastic. In the column for initial row 4, the entry in
row 4 stays at least $e^{-3J}$. Row 5 acquires a uniform positive
part of this column by time one and retains it through time three,
by comparison in $d_5'=w(d_4-d_5)+N(d_6-d_5)$ with nonnegative
entries. Row 6 then has a uniform positive part on $[2,3]$.
For row 3 count both this column and the absorbing column.
On $[2,3]$ their sum has input at least a fixed positive fraction
of $I+v+g$, and loss $I+v+g\ge I$. Thus at time three every
row has either a uniformly positive absorbing part or a uniformly
positive part from initial row 4.

In the determinant expansion for any pair of terminal rows,
terms involving an absorbing entry or two copies of initial row
4 vanish. Their combined weight is uniformly positive by the
preceding alternative. The sum of absolute coefficients on
the remaining determinants is therefore bounded strictly below
one. Iterating on a sufficiently long fixed interval before the
record makes the comparison core area norm less than $1/2$
in maximum pair norm. Restoring dilution only helps. By (4)
and fixed-interval comparison the true weighted core determinants
at the record have norm at most $1/2+o(1)$ since all initial
areas are bounded. This is impossible.

## The remaining records

We are left with bounded w and vanishing q on each fixed past
interval. The proof in 88 from propagation of equality backwards
now applies locally. In detail, the bound away from one for
$|D_{56}|$ follows on each fixed interval by starting one unit
earlier with $|D_{56}|\le1$ and using its scalar loss $N+O+w$.
The same record derivatives exclude pairs 34 and 56. The cross
deficit inequalities give vanishing integrals of $g+v+w+m$ on
each compact subinterval of the open past and, for a record
using row 3, of $g+v$ through zero. Thus the limiting mixed
entries and endpoint determinants are exactly those in 88.
In particular limiting m is zero here. The only use there of
$b\to\infty$ in the endpoint argument was to show
$q(0)\le K(F+w(0))$, already supplied by the local scale.
The same strictly negative record derivative contradicts
failure, proving the theorem.
