# Effective phosphorylation with unrestricted transfer speeds above a residence bound

In [90](90_effective_phosphorylation.md) replace compact positive
ranges for I and J by the single condition
\[
                            I+J\ge d>0 .
\]
Thus for fixed compact positive ranges of $A,B,N,O$, fixed positive
lower bounds on $D+F,I+J$ and a fixed upper bound on $C/(D+F)$,
sufficiently small $f=CF/(D+F)$ gives global convergence for every
$b,k,E,R>0$ and $m\ge0$. Use the closed classification and
stationary exception of [04](04_execution_trace.md).

The upper bound on mean residence time in the transfer complex
allows its probability of releasing phosphorylated regulator to
approach either zero or one. Neither dissociation nor catalytic
release has an upper bound. This connects slow phosphorylation
and slow catalytic release even if both become slow together,
provided the complex can still dissociate sufficiently quickly.

Two issues arise. The transfer flux can now have an arbitrarily
short response time. Also, proximity to a maximum of one area no
longer propagates in both directions across the entire graph of
[88](88_transfer_records.md). We use an integral estimate for the
flux and a two-state chain killed on exit to resolve these issues.

## No concentration of transfer flux on the active scale

Take a sequence of failures with $f\to0$, $E=1$ and compact
invariant supports as in [36](36_transverse.md). Keep the notation
and tangent equations of 90, including $L=D+F,r_0=C/L$. In
particular
\[
 Ft\le 2f Z,\qquad q=ky\le K(f+kZ),\qquad w=ka,
 \qquad Z=1-P,\quad P=p+c,\quad u=y+h .
\]
Here K denotes uniform constants which may change. We first prove
\[
                    \sup q/(1+w)=o(1).                        \tag{1}
\]
For m bounded away from zero, maximizing $P+u$ gives
$m(P+u)\le2f$. At a maximum of t we have
$t\le r_0/(1+r_0)$ throughout. Also $X=a+h$ satisfies
$X'=Bz-Aa-mX$. At a minimum of X use
$z=1-P-X-t\ge c_0-X$ for a uniform $c_0>0$ to get
$X\ge Bc_0/(A+B+m)$. Since $h,y\le 2f/m$, $y/a=o(1)$,
even for unbounded m. This proves (1) in this case.

Take $m\to0$. At arbitrary translated endpoints put $l=Z(0)$
and use hats for division by l. With $j=Jc$, as in 89 and 90,
\[
 \widehat Z(s)\le e^{2fT},\quad
 \int_{-T}^0(\widehat j+m\widehat P)\le 1+2fT e^{2fT}
                 \qquad(-T\le s\le0).                         \tag{2}
\]
If $kl=O(f)$ then $q,w=O_T(f)$ on every fixed past interval.
Otherwise pass to $kl/f\to\infty$, so $\widehat u$ is bounded
there by the shifted bound. We claim
\[
                  \int_{-T}^0\widehat j\to0                    \tag{3}
\]
for each fixed T. No compactness of the instantaneous flux is
assumed.

Suppose instead this integral is at least $\eta>0$ for a fixed
$T>0$. Choose $T_n\to\infty$ slowly with $(f+m)T_n\to0$.
On $[-T_n,0]$, $\widehat Z,\widehat u$ are uniformly bounded,
and so are the integrals of $\widehat j$ and $\widehat h$ by
(2) and $u'=j-Oh-mu$. There are earlier intervals contained
in $[-T_n,-T]$ of lengths tending to infinity where both
integrals tend to zero, by subdividing into a growing number
of equal long intervals. Work on a central unit subinterval $B_0$
of each such interval. Put $W=R-u$. We show there is a uniform
$c_1>0$ with
\[
                        P\ge c_1,\qquad W\ge c_1 R
                              \quad\hbox{on }B_0.              \tag{4}
\]
For P use $P'\le 2f Z-j$, so $\widehat P\ge\eta-o(1)$ earlier,
and $P=1-O(l)$ if l tends to zero. For W, first
$u'\ge j-(O+m)u$ gives $R/l\ge\widehat u(0)\ge c_2>0$.
When $R/l\to\infty$ the bound follows immediately.

For bounded $R/l$ take subsequential limits of kl. If $kl\to0$,
the h equation and the bounds on scaled a,y give
$\widehat h=o(1)$ on each fixed past interval. On the longer
interval its pointwise production is at most $Kkl$ in scaled
units. Choose $T_n$ initially so slowly that also $kl T_n\to0$
in this case. Its integral from $B_0$ through zero is $o(1)$ by
the scalar damping and the long preceding interval.
Now $W'=Oh+mu-j$ gives $\widehat W\ge\eta-o(1)$ on $B_0$.

If kl stays bounded below, then $\widehat u\to0$ on $B_0$.
Indeed its total variation tends to zero on the long interval
by the two small integrals and $mT_n\to0$. Were its value
bounded below, every fixed window around the midpoint would have
$\widehat y$ bounded below except on a set of vanishing length
since $\int\widehat h\to0$. Integrating the scaled h equation
between endpoints with vanishing $\widehat h$ on slightly larger
windows gives $\int kl\,\widehat a\widehat y\to0$. Hence
$\int\widehat a\to0$ on each fixed window. The scaled X equation
then gives $\int\widehat z\to0$ on interior windows, using
endpoints with small $\widehat X$. Finally integrate the t equation
on slightly larger windows to get $\int\widehat t\to0$ there.
In detail its exponential kernel has integral at most $r_0$
for the z input, and the initial contribution decays at least
at the fixed lower rate for L. Take the earlier window arbitrarily
long after passing to the limit. Thus $\int\widehat Z\to0$ on
$B_0$, contradicting the shifted bound
$\widehat y\le K(f/(kl)+\widehat Z)$. This proves (4).

Put $K_c=I+J+m$, $b_0=bJ/K_c$. From the hypothesized integral
on $[-T,0]$ we have $J\min(1,R)/l\ge\eta/T$.
On all but a vanishing fraction of $B_0$,
$c\le c_1\min(1,R)/2$ by the small integral of $\widehat j$.
Hence $pr\ge c_1^2 R/4$ there. Integrate
\[
              \widehat j'/K_c+\widehat j=b_0 pr/l
\]
from the beginning of $B_0$ to a point in its last quarter with
$\widehat j=o(1)$. Since $K_c\ge d$, this gives $b_0 R/l=o(1)$.
But $pr\le R$ globally, so comparison from the infinite past
gives $\widehat j\le b_0 R/l$ everywhere, contradicting the
hypothesis. This proves (3).

## Consequences for the binding derivatives

The integral of $m\widehat P$ on fixed past intervals also
vanishes. For $l\to0$ use $P\to1$ and (2) for arbitrarily large
fixed T to get $m/l\to0$. Otherwise this is immediate. Therefore
$\widehat Z\to1$ uniformly there. The scaled X and nucleotide
rows are compact as in 90. For $kl\to0$, $\widehat h\to0$ by
the stable scalar equation. For kl bounded below,
$\widehat u\to0$ on every fixed past interval. To see this, if
it stays positive somewhere, (3) and $u'\le j$ give a positive
lower bound throughout the earlier past up to $-T$ for some
fixed T. On a slowly growing such interval the integral of
$\widehat h$ is bounded, and a long subinterval with vanishing
integral gives the same contradiction as for (4).

Thus $\widehat a$ converges to the strictly positive stationary
fraction of 90. This proves (1) and shows that for $m\to0$,
after extraction at arbitrary endpoints, either w is bounded
below by a positive constant on every fixed past interval, or
$w,q\to0$ uniformly there with $q(0)\le K(f+w(0))$. The lower
bound can be chosen independently of the interval length, for
sufficiently late members depending on that length.


## A uniform comparison over all transfer speeds

Use [90](90_effective_phosphorylation.md)'s tangent coordinates
$d_3,d_4,d_5,d_6,x,T$, with T now the rescaled ATP variation.
Omit dilution and compare to the system deleting $-fT,q a_1$
from the first four rows, retaining the actual coefficients.
Its core is
\[
 d_3'=I(d_4-d_3)+v(d_6-d_3)-g d_3,\quad d_4'=J(d_3-d_4),
 \quad d_5'=w(d_4-d_5)+N(d_6-d_5),\quad d_6'=O(d_5-d_6),
\]
where $g=br,v=bp$. The same $o(1)$ fixed-interval comparison
as in 89 holds. For unbounded J, treat rows 3 and 4 together.
By the maximum principle their errors are bounded by the running
maximum error in row 6 plus elapsed time times $f\sup|T|$.
Row 5 has the bound in 89 by (1), leaving only row 6 for the
Gronwall estimate. The fast rows have the uniform gain proved
in 90. This also shows uniform boundedness of the undiluted true
propagator on each fixed interval. If m is bounded below away
from zero, the comparison propagator without dilution is bounded
even over all durations by the core maximum principle and fast
gain. Choose a sufficiently long fixed duration and restore
$e^{-mt}$ to get strict contraction for the true equations.
Thus [36](36_transverse.md) leaves only $m\to0$.

As in 89 and 90 take first records among the six core determinants
weighted by $e^{f^2 t}$. The triangular comparison and uniform
decay of its mixed and fast block apply verbatim. Normalize so all
weighted determinants are bounded, all six core absolute values
are at most one, and a signed core entry reaches one at zero
with nonnegative derivative.

## Mixing when w stays positive

Here we prove uniform area contraction for the comparison core
on intervals with $w\ge w_0>0$, without upper bounds on any
transfer rate. Read its substochastic rows by following the
copy equations backwards in time, with killing sent to a fixed
zero row as in [89](89_active_scale.md). An initial state in
the following chain means the index at the *later* endpoint.
Transitions in backwards elapsed time are
\[
  3\to4,\ 4\to3,\ 3\to6,\ 3\to0,\ 5\to4,\ 5\to6,\ 6\to5
       \qquad\text{at rates } I,J,v,g,w,N,O.
\]
This representation follows by conditioning on the first jump,
or by the integral equations for the rows. Only finite rates for
each individual system are needed.

In the pair $G=\{3,4\}$ count jumps to 6 or 0 as exits.
Starting at 4 maximizes survival in G to any specified later
chain time. Indeed in the two backward equations for survival
with terminal data one, the difference of values at 4 and 3 in
time remaining has damping $I+J$ and nonnegative input
$(g+v)$ times the value at 3. In particular survival from 4
can only increase if the start of the interval is delayed while
the end is fixed.

Choose H at least one with $e^{-dH}<1/16$. Use one unit of
preparation followed by a test of length $2H+1$ in chain time.
If survival from 4 during the test is at most $15/16$, both
states in G have exit probability at least $1/16$. Thus either
has a uniform positive probability of ending at 0 or 6 by asking
6 to stay put after an exit. A start at 6 can stay there throughout.
A start at 5 at the beginning of preparation has uniformly positive
probability of jumping first to 4 within one unit since $w\ge w_0$
and N is bounded. For this start or a start in G, any earlier
exit during preparation can again be followed by staying at 6
or 0. Hence every row puts uniformly positive mass on $\{0,6\}$.

Otherwise, from 4 at any time in the first $H+1$ units of the test,
survival to the end exceeds $15/16$. Without exits the two-state
distribution at the end differs from the stationary law by at most
$e^{-dH}$ in each coordinate. Choose its larger stationary
coordinate i. Subtracting the exit probability shows that the
chance to end at i is at least $3/8$. From 5 or 6 at the start of
the test there is a uniform positive chance to reach 4 within
one unit, using $6\to5$ if needed and then $5\to4$.
From 3, if exit probability during the first H units is at least
$1/16$, such an exit either kills the path or leaves at least
one unit for 6 to reach 4 before the arrival deadline $H+1$.
If instead early exit probability is smaller, compare the two
starts 3 and 4 at time H. Without exits their distributions
differ in total variation by $e^{-(I+J)H}$. Restoring exits
changes expectations of any function valued in $[0,1]$ by at
most $1/16$ for each start. Apply this to the conditional chance
of ending at i given the state at H. Thus starting at 3 the
chance is at least $3/8-3/16$. All states at the beginning of
the test put uniformly positive mass on $\{0,i\}$ at its end,
which persists under prepending the preparation period.

Either way there is a common column such that every row puts
at least a fixed positive mass on that column together with zero.
Expansion of pair determinants as in 89 gives a strict uniform
area contraction, since two choices in this same set contribute
zero. Repeating on a long fixed interval and using fixed-interval
comparison excludes the record when w stays bounded below.

## The shape at the remaining records

Now $w,q\to0$ uniformly on every fixed past interval. Pairs 34
and 56 are excluded at the record by their derivative as in 88,
using only $I+J\ge d$ and $N+O$ bounded below. Reverse orientation
to have $D_{ij}(0)=1$, $i\in G,j\in\{5,6\}$. The determinant
$D_{56}$ tends to zero throughout compact past intervals by
its stable scalar equation with vanishing input.

On each fixed interval $[-S,0]$ delete w as well as the feedback
terms in the comparison. This still changes vector and area
propagators by $o(1)$ by boundedness of the comparison propagator
and variation of constants. Drop the vanishing dilution and weight
too. In this comparison a path starting at j ends in $\{5,6\}$,
and one starting at i which exits G ends there or at zero.
Expanding the record determinant in the initial entries at $-S$
therefore bounds it above by
\[
 \Pr_i(\text{survival in G over S})+|D_{56}(-S)|+o(1).
\]
Hence survival tends to one. By the ordering above, survival
starting at 4 at **any** time of the interval back to $-S$
also tends to one, uniformly on that interval.

Consequently, for the output rows $d_i(0)$ and $d_4(s)$,
$-S\le s\le0$, the comparison vector maps differ by $o(1)$
from the ones deleting exits from G. Couple each path to the
one without exits until the first exit. Rows 5 and 6 do not
depend on G after w is deleted. The fast rows x,T therefore
also change by $o(1)$ at zero by their uniform input gain from
$d_4,d_5,d_6$. These statements concern operator norms, so all
pair minors using the specified rows have the same approximation
on the bounded normalized initial area, without requiring bounded
individual tangent vectors.

For the exit-free equations the two pairs approach their respective
stationary averages H and M at uniform exponential rates since
$I+J\ge d$ and $N+O$ is bounded below. The fast rows at zero
therefore approach
\[
             T=\zeta H,\quad x=(B/A)\zeta H,\qquad
             \zeta=(1+B/A+r_0)^{-1}.
\]
Indeed apply exponential decay of the fast homogeneous block
on the second half of the interval and the gain bound there for
the exponentially small deviations of the driving rows. The
errors in these vector maps are uniform in the rates as S grows.
First take the sequence limit at fixed S and then let S increase.
The record $D_{ij}=1$ fixes $H\wedge M$ up to vanishing errors,
so at zero
\[
 T\wedge d_j+d_i\wedge T=\zeta+o(1),\qquad
 d_i\wedge a_1=o(1),\qquad D_{i4}=o(1),
 \quad a_1=x-d_5+d_6 .
\]
Together with $q(0)\le K(f+w(0))$ this gives the same strictly
negative upper bound for the record derivative as in 90.
This contradiction completes the proof.
