# Low phosphorylation relative to complex turnover

Keep the bounds on $A,B,N,O,D+F,C/(D+F)$ in
[91](91_transfer_mixing.md), in fixed time units. There is a
common $\delta>0$ such that global convergence holds if
\[
            f=\frac{CF}{D+F}<\delta,\qquad
            \frac{f}{I+J}<\delta .
\]
Here $I+J$ can itself approach zero. Thus complexes may become
arbitrarily long lived when effective phosphorylation is sufficiently
slow in comparison. The conclusions for arbitrary association
rates, totals and growth are the same as in 91.

Use 91 unless along a sequence of failures $\sigma=I+J\to0$.
In the latter case change time to $\sigma t$, dividing **all**
rates by $\sigma$. Below the letters refer to these new rates,
so $I+J=1$, $f\to0$ and $A,B,N,O$ are between fixed positive
multiples of $M=1/\sigma\to\infty$. Also $L=D+F\ge cM$ and
$r_0=C/L$ is bounded. We check the proof under this change of
scale. The normalization $E=1$ is retained.

## Concentrations

The two estimates $Ft\le 2fZ$ and $q=ky\le K(f+kZ)$ in 91 are
unchanged because the fractions in the shifted weight stay bounded
and $A/B$ and $\beta=O/(N+O)$ stay bounded above and away from
zero. For m bounded below the proof there gives
$X=a+h\ge c_0 M/(M+m)$ and $h,y\le2f/m$. Hence
$q/(1+w)=o(1)$ with $w=ka$, even if m is unbounded.

Take $m\to0$ and again use the local scale $l=Z(0)$ at arbitrary
translated endpoints. Equation (2) of 91 holds. For $kl=O(f)$
we already have $w,q=O_T(f)$ on fixed past intervals. Otherwise
take $kl/f\to\infty$ and use the same long interval
$[-T_n,0]$ as there. In particular the integrals of
$\widehat j$ and $O\widehat h$ are bounded, where hats divide
concentrations and flux by l and $j=Jc$. The integral of
$kl\,\widehat a\widehat y$ is bounded too, by
\[
         \widehat h'=kl\,\widehat a\widehat y-(N+O+m)\widehat h
\]
and the bounded ratio $N/O$.

We show again that $\int_{-T}^0\widehat j\to0$ on every fixed
interval. Suppose this integral is at least $\eta>0$. The
inequality $j\le R$ now gives $R/l\ge\eta/T$ directly.
As in 91, choose an earlier long interval on which the integrals
of $\widehat j,O\widehat h$ and $kl\,\widehat a\widehat y$
all tend to zero. On its central unit interval $P\ge c_1>0$
as before. To show $W=R-u\ge c_1R$ for bounded $R/l$ we need
the following details.

* When $kl\to0$, take $kl T_n\to0$. Integrating the h equation
  from an early point on the chosen interval with small
  $\widehat h$ through zero shows $\int O\widehat h=o(1)$
  on this part, since the production integral is $O(kl T_n)$.
  Thus $W'=Oh+mu-j$ gives $\widehat W\ge\eta-o(1)$ on the
  central interval.
* When kl is bounded below, $\widehat u$ varies by $o(1)$
  throughout the chosen interval. A positive lower bound would
  give $\int\widehat a\to0$ on each central fixed window by
  the formation integral and small $\int\widehat h$. Integrate
  $X'=Bz-Aa-mX$ divided by $Bl$ to get $\int\widehat z\to0$
  since the endpoint terms are $O(1/M)$. Similarly integrating
  the t equation divided by $Ll$ gives $\int\widehat t\to0$.
  This contradicts $\widehat y\le K(f/(kl)+\widehat Z)$.
  Thus $\widehat u\to0$ there.

For unbounded $R/l$ the W bound follows directly. Now the last
integration in the proof of (3) of 91 uses only $I+J+m\ge1$.
It yields the same contradiction. Hence $\widehat Z\to1$ on
each compact past interval by (2) and the estimate on
$m\widehat P$ in 91. For kl bounded below, $\widehat u\to0$
there too. Otherwise $\widehat u'\le\widehat j$ gives a uniform
positive lower bound on an arbitrarily long earlier interval
by taking a diagonal sequence, contradicting the second bullet.
When $kl\to0$ the stable scalar h equation gives
$\widehat h\to0$ on fixed past intervals.

In these limits the nucleotide rows track their stationary
fractions. Indeed the equations for $X,t/r_0$ with input Z
and h are the fast equations of 90 with scalar dilution, with
$X'=B(Z-X-t)-AX+Ah-mX$. In time $Ms$ for current time s their
homogeneous block has uniform exponential decay and their input
gain is bounded by 90, since $L/M$ stays bounded below. The
scaled $t/r_0$ is bounded on compact past intervals by
$t\le2r_0 Z$. Compare on a slightly longer interval with the
stationary input $\widehat Z=1,\widehat h=0$ and absorb the
vanishing term $m/M$. In particular $\widehat a$ tends to the
positive stationary fraction along subsequences.

Consequently $\sup q/(1+w)=o(1)$ and the same two alternatives as
in 91 hold for $m\to0$. Either w is bounded below on fixed past
intervals, or $q,w\to0$ there and $q(0)\le K(f+w(0))$.

## Uniform comparison with fast output exchange

Use the core and fast tangent rows of 91, still omitting dilution
for comparison. To allow unbounded N,O we give the error estimate
explicitly. On a fixed interval starting with identical data let
$B_0$ bound the true vector norm and let $e_i$ denote the errors in
the four core rows between true and comparison systems. Write
$r=\sup q/(1+w)$. For any elapsed time s,
\[
 \max_{i=5,6}\sup_{[0,s]}|e_i|
 \le \sup_{[0,s]}|e_4|+K B_0\{r+(r+f)s\}.
\]
Indeed use the right side, with the supremum of row 4 fixed at
its final value, as a common upper barrier at each intermediate
time replacing s by that time. The extra constant absorbs the
$rw$ part of the input to row 5 via its loss w. The slope absorbs
the remaining inputs, and internal exchange between 5 and 6
preserves the bound. The same argument applies to negatives.
Row 3 is bounded by the larger running error in rows 4 and 6
plus $KfB_0s$ by comparison. Row 4 has rate $J\le1$, so
Gronwall and the fast gain estimate give $o(1)B_0$ total
error on the fixed interval. This proves uniform comparison
as in 91. The mixed and fast area estimate, exclusion of m
bounded below and normalization of first records all follow
as there.

## Mixing in the new time units

For $w\ge w_0>0$, the backwards copy chain from either 5 or 6
hits 4 within one unit with uniformly positive probability.
Indeed, before hitting 4 it is the two-state chain with rates
N,O, killed from 5 at rate w. Ignoring killing, the expected
time in 5 during the unit interval is bounded below by a fixed
positive number by the explicit two-state transition formula
and $O/(N+O)$ bounded below. Given occupation time H, the
probability of at least one killing mark is at least
$1-e^{-w_0 H}\ge H(1-e^{-w_0})$.

In the first unit, a start at 3 either remains there or departs
to 4,6 or zero. If the probability of departure is at least
$1/4$, use column 4 together with zero. In two units every
start has uniformly positive probability of ending in this
set by the hitting estimate and by staying at 4 after arrival
($J\le1$). If departure probability is smaller then $I<1/2$
and $J>1/2$. From 5 or 6 ask to hit 4 in the
first half of the test unit (the same occupation estimate holds
on a half unit). From 4 with at least half a unit left there
is a uniformly positive probability of jumping to 3 and remaining
there, since the probability of no departure from 3 over any
subinterval is at least $3/4$. From 3 at the test start use
this same survival directly.

Thus in the small-departure case the common mass on column 3 or
zero after one unit already contracts all pair determinants.
A further stochastic factor on the right cannot increase the
exterior maximum norm. In either case two units suffice.
This excludes records with w bounded below.

In the remaining case the comparison after deleting w has
independent mixing on 5,6 with rate $N+O$ bounded below.
The derivative exclusions for pairs 34 and 56 still hold,
and the latter determinant tends to zero on compact intervals
by damping. All other estimates in the final section of 91 use
only $I+J=1$, the lower bound on $N+O$, and uniform exponential
decay and input gain of the fast rows. Thus the same stationary
lift and strictly negative record derivative complete the proof.
