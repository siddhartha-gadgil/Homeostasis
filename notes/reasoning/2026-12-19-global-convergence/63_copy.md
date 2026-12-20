# An area proof by copying rows of the variational equation

Use the [physical notation](04_execution_trace.md). Put F, J, O in
compact positive ranges and give N a positive lower bound. There is a
common finite threshold such that global convergence holds if
\[
                 \min\{BD/(C+D),D,I\}
\]
exceeds it. There are **no restrictions** on positive A, b, k, E or R
and no upper bound on N or dilution. The conclusion at zero growth
uses the usual boundary classification and exception in 04.

Compared to [62](62_fast_area.md), release from the dephosphorylation
complex no longer needs to be fast. Compared to [61](61_area.md),
neither effective binding rate nor the totals need be bounded. The
argument proves exponential area decay even if the four derivatives
of the association fluxes are replaced by arbitrary bounded,
continuous, nonnegative functions of time. The fast threshold is
independent of their bounds. The decay exponent need not be.

The proof uses the backward paths of copying processes as in the
[graphical construction of voter models](https://sites.math.duke.edu/~rtd/DoG/Chapter7.pdf).
All random events below are devices for solving a deterministic
linear ODE. The biochemical model is unchanged.

## Exact representation

Use two tangent vectors in the coordinates of 62 after removing
dilution. Denote their six rows (each in the plane) by
\[
 (x,g,h,y,z,s)=(-S_1,S_2,Y_1,Y_2,Y_3,-Y_4).
\]
In particular y,z here are cumulative tangent coordinates. Use
independent Poisson clocks with the following updates. Within a row
of the table all assignments use the old values.

| Clock | Update |
|---|---|
| F | $x\gets z$ |
| O | $g\gets g-h,\ h\gets0$ |
| J | $x\gets x-s,\ g\gets g-s,\ z\gets z-s,\ s\gets0$ |
| N | $h\gets0$ |
| $u=k y_{\rm free}$ | $h\gets y$ |
| $v=k a_{\rm free}$ | $h\gets g$ |
| A | $y\gets h$ |
| B | $y\gets z$ |
| C | $z\gets y$ |
| D | $z\gets x$ |
| I | $s\gets0$ |
| $br_{\rm free}$ | $s\gets x$ |
| $bp_{\rm free}$ | $s\gets g$ |

Call just the first three clocks slow, with total rate $M=F+O+J$.
All other clocks are called copies, including resets to zero.
Each update matrix U has $U-1$ of rank one. Hence
$\wedge^2 U-1=(U-1)^{[2]}$, where the right side is the additive
compound. The sum of the rates times $U-1$ is exactly the tangent
matrix of 62. By conditioning on the next infinitesimal interval,
the expected vector of all fifteen row determinants follows the
required area equation. The [symbolic and finite checks](computations/verify_copy.py)
verify these identities and the elementary configurations below.

Write Dm for the maximum absolute pair determinant. Copies cannot
increase it. At each slow event it increases by a factor at most
four, by bilinearity. Consequently over bounded intervals all moments
of this growth bound are uniform.

## Two families of starting states

Rows are understood up to a common change of planar basis of
absolute determinant one. Write e,f for the standard basis.

* R has $x=e,g=f$ and all other rows in $\{0,e,f\}$. These 81
  determinant vectors span the entire area space, by the finite check.
* Dp has $(x,g)$ equal to $(e,0),(0,e),(e,e)$ and the four other
  rows integral in this basis with both coefficients bounded in
  modulus by two and f coefficient bounded by one. A configuration
  with Dm zero is always called dead. It stays dead.

For initial data in R, copies preserve R. Stop at the first of
the following triggers.

1. A loss occurs at F with $z\ne x$, at J with $s\ne0$, or at O
   with $h=g$. The new state is dead or in Dp. Indeed x,g collapse
   to one direction, and every remaining row has determinant at
   most one in modulus against that direction. For J, where the
   surviving direction can be $e-f$ or $f-e$, complete it by e.
2. A warning occurs at O with $h=x$ and at least one of y,z,s
   equal to g. In this case x,g remain a basis but the old g can
   still be copied.

Every other slow event preserves R. In particular an O shear when
$h=x$ is harmless if there is no stored g. All equality and colour
tests during an R segment use the current pair x,g.

## Copy estimates

Set $\ell=\tfrac12\min(BD/(C+D),D,I)$. In a time interval without
slow events, trace a row backwards along the arrows that last wrote
it. The path stops at a reset or when it reaches x or g. The transient
rows h,y,z have backward rate matrix
\[
 Q=\begin{pmatrix}
 -N-u-v&u&0\\ A&-A-B&B\\0&C&-C-D
 \end{pmatrix}.
\]
The vector $w=(1,1,1-D/(2(C+D)))^\top$ satisfies
$Qw\le-(N+v,\ell,\ell)^\top$.
The s path leaves s at rate at least I. These facts give three
bounds for an interval of length t.

* Survival to its beginning from any of the four rows has probability
  at most $2e^{-\min(N,\ell)t}$. For two paths in h,y,z the
  probability of surviving separately is at most $4e^{-\ell t}$.
  Until they meet, paths use independent clocks, and at least one
  is in y,z. Apply the same weighted comparison with product weights,
  killing on meeting.
* For a path starting at a specified terminal row, the integral over
  possible earlier times of the probability of being in y,z,s is
  at most $2/\ell$. Indeed the expected weight decreases at least
  at rate $\ell$ times this probability, giving the claim even with
  time-dependent rates. Use weight one for s and zero after killing.
* The probability of surviving with at least a time a spent in y,z
  is at most $2e^{-\ell a}$. Multiply the surviving path weight by
  the exponential of $\ell$ times the accumulated occupation of y,z.
  Its expectation cannot increase by the displayed inequality for Q.

These comparisons follow by differentiating expectations in backward
elapsed time. They require no upper bound common to the copying rates.

## A bounded interval starting in Dp

We use a fixed time T large enough that, conditional on no slow clocks,
all four transient rows descend from x,g or zero by T with probability
at least one half, by the first estimate. Thus Dp dies with probability
at least $p_0=e^{-MT}/2$ (use the upper bound on M).

Apart from an event of probability $O_T(1/\ell)$, the state at T
is dead or in R or Dp. To prove this first consider an auxiliary
calculation discarding y,z,s (setting them to zero) just after each
slow event. At the first slow event or T, whichever comes first,
the s row has forgotten its initial value and there is at most one
distinct surviving initial ancestor among h,y,z, except with probability
$O_T(1/\ell)$. Integrate the separate survival bounds against the
bounded first-event density and include the endpoint T.

If there is a noncollinear survivor H, use e,H as basis. All three
rows h,y,z belong to $\{0,x,g,H\}$ and s belongs to $\{0,x,g\}$.
After a slow event with the discard, the core x,g,h is dead, regular
(as in R), or dependent with one independent h (as in Dp).
This follows by substitution, including the possibility $x=g$.
Between events only one extra ancestor h can again be used. Starting
from R the discard also removes every warning. Induction proves the
terminal assertion in the auxiliary calculation.

For the true calculation the two outcomes agree if no discarded row
is read by a backward path from the next slow event just before its
update, or from T. To bound the exceptional probability, sum over
consecutive slow events at times $s<t$ and over the final interval.
Their joint densities are bounded by $M^2$ and M respectively. For
fixed t integrate backwards in s and use the second copy estimate
for each terminal row. The resulting probability is $O_T(1/\ell)$.
By Cauchy–Schwarz and the moment bound, the expected Dm on the
exceptional event tends uniformly to zero.

## Charging warnings to losses

Here the estimate must be relative. A loss can be arbitrarily rare
when the association rates are large. Start in R and write $\tau$
for the first trigger. For any particular bounded coefficient family
there is a uniform finite bound on $\mathbb E\tau$ over starting
times. Indeed in a unit interval prescribe in order the clocks
N,A,C,F and no others, so $h,y,z$ become zero and F gives a loss.
This has a positive lower probability for that family.

Let $p_i(t)$ denote the probability of still waiting at time t
and of row i equalling the current g, for $i=h,y,z,s$. Let L be
the probability of a loss at the trigger. Integrating the hazards,
\[
       O\int p_h+J\int p_s\le L .
\]
All unmarked integrals run from zero to infinity. Define the column
$p=(p_y,p_z)^\top$ and
\[
 H=\begin{pmatrix} A+B&-B\\-C&C+D\end{pmatrix},\qquad
 W=(1,1)H^{-1}p(0).
\]
Then $p'\le-Hp+(A p_h,0)^\top$. Killing only decreases these
probabilities, and a non-triggering shear changes no y,z colour to g.
As in 62, $H^{-1}$ is nonnegative, its entries are $O(1/\ell)$
by the determinant formula, and $H^{-1}(A,0)^\top\le(1,1)^\top$.
Consequently
\[
 \int(p_y+p_z)\le W+2\int p_h,\qquad
 1-L\le O\int(p_y+p_z+p_s)\le K(W+L).
\]
Here and below K is a uniform constant independent of the association
rates. In particular $W=O(1/\ell)$, so **L is uniformly bounded
below** for large $\ell$. This lower bound concerns the eventual
type of the trigger, regardless of the waiting time.

After a warning wait an additional independent time uniform on
$[\delta,2\delta]$. The expected Dm on outcomes with any additional
slow event during this wait is $O(\delta)$ by the Poisson growth
bound. With none, failure to be in R requires that some copy of the
old g in y,z,s survive to the end of the wait. For s this probability
is at most $e^{-I\delta}$. For h,y,z split the backward paths
according to whether their occupation time in y,z during the wait
is at least $a>0$. The long part has probability at most
$6e^{-\ell a}$ by the third estimate.

For the short part fix the endpoint t, and integrate over the
possible warning times r in $[t-2\delta,t-\delta]$ with $r\ge0$.
Remove the proposed O event at r and use the same copy clocks.
There are no slow events between r and t. A surviving path of the
specified kind is in y,z at r, so removing the event leaves its
value unchanged. In the calculation without the event the process
is still waiting at t and the terminal row equals g. For each fixed
realization without that event the set of eligible r has length
at most a, since only times spent in y,z before accumulating a
units of such backward occupation count. The density for inserting
the O event and choosing the delay is $O/\delta$, with O the rate.
This insertion formula follows directly by conditioning on the
ordered Poisson times, whose density gains a factor O for one extra
specified event. Thus the total short-part probability is at most
\[
           (Oa/\delta)\int(p_h+p_y+p_z)\le K a/\delta .
\]
This step accounts for the possibility that a very fast clock writes
a stored value into h immediately after the shear. An estimate at
deterministic starting times alone would not suffice.

Combining, the unconditional expected Dm contributed by warnings
which do not return to R after the extra wait can be made arbitrarily
small. First choose small $\delta$, then small $a/\delta$, and
finally large $\ell$. The bound is uniform in the starting R state.

## Closing the estimates

For finite horizon Ht let $B_R,B_D$ be the suprema of
$\mathbb E\int_0^t {\rm Dm}(s)\,ds$ for $0\le t\le{\rm Ht}$,
all starting times, and the two respective families. Fix the
coefficient functions, with their individual bounds. Put
$B=\max(B_R,B_D)$. It is finite by the growth bound. For arbitrary
initial rows with determinant norm d the same expectation is at most
$K_0 d B$ for a fixed finite constant: expand their determinant vector
in a basis selected from R and use linearity along every clock path.
The same estimate applies to the remaining horizon at a stopping
time, conditional on the current state.

Starting in Dp, charge the first T units by a uniform constant, then
use the death probability and terminal estimate to obtain
\[
                  B_D\le K_T+(1-p_0/2) B
\]
for large enough $\ell$. Indeed on exceptional outcomes use the
basis bound and choose the expected exceptional Dm below
$p_0/(2K_0)$. Starting in R, charge the waiting time and the extra
delay by a finite constant K' which may depend on the individual
bounds. At a loss use the preceding Dp estimate. At a warning use
B after a successful return, and the basis bound on the other
outcomes. Thus, writing $L_*>0$ for the uniform lower bound on L,
\[
 B_R\le K'+K_T+(1-L_*p_0/2+\varepsilon)B .
\]
Choose the warning estimate so $\varepsilon<L_*p_0/4$. When the
horizon expires early the omitted continuation costs are nonnegative,
so the same inequalities hold. The resulting bound on B is independent
of the horizon.

In particular the deterministic area propagator has integrable
operator norm uniformly in the starting time, by the finite spanning
set and the expected determinant formula. This implies exponential
decay directly. If the common integral bound is K, some time within
$2K+1$ units gives norm at most $1/2$. Iterate these choices, using
the uniform propagator bound on short intervals from the Poisson
growth estimate for the remaining fraction. The times cannot
accumulate since the coefficients of the given system are bounded.
Restoring dilution gives the additional factor $e^{-2mt}$. The
[transverse argument](36_transverse.md) now excludes any failure of
global convergence, as in 61.

## Removing the lower bound on N

There is a second version. Keep the compact positive ranges for
F,J,O and replace the lower bound on N by
\[
                \frac{AC}{A(C+D)+BD}\ge\pi_0>0.
\]
This is the fraction of ATP-bound enzyme at equilibrium in the
isolated three-state nucleotide chain. Allow arbitrary $N>0$,
including sequences tending to zero.

Only the positive probability of death from Dp needs a new
argument. Indeed, the finite individual waiting-time argument
requires only that N is positive for each system. All the weighted
estimates using occupation of y,z or survival of separate paths
are independent of any lower bound on N.

Use $T=3$. Consider only copies, marking h,y,z initially and
marking a row later if its ancestor is one of these three initial
rows. In this paragraph resets and copying x or g erase marks.
Set $\epsilon=\pi_0/16$. If all marks have vanished by time 3
with probability at least $\epsilon$, the no-slow-event outcome
already gives the required death probability, up to the probability
$e^{-3I}$ of remembering the initial s.

Otherwise, with probability at least $1-\epsilon$ a backward path
from some terminal row survives all the way. Along that path at
earlier times the visited row is marked. Its time away from h is
bounded by the sum of y,z occupation times of the three paths from
the terminal rows, with expectation at most $6/\ell$. Thus, writing
$m_i$ for mark probabilities,
\[
                \int_1^2 (1-m_h)\le\epsilon+6/\ell .
\]
The two equations for $m_y,m_z$ are exactly the linear filter with
matrix $-H$ above, driven by $(A m_h,0)^\top$. Integrating over
$[1,2]$ gives
\[
       \int_1^2 m_z\ge \pi_0\int_1^2 m_h-O(1/\ell).
\]
Consequently the integral of the probability that both h and z
are marked at time t over this interval is at least $\pi_0/2$
for sufficiently large $\ell$, by the union bound.

For $t\in[1,2]$ and $r\in[0,1/2]$, follow both marked paths
backwards from t to r. The probability they have survived separately
is at most $4e^{-\ell/2}$. The integral in r of the probability of
finding a surviving h path in y,z is at most $2/\ell$. Therefore
the double integral of the probability that **both** paths occupy
h at r is at least $\pi_0/8$ for sufficiently large $\ell$.

Insert exactly two slow clocks, O at r and F at t, with density
$OF e^{-3M}$. In the auxiliary calculation O sets h to zero.
The two backward paths ensure that both h and z are zero just
before F. Indeed they reach h at r without reading x or g or
another discarded row at r. The F event sets x to zero and
discarding y,z,s leaves only g, so the area vanishes. The
probability of disagreement with the true terminal state is
$O_T(1/\ell)$ by the same consecutive-event estimate as before.
This proves a uniform positive death probability and completes
the second version.
