# Slow phosphotransfer, including a two-dimensional reduction

Allow $b,I,J$ to vary freely over the positive numbers. Fix compact
subsets of the positive domains for both totals and all remaining rates.
There is a $\delta>0$ such that global convergence holds whenever
\[
                   \min(J,bJ/(I+J))<\delta ,
\]
**uniformly over every dilution rate**. This includes slow catalysis,
slow association and the regime where most associations end by
dissociation and net transfer is small. The conclusions are those of
the [boundary and convergence results](04_execution_trace.md), with the
same exception for the stationary boundary start at zero dilution above
threshold.

## Coordinates and uniform bounds

Assume failures with the displayed minimum tending to zero. Work on
the compact omega sets disjoint from equilibrium as in the
[large-enzyme proof](12_large_enzyme.md). Use coordinates
\[
 X=(a,z,t,h),\quad u=y+h,\quad c,\qquad
 p=E-\mathbf1^\top X-c,\quad r=R-u-c,\quad R=I_R.
\]
The equations are
\[
 X'=\mathcal L(y)X-mX+e_z(Jc+mE),\qquad
 u'=Jc-Oh-mu,\qquad c'=bpr-(I+J+m)c.
\]
The transient generator $\mathcal L$ has transitions $a\rightleftarrows z$
at A,B, $z\rightleftarrows t$ at C,D, $a\rightleftarrows h$
at $ky,N+O$, and exit from t at F. All matrices here act on columns.
For differences one can use the first trajectory's y and the second
trajectory's a. Substituting $\delta y=\delta u-\delta h$ then adds
$k a_2$ to the transition rate from h to a, with remaining forcing
$k a_2(e_h-e_a)\delta u$. Both versions of the transient generator
have uniform exponential decay, even with time-dependent entries.
Append an absorbing state, use the path from h through a,z,t to the
exit and the corresponding suffixes, and bound the probability of
absorption in one unit of time below by a positive constant. This follows
by the same nonnegative iterated integrals as in the earlier small
enzyme proof. Dilution further increases the decay rate by m.

Write $\eta=\min(J,bJ/(I+J))$. Constants denoted K may increase from
line to line and are independent of $b,I,J,m$ along the sequence.
Scalar comparison gives
\[
 Jc\le K\eta,\qquad |X|\le K(m+\eta).
\]
The first estimate uses both $c\le E$ and $c\le bER/(I+J+m)$.
For two complete orbits,
\[
 (\delta c)'=-[I+J+m+b(r_1+p_2)]\delta c
       -br_1\,\mathbf1^\top\delta X-bp_2\,\delta u .
\]
One can also take arithmetic means for $r_1,p_2$ in this formula.
Integration from the past in the unweighted time supremum gives
\[
 J\|\delta c\|_\infty\le
       K\eta(\|\delta X\|_\infty+\|\delta u\|_\infty).
\]
Indeed one bound uses the two b terms of the decay coefficient and
the other uses $I+J$.

If m stays bounded below, $y\le u\le K\eta/m$. On $(y,h)$ use the
linear generator with transitions from y to h at $ka_1$, back at N,
exit at O from h and common dilution. Difference forcing is bounded
by $J|\delta c|+2ky_2|\delta a|$ in 1-norm. Integration gives
$\|(\delta y,\delta h)\|_\infty\le
K\eta(\|\delta X\|_\infty+\|\delta u\|_\infty)$.
The X difference equation gives the same bound for $\|\delta X\|_\infty$.
Thus all differences vanish, impossible for a failure.

## One slow coordinate

Henceforth $m\to0$. For $\lambda>0$ use the norm
$\|v\|_-=\sup_{t\le0}e^{\lambda t}|v(t)|$. Put $\epsilon=m+\eta$.
First suppose the infimum of $I+J+m+b(p+r)$ over the omega set,
divided by $\epsilon$, tends to infinity. Choose $\lambda$ tending to
zero, much larger than $\epsilon$ and less than half that infimum.
For the c estimate use arithmetic means. The weighted estimate with
coefficient $KJ$ still holds by retaining half the decay. When
$\eta=bJ/(I+J)<J$ and $I+J\gg\epsilon$, take $\lambda$ also
below $(I+J)/2$ to retain the bound with coefficient $K\eta$.
If $I+J=O(\epsilon)$, then $J=O(\epsilon)$ suffices. These cases
exhaust subsequences. Thus
\[
 J\|\delta c\|_-\le K\epsilon(\|\delta X\|_-+\|\delta u\|_-).
\]
Uniform exponential decay in the X equation and $a_2=O(\epsilon)$
give $\|\delta X\|_-\le K\epsilon\|\delta u\|_-$. Integrating the u
difference backward gives
$\|\delta u\|_-\le|\delta u(0)|+K(\epsilon/\lambda)\|\delta u\|_-$.
Consequently projection to u has a Lipschitz inverse on the omega set.
As in the earlier proof, extrema of the scalar field along the set
(where u takes its maximum and minimum) yield equilibria by uniqueness
for the Lipschitz equation. This contradicts failure.

## When two coordinates are slow

In the remaining subsequence $I+J=O(\epsilon)$ and at some point
$b(p+r)=O(\epsilon)$. We claim $b=O(\epsilon)$.
Otherwise take $b/\epsilon\to\infty$ and a complete orbit through
such a point at time zero. Put $w=p+r$. Since
\[
 w'=Ft+Oh+2Ic+mR-mw-2bpr\ge -mw-bw^2/2 ,
\]
on $[-2,0]$ one has $w=O(\epsilon/b)=o(1)$ by backward scalar
comparison (apply the inequality to $bw$). Thus $c=E-o(1)$ there.
The z and t equations give $Ft\ge K_0(m+J)$ on $[-1,0]$ for a uniform
$K_0>0$, using the forcing $Jc+mE$ first in z and then in t.
In particular $w'\ge K_0\epsilon-o(\epsilon)$ on that interval.
This by itself gives only a bound on b. For the stronger claim
apply the same argument on $[-\tau/\epsilon,0]$ for a sufficiently
small fixed $\tau>0$. Indeed $bw/\epsilon$ satisfies, in time
$\epsilon t$, the lower differential bound $-v-v^2/2$ with v its
own value, and has bounded terminal value. After an initial interval
of length one the same positive lower bound for $w'$ holds throughout.
Integration contradicts $w=o(1)$. This proves the claim.

Write $v=(u,c)$, now with $m,b,I,J=O(\epsilon)$.
The v field has size and Lipschitz constant $O(\epsilon)$ on the
bounded domain of interest. Fix $\lambda>0$ strictly below the
uniform transient decay rate. Integrating the X equation forward
from the past and v backward from zero yields
\[
 \|\delta X\|_-\le K\epsilon\|\delta v\|_-,\qquad
 \|\delta v\|_-\le|\delta v(0)|+K\epsilon(\|\delta v\|_-+\|\delta X\|_-).
\]
The omega set is a Lipschitz graph $X=\psi(v)$ with Lipschitz constant
$O(\epsilon)$.

For the planar divergence we need one more order. Define the frozen
solution
\[
 X_0(v)=-\mathcal L(u)^{-1}e_z(Jc+mE).
\]
It and its first two derivatives are uniformly $O(\epsilon)$ on the
bounded rectangle. With $W=X-X_0(v)$ one has
\[
 W'=\mathcal L(u)W+
 (\mathcal L(u-h)-\mathcal L(u))X-mX-X_0'(v)v'.
\]
The last three terms are $O(\epsilon^2)$ and their differences have
weighted norm at most $K\epsilon^2\|\delta v\|_-$ by the preceding
estimates. Hence $W=O(\epsilon^2)$ on the graph by integration.
The difference equation adds only
$(\mathcal L(u_1)-\mathcal L(u_2))W_2$ of the same order in the
weighted estimate. Thus $\psi-X_0$ has Lipschitz constant
$O(\epsilon^2)$.

Extend this remainder componentwise to the plane preserving its
Lipschitz bound, and add back $X_0$ on a neighborhood of the projected
set and its convex hull. The remainder stays $O(\epsilon^2)$ there.
Use the resulting graph in the planar equations. A fixed point of
this planar field on the projected set would give a constant full
orbit by uniqueness and the graph property. Thus by the planar
Poincaré–Bendixson theorem there is a periodic orbit on the projected
compact invariant set. Here one uses the locally Lipschitz version:
through a nonzero point a short transverse segment is crossed in
one direction by continuity, local flow boxes follow from uniqueness
and continuous dependence, and the usual ordered-crossing argument
applies.

The interior of the periodic orbit lies in its convex hull, where
$c\ge0$, $R-u-c\ge0$, and $E-c\ge0$ by linearity of the constraints.
The h component of $X_0$ is exactly
\[
 \frac{k B(D+F)}{(N+O)ACF}\,u(Jc+mE).
\]
Its u derivative is nonnegative. Thus almost everywhere the u
diagonal derivative is at most $-m+O(\epsilon^2)$. The c diagonal
derivative equals
\[
 -(I+J+m)-b\big((1+\partial_c\mathbf1^\top\psi)(R-u-c)
                         +E-\mathbf1^\top\psi-c\big)
 \le -(I+J+m)+O(\epsilon^2).
\]
Here the extension is used for $\psi$. The divergence is strictly
negative since $m+J\ge\epsilon$. Green's theorem contradicts zero
outward flux along the periodic orbit. For the Lipschitz field the
same integral follows by mollification on a neighborhood. This rules
out the final subsequence.
