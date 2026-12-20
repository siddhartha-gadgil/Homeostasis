# Global convergence and periodic changes of the two association rates

**Theorem.** Fix all parameters with positive growth, or zero growth
above the closed threshold. Take the admissible starts of
[04](04_execution_trace.md), excluding the stationary boundary
point in the closed case. Replace the two association constants
$b,k$ by $b(1+\xi(t)),k(1+\eta(t))$ with smooth T-periodic inputs.
Let $\rho=\max(\|\xi\|_\infty,\|\eta\|_\infty)$.

Global convergence of the autonomous system is equivalent to the
following statement. For some $C,\delta>0$ independent of T, whenever
$\rho<\delta$ there is a unique positive T-periodic response, it
attracts every admissible start, and its maximum distance from the
unforced equilibrium is at most $C\rho$.

In fact failure implies two distinct positive periodic responses
for nonzero inputs tending to zero in every fixed smooth norm.
Periods may be taken to be integers tending to infinity, with
inputs supported in just the first unit interval per period.
One response is within $C\rho$ of equilibrium. In the other, the
time variance over a period stays bounded below for **each** of the
eight species, including free OmpR-P. The latter lower bound may
be chosen uniformly on compact parameter ranges as in
[35](35_gap.md).

Thus in the regime of [151](151_output_cover.md) small periodic
variations of the two binding rates produce a reproducible response
at arbitrary forcing frequencies. The allowed amplitude depends on
the fixed parameters, and the theorem does not assert stable coexistence
of two responses in the hypothetical failure case. A periodic solution
need not have T as its least period.

## The local response and global entry

The [local theorem](../2026-12-19-growth-stability/05_final_manuscript.md)
gives a Hurwitz derivative on the class, and in the full space for
positive growth since the two total modes have eigenvalue $-m$.
Choose the corresponding quadratic Lyapunov norm. On a small closed
ball about equilibrium the symmetric part in this metric remains
strictly negative for small inputs. With a uniform contraction
constant $\lambda>0$ the upper derivative of distance d to equilibrium
is bounded by $-\lambda d+K\rho$. Thus the ball is invariant and
the period map contracts by $\exp(-\lambda T)$, giving the local
response and the asserted bound. No derivative of an input occurs.

Suppose there is autonomous global convergence. At positive growth
choose the compact absorbing region of nonnegative states with both
totals at most twice their prescribed values. At zero growth choose
a small positive level of W of 04 below half the excess regulator
total over the set point. For small inputs the varying set point
still leaves a strictly positive margin below that level in the
identity $W'=\beta k(t)a(y-S(t))$, since $y\ge R-W$.
More explicitly $R-W-S(t)>0$ throughout the lower region.
Thus the upper region is invariant, and every nonexceptional start
enters it. Otherwise W increases to a positive limit and translating
by multiples of T gives a complete solution with W constant there.
It has $a=0$ and hence is the exceptional point by 04, impossible.
On the resulting compact region autonomous convergence and local
trapping give a common finite time to enter the half-radius ball by
a finite subcover. Continuous dependence on that finite interval,
uniform in the initial phase and period by the sup norm bound, gives
entry into the contraction ball for all sufficiently small inputs.

## Closing by two kinetic controls

Here we use the idea of closing a recurrent trajectory as in
[ergodic closing arguments](https://annals.math.princeton.edu/wp-content/uploads/annals-v158-n2-p01.pdf).
We need an exact periodic solution of a time-dependent mass-action
system and can prove the required control property directly.

On **any** interior autonomous orbit segment of length one on the
prescribed totals, the endpoint derivative with respect to pairs
of smooth controls supported in $(0,1)$ is onto the tangent space
of the class. Indeed let a terminal covector annihilate the image
and propagate it by the adjoint equation. In coordinates
$(a,z,t,h,c,r)$ write its components $(u,v,w,d,e,f)$.
Variation of constants and arbitrary bump functions imply
\[
                      e=f,\qquad d=u
\]
throughout the segment, since the input vectors are positive multiples
of the c minus r and h minus a directions. Both binding derivatives
therefore disappear from the adjoint. With $\mathcal D=m-d/dt$,
[the linear part](59_open_polytope.md) gives
\[
 \mathcal D e=J(v-e),\quad \mathcal D f=0,\qquad
 \mathcal D u=A(v-u),\quad \mathcal D d=Of,\qquad
 \mathcal D v=B(u-v)+C(w-v).
\]
Thus $v=e=f$ and $u=v-Of/A$, so $\mathcal D u=0$.
It follows that $f=0$, then $u=0$ and $w=0$, proving surjectivity.

At a failure take an ergodic invariant probability supported on a
compact interior invariant set disjoint from equilibria as in
[36](36_transverse.md). Take a point x generic for the continuous
time means of all coordinates and their squares, recurrent for the
time-one map. Write $x_n=\phi_n(x)$ along integer return times
$n\to\infty$ with $x_n\to x$. Fix six pairs of bumps with independent
endpoint derivatives, and a seventh independent of them as functions.
The implicit function theorem supplies coefficients tending to zero
that send $x_n$ exactly to $\phi_1(x)$ at time one, with the seventh
coefficient freely chosen nonzero and tending to zero. Follow the
original orbit from time one to time n, and repeat periodically.
The bumps vanish near both ends, so the controls are smooth and
converge to zero with every fixed number of derivatives. Positivity
follows from interiority and continuous dependence.

Only one unit of time was changed. Hence all eight period variances
converge to the corresponding invariant variances, bounded below by
35. This distinguishes the constructed response from the local one
and proves the dichotomy.
