# Zero-energy periodic orbits at a last failure

Fix all rates and totals except growth, in the setup of
[156](156_last_failure.md). On the six-dimensional class use
$x=(a,z,t,h,c,r)$ and the vector field $f_m$. Put
\[
 B_0=(e_c-e_r,\ e_h-e_a),\qquad
 Q(d)=(b\,d_p d_r,\ k\,d_a d_y)^\top ,
\]
where differences in the two omitted concentrations are fixed
by the totals. Thus the quadratic part of $f_m$ is $B_0 Q$.
Use the following autonomous polynomial Hamiltonian:
\[
 \mathcal H_m(x,z)=z^\top f_m(x)+\tfrac12|B_0^\top z|^2 .
\]
Here z as a vector denotes a covector, distinct from the free
sensor coordinate of x. The construction uses free-period
[action minimization](https://webusers.imj-prg.fr/~marco.mazzucchelli/preprints/tonelli.pdf).
Only the two association fluxes may be perturbed, so we give
the compactness and normality arguments directly.

**Theorem.** If convergence ever fails, let $m_*$ be the greatest
failing growth. There are $m_n\downarrow m_*$ strictly above it
and nonconstant periodic solutions with periods $T_n$ of
\[
 x'=f_{m_n}(x)+B_0u,\qquad u=B_0^\top z,\qquad
 z'=-Df_{m_n}(x)^\top z,\qquad \mathcal H_{m_n}=0.             \tag{1}
\]
The states x stay in a common compact interior region separated
from all limiting equilibria. We have
$0<\int_0^{T_n}|u|^2\,dt\to0$ and $\|z\|_\infty\to0$.
Every species has period variance bounded away from zero.
The errors u are additive fluxes. They can be implemented on
the orbit by changes $u_1/(pr),u_2/(ay)$ in b and k tending to
zero in every fixed smooth norm.

For each orbit abbreviate $f=f_{m_n}$ and integrate over its period.
For **every** periodic variation w and input v with
$w'=Df(x)w+B_0v$ we have
\[
                     2\int u^\top Q(w)\le\int |v|^2.        \tag{2}
\]
In particular the quadratic form on the left is nonpositive
on periodic solutions of the homogeneous variational equation.
For $d=x-e$ relative to the autonomous equilibrium at $m_n$,
\[
            \int u^\top Q(d)=\int |u|^2,\qquad
            \int |Q(d)|^2\ge3\int |u|^2 .                   \tag{3}
\]
A multiplier of the variational equation $w'=Df(x)w$ is exactly
one by the periodic adjoint. This statement treats the additive
fluxes as prescribed functions of time. Converting them to
association rates changes the variational equation.

Conversely any sequence as in (1) with the compact separation and
vanishing covectors gives failure at the limiting growth by taking
a locally uniform limit. Thus it would suffice to exclude these
special zero-energy periodic orbits. This is a conditional test,
not evidence that any such orbits exist.

## Isolating the remote motions

Work at the last failure. In the compact nonnegative class remove
a small open attracting ellipsoid around the positive equilibrium,
chosen with strict inward field on its boundary by local stability.
When $m_*=0$ also impose $W\ge w_0$ as in [153](153_periodic.md),
choosing the positive level sufficiently small. Call the remaining
compact set K. It contains a compact invariant set without equilibria
by [04](04_execution_trace.md), taking the ellipsoid and cut small
enough. No entire trajectory in K meets its relative boundary.
Indeed a zero species forces the stationary boundary exception or
contradicts the sources, the low W face points strictly inside the
retained region at interior points, and the ellipsoid face points
strictly out. The strict face arguments use both directions of time.

Fix a small $T_0>0$ such that no unforced $T_0$-periodic solution at
$m_*$ lies in K. This follows from uniform nonvanishing and bounded
derivative of the field there, by the uniform expansion of the flow
at short times. We minimize $\tfrac12\int|u|^2$ for loops staying in
K, periods $T\ge T_0$, and $L^2$ additive controls.

## Small competitors and attainment

There are competitors of arbitrarily small cost at $m_*$, by
closing integer returns to a recurrent point of the invariant set
as in 153. The endpoint derivative is onto also for additive controls,
since the input directions there only lose positive scalar factors.
Choose the closing bumps supported in the first unit interval.
The same six bump coefficients can be adjusted for small changes
of m by the implicit function theorem, because propagation during
the remaining fixed finite time is invertible. For each competitor
choose a sufficiently small positive growth increment, decreasing
to zero, to keep the loop inside K and the costs tending to zero.

For each fixed such growth the unforced system converges globally.
All starts in K therefore enter the removed ellipsoid within a common
finite time L, with room to spare. Indeed the limiting ellipsoid
remains strictly inward and contains the perturbed equilibrium.
Use continuous dependence and a finite subcover. By Gronwall and
Cauchy-Schwarz there is a positive cost below which no controlled
path can remain in K for that duration. Thus each bounded cost
sublevel at this fixed growth has bounded periods by partition into
disjoint intervals of length L. No uniformity in n is needed.

Rescale to a unit interval, extract converging periods, weak $L^2$
controls and uniformly converging paths by equicontinuity, and pass
to the integral equations. Weak lower semicontinuity gives a minimizer.
Its cost is positive, since a true periodic orbit in K is impossible.
Along the sequence these costs tend to zero. Periodic extension gives
vanishing control norms on each bounded interval, even under arbitrary
time translations, since periods are bounded below. Consequently
every translated subsequential limit is an entire unforced orbit
at $m_*$ in K. This proves uniform interiority, separation from the
faces and exclusion of periods tending to $T_0$. Retain only this
tail. In particular the minimizers are nonconstant. Period
distributions limit to invariant probabilities in K by integrating
derivatives of smooth observables and using Cauchy-Schwarz, giving
the variance assertion by [35](35_gap.md).

## Necessary equations

The same adjoint calculation as in 153 works along the minimizing
paths. It uses only the coefficient matrix $Df(x)$ evaluated on
the class and the two constant input directions, and proves onto
endpoint derivative on any nonempty interval. On unit time, with
period as a variable, the endpoint-minus-start constraint is
therefore a submersion. The endpoint is smooth in initial state,
period and $L^2$ controls, by the integral equation with additive
forcing on a finite interval. All inequality constraints are slack.
Apply the multiplier rule, or solve for six bump coefficients.
Adding $\int z^\top(x'-f-B_0u)$ to the cost in physical time,
stationarity in u and x gives (1) with periodic z. Equivalently
propagate the endpoint multiplier backwards, with initial-state
stationarity giving equality of endpoint covectors. Differentiating
in the period on unit time gives zero average Hamiltonian. It is
constant by (1), hence zero everywhere. The second derivative with
period held fixed along the constraint tangent gives (2), since
$D^2 f[w,w]=2B_0Q(w)$. These equations bootstrap to smoothness.

The adjoint is uniformly observable over unit intervals. Otherwise
normalize a sequence of failing estimates to initial norm one with
$\int_0^1|B_0^\top z|^2\to0$, using time translations. Compactness
of the paths and bounded adjoint coefficients give an adjoint limit
of initial norm one annihilating both input columns throughout the
unit interval, impossible by 153. Thus $\|z\|_\infty\to0$ by the
vanishing local costs. Equation (1) gives the same for every fixed
derivative of z and uniform bounds on all fixed derivatives of x.

Finally $d'=Df(x)d+B_0(u-Q(d))$ by quadraticity. Integrate the
derivative of $z^\top d$ to obtain the first identity of (3).
Use (2) with $w=d,v=u-Q(d)$ to obtain the second.
