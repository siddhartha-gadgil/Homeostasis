# A fixed point index criterion using only two varying associations

Keep the setting of [153](153_periodic.md), with arbitrary positive
kinetics, prescribed totals, and either positive growth or zero
growth above threshold. Write $P_T$ for the period map on the
six-dimensional class and M for its derivative at a fixed point.

**Theorem.** Autonomous global convergence is equivalent to the
following exclusion. For some $\delta>0$ independent of period,
there is no positive periodic response to smooth T-periodic changes
of the two associations of relative sup norm below $\delta$ with
\[
                    \det(\mathrm{Id}-M)<0 .
\]
It even suffices to test hyperbolic responses at integer periods.
Hyperbolic here means no eigenvalue on the unit circle.

More precisely, failure implies inputs of integer periods tending to
infinity, tending to zero in every fixed smooth norm, with finitely
many positive responses, all hyperbolic. Besides the attracting local
response, there are a **positive even number** of others. Half have
each index sign. Every one of these other responses has time variance
bounded away from zero in every species. In particular at least one
has a real multiplier strictly greater than one. These properties
hold on open sets of inputs for each of the chosen periods, allowing
a smaller variance bound. There is no assertion of multiple stable
responses. We lose the restriction to one short pulse of 153.

The mathematical advantage is that excluding just an odd number of
real expanding multipliers above one for weak periodic interventions
would settle the autonomous question, without controlling all directions
or even ruling out every instability directly. The prescribed variables
are the two association rates, with all other kinetic parameters fixed.
This does not mean that changing osmolarity realizes the interventions.

## Moving a periodic response off the unit circle

Fix a smooth input with a positive periodic solution x(t), and let e
be the positive autonomous equilibrium. For $0\le u\le1$ set
$x_u=(1-u)x+ue$. Denote the actual association constants by
$b(t),k(t)$ and the baseline values by $b_0,k_0$. Set
\[
 b_u(t)=\frac{(1-u)b(t)p(t)r(t)+u b_0 p_e r_e}{p_u(t)r_u(t)},
 \qquad
 k_u(t)=\frac{(1-u)k(t)a(t)y(t)+u k_0 a_e y_e}{a_u(t)y_u(t)} .
\]
These are smooth positive periodic functions. The ODE is affine in
state and the two association fluxes treated as independent variables.
Thus $x_u$ solves it exactly for these inputs. The coefficients of
the variational equation, hence the period matrix $M_u$, are analytic
in u on a neighbourhood of the interval. This follows for instance
by the locally uniformly convergent iterated integral expansion with
complex u, as all denominators stay away from zero for fixed T.

At $u=1$ the spectrum lies strictly inside the unit disk by local
exponential stability. Therefore
$\det(\mathrm{Id}-M_u\otimes M_u)$ is analytic and nonzero at one.
Any multiplier of modulus one would force a zero, by taking its
product with its complex conjugate. Arbitrarily small positive u
therefore give hyperbolicity. This step requires neither a rank test
for matrix-valued controls nor a change in the reaction list.

## Finiteness and the index sum

Use the closed nonnegative class for positive growth. At zero growth
intersect it with $W\ge w_0$ using the strictly positive small
barrier of 153. In both cases we obtain a convex compact set K with
nonempty interior in the class. For all weak inputs all positive
periodic solutions lie in its interior. There are no boundary fixed
points, by the production equations along a whole periodic solution
and strict increase in the low W region at zero growth.
The period map preserves K. The
[Brouwer degree](https://www.ljll.fr/~smets/ULM/Brouwer_Degree_and_applications.pdf)
of $\mathrm{Id}-P_T$ on its interior at zero is one, by deforming
$P_T$ to a constant interior map by straight lines.

Start with the two responses of 153 for each n. At fixed period
make the remote one hyperbolic as above, keeping it remote.
It persists under small changes by the implicit function theorem.
To make **every** fixed point nondegenerate, the endpoint derivative
argument of 153 works on any interior forced trajectory as well.
The annihilating covector eliminates both time-dependent binding
derivatives identically. Use bumps inside the period. By compactness
of the fixed point set choose finitely many pairs of bumps altogether
whose coefficients give onto endpoint derivative at every fixed
point. This remains true at all zeros of $P_T(x)-x$ for sufficiently
small coefficients, by compactness and boundary exclusion.

The zero set in state and coefficient space is therefore a smooth
manifold. By [Sard's theorem](https://people.math.ethz.ch/~salamon/PREPRINTS/difftop.pdf)
choose arbitrarily small regular values of its projection onto
coefficient space. At such a value all zeros have invertible
state derivative, by surjectivity in the coefficient directions.
They are finite by compactness. They continue individually, with
no further zeros appearing under sufficiently small input changes.
Apply the interpolation step successively to any remaining
nonhyperbolic zeros, preserving the preceding open conditions.
All perturbations together may be taken smaller than $1/n$ in
the first n smooth norms, as no uniform perturbation size is needed.

The local contraction has index $+1$. Every other fixed point now
has index $\operatorname{sign}\det(\mathrm{Id}-M)$, so the remote
indices sum to zero and both signs occur. Nonreal multipliers occur
in conjugate pairs. A negative sign requires an odd algebraic count
of real multipliers above one. Conversely under global convergence
the small-input result of 153 leaves only the local response, of
positive index. This proves the equivalence.

## The additional responses also fluctuate

All remote periodic solutions avoid the fixed local trapping ball
at every phase by its forward invariance and contraction. If along
a subsequence a remote response has vanishing variance in one
species, take a weak limit of its uniform time distributions on K.
It is invariant for the autonomous flow by continuous dependence
over each fixed time interval and periodicity of the distributions.
It avoids the equilibrium and at zero growth also the exceptional
point. This contradicts [35](35_gap.md). The finitely many hyperbolic
responses and their indices persist for each period, as do the strict
variance bounds, giving the open sets asserted above.
