# One scalar feedback suffices for every choice of rates

Use the setting of [153](153_periodic.md), including its exception
at zero dilution. In the physical equations temporarily prescribe
the association flux $l=kay$ externally, with its usual signs in
the a, y and h balances. The other binding reaction remains nonlinear.

**Theorem.** On any compact subset of the interior of the prescribed
class, solutions driven by the same l forget their initial conditions
exponentially, for arbitrary positive kinetics and $m\ge0$. More
precisely, for a pair remaining there on $[t_0,t]$ the distance
at t is at most $C e^{-\gamma(t-t_0)}$ times its initial value,
with constants independent of the input and time interval. The
same holds for differences of the other five coordinates when
h itself is prescribed in the coordinates below.

Consequently the global convergence equivalence of 153 holds
**varying k alone**. Failure gives smooth positive periodic $k_n$
of integer periods $T_n\to\infty$ and two distinct positive
responses, one local, the other with nonvanishing time variance in
every species. For each fixed $j\ge0$,
\[
 \|k_n-k\|_{C^j}+\|k_n-k\|_{L^2(0,T_n)}\to0 .
\]
The input need not have short support, and the index count in
[166](166_index.md) still uses both rates. The condition concerns
the association of phosphorylated OmpR to ADP-bound EnvZ alone.
Convergence of an individual autonomous trajectory follows already
if this **flux** has a limit. None of these statements asserts that
prescribing an arbitrary positive flux preserves feasibility.

## Linear change of coordinates

Let $n=(a,z,t)^\top$, $U=y+h$, $s=\partial+m$, and use M from
[161](161_flux_form.md). For signed differences set
\[
 H=\Delta h,\quad v=\Delta U,\quad d=v+\Delta c=-\Delta r,\quad
 w=M^{-1}(\Delta n+H e_a-v e_z).
\]
The transformation is invertible on the class by the two totals.
In particular $\Delta p=F w_t-d$ by the column sums of M.
With $g=b r_1,\ j=b p_2$ from the two solutions we obtain
\[
 \begin{aligned}
 sH&=-(N+O)H+\Delta l,\\
 sw&=Mw+e_z v+(O M^{-1}e_z-e_a)H,\\
 sv&=J(d-v)-OH,\\
 sd&=g(Fw_t-d)-j d+I(v-d)-OH .
 \end{aligned}                                                \tag{1}
\]
Indeed $s(\Delta n+H e_a)=M\Delta n+J\Delta c\,e_z$ and
$sv=J\Delta c-OH$. The last row is the free regulator balance.
With h prescribed the last three rows use no derivative of h.

For $H=0$ the matrix on $(w,v,d)$ is Metzler. At the positive
vector $(w_0,1,1)$ with $w_0=-M^{-1}e_z$ the right sides are
$(0,0,-j)$ since $F(w_0)_t=1$. After division by these weights
the row sums are nonpositive and one has loss bounded below by
$\inf j>0$. The loss reaches v and then all three w entries by
fixed positive edges. Explicitly compare the solution from ones
with ones on a unit interval, omitting m. The deficit solves the
same linear system with source j at d. Replacing the diagonal by
a common lower bound and retaining just those fixed edges gives
a strictly positive lower bound on every deficit at one by the
exponential series. Positivity therefore gives a common strict
contraction each unit interval. This works for arbitrary measurable
g and j in bounded nonnegative ranges with j bounded below.
Adding the stable first row gives exponential decay by convolution.
It holds also for the linearization of the prescribed-flux dynamics
along **any** interior path in that compact set.

If l tends to a limit on an autonomous solution, any interior
omega set carries only one complete trajectory by comparison
from the infinite past with that constant input. Time translation
makes it constant. The boundary alternatives are covered by 04.

## Closing by replaying a single flux

At a failure take the remote positive periodic solutions of 153
for the two-rate pulses, on a common compact interior subset by
their construction. Prescribe for each period the actual output
association flux along this solution. Restore b to its baseline
value. In the resulting equation the old periodic curve has
residual supported in one unit per period tending to zero in
every fixed smooth norm and in period $L^2$.

The linearization of the restored equation along the old curve
has the uniform exponential bound just proved. Thus the periodic
inverse of $\partial-L(t)$, L the linearization, is bounded
independently of period in the sup norm and in period $L^2$.
Indeed integrate from the infinite past using the exponential
kernel and the triangle inequality for the respective norms.
For the correction solve by this inverse applied to the negative
residual plus the quadratic Taylor remainder. This contracts on
a small fixed sup ball and the correction tends to zero uniformly.
Its $L^2$ norm tends to zero by absorbing a constant times the
sup norm times the $L^2$ norm. The equations give decay of each
fixed sup derivative inductively since all fixed derivatives of
the original curves and inputs are uniformly bounded.

The corrected curve remains interior. Divide the prescribed flux
by its corrected $ay$ to obtain $k_n$. Uniform positivity gives
the asserted estimates including $L^2$, since the original rate
pulse also has vanishing $L^2$ norm. Uniform closeness preserves
the variance gap. The local response and the converse direction
are those of 153.

## The least-action test with one column

In [167](167_action.md) one can use only $B_1=e_h-e_a$ in place
of $B_0$ in the cost Hamiltonian and (1) there. Thus $u=B_1^\top z$
is scalar. The second variation (2) still holds with
$u^\top Q(w)$ replaced by $z^\top B_0 Q(w)$ and with
$w'=Df(x)w+B_1v$. The first identity of (3) becomes
$\int z^\top B_0 Q(d)=\int |u|^2$ by direct differentiation.
We do not claim the second bound of (3) in this variant.

Indeed the replay construction gives small-cost additive competitors
at the last failure by using $u=(k_n-k)ay$. At each fixed period
they persist with arbitrarily small additional cost on increasing
growth sufficiently little. To see this, the endpoint-minus-start
derivative in initial state and additive input together is onto.
An annihilator would be a periodic adjoint with $B_1^\top z=0$.
Write $Df=L+B_1D(kay)$ with L the prescribed-flux linearization.
Such an adjoint obeys $z'=-L^\top z$ and vanishes by uniform
forward stability of L, integrating the adjoint backwards.
This argument also gives the multiplier rule at each minimizer,
since (1) applies along the minimizing paths. For the uniform
estimate write the actual adjoint as
\[
              z'=-L^\top z-D(kay)^\top u .
\]
Integrate from the infinite future using the transpose forward
propagator of L. The exponential bound gives $\|z\|_\infty\to0$
from vanishing local $L^2$ costs. The compactness and free-period
steps of 167 are unchanged.

## Order of the response

All coefficients of H feeding $(w,v,d)$ in (1) are nonpositive.
Consequently, on complete solutions in a common compact interior
set, ordered association fluxes $l_1\ge l_2$ imply
$h_1\ge h_2$, $U_1\le U_2$, $r_1\ge r_2$ and $y_1\le y_2$.
Indeed solve the first row from the past, then use positivity
of the remaining propagator and past decay. The last three
conclusions already follow from ordered h. The same comparison
works from equal starting states on a finite feasible interval.
This compares whole histories, with the instantaneous value
alone insufficient for the argument.
