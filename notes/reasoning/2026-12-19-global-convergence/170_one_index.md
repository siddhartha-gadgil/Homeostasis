# The negative fixed point index test needs just one association rate

**Theorem.** In [166](166_index.md) it suffices to exclude a
negative index for small smooth periodic perturbations of **k alone**.
On failure one can choose integer periods tending to infinity and
$k_n-k$ tending to zero in every fixed smooth norm and in period
$L^2$. There are finitely many positive responses, all nondegenerate
(no multiplier one), including the local attracting response and
a positive even number of remote responses with the variance gap
and both index signs, equally often. This count persists on an open
set of single-rate inputs for each period. Unlike 166, we do not
exclude other unit-modulus multipliers. The topological criterion
now tests only binding of free OmpR-P to ADP-bound EnvZ.

## Density of nondegeneracy on the solution space

Fix the period T and any smooth positive periodic solution with
positive k(t), the other kinetic rates constant. Arbitrarily close
in any fixed smooth norms there is such a pair (solution, input)
with no multiplier one. The difficulty is preserving a chosen
response while perturbing k. We use h as a local parameter on
solutions, as suggested by [168](168_single_input.md).

Write $X=a+h$, $U=y+h$, $x=(X,z,t,c,U)$ using t in the vector
for ATP-bound sensor. Then $p=E-X-z-t-c$, $r=R-U-c$ and
\[
 x'=g(x)+R_0 a,\quad R_0=(-A,A,0,0,O)^\top,\qquad a=X-h .
\]
In particular at prescribed h the forcing is additive. The
linearization at prescribed h is exponentially stable by 168,
so the periodic initial value is locally a smooth function of
prescribed h by the implicit function theorem. It is analytic
along affine lines of h by analytic dependence of the polynomial
ODE on parameters on finite intervals. The recovered rate is
$(h'+K h)/(ay)$ where $K=N+O+m$.
Small smooth changes preserve positivity. Analytic periodic h
are dense by trigonometric approximation, and then x and k are
analytic in time as well.

Suppose some open patch of this family has only degenerate
responses. Shrink to a patch with constant positive nullity of
$\mathrm{Id}-M$ by choosing minimum nullity, with M the period
matrix at **prescribed k**. Choose an analytic member there with
$D=U-X$ not identically zero. Indeed
\[
 D'=Q(x)+(A+O)a,\quad Q=Jc-Bz-OX-mD .
\]
A perturbation of h by a smooth bump of unit height and width
$\epsilon$ changes x to first order by $O(\epsilon)$ uniformly,
by the periodic linear inverse. Its first variation of $D'$ at
the peak tends to $-(A+O)$, and one can approximate by analytic
members afterwards.

Use coordinates $(x,\eta)$ where
\[
 \eta=\log(1+D/a)/D,\qquad \eta|_{D=0}=1/a .
\]
These are analytic with $\partial_a\eta=-1/(ay)$ at fixed D.
Since $a'=P(x)-(A+K)a-k(t)ay$, $P=Bz+(N+O)X$, we have
\[
 \eta'=k(t)-\frac{P}{ay}+\frac{A+K}{y}
                +\frac{1/y-\eta}{D}\big(Q+(A+O)a\big).       \tag{1}
\]
Use the removable extension at zero. In these coordinates the
Jacobian L at prescribed k is independent of k explicitly. Write
it as $L(x,h)$ by evaluating at the indicated state. In particular
no derivative of prescribed h enters its evaluation.

Take a nonzero periodic solution w of $w'=Lw$ and a nonzero
periodic adjoint solution z of $z'=-L^\top z$. Both are analytic.
The component $z_\eta$ is not identically zero: otherwise the
adjoint annihilates variations of k, hence also the additive flux
column in original coordinates since $ay>0$. The prescribed-flux
stability argument of 168 excludes such a periodic adjoint.

## A local identity from short variations

At each fixed time s we claim that
\[
                 z(s)^\top L(x(s),h(s)+q) w(s)               \tag{2}
\]
is affine in the scalar q near zero. Here z and w are held fixed
in the new coordinates. To verify the claim take a smooth bump
$\phi$ supported in $(-1,1)$, $0\le\phi\le1$, nonzero, and
replace h by $h+q\phi((t-s)/\epsilon)$ on the time circle.
For fixed small $\epsilon$, the period matrix has constant nullity
relative to the identity for q near zero. This neighbourhood may
depend on $\epsilon$. Extend w to a periodic variation solution
$w_q$ for the new base by choosing its initial value in the moving
kernel using a fixed invertible minor and fixed free entries.

For any fixed positive differentiation order at $q=0$, derivatives
of $x_q$ are uniformly $O(\epsilon)$, and of order at least two
they are $O(\epsilon^2)$. Indeed the first derivative has localized
additive forcing, and higher derivatives have products of at least
two lower derivatives as forcing in the same periodic equation.
The derivatives of $L(x_q,h_q)$ have integral norm $O(\epsilon)$
by the chain rule. Variation of constants then gives $O(\epsilon)$
for the positive order derivatives of the fundamental matrix, hence
also for those of $w_q$ by the fixed minor construction.

Integration against the original adjoint gives
$\int z^\top(L(x_q,h_q)-L(x,h)) w_q=0$. Differentiate at zero
to any order $j\ge2$. All terms except
\[
 \int z^\top(\partial_h^j L)w\,\phi((t-s)/\epsilon)^j
\]
are $O(\epsilon^2)$: a derivative on $w_q$ multiplies an integral
of order $\epsilon$, and within L a mixed term with one derivative
on x has a localized factor or another derivative on x.
Divide by $\epsilon$ and pass to zero. Since $\int\phi^j>0$,
analyticity in the state proves (2). No high frequency perturbation
of fixed amplitude is required to stay in the patch.

## The logarithm rules out the identity

At a time with $D z_\eta\ne0$, use $\delta$ for the fixed
variation w in $(x,\eta)$ coordinates. In (2) vary a at fixed x,
so $y=a+D$. Compute Lw by differentiation using
\[
 \delta a=ay\left(-\delta\eta+\frac{1/y-\eta}{D}\delta D\right).
\]
The result in (2) is a polynomial of degree at most two in
$\eta=\log(1+D/a)/D$ with rational functions of a as coefficients.
If it is affine in a, both logarithmic coefficients vanish.
Indeed after subtracting that affine function and clearing
denominators a polynomial identity continues to $a>\max(0,-D)$.
At the finite left endpoint the logarithm diverges like a signed
logarithm of distance. Among nonzero polynomial coefficients take
the smallest vanishing order there and then the highest log power
at that order. Its leading term cannot cancel.

Only the derivative of the last term of (1) contributes to the
quadratic coefficient, which equals
\[
             z_\eta (A+O)ay\,\delta D/D^2 .
\]
Thus $\delta D=0$. The linear coefficient now equals
\[
             -z_\eta\big(\delta Q-(A+O)ay\,\delta\eta\big)/D.
\]
It vanishes for an interval of a, forcing $\delta\eta=0$.
By analyticity in time $\delta D=\delta\eta=0$ throughout.
Hence $\delta a=\delta y=0$, and the h equation at fixed input
gives $\delta h'=-K\delta h$, so $\delta h=0$. The remaining
periodic variation vanishes by 168, contradicting the choice of w.

## Counting

Apply the density result to the remote responses from 168, with
perturbations small enough to retain the convergence in all stated
norms by diagonal choice. This nondegenerate remote response persists.
At every fixed point the derivative of the period-map-minus-identity
in initial state and k input **together** is onto, since otherwise
a nonzero periodic adjoint would annihilate every k variation as
excluded above. Compactness selects finitely many k bumps giving
this joint surjectivity at all zeros. Apply the regular value
argument of 166 to the projection of the joint zero set onto
those bump parameters. At a regular parameter the initial-state
derivative is onto by joint surjectivity. The same degree sum,
boundary exclusion, variance argument and persistence as in 166
give the theorem.
