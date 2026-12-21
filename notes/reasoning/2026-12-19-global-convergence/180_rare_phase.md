# Rare ADP capture at all removal and release speeds

**Lean status, 21 December 2026.** Phase.compact_exclusion checks
the proof from the localized compact flow to a contradiction in the
absence of a steady state. See the last section for precise assumptions.
The earlier verification sections record intermediate checkpoints.
Construction and localization of the flow and the other regimes remain
informal. See the [implementation plan](../../implementation-plan.md).

**Theorem.** In [177](177_rare_adp.md) drop both free pool bounds.
For compact positive ranges of $C,D,F,b,I,J,N,O,E,R$ there exists
$B_0>0$ such that $0<B<B_0$ gives global convergence for every
$A,k>0$ and $m\ge0$. Use [04](04_execution_trace.md) at zero growth,
including the boundary case without a positive equilibrium.

Thus even if removal association is arbitrarily fast relative to
ADP release, a sufficiently small effective ADP capture rate suffices
without a phosphorylation measurement. As in 177 this is qualitative.
We do not infer an intracellular nucleotide concentration.

## The remaining corner

Use 177, [178](178_rare_return.md) and [179](179_unbounded_capture.md).
Otherwise take failures with compact interior invariant sets disjoint
from equilibrium, along a subsequence satisfying
\[
 B,m,y_*,1/k,A/k\longrightarrow0,\qquad A\ge A_0>0.
\]
Use the notation $X=a+h,\ u=y+h,\ Z=E-X,\ K=N+O$ of 177 and
$W=X-L/\alpha$ of its fast binding proof. Thus
$\alpha=f/B,\ f=CF/(D+F),\ L=u+p+c+Ft/(D+F)$.
Pass throughout to limits of parameters including $1/A$.
By $Aa_*\le BE$, $a_*\to0$. The limiting equilibrium has
$0<X_*<E$, $u_*=h_*=X_*$, $r_*,p_*>0$. Indeed if $h_*=0$
in the limit then $r_*=R$, and the balances give zero sensor
total. Positive $h_*$ forces positive c,t,z,p,r.

### Complete translates cannot leave the saturated branch

At any time $Aa\le BE+KE$ on the compact sets by the scalar
a equation. Hence X and $(t,p,c,u)$ have uniformly bounded
derivatives. Also $\min(a,y)\to0$ uniformly as in 177.
Extract arbitrary complete limiting translates. Here X is
nonincreasing, $h=\min(X,u)$ and the remaining four rows obey
the fixed-X equations of 177 with this varying X. On an open
interval with $u>X$, X is constant: on any smaller compact
interval $y$ is bounded below, so $Aa\to0$ by integration in
the a equation, using $A/k\to0$.

In the limit X is bounded away from E. Indeed, at maxima of X
on the original sets $Aa\le BE$, and on each fixed past interval
X tends to the same constant since $X'\le BE$. If this constant
were E, the bounded past equation $u'=-O\min(u,E)$ would force
$u=0$, giving $a=E$ at the maximum, a contradiction.

Let $X_-$ be the past limit along any limiting translate.
The four other coordinates converge at the past end to the
unique stationary state there, since translating further back
gives only the constant past solutions of 177 with $Z>0$
(uniqueness follows by the same diameter contraction).
There $u_-\ge X_-$. Otherwise a would be bounded below at the
past end, forcing X to decrease at a fixed positive speed by
$A\ge A_0$. Write $h_-=X_-$.

In fact $u\ge u_-$ on the whole limiting path. Compare the
four rows with this stationary state as in 177. Use the same
reaction coordinates but now $\Delta z=U_4-U_1-\Delta X$.
The first row gains $-C\Delta X\ge0$, and $U_6'=O(h-h_-)\le0$
since $h\le X\le X_-$. Subtract $U_6$ from rows 1 to 4.
The result is a cooperative system with nonpositive row sums
and nonnegative forcing. The four differences from row 6 tend
to zero at the past end, hence remain nonnegative by comparison
with constant negative vectors. In particular $u-u_-=U_4-U_6\ge0$.
Wherever $X<X_-$ this gives $u>X$ and X is constant. Continuity
and the past limit exclude any such interval. All limiting
translates are thus stationary with $h=X$.

### Selecting the stationary point

On the saturated stationary curve of 177, free y strictly
decreases with X down to zero at the limiting equilibrium.
At $X=0$ we have $y=R$. It follows that all subsequential
limiting X values are at most the limiting $X_*$.
At a minimum of W, any limiting $0<X<X_*$ is impossible.
Indeed $ka\to KX/y$ there while $ka_*/X_*\to\infty$,
and $L/X>L_*/X_*$ in the limit by 177. Both terms in
(2) of 177 give positive drift when present.

If the limiting minimum X is zero, minimize instead
$\alpha W-\nu h$ with $\nu=\alpha(A+m)/(k y_0)$ and
$y_0=R/2$. Since $\nu/\alpha\to0$ these minimizing states
still have $X\to0$, $y\to R$, $L\to E+R$. As in 177 the
derivative is bounded below by
\[
 \nu k a(y-y_0)+m(L-L_*h/h_*),
\]
strictly positive for late members. Thus the sets converge
uniformly to the limiting equilibrium. Also $ka\to\infty$
uniformly: in $a'=Bz+Kh-(A+m+ky)a$ the source is bounded
below and the loss coefficient divided by k tends uniformly
to zero.

## A strict frequency inequality

On each compact invariant set take an invariant probability, brackets
for its integral, and norms in its $L^2$. Put $D_0=\|X'\|$ and
$d=X-u=a-y$. We prove
\[
                       [X'd']\ge c_0 D_0^2                     \tag{1}
\]
with a fixed $c_0>0$ for late members.

Use $h=X+(X'+mX-Bz)/A$ and $V=u+OX/A$. Then
\[
 V'=Jc-OX+OBz/A-mV .
\]
Consequently the four coordinates $b_0=(t,p,c,V)$ satisfy smooth
equations $b_0'=G(X,b_0)$ with bounded derivatives, including
when $1/A\to0$. At fixed X the limiting matrix $G_b$ is Hurwitz
by the fixed-X contraction of 177 with h prescribed as X
(take the secant coefficient zero, also valid at the corner).
The extra $OX/A$ is constant at fixed X. Differentiating,
integrating against the limiting stable exponential from the
past and absorbing $o(1)\|b_0'\|$ gives
\[
 \|b_0'\|+\|u'\|+\|z'\|\le C_0D_0 .
\]
More precisely the derivatives differ by $o(D_0)$ in norm from
the outputs of the limiting linear filters on $X'$, since the
coefficient matrices converge uniformly. We will also use the
smooth fixed-input stationary branch $b_s(X)$ for the actual
parameters near the limiting point, supplied by the implicit
function theorem. Its derivatives are uniformly bounded and
\[
                        \|b_0-b_s(X)\|\le C_0D_0.              \tag{2}
\]
Indeed subtract this branch in the differential equation and
apply the same stable exponential estimate to the forcing
$-b_s'(X)X'$. Write $z_s,u_s,d_s$ for the corresponding functions.

For the limiting derivative filters use $s=i\omega$ and put
$g=br_*, v=bp_*$ at the limit. Let
\[
 l=C+D+F,\quad P=s(s+l)+CF,\quad
 T=(s+g+v+I+J)P+gJ(s+l),\quad Q=sT+JvP.
\]
The transfer from $X'$ to $d'$ is
\[
                \frac{Q+JgCF+O T+(O/A)sT}{Q}.                \tag{3}
\]
Indeed for input amplitude x and output amplitudes t,p,c,u
of the derivative rows, $(s+l)t=-C(x+p+c)$,
$s(p+c)=Ft-Jc$, $(s+g+v+I+J)c=g(p+c)-v u$ and
$su=Jc-O(1+s/A)x$. Elimination gives (3). Q is the monic
characteristic polynomial of the four fixed-input rows.

The [symbolic check](computations/verify_rare_phase.py) expands
$\Re(N\overline Q)$ in $\omega^2$ for $N=Q+JgCF,T,sT$.
In the coefficient of $\omega^4$ subtract respectively
$1/2,0,1$ times $(CF-Jg)^2$. All remaining coefficients
are polynomials with nonnegative coefficients. For the first
case the constant is $J^2v(v+g)C^2F^2>0$ and the leading
coefficient at $\omega^8$ is one. Hence (3) has real part
bounded below by a positive constant at all frequencies.
The spectral theorem for time translations as in 175, or
Plancherel with long cutoffs, gives (1) after absorbing
$o(D_0^2)$. If $D_0=0$ all four coordinates are constant
along almost every path, and so is a by the X balance,
contradicting disjointness.

## Controlling the nonlinear error

All integrations by parts below use invariant averages. First,
\[
                       A\|a'\|^2\le C_1D_0^2 .                \tag{4}
\]
Differentiate $a'=Bz+KX-(A+m+K+ky)a$, multiply by $a'/(ka)$
and use $y'=a'-d'$ to obtain
\[
 \left[\left(1+\frac{A+m+K+ky}{ka}+
                  \frac{a'}{2ka^2}\right)a'^2\right]
 = [a'd']+\left[\frac{(Bz'+KX')a'}{ka}\right].
\]
The coefficient on the left is at least one since
$a'\ge-(A+m+K+ky)a$. Initially this gives $\|a'\|\le C_2 D_0$
by (1)'s derivative estimates and $1/(ka)=o(1)$ uniformly.
Thus $\|u''\|\le C_3D_0$ from $u'=Jc-Oh-mu$.
Now multiply the identity by A. For the first term use
\[
 A[a'd']=[(Bz'-mX')d']-[X'u'']
\]
by $Aa'=Bz'-mX'-X''$. For the other term put $j=Bz+KX$,
bounded away from zero, and $l_a=(\log a)'$. Differentiating
$l_a=j/a-(A+m+K+ky)$ and multiplying by $a l_a$ gives
\[
 [(j-a'/2)l_a^2]=[(j'-ka y')l_a].
\]
Since $a'\le j$ and $Aa$ is uniformly bounded,
$(A/k)\|l_a\|\le C_4D_0$. This proves (4).

Finally set $F_0=(A/k)\log a$ (the symbol F without a subscript
still denotes autophosphorylation). The exact equation for a gives
\[
 d=a+(A+m+K)/k-j/(ka)+a'/(ka).
\]
Using $X'=Bz-mX-Aa$ and integrating by parts yields
\[
 [X'd']=[(Bz-mX)d']+[j' F_0]+A[a'^2/(ka)].                    \tag{5}
\]
The last term is $o(D_0^2)$ by (4). The first is
$O(B+m)D_0^2$ by (2): write $z=z_s(X)+(z-z_s(X))$, and
integrate by parts against $d-d_s(X)$ for the part depending
only on X. Products of a function of X with $X'$ average to zero.

### A truncated logarithm

For fixed positive M let $F_M=(A/k)\log\min(a,M/A)$.
We will use
\[
                  \|F_M-f_M(X)\|\le C_5 (M+A/k)D_0                 \tag{6}
\]
for a Lipschitz function $f_M$ with Lipschitz constant at most
$C_5(M+A/k)$ on the interval in question. The estimates are uniform
for M bounded above. Indeed regard a as the positive solution
of $a-j/(ka)=d-(A+m+K)/k-a'/(ka)$. As a function of the right
side and j the truncated logarithm has absolute partial derivatives
at most
\[
       \frac{Aa}{ka^2+j}\le M/j,\qquad
       \frac{A}{k}\frac{1}{ka^2+j}\le A/(kj)
\]
where active, and zero above the cap. For $f_M$ insert
$d_s(X)$ for d, zero for $a'$, and $Bz_s(X)+KX$ for j.
Then (2), the first bound on $\|a'\|$ and $1/(ka)=o(1)$ give (6).

Choose a fixed large M so $F_M=F_0$. By (6),
$[z' F_0]=O(D_0^2)$, using integration by parts for
$[z'f_M(X)]$ with $z-z_s(X)$. For the part with $KX'$
instead choose $M=BE$. Wherever $Aa>M$ one has $X'<0$.
Thus
\[
          [X'F_0]\le[X'F_{BE}]\le C_5(BE+A/k)D_0^2
\]
by (6), subtracting a function of X. It follows from (5) that
$[X'd']\le o(D_0^2)$, contradicting (1). This completes the proof.

## Lean verification of the linear calculation

[EnvZPhase](../../../LeanTheory/Design/EnvZPhase.lean) proves more than
the coefficient check. In LeanTheory.CRN.Design.Phase, certificates proves
positivity of the pairing for Q/2 + JgCF and nonnegativity for T and sT.
Thus frequency gives real part strictly greater than 1/2 for (3), even
for O or inverse A zero. Theorem eliminate derives the numerator identity
before division, and dissipation bounds the pairing with the input for
any solution of the frequency equations. These statements concern the
limiting rows. The passage to invariant averages, the limiting argument
and nonlinear estimates require separate verification.

[EnvZAverage](../../../LeanTheory/Design/EnvZAverage.lean) proves the
exact averaged inequality without the spectral theorem for the full flow.
Take the complex span K of the five signals in the ambient inner product
space and compress differentiation by orthogonal projection onto K.
Integration by parts makes the compression skew symmetric. All four
rows survive projection, including the derivative of the input in the
last row. Diagonalize the compression multiplied by minus i and sum
dissipation on its orthonormal eigenbasis. Theorem Phase.projected gives
this implication for any finite K with a skew derivative into the ambient
space, with no assumption that K is invariant. Application to invariant
measures and control of residuals still need verification.

### Direct perturbation proof of (1)

[EnvZResidual](../../../LeanTheory/Design/EnvZResidual.lean) and
[EnvZPerturbation](../../../LeanTheory/Design/EnvZPerturbation.lean)
replace the comparison with exact filtered signals for (1).
Freeze the limiting rates. Use x = X', w = (p+c)', and the corrected
amplitude u = V' − (O/A)_lim x. The physical u' is u − θx where
θ = (O/A)_actual − (O/A)_lim. This choice avoids any error term
proportional to X''. Use t,c for their derivative amplitudes.
Write S for the sum of the five squared norms and R for the sum of
the four squared residual norms in the limiting rows.

Phase.robust homogenizes the frequency to (a,b), with (1,ω) the usual
chart, and takes unit spheres for frequency and amplitude. On zero residuals
the supply Re⟨x,x−u⟩ − |x|²/4 is strictly positive. At a = 0 only
u = −(O/A)_lim x survives alongside x. For a ≠ 0, zero x forces zero
u by elimination and then zero c,w,t. Compactness gives a positive
lower bound after adding M times the squared residual. Rescaling back
only enlarges the available penalty since ‖(1,ω)‖ ≥ 1.
Phase.energy_bound converts product norms to sums of squares.

Phase.perturbation sums on the compressed spectral basis. For constants
ε,η > 0 depending only on the frozen rates, R ≤ η S implies
ε S + ‖x‖²/4 ≤ Re⟨x,x−u⟩. Phase.recover gives (1) with 1/8
for θ ≥ −1/8 and bounds S by (3ε/2+1)‖x‖²/ε².
The application uses uniform convergence of the differentiated row
coefficients to give R = o(S) in the sense R ≤ o(1) S. This application
and construction of the skew derivative on invariant averages are
still informal. The stable exponential argument for (2) is separate.

### From pointwise derivatives to invariant averages

[EnvZInvariant](../../../LeanTheory/Design/EnvZInvariant.lean) now
proves this passage. Phase.uniform_derivative integrates the continuous
derivative in the space of continuous functions, then evaluates at
each point. Phase.translate_derivative passes through the bounded map
to L². The pullbacks by measure-preserving maps are linear isometries.
Differentiation at zero thus gives a well-defined skew map from the
span of the signals to L², even in the presence of almost-everywhere
dependencies (Phase.invariant_span).
Phase.observable_bound combines this with the perturbation proof.
For any compact space with a finite invariant Borel measure, jointly
continuous translates starting at the identity, five continuous signals
and their continuous derivatives along translates, pointwise R ≤ η S
and θ ≥ −1/8 imply the integrated 1/8 estimate and the integrated
five-signal energy bound. The constants are independent of the space,
the measure and the flow. The model-specific bound on the four
residuals, compact invariant set and measure construction remain separate.

[EnvZTangent](../../../LeanTheory/Design/EnvZTangent.lean) now supplies
the pointwise error estimate by compactness on the unit sphere of
signals. Phase.nearby_estimate concludes both integrated inequalities
from the four differentiated equations with coefficient vectors in
one neighborhood of the limiting vector. Each vector includes the
two variable effective transfer speeds and the actual ratio O/A.
The neighborhood is independent of the flow and invariant measure.

### Eight-species theorem for (1)

[EnvZFlow](../../../LeanTheory/Design/EnvZFlow.lean) proves
Phase.flow_estimate from the mass-action field plus balanced synthesis
and dilution. For every limiting coefficient vector as in
Phase.nearby_estimate there is a neighborhood and a finite energy
constant. On any compact continuous realization with finite invariant
Borel measure, prescribed totals, nonzero ADP release and coefficients
in this neighborhood throughout, the eight scalar derivative equations
imply (1) with 1/8 and an upper bound on the five corrected energies.
The model bridge uses envz_field, differentiates the five polynomial
signals, and eliminates the two total derivatives. No residual or
spectral hypothesis remains. The coefficient neighborhood condition
and the existence of such a measured flow are explicit assumptions.
This supersedes the earlier status of the pointwise and averaging steps.

### Probability and strict positivity

[FlowMeasure](../../../LeanTheory/Theory/Stability/FlowMeasure.lean)
proves LeanTheory.FlowMeasure.invariant_probability for any continuous
real flow on a nonempty compact metric space. The fixed sets in the
space of probabilities for times 1/n (positive integers n) are closed
and nonempty by the discrete Krylov–Bogolyubov theorem. Common
denominators and compactness yield a common fixed measure, invariant
at all rational times, then all real times by weak continuity.

[EnvZStationary](../../../LeanTheory/Design/EnvZStationary.lean)
proves Phase.stationary_ae and Phase.strict_flow. Zero energy in the
five signals makes them vanish along almost every trajectory, using
countably many rational times then continuity. Differentiating the
vanishing first signal and using both totals forces every velocity
to vanish. Thus a nonempty compact metric flow in the coefficient
neighborhood on the prescribed totals with no steady state admits
an invariant probability with positive input energy and (1) with 1/8.
Entry into this neighborhood and the contradictory upper estimate
remain separate.

### Nonlinear identities in Lean

[EnvZLog](../../../LeanTheory/Design/EnvZLog.lean) proves
Phase.removal_identity, equation (5) for the eight-species field, by
taking the invariant mean of the derivative of
$A(ad-a^2/2-(A+m+K)a/k+j\log(a)/k)$.
Phase.capped_lipschitz proves a global two-point estimate even across
the cap. For positive a,b and j,l ≥ L > 0 write H(a,j) = a − j/(ka).
Then
\[
 |F_M(a)-F_M(b)| \le (M/L)|H(a,j)-H(b,l)| + (A/(kL))|j-l|.
\]
Indeed for c = min(a,M/A) ≥ b use log(c/b) ≤ c/b − 1.
Multiplying by l A/k gives at most
A c (H(a,j) − H(b,l) + (j−l)/(ka)), since the difference is
A c (a−b) + A l (a−c)/(ka) ≥ 0. Bound A c by M and c/a by 1,
then interchange a,b and j,l. Phase.capped_sign proves the pointwise
sign at M = BE. The averaged estimates (2), (4) and (6) are separate.

### A shorter weighted estimate for (4)

[EnvZEnergy](../../../LeanTheory/Design/EnvZEnergy.lean) proves
Phase.weighted_flow for the eight-species equations. This supersedes
the two successive multipliers in the proof of (4). Write x=X', U=u',
b=Bz'−mx, w=Jc'−Ox−mU, ℓ=a'/a. Differentiate
A(a')²/(2ka)+x²/2−xU. With j>0 and a'≤j, completing two squares gives
\[
 [A(a')^2/2+Aj\ell^2/(4k)]
 \le [b(x-U)-xw+O^2 x^2/(2A)+A(j')^2/(kj)] .
\]
The exact pointwise gap after subtracting the derivative is
$(Aa'+Ox)^2/(2A)+(A/k)((2j'-j\ell)^2/(4j)+(j-a')\ell^2/2)$.
Thus (4) follows by Cauchy–Schwarz and the grouped derivative bounds,
since A is bounded below, A/k bounded above and j bounded below.
There is no need for preliminary control of u'' or a separate
logarithmic derivative identity. Moreover (a'/(ka))² is bounded by
4/(Akj) times the second cost term, and A(a')²/(ka) is exactly
4a/j times that term. This also avoids requiring a small pointwise
1/(ka) in these two error estimates. The integrated inequality is checked.
The uniform constant deductions here are still informal.

### Replacing the stationary branch in (2) and (6)

[EnvZSecant](../../../LeanTheory/Design/EnvZSecant.lean) and
[EnvZTracking](../../../LeanTheory/Design/EnvZTracking.lean) give a
direct alternative. Write W=p+c, V=u+OX/A. For two states with the same
totals and rates, take differences denoted by lower-case z,t,w,c,u
and x=−z−t−w. The differences of (X,t',W',c',V') are
\[
 (x,Cz-(D+F+m)t,Ft-Jc-mw,
 g(w-c)-v(u+c)-(I+J+m)c,Jc-Ox+(O/A)Bz-m(u+(O/A)x).
\]
Here g uses free OmpR at the first state and v free phospho-EnvZ at
the second, each times the association rate. At zero readout, z>0
forces t>0,w<0,c>0,u<0, impossible in the last row. Negation then
forces z=0 and all coordinates vanish. This holds with C,F,v,J
positive and D,g,I,O/A,B,m nonnegative. Compactness on the unit
sphere and continuity of splicing the v coordinate give one inverse
bound L in neighborhoods of every point of a compact admissible
set (Phase.secant_uniform). In particular with s the maximum of
the four absolute velocities, the variation of free EnvZ is bounded
by L times the sum of the absolute X difference and the two speeds.
For d=a−y=X−u only the X coefficient changes to 1+L.

For any observable f with pairwise bound
$|f_i-f_j|\le H|X_i-X_j|+e_i+e_j$, take the infimum of
$f_i+e_i+H|t-X_i|$ over i. This H-Lipschitz function approximates
f within e at each state. Phase.pool_tracking supplies the two
functions above with e=Ls. Phase.cap_tracking applies the same
construction to the capped logarithm via the finite-difference theorem.
Writing J₀ for a positive lower bound on j and K=N+O, its slope bound is
$M(1+L)/J_0+A(BL+K)/(kJ_0)$ and pointwise error at most
$M(e+|a'/(ka)|)/J_0+ABe/(kJ_0)$. This yields the needed versions of
(2) and (6) without solving stationary equations. For invariant
integration one may smooth a Lipschitz scalar function by averaging
over an interval of length δ, preserving its slope bound with uniform
error at most δ times that bound.

### Averaging the Lipschitz approximants

[EnvZPairing](../../../LeanTheory/Design/EnvZPairing.lean) proves
Phase.tracked_pairing. For f,g approximated by Lipschitz functions
of X with pointwise errors e,r and second slope bound M,
$|[f'g]|\le [|f'|r+eM|X'|]$. Smooth the second approximation by
interval averages and use a primitive of the first times the derivative
of the smoothed second. No derivative of g is needed.
[EnvZUpper](../../../LeanTheory/Design/EnvZUpper.lean) applies this
to the three terms after splitting the caps. With P bounding the
speeds, |d'|, |z'|, |X'| and |a'/(ka)|, Phase.nonlinear gives
an explicit coefficient Phase.loss multiplying [P²], plus the
remaining positive term A[(a')²/(ka)]. The coefficient tends to
zero with B,m,A/k when the other arguments stay in compact ranges
with positive lower bound on j.

### Verified compact-flow exclusion, 21 December 2026

[EnvZBudget](../../../LeanTheory/Design/EnvZBudget.lean) and
[EnvZExclusion](../../../LeanTheory/Design/EnvZExclusion.lean)
now close the contradiction from the localized compact flow onwards.
Phase.compact_exclusion is the main theorem. Let p be the limiting
coefficient vector in EnvZTangent, with C,D,F,g,v,I,J positive,
O nonnegative, inverse release r nonnegative, p₈=Or and B=m=0.
Fix the limiting sensor total and K=N+O and a positive lower bound
on j=Bz+KX. There is a neighborhood of
(p,r,0,E,K,0) in which every nonempty compact metric real flow
solving the eight-species equations on prescribed totals with
positive rates, m≥0, E>0, nonnegative species, a>0 and this source
bound has a steady state. The tested data at each state are its
coefficient vector, 1/A, A/k, E, K and a. No measure is assumed.

For the constants below J₀ is the lower source bound and T the
transfer rate. Write r=1/A, q=A/k, ρ the limiting O/A and θ=Or−ρ.
The base D is (3+|θ|+|Or|) times the Euclidean length of the
five corrected velocities. It dominates the speeds in the secant
bound as well as |X'|, |u'|, |z'|, |c'|, |d'|. Put P=D+|a'/(ka)|.
The weighted cost W from Phase.weighted_flow satisfies
\[
 [W]\le C[D^2],\quad
 C=B+m+T+O+m+O^2r/2+q(B+K)^2/J_0 .
\]
Then (a'/(ka))²≤4r²q W/J₀ and A(a')²/(ka)≤4α W/J₀ for
α=max a. At that maximum Aa≤(B+K)E by the a equation.
Use this last bound for the large logarithmic cap N.
With l=Phase.loss from the preceding estimate the result is
\[
 [X'd']\le (2l+(8lr^2q+4α)C/J_0)[D^2].
\]
The full coefficient multiplying the sum of five mean squares is
Phase.factor. It is continuous and zero at B=m=q=α=0. Shrinking the
neighborhood makes the upper bound strictly below the lower bound
for positive input energy. Phase.strict_flow supplies an invariant
probability with positive input energy in the absence of a steady
state. This argument uses neither the stationary branch nor any
unchecked spectral or asymptotic estimate. Constructing the compact
flow and proving localization in this neighborhood remain separate.

### A single forward trajectory

[LimitPaths](../../../LeanTheory/Theory/Stability/LimitPaths.lean)
proves LeanTheory.LimitPaths.forward. A positive-time trajectory of a
continuous finite-dimensional field in a compact set has uniformly
bounded velocity. Extend it constantly before time one. Its translates
have compact closure in the compact-open topology by Arzelà–Ascoli.
Their cluster paths for shifts tending to positive infinity form a
nonempty compact metrizable space carrying the real translation flow.
Local uniform convergence of paths and of the continuous field applied
to them passes the ODE to each complete limiting path. Evaluation at
zero belongs to the forward cluster set.

[EnvZCluster](../../../LeanTheory/Design/EnvZCluster.lean)
proves Phase.limit_flow and Phase.steady_cluster. For a nonnegative
solution on the prescribed totals, assume its tail remains in a
sufficiently small neighborhood of the limiting data of compact_exclusion
augmented by X near X₀>0 with K₀>0. The compact flow above inherits
a source lower bound K₀X₀/2 by first shrinking to a closed neighborhood.
At a point with a=0, nonnegativity makes a'=0 on a limiting path,
contradicting the source bound. Thus compact_exclusion gives a
steady accumulation point. No two-sided existence is assumed for
the original solution. Convergence still needs an attraction or
no-return argument, and entry into this neighborhood is separate.

### Finite intervals and boundary traces

LeanTheory.SkewCompression.compress constructs a skew operator from
pairwise skew identities alone. To see why dependence is harmless,
pair a linear combination of proposed derivatives with the generators.
If the original combination vanishes, the derivative combination is
orthogonal to their span, so projecting removes the ambiguity.
For data x,d with Gram boundary form b*b − a*a (outer products),
attach the two traces a,b to x and a/2,−b/2 to d. The new boundary
form is zero by SkewCompression.corrected.

EnvZWindow proves Phase.window_margin. Write Q(x,d) for the pairing
plus M times the four squared row residuals minus ε times the sum of
the five squared norms and minus one quarter of the first squared
norm. Then Q(x,d)+Q(a,a/2)+Q(b,−b/2) ≥ 0 under the Gram boundary
identity, with ε,M uniform in the space. This gives an algebraic
finite-interval alternative to using an invariant probability.
The application to time integrals and nonlinear endpoint estimates
remain to be proved. Aim to bound the total integrated squared
velocity on long intervals and exclude recurrent excursions.

Phase.window_bound (EnvZWindowIntegral) now absorbs the pointwise
residuals and the physical output correction θ ≥ −1/8 under the L²
Gram boundary identity for any finite measure on a compact space.
It retains ε times the integrated five-signal energy plus one eighth
of the integrated input energy on the left. The trace charges on the
right use the original margin coefficient 2ε.

### Physical windows and nonlinear traces

EnvZOccupation defines occupation as the pushforward of unnormalized
Lebesgue measure on (l,h] along a continuous path into a compact
observation space. Phase.occupation_gram derives the boundary identity
using only interior derivatives. Phase.occupation_estimate applies the
five-signal bound to the eight-species field. For fixed limiting p,r
as in nearby_estimate there are N and ε>0 such that on each compact
observation space with continuous species satisfying prescribed totals,
k₀≠0 and coefficients in N, a single B works for all paths solving the
equations on the window and all l≤h. With Sᵢ the integrated squares of
the five grouped velocities, ε Σ Sᵢ + S₀/8 ≤ ∫ X′(a′−y′) + B.
Here y in the formula denotes free OmpR-P.

EnvZBoundary proves weighted_flow_window and removal_identity_window.
Add the final minus initial storage to the left of the weighted estimate,
and the final minus initial logarithmic primitive to the left of the
removal identity. These require the stated positivity or nonvanishing
conditions on the compact observation space.

EnvZTracePairing proves tracked_window. For fixed observables tracking
a scalar on a compact space the previous pairing bound holds with an
additive constant independent of path and duration. Smooth G to H with
|H′|≤M. For T′=F H′ and U′=M|F| both U+T and U−T are monotone.
Thus |T(b)−T(a)|≤|U(b)−U(a)| uniformly in the smoothing scale.
Compactness now controls the endpoint cost before passing to the limit.
Next assemble the nonlinear bound with these terms, absorb the small
errors, and pass from finite integrated energy to convergence.

### Uniform finite energy on physical windows

EnvZWindowUpper proves nonlinear_window, pay_window and upper_window.
The three tracking constants enter additively with weights 1,B,K.
The decrement of storage is charged at the dissipation weight and
the primitive decrement at unit weight. Both costs are bounded by
compactness. The factor multiplying the sum of squared velocities
is exactly the previous comparison factor.

Phase.window_energy now combines the upper and lower estimates.
For fixed limiting p,r,E₀,K₀ and source floor J>0 as in compact_exclusion,
there is a neighborhood U of the limiting regime such that on each
nonempty compact metric observation space with continuous nonnegative
species, prescribed totals, positive rates, m≥0, E>0, a>0, j≥J,
regime in U and A a ≤ (B+K) E, the integral of each squared grouped
velocity along any solution on any finite interval has a common
finite upper bound. Shrink U so |comparison|/ε<1/8 at the state
maximizing a. Subtract the estimates and divide by the positive gap.
The finite-window release cap is an explicit hypothesis. It should
hold eventually by strict inward pointing at the cap or by applying
the two-sided maximum argument on the omega limit with strict slack.
Next derive velocity decay and convergence for one forward trajectory.

### Convergence of a forward trajectory in the rare-capture neighborhood

LeanTheory.LimitPaths.through_cluster lifts every prescribed cluster point
of a bounded solution into a complete limit path. Along such paths every
continuous state observable with finite integrated square on a tail is
identically zero. Indeed the indefinite integral of the square converges,
its translates tend pointwise to a constant, and their derivatives
converge locally uniformly to the square on the limit path. This argument
needs no backwards uniqueness or local stability.

EnvZTail proves tail_cap by minimizing and maximizing a on the compact
cluster set. The source floor rules out zero at the minimum. At the
maximum, positivity implies both z<E and h<E, so the release inequality
is strict. Compactness then gives both bounds on a tail. Restricting the
observation space to a compact set containing this tail allows window_energy
to be applied to the clamped solution. The five grouped velocities vanish
on every limit path. Differentiating the first zero signal recovers the
missing derivative, hence stationary applies. This proves all_clusters_steady.

EnvZConvergence proves Phase.rare_convergence with exactly the trajectory
hypotheses of steady_cluster, after shrinking the existential neighborhood.
The limit has positive a and free OmpR (by g=b r bounded below) and the
balances give positivity of all species. Growth.unique_equilibrium handles
m>0. For m=0, closed_unique orders the two candidates by a. Then z,t,c,h
are ordered the same way, free OmpR-P is fixed by ACR and both p and free
OmpR are ordered oppositely by the two totals. The product balance forces
equality. A unique cluster point in a compact set gives convergence.

Thus the full conditional convergence step is verified for m≥0. The
trajectory localization hypothesis still needs to be deduced from
conditions on parameters and totals. There is no numerical neighborhood
size implicit in this existential statement.
