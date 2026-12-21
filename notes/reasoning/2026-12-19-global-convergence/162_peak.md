# A bound on total phosphorylated regulator with no convergence hypothesis

Use [161](161_flux_form.md) and the physical notation of 04. Put
$U=y+h$, $x=(a+h,z,t)^\top$, $\ell=(1+\alpha,1,\theta)$,
$\rho=\mathbf1^\top(-M)^{-1}$. For any $0<q<O$ set
\[
 K=1+q\rho_z,\qquad
 \lambda=\min\left\{\frac q{1+\alpha+q\rho_a},\frac{O-q}{\beta}\right\}.
\]

**Theorem.** For every trajectory, writing $j=\limsup_{t\to\infty}Jc(t)$,
\[
 \limsup_{t\to\infty} U(t)\le S+\frac{(Kj-mS)_+}{m+\beta\lambda}.
\]
One may replace j by $J\min(E,R)$. At zero growth exclude only
the stationary boundary start above threshold. Thus this upper
bound may also be used for Y in 161. It needs no small gain
assumption and contains no source term $mE$ in the numerator.
Independently $m\limsup U\le j$ by the scalar balance.

For a transient version start on the prescribed totals, let
$j_0$ bound $Jc$ on the observation interval starting at zero,
$Z_0=U(0)+q\rho x(0)$ and $D_0=U(0)-S-\beta h(0)-\ell x(0)$.
Then throughout that interval, including the exceptional start,
\[
 U(t)\le S+\frac{(Kj_0-mS)_+}{m+\beta\lambda}
      +e^{-mt}\max\{0,Z_0-S,D_0/(1-\beta)\}.
\]
In particular an initially all EnvZ-P and unphosphorylated OmpR
mixture has zero last term. This bounds even transient overshoot
in that preparation. Total phosphorylated regulator combines the
free and removal-complex pools. The bound gives no lower estimate
of the free fraction or of transcription.

## Proof

Subtract the response $x_b$ to the free sensor source alone,
$x_b'=Mx_b-mx_b+mE e_z$, using its steady value on the omega
set and initial value zero in the transient problem. Then
$X=x-x_b$ satisfies
\[
 (\partial+m)X=MX-Me_a h+Jc e_z .
\]
All partial sums of X are nonnegative. Indeed their equations
have off-diagonal coefficients nonnegative, forcing
$(Ah,Jc,Jc)$, and a stable matrix similar to $M-m\,\mathrm{Id}$.
Compare from zero or from the infinite past.
Write $T=\mathbf1^\top X$. Both $\ell$ and $\rho$ decrease along
the chain and are positive, since $\rho_a-\rho_z=1/A$ and
$C(\rho_z-\rho_t)=1+B/A$. Thus
$0\le\ell X\le(1+\alpha)T$ and $0\le\rho X\le\rho_a T$.

Set $Z=U+q\rho X$, $D_1=U-S-\beta h-\ell X$.
Using $\ell M=(-A\alpha,0,0)$ gives
\[
 (\partial+m)D_1=-mS-A\alpha (x_b)_a-k\beta a(y-S),\qquad
 (\partial+m)Z=KJc-qT-(O-q)h .
\]
In particular $(\partial+m)Z\le KJc-\lambda(Z-S-D_1)$.
For $y\le S$ one has $D_1\le(1-\beta)(Z-S)$.

On an interior omega set a positive maximum of $D_1$ requires
$y\le S$ **at the maximum** by the first equation. For $y\le S$
one has $D_1\le(1-\beta)(Z-S)$ directly by subtraction.
Thus $\max D_1\le(1-\beta)(\max Z-S)_+$, and the second inequality
at a maximum of Z proves the claim. Boundary limits follow from 04.

For the transient argument let B denote the two terms after S in
the asserted bound. The moving upper barriers $Z-S\le B$ and
$D_1\le(1-\beta)B$ are simultaneous. Indeed on the second face
$y\le S$ would give $D_1\le(1-\beta)(Z-S)$, with strict inequality
for $y<S$. Hence $y\ge S$ there and $(\partial+m)D_1\le0$.
On the first face $(\partial+m)(Z-S)\le Kj_0-mS-\lambda\beta B
\le(\partial+m)B$. For strict comparison add $\epsilon e^t$ to
B and let $\epsilon$ decrease to zero.


## Example with substantial output binding

In closed flux units take $a=2$, $z=t=r=h=y=1$, $p=100$,
$c=10000$, $A=5,B=10,C=2,D=F=O=1,N=1/100,k=101/100$.
Take $J=1/c$ and any positive I with $b=(I+J)c/(pr)$.
Then $\alpha=1/10$, $\rho_z=4$, $\rho_a=4.2$ and $S=1$.
With $q=4/5$, $K=4.2$, $\lambda=0.8/4.46$, $j\le1.0003$,
the new test permits $Y=25$ whereas $M_1\ge1.1$ in 161.
In (3) of 161 the diagonal entries exceed 10000 and 0.43
and the absolute mixed coefficient is below 26. Thus the test
proves convergence even though using $Y=R$ fails. The example
is a check on the estimate, without physiological calibration.
