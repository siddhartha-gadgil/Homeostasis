# Abundant OmpR and fast exchange without the phosphate supply restriction

**Theorem.** Delete (1) of [126](126_abundant_phase.md). For compact
positive ranges of $B/A,C/D,F,O$ there are finite thresholds on
$\min(A,D)$ and $R/E$ above which global convergence holds for
**every** $b,k,I,J,N>0$ and every growth rate. Use the closed
boundary convention of 04.

Thus with abundant regulator and sufficiently rapid nucleotide
exchange the two catalytic rates may have any fixed positive ratio,
including when most removal encounters succeed. The thresholds may
depend on the chosen ranges. Neither a numerical threshold nor a
claim about the kinetics of a particular strain follows.

## A bound on temporal Fisher information

Use invariant averages of bounded smooth positive signals bounded
away from zero with bounded derivatives. Write
$\mathcal I(x)=[x'^2/x]$. Let w be a probability convolution of x
and $z'=\rho(w-z)$ for constant $\rho>0$ with the bounded past
solution. Put
\[
 D=[(x-z)\log x],\qquad J_0=\mathcal I(x)-\mathcal I(z).
\]
Then
\[
 \mathcal I(x)\le 4J_0+10\rho^2D,\qquad
 [(x-z)x'/x]\le \rho D .                                      \tag{1}
\]
Indeed z too is a probability convolution. Jensen and the tangent
inequality for $x\log x$ give
$[(x-w)\log x]\ge0$, proving the second bound by parts.
For $u=w/z$, $\phi(u)=u\log u-u+1$, we have
\[
 [z\phi(u)]=[w\log w-z\log z]\le D
\]
by $[z'\log z]=0$, Jensen and $[z\log(z/x)]\ge0$.
The quadratic perspective gives $\mathcal I(x)\ge\mathcal I(w)$.
Moreover
\[
 \mathcal I(w)-\mathcal I(z)=[z u'^2/u].
\]
To see the cancellation, the cross term $2[z'u']$ in the expansion
is $-\rho^2[z(u-1)^3]$ by parts and cancels
$[(u-1)z'^2/z]$.

On $0<u\le4$ use $(u-1)^2\le8\phi(u)$ by the second derivative.
Above four use $(u-1)^2\le2(u-1)(u-2)$. Since $u\le6\phi(u)$
for $u\ge2$ by monotonicity of $\phi(u)/u$ and $\log2>2/3$,
\[
 \begin{aligned}
 \mathcal I(z)&\le 8\rho^2D+2\rho[z'(u-2)_+]\\
 &\le 8\rho^2D+2\rho\sqrt{6D J_0}\le10\rho^2D+3J_0 .
 \end{aligned}
\]
Here integrate the positive part by parts and use Cauchy-Schwarz
on $u>2$. This proves (1).

## A shorter derivative multiplier

In the limit (2) of 126 we only need $J\le1$ in units $O=1$ by
[122](122_slow_exit.md). Keep $K=1+N$, $\eta=1/(K+m)$,
$Y=\kappa y/(K+m)$ and
\[
 xY=h+\eta h',\qquad x'+h'=-f(x-z),\qquad z=\mathcal L x.
\]
Here z denotes a filtered signal, not free EnvZ. In the finite
capture case write $s^2+ds+j=(s+l)(s+L)$, $0<l\le L$, where
$d=g+I+J$, $j=gJ$, $s=m+\partial_t$. The polynomial evaluated
at $-J$ is $-IJ\le0$, hence $l\le J$. Then
\[
 \mathcal L=\frac{l+m}{s+l}
 \left(\frac m{l+m}+\frac l{l+m}\frac{L+m}{s+L}\right).
\]
The bracket gives w for (1) and $\rho=l+m\le1+m$.
For instantaneous capture take $w=x$, $\rho=J+m$.

Only $f>78$, $K<3/2$ needs a new estimate. Put
$\tau=1/(3/2+m)$, $\delta=\eta-\tau=(3/2-K)\eta\tau$.
We claim
\[
                       [(x+\tau x')Y']\le0 .                 \tag{2}
\]
The exact identity (3) of 126, dropping two nonpositive terms,
gives $[(x+\eta x')Y']\le-fD-f\eta^2 J_0/2$.
On the other hand
\[
 [xY']=-fD+\eta\{\mathcal I(x)+f[(x-z)x'/x]\}
\]
by $[xY']=-[x'Y]$ and integration by parts with $\log x$.
Take the convex combination with weights $\tau/\eta,\delta/\eta$.
By (1) the result is at most
\[
 (-f+f\delta\rho+10\delta\rho^2)D+
              (-f\eta\tau/2+4\delta)J_0\le0,
\]
since $\delta\rho\le1/3$, $\delta\rho^2\le1/2$ and
$\delta\le\eta\tau/2$.

## Phase comparison and collapse

The transfer from x to y on nonzero frequencies in 126 does not
contain K. Thus (2) uses exactly the phase polynomial there with
**test value** $K=3/2$, leaving the actual chemistry unchanged.
At this value the zero-growth coefficients are positive by
$d^2\ge4j$, and all growth additions are nonnegative by the
[same expansion](computations/verify_abundant_phase.py).
The instantaneous case follows as in 126. This forces x constant
on the support and then all other signals constant.

For clarity the shorter multiplier also works in the linearization.
For a real periodic mode X,H of the linear equations take
$x=x_0+\epsilon X$, $h=h_0+\epsilon H$ with $x_0,h_0>0$,
$h_0/x_0=c_1/(K+m)$ in the notation of 126. These satisfy exactly
the two identities used for (2) on defining $Y=(h+\eta h')/x$.
Its first variation is $c_2 Y_1/((K+m)x_0)$ by the linearized
binding equation. Divide (2) by $\epsilon^2$ and pass to zero,
using that the constant term times a derivative averages to zero.
This contradicts the same positive phase test for a nonzero
imaginary mode. Zero frequency, stability by shifting growth at
fixed linear coefficients, and the compactness arguments now
follow verbatim from 126.
