# Finite exchange and a bound on the total removal-complex exit rate

**Theorem.** In [127](127_finite_abundance.md) add the alternative
\[
 K=N+O\ge B+C,\qquad
       (A\le6F\quad\text{or}\quad C\le F\quad\text{or}\quad 2D\ge F).
\]
For compact positive ranges in this region, sufficiently large
$R/E$ gives global convergence uniformly for all $b,k,I,J>0$ and
$m\ge0$, with the closed convention of 04.

The new comparison is between the two exit rates from the removal
complex taken together and the sum of the rates for free EnvZ to
bind ADP or ATP. Neither the fraction of encounters that remove
phosphate nor the rate of ADP release needs a separate bound when
$C\le F$ or $2D\ge F$. For instance $B=C=D=F=O=N=1$ allows any
fixed A, even well above one, without requiring rapid nucleotide
exchange. The abundance threshold may depend on A. No measured
abundance is asserted sufficient.

## A sharper filter inequality

In [172](172_fisher.md) keep the notation of its first estimate.
Then
\[
                   \mathcal I(x)\le\tfrac32 J_0+3\rho^2D.      \tag{1}
\]
Indeed put $G(u)=u-1-\log u$ above one and zero otherwise.
For $u>0$,
\[
 (u-1)^2\le 2\phi(u)+(u-1)G(u),\qquad uG'(u)^2\le2\phi(u).
\]
Below one use $\phi''(u)\ge1$. Above it use
$(u+1)\log u\ge2(u-1)$ and $\phi''(v)\ge1/u$ for $1\le v\le u$.
Thus
\[
 \mathcal I(z)\le2\rho^2 D+\rho[z'G(u)]
    \le2\rho^2 D+\rho\sqrt{2D J_0}
    \le3\rho^2D+J_0/2
\]
by parts and the same information difference identity as in 172.

For any $xY=h+\eta h'$, $x'+h'=-A(x-z)$ as in 172, take
$\eta=1/(K+m)$, $\sigma=1/(K+m+e)$.
Whenever $0\le e\le A/3$ and $\rho\le K+m$ we have
\[
                      [(x+\sigma x')Y']\le0.                  \tag{2}
\]
In fact for $\delta=\eta-\sigma=e\eta\sigma$ the convex
combination in 172 now gives coefficients
\[
 -A(1-\delta\rho)+3\delta\rho^2,\qquad
 -A\eta\sigma/2+3\delta/2
\]
of $D,J_0$. Both are nonpositive since
$1-\delta\rho\ge(K+m)^2\eta\sigma$.

## Extracting an exponential stage

Apply this to 127 with x the amount of ADP-bound sensor, and
z in (1) the filtered signal $\mathcal L x$. The impulse density
of that filter is $l=Bz_s+mS$ where $z_s$ is free sensor and S
the total in the transient chain from a unit pulse entering
free sensor at time zero. Here $S'=-l$ and
$z_s'=-(B+C+m)z_s+Dt_s+j_s$ with nonnegative returns.
For $\rho=B+C+m$ we have
\[
 l'+\rho l=B(Dt_s+j_s)+m((B+C)S-Bz_s)\ge0.
\]
Consequently $l$ is an exponential filter of a probability
measure with mass $l(0)/\rho$ at zero and density
$(l'+\rho l)/\rho$ on the positive half-line. This verifies
the exact factorization for (1), including instantaneous second
transfer stage. The new rate condition gives $\rho\le K+m$.

## Phase certificate

Use the polynomial V in [127](127_finite_abundance.md) with K
replaced in the multiplier alone by $K+e$. In its notation
this replaces N by $N+e$ while keeping O in Q unchanged.
Take $e=0$ if $A\le K$ and $e=A/3$ otherwise for the cases
$C\le F$ or $2D\ge F$. For the remaining case $C>F$, $A\le6F$
take $e=A/3$. At fixed K and e this polynomial is affine in O,
so interpolate between zero and K.

Here are details of the [exact verification](computations/verify_shorter.py).
Order $u\gets u+v$ throughout. At $O=0$ substitute
$N\gets N+B+C$ to cover all $K+e\ge B+C$. For $C\le F$
put $F\gets F+C$, or for $2D\ge F$ put $D\gets D+F/2$.
At the other endpoint $O=K$ use $O\gets O+B+C$. For $A\le K$
use the unshifted endpoints $A=0,O$ by affinity. For $A\ge K$
first subtract the nonnegative square sum in 127, then set
$N\gets N+A/3$, $A\gets A+O$ in that order before the O and
region substitutions. The slack N may be zero. After all
substitutions subtract respectively
\[
 \begin{aligned}
 &C^2 x\left\{(A(C+F)(u+2v)/2-(C+2F)/3)^2+(A-F/3)^2\right\},\\
 &C^2 F^2 x(A(u+2v)/2-1/2)^2 ,
 \end{aligned}
\]
where x is now squared frequency and letters denote the new
variables. In the remaining case substitute $C\gets C+F$,
using $A=0,6F$ at $O=0$. At $O=K$ use $N\gets A/3$,
$O\gets O+B+C$ and substitute $A=F(3+iw)/(1+w)$ for
$i=0,6$ and $w\ge0$, multiplying by $(1+w)^2$.
This covers the interval by continuity. All resulting coefficients
are nonnegative. The upper endpoint retains a positive multiple
of $B^4\min(C,F)^2$ in original rates, sufficient since $O>0$.

Thus (2) and the strict spectral sign give rigidity by 127.
For a linearized imaginary mode use the perturbation argument
at the end of 172. The phase test holds for all growth rates at
fixed chemical coefficients and e, as needed in the Hurwitz
argument. The graph case of 127 works for every positive
multiplier length, hence for $\sigma$. The compactness and
exclusion of complete excursions in 127 now apply unchanged.
