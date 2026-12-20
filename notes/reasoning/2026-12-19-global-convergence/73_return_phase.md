# A phase inequality for the two-stage return

Use the [large-sensor reduction](72_transfer_limits.md) including
its notation and scaling $k=1$. Every remaining limiting failure
requires
\[
 \boxed{\displaystyle \beta+\frac{1+\alpha}{g}>\frac78,
 \qquad \beta=\frac O{N+O},\quad \alpha=\frac{CF}{B(D+F)},
 \quad g=1+B_*/f.}                                             \tag{1}
\]
In fact there is a lower bound on the rate of increase of the
free ADP-bound sensor weighted by the squared error in free output.
The technique uses a derivative multiplier in the spirit of the
[Popov criterion](https://liberzon.csl.illinois.edu/teaching/ece528notes.pdf).
The gain in the remaining feedback law varies along each trajectory,
so a derivative of that gain remains in the identity below.

For instance take $A,B,C,D,F,O=1$, $N=3$, $J=I=1$, $bE\to2$,
$mE\to2$, $R=11/3$. Then $l=2$, $\tau=1/4$, $s=2$ for the
closed set point, and $f=1$ gives $y_0=2/3$ and $g=3$.
The left side is $3/4$. Thus all sufficiently late members converge
as $E\to\infty$, also under small perturbations of these limiting
parameters by compactness. Both return stages have finite speeds.

## Two frequency signs

Use the transfers in (7) of 72. Define
\[
 V=UY=H+\eta H',\qquad Q=y_b(1-Y),\qquad X=V-U=-UQ/y_b .
\]
As maps on $\widetilde S=S-1$, their linear representatives are
\[
 Q_0=h_bP+W,\qquad X_0=(1+\eta s+h_b sD_1)P-L_1 .
\]
For $\omega>0$ at $s=\mathrm i\omega$ we claim
\[
 \begin{aligned}
 \Re(X_0\overline{sQ_0}) &>0,\\
 \Re(X_0\overline{Q_0})+
 \theta\,\Re(X_0\overline{sQ_0}) &\ge0,\qquad
 \theta=\tfrac85 h_b\left(\beta+(1+\alpha)/g-7/8\right)_+ .
 \end{aligned}                                                  \tag{2}
\]
Both weak inequalities also hold at frequency zero.

Put $b_1=\omega h_b$, $u=\omega l$, $K=\omega^2l\tau\le u^2/4$,
$x=1-K$, $M=u^2-K+K^2$, and write $D_1=r-\mathrm i v$,
$L_1=e-\mathrm i f_1$ at the frequency in question. Then
\[
 P=x+\mathrm i u,\quad P\overline{\omega W}=u+\mathrm i M,\quad
 X_0=(1+b_1 v+\mathrm i b_1(\beta+r))P-L_1.
\]
By the positive first-order mixtures in 12,
\[
 v\ge0,\quad 0\le r\le D_1(0)=1/q+1/g=(1+\alpha)/g,\quad
 f_1\ge0,\quad -1/8\le e\le1,\quad r\ge|L_1|^2 .
\]
For e use that $L_1$ is a positive mixture of two-filter cascades
of total gain $1/g\le1$. For nonnegative x,y, the real part of
$1/((1+\mathrm i x)(1+\mathrm i y))$ is at least $-1/8$ by
$(1+x^2)(1+y^2)+8(1-xy)=(x-y)^2+(xy-3)^2$.
For the last bound use
$\Re(1/D_1)=q-q^2\Re(1/(q+B_1))\ge qg/(q+g)$ since
$\Re B_1\ge g$, while $|L_1/D_1|\le q/(q+g)$.

The [exact algebra](computations/verify_return.py) gives
\[
 \begin{aligned}
 \omega\Re(X_0\overline{Q_0})
  &=(1+b_1v)(b_1|P|^2+u)-b_1(\beta+r)M
       -e(b_1 x+u)+f_1(b_1u+K),\\
 \Re(X_0\overline{sQ_0})
  &=(1+b_1v)M+b_1(\beta+r)(b_1|P|^2+u)
       +e(b_1u+K)+f_1(b_1 x+u).
 \end{aligned}
\]
In the first line $|P|^2-ex\ge7M/8$. For $x\ge0$ subtracting x
leaves M. Otherwise use $8|P|^2-(K-1)-7M=(K-3)^2+u^2-4K$.
This proves the lower bound $b_1(7/8-\beta-r)M$.

In the second line keep $M+b_1^2|L_1|^2|P|^2$. The possible
negative terms cost at most $K/8+b_1|L_1|\sqrt{u^2+K^2}$ by
Cauchy–Schwarz. Completing the square gives the lower bound
\[
 M-\frac K8-\frac{u^2+K^2}{4|P|^2}
 \ \ge\ M-\frac K8-\frac{u^2}4\ \ge\ \frac58 M.
\]
Indeed $|P|^2\ge1+u^2/2+K^2$, $K^2\le u^4/16$,
$M\ge3u^2/4$. This proves (2).

## Consequence for sustained motion

On the compact invariant set away from equilibria supplied by 72,
take invariant averages. Stable rational frequency signs transfer
to these averages by clearing a common stable denominator and
integrating squares of derivatives as in [23](23_derivative.md).
In detail apply the inverse common denominator to the bounded
smooth input, then the remaining operators are polynomials.
A nonnegative even polynomial in frequency is a sum of real
squares by conjugate factorization. Average the squares at both
signs of frequency to separate even and odd parts before replacing
squared frequency by negative second differentiation.
Thus $[XQ']\ge0$ and $[XQ]+\theta[XQ']\ge0$. Substitution of the
binding law and integration by parts yield
\[
                      2[UQ^2]\le\theta[U'Q^2].                 \tag{3}
\]
The left side is strictly positive. Otherwise $Q=0$ on the
support since U is positive. By (7), $Q_0=h_bP+W$ is a stable
quadratic (positive coefficients), so $\widetilde S=0$ there,
forcing equilibrium by (7). This proves (1) and requires
$\max U'/U\ge2/\theta$ on the support. It does not exclude all
rates, in particular (1) alone never excludes $g=1$.


## A finite interval including zero growth

In the time unit with $A=B=C=D=F=O=1$, no limiting failure is
possible if
\[
                l\le15,\qquad N\ge\frac{g-1}{2g}.             \tag{4}
\]
For the closed system the second inequality is automatic.
In particular, fix compact positive ranges of N and a finite
upper bound on $kR$. At all sufficiently large $kE$ there is
convergence for every dilution rate if $N\ge1/2$ and
\[
            \frac{bE+I+J}{JbE}\le15 .
\]
At zero growth the lower bound $1/2$ may be dropped. This follows
by (1) of 72 and passage to a subsequence, since the displayed
fraction tends to l there. The usual closed exception applies.
For example one may take $I=J=bE=1$ so the limiting delay is
three even though the actual association constant tends to zero.

To prove (4), it suffices to show $\Re(X_0\overline{Q_0})\ge0$
at all frequencies, since $[XQ]=-[UQ^2]/y_b$.
Here $\bar a=\bar z=q=2g$, $\bar t=d_b=g$, $h_b=1$.
Put
\[
 T=2+s,\quad Z=(3+2s)T+s,\quad \Delta=(2s+2)Z-4T.
\]
Then $D_1=Z/(g\Delta)$ and $L_1=2T/(g\Delta)$.
Clear the positive denominator $(1+N)g|\Delta|^2$. The resulting
polynomial in $v=\omega^2$ is the real part of
\[
 \big((1+N+s)P\Delta g+(1+N)(sPZ-2T)\big)
                      \overline{(P+W)\Delta}.
\]
The [exact test](computations/verify_return_box.py) multiplies
by g and substitutes $N=n+(g-1)/(2g)$, $g=1+d$ with $n,d\ge0$.
For each power of d it covers intervals $[a,b]=[0,4],[4,15]$
using $l=(b+ar)/(1+r)$ and $\tau=l/(4(1+w))$ with $r,w\ge0$.
Multiply by $16(1+r)^p(1+w)^{p-2}$ with $p=5,4$ respectively.
The 234 nonzero coefficients in d,n,r,w are polynomials in v.
After stripping powers of v, 224 have nonnegative coefficients
and the other ten have positive constant term and no positive
real roots by exact root counting. Continuity gives the omitted
endpoints. This establishes the nonnegative sign including DC.


The same checker evaluates the cleared real part before the final
multiplication by g at
\[
 g=1,\quad N=1/1000,\quad l=16,\quad
 \tau=399/100,\quad \omega^2=1/5.
\]
It is $-52209697397/244140625$. These transfer scales are feasible:
take the limiting $bE=J=1/\sqrt{l\tau}$ and
$I=1/\tau-2/\sqrt{l\tau}>0$. This excludes simply extending this
static frequency test to 16. The negative sign is for a sinusoidal
input to the linear relations (7) of 72. It gives no counterexample
for the nonlinear autonomous system.
