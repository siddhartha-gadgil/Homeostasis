# A sensor allocation test at high regulator abundance

**Theorem.** Fix positive first-order rates, k and the EnvZ total E
in [physical notation](04_execution_trace.md). Define the positive
limiting amounts at zero growth and abundant regulator as in
[09](09_projection.md), with j for the transfer complex:
\[
 Bz=Aa,\qquad Cz=(D+F)t,\qquad Ft=Jj=Oh=f,\qquad
 a+z+t+j+h=E .
\]
If
\[
                       5a\ge 3(z+t+j),                       \tag{1}
\]
there are finite thresholds on R and $bR$ and a positive upper
bound on m such that above both thresholds and at or below that
growth bound there is global convergence. Use the closed boundary
exception of 04. In particular b may be fixed. The thresholds may
depend on all fixed data.

Thus ADP-bound EnvZ need only account for at least three eighths
of the limiting sensor outside the OmpR-P removal complex. One
can test the condition with rates alone since
\[
   a/(z+t+j)=\frac{B(D+F)}{A(D+F+C+CF/J)} .
\]
It puts no condition on the other binding reaction's release or
catalysis rates N and O. The theorem gives no calibration of the
abundance and growth thresholds.

Write
\[
 q=Aa/f,\quad d=Dt/f,\quad u=t/(1+d),\quad l=z+t+j,\quad
 \beta=O/(N+O),\quad \eta=\beta h .
\]
We give a new positivity proof for the impulse response used in
[11](11_kernel.md), then show that the resulting test together
with the [derivative](23_derivative.md) and
[weighted](67_weighted.md) tests covers (1).

## A cone for the impulse response

**Lemma.** If $a/q\ge2l$, the response of
\[
 {\cal K}(s)=\frac{q Z_0+(q/a)X_0}{s X_0+q Z_0+(q/a)X_0},
 \quad Z_0=(1+us)(1+js),\quad X_0=z Z_0+t(1+js)+j
\]
is a nonnegative probability kernel. Here s is the derivative
in flux time. No assumption that the poles are real is needed.

To see stability, delete h and its reactions from the closed
limiting sensor chain. The remaining four states form an
irreducible conservative Markov system. Its nonconstant modes
on the zero-total subspace have precisely the displayed cubic
denominator up to scale. Indeed with ratios $Z,T,C_1$ for the
three recycling states and $x=zZ+tT+jC_1$, the ADP-bound
ratio perturbation is $-x/a$, and the equations are
\[
 x'=-q(Z+x/a),\qquad uT'=Z-T,\qquad jC_1'=T-C_1 .
\]
Elimination gives the denominator directly.

Start this system at $Z=1/z,T=C_1=0$. Then the Laplace transform
of $-x'$ is exactly $\mathcal K$ by $x(0)=1$ and
$\widehat x=X_0\widehat C_1$. Its integral is one.
Set
\[
 U=Z+x/a,\quad V=T+x/a,\quad W=C_1+x/a,\quad
 r=q/a,\quad c=1/u,\quad e=1/j,\quad \alpha=(1+d+q)/z+r .
\]
The letters r,c are local rates. Direct differentiation gives
\[
 U'=-\alpha U+(dV+W)/z,\quad
 V'=(c-r)U-cV,\quad W'=eV-eW-rU .
\]
Adjoin to the nonnegative orthant the inequality
\[
 L=W+\sigma V-\delta U\ge0,\qquad
       \delta=z/(a+z),\qquad \sigma=\delta/(rj).
\]
Initially $\delta U=W=1/a$. At the U and V faces the field is
inward. At $W=0$ the extra inequality gives $V\ge rjU$ as
needed. On $L=0$ it suffices by linearity to check the two rays
$V=0,W=\delta U$ and $W=0,V=rjU$. The respective values of
$L'/U$ are
\[
 \sigma(c-2r)+\delta(1+d-\delta)/z,\qquad
 \sigma(c(1-rj)-r)+\delta(\alpha-rj d/z).
\]
Both are nonnegative since $2ru\le1$ and $r(u+j)\le1$.
This proves invariance of the polyhedral cone and $-x'=qU\ge0$.

**Consequence.** Without (1), the theorem holds under the pair
of assumptions
\[
       a/q\ge2l,\qquad \beta+(1-\beta)h/E\ge3/4.              \tag{2}
\]
Indeed the kernel is exactly the transfer of 11. Its positivity
gives the logarithmic estimate (3) of 67 with $\theta=1$ by
the supporting line argument of 11. The finishing estimate of 67
needs only the second inequality of (2). All limiting replacements
there allow simultaneous $R,bR\to\infty$ and $m\to0$.

## Combining the tests

Rescale amounts by l, so $l=1$. This merely rescales the frequency
in 23. Put $k_0=1/q$ (unrelated to the binding rate k), $v=u+j$
and $\lambda=a k_0/(1+a)$. Assume $a\ge3/5$.

We will use the following simple sufficient form of the
frequency test of 23:
\[
   2/3-\beta+\eta(a/k_0-1)
      +2\sqrt{a(\eta+\beta(a+1)/2)}>0.                         \tag{3}
\]
In fact the coefficients there satisfy
\[
\begin{aligned}
 Q_1&\ge (1/2-\beta)v^2/2+(2/3-\beta)k_0+\eta(a-k_0),\\
 Q_0Q_2&\ge a(\eta+\beta(a+1))(v^2/2+k_0^2).
\end{aligned}
\]
Use $uj\le v^2/4$, $B\ge v^2/2$, $K\le1/3$ by the pairwise
product inequality for $z,t,j$ summing to one, and retain just
the contribution from $\eta a|sA_0|^2$ to $Q_2$.
Cauchy–Schwarz gives
\[
 2\sqrt{Q_0Q_2}\ge
 v\sqrt{a\beta(a+1)}+2 k_0\sqrt{a(\eta+\beta(a+1)/2)} .
\]
The first term covers any negative quadratic in v above since
$v\le1$ and for $\beta>1/2$ its coefficient exceeds $1/4$.
Thus (3) gives $Q_1+2\sqrt{Q_0Q_2}>0$.

First let $a k_0\ge2$. If (2) fails, then
\[
 \eta <(3-4\beta)\beta(a+1)\le9(a+1)/16\le 3a/2.
\]
The last term in (3) is at least
$\sqrt{2a\eta}+\sqrt{a\beta(a+1)}$. The first summand exceeds
$\eta$ and the second covers any deficit for $\beta>2/3$.

Now let $a k_0<2$. If the weighted test of 67 fails then
\[
 \eta\le\max\{(1+\lambda)/2,\
      (3-4\beta)\beta(a+1)+2(1-\beta)(1+\lambda)\}.            \tag{4}
\]
This follows simply by clearing the denominator in that test.
For $a\ge1$ we get $\eta\le 9(a+1)/16+4\le41a/8$.
Here $a/k_0>1/2$, so the same two summands work, using
$\sqrt{2a\eta}>\eta/2$.

Finally suppose $3/5\le a\le1$. It suffices to check
\[
      2/3-\beta-41\eta/50+2\sqrt{(3/5)(\eta+4\beta/5)}>0,     \tag{5}
\]
since $a/k_0>a^2/2$. In (4) the first entry is at most $9/8$.
For the second replace $\lambda$ by $2/(a+1)$ and maximize the
resulting convex function of $a+1$ at the two endpoints. This gives
the larger of $4+2\beta-8\beta^2$ and
$T=9/2+3\beta/10-32\beta^2/5$, always T by subtraction.
For $\beta\ge3/4$ we have $T\le9/8$.

The left side of (5) is concave in $\eta$, and positive at zero.
It is also positive at $9/8$ for all $\beta\in[0,1]$ by concavity
in $\beta$ and checking zero and one. For $0\le\beta\le3/4$
the remaining endpoint T works since
\[
 P(\beta)=2250000\left(\tfrac{12}5(T+4\beta/5)
       -(\beta-2/3+41T/50)^2\right)>0 .
\]
Indeed substituting $\beta=3w/(4(1+w))$ and multiplying by
$16(1+w)^4$ gives coefficients in ascending order
\[
 59740400,\quad 106819640,\quad 262129431,\quad
 641383910,\quad 112618775 .
\]
The leading coefficient includes the endpoint at infinity.
This proves (5), completing coverage of all parameter choices
under (1).
