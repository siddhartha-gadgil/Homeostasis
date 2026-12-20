# Large complex and bounded free regulator under growth

Use [the balanced-growth parametrization](21_growth_filter.md).
Suppose $a,z,t,p,c,y,d,i,n$ range in compact positive sets, and r
has a fixed upper bound but **no positive lower bound**. For all
sufficiently large h global convergence holds uniformly in every q
and every admissible dilution, including zero with the usual exception.
By the result for [q bounded below](24_small_regulator.md), we need
only prove this on a sequence with
\[
                      h\to\infty,\qquad q\to0 .
\]
We prove that case directly, independently of the closed small-q
assertion in the preceding note. Work on compact interior omega
sets disjoint from equilibrium as in the previous proofs.

## Bound for the active mass

In addition to the notation of the growth proof put
$b=q+\mu(a+h)$, $l=z+t+p+c$, $D=x'$. In this note b is a
dimensionless exchange flux, not a rate of association. We have
\[
 D=q A_1-b Z+\mu(E-x),\quad
 a A_1'=-D+(1+n-\mu y)(H-A_1Y),\quad
 hH'=(1+n-\mu y)(A_1Y-H).
\]
Write $M=\max x$, $B=\max A_1$. We prove $M=O(1)$.
Suppose instead $M\to\infty$. The product $A_1Y=O(1+M)$ by
the maximum argument of [tracking](16_tracking.md), since $H=O(1)$
and $-D\le bZ$. By the regulator identity
\[
 r(R-1)=a(A_1-1)+x-l-c(C_1-1)-y(Y-1)
\]
we have $Y=O(1+M)$, since r is bounded.

Also $A_1'\le K(1+bM)$. Whenever $B\ge1$ we have
\[
                     qB\le K b+K M(1+bM)/B.
\]
Indeed on a preceding interval of duration $L=B/(2K(1+bM))$
at a maximum of $A_1$, we have $A_1\ge B/2$.
The increase of $hH$ is at most M over that interval since
$aA_1+x+hH=E$ and $A_1$ ends at its maximum.
Integration of $(yY+hH)'=C_1-gH-\mu(yY+hH)$ gives
$\int C_1=O(M+L)$ since $\mu M=O(1)$. The equations for
$pP+cC_1$ and T give the same bound on the integrals of T and Z.
Integrating D proves the claim. In particular $qB=o(M)$.

Translate time to a maximum of x. We show $Z(0)=o(M)$.
This follows from $D(0)=0$ when b is bounded below.
If $b\to0$ and $Z(0)\ge\kappa M$, then $A_1(0)\ge \kappa' b M/q$
since $\mu E=O(b)$. In particular $qB^2\le KM(1+bM)$ by the
previous estimate. Go backward until $A_1$ first falls to half
this lower bound or until duration $M/(2(qB+\mu E))$ has elapsed.
Throughout this interval of duration L we have $x\ge M/2$ and
$L\to\infty$ by the upper derivative bound and $qB=o(M)$.
Moreover $A_1(-L)\le KL(1+bM)$, directly at the crossing and
at the cutoff by the estimate on $qB^2$. Consequently the increase
of $hH$ is at most $M+KL(1+bM)=o(LM)$.
Integrating as before gives $\int(C_1+T+Z)=o(LM)$, and hence
$\int PR=o(LM)$ by the complex equation. But $A_1\ge\kappa'M/2$
implies $Y=O(1)$, so $rR\to\infty$ uniformly by the regulator
identity. Thus $\int P=o(LM)$, contradicting $x\ge M/2$.

So $Z(0)=o(M)$, forcing $Z=o(M)$ on every preceding bounded
interval and $\int C_1=o(M)$ there by the Z equation. The T filter
gives $T=o(M)$ there too. On $[-1,0]$, $|A_1'|=O(M)$ by the product
bound. Since $q A_1(0)\le b Z(0)$, we have $D\le o(bM)+KqM|t_{\rm time}|$.
Thus on a sufficiently short fixed interval $[-\delta,0]$ we have
$x\ge M-\epsilon bM$ for any fixed small $\epsilon>0$.
Choose an interior point with $C_1=o(M)$ and $PR=o(M)$: integrate
the $C_1$ equation between two points with $C_1=o(M)$ in the first
and last thirds. At the chosen point $pP\ge M/2$ so $R=o(1)$.

Use S from the growth proof, $\gamma=(q+\mu a)\alpha$ and
$L_0=(1-\tau)t+p+c+y$. Then
\[
 S'=\gamma(A_1-H)+\mu(L_0H-(1-\tau)tT-pP-cC_1-yY).
\]
Since $\alpha b=1+O(\mu)$, the second S identity at the chosen
point gives, on letting $\epsilon\downarrow0$,
$\max S\ge(1+\alpha)M-o(M)$. Translate to this maximum.
As long as $S\ge(1+\alpha)M-M/2$, we have $yY\ge M/2$,
$A_1=O(1)$ by the product bound, and $S'\le K$. Thus on $[-1,0]$
the same maximum lower bound with error $o(M)$ holds, and
$Z,T,C_1=o(M)$ uniformly by the second S identity. At zero
$S'=0$ implies $A_1(0)\ge H(0)$ and $\mu M\le K\gamma A_1(0)$.

In fact
\[
                      A_1(0)\le o(b)+o(H(0)).
\]
On this interval $H(t)\le K H(0)$ by its equation, and
$A_1'\le -\kappa M A_1+o(bM)+K H(0)$.
If $M=o(h)$ then $H(0)\to1$ and ordinary comparison suffices.
Otherwise pass to $h=O(M)$. Integration of the H equation gives
$\int A_1\le K hH(0)/M$, using the lower bound on Y. Start the
comparison at a point in the first half with $A_1=O(H(0))$.
This proves the estimate. Hence $H(0)=o(b)$, $A_1(0)=o(b)$,
$h=O(M)$ and $\mu h=o(b)$ since $\gamma=O(1)$. Thus $g\to1$
and the [shifted weight](06_logarithm.md) gives
\[
 yY(0)\le s+(1+\alpha)a A_1(0)+zZ(0)+\tau tT(0)+(\alpha+\beta)hH(0)
         =o(M),
\]
since $s=O(q/b)$ and $\beta$ is bounded. This contradicts the
lower bound on Y, proving $M=O(1)$.

In particular $Y,A_1Y=O(1)$, $qB=O(b+\sqrt q)$ and $|A_1'|=O(1)$.
When $b\to0$ we have $x'=o(1)$ uniformly.

## When b tends to zero

Here we prove uniform bounds on $A_1$ and positive lower bounds on P.
Put $l_0=z+t+c$ and write $\xi$ for a subsequential limit of $\min x$.
We claim $\xi>l_0$ using limiting constants on the right.

Translate to a minimum of S. There $A_1$ is bounded by the equation
for $S'$ since $\mu/\gamma\le1/(a\alpha)=O(b)$.
Also $x-\min x=O(b)$ there by comparison with S at a minimum of x,
using bounded Y and the sign of $-aA_1$. On every fixed interval
about zero $A_1$ stays bounded, $H\to1$ and $x\to\xi$.
We can pass to complete limiting trajectories in the coordinates
$A_1,Y,Z,T,P,C_1,rR$. Indeed $PR$ is uniformly bounded:
at its maximum the two-input formula of
[the fast-binding proof](24_small_regulator.md) puts the net flux
between two bounded inputs, since $\mu rR$ is bounded by the totals.
This bounds the derivatives of P, $C_1$ and $rR$.
If $r\to0$ the limiting product $(rR)P$ vanishes identically.
Write $R_a$ for the limit of $rR$.

Take averages on $[-L,0]$ in the limiting trajectory. The minimum
property of S and integration of $S'/\gamma$ give
$\langle A_1\rangle\le1$. Also
\[
 \langle C_1\rangle\ge1-O(1/L),\qquad
 \langle T\rangle=\langle Z\rangle+O(1/L)
                 =\langle C_1\rangle+O(1/L)
\]
by $(R_a+cC_1)'=1-C_1$, nonnegativity and the active equations.
Thus $\xi\ge l_0$. At equality $\langle P\rangle\to0$.
When r has positive limit, $\langle R_a\rangle$ is bounded by
the regulator identity and bounded mean of $A_1$. Splitting at
$R_a=K$ and using the product bound gives $\langle PR\rangle\to0$,
contradicting the complex equation. When $r\to0$, use instead
$aA_1'=(1+n)(1-A_1Y)$. Bounded Y gives a positive lower bound
on $A_1$ by comparison from the past. Also $A_1(-L)=O(1+L)$.
Averaging the logarithmic derivative and using Jensen gives
$\langle Y\rangle\ge1-o(1)$. The regulator identity now gives
$\langle R_a\rangle\le -p+o(1)$ at equality, another contradiction.

If $rR$ were unbounded, translate to a maximum of $rR+cC_1$.
Then $rR\to\infty$ on each bounded interval by the bounded derivative
of this sum, so $P\to0$ by bounded PR. The limiting active system
on $Z,T,C_1$ has constant mass at least $\xi$, with $cC_1'=T-C_1$
by the equation for $pP+cC_1$. It is an irreducible three-state
Markov system, hence all three ratios are equal and constant on
a bounded complete trajectory. But at the maximum,
$C_1=gH+\mu(I_R-rR-cC_1)$ in the original equation for the sum,
so $C_1\le1+o(1)$ since $H\le1+O(1/h)$.
This contradicts $\xi>l_0$. Thus $rR$ is bounded, so $A_1$ is
bounded by the regulator identity and $H\to1$ uniformly.

For r bounded away from zero, P is bounded below as in
[slow exchange](18_exchange.md), by translating to a hypothetical
zero in the limiting trajectory and propagating zeros to T, Z and
$C_1$. For $r\to0$ consider any complete limiting trajectory.
Write $w=pP-R_a$ so $pP=w_+$ and $w'=T-1$.
Then
\[
 c C_1'=T-C_1-(w_+)' .
\]
Almost everywhere the right side is either $1-C_1$ or $T-C_1$.
We show $C_1=1$. The pair Z,T is the stable linear response to
$C_1$ with $D=0$, so T is a probability convolution of $C_1$ with
strictly positive density at all positive delays. If $\sup C_1>1$,
translate to a maximum, taking a further limit of translates as
necessary. There T must equal that maximum, since otherwise the
derivative would be bounded strictly below zero almost everywhere
just before the maximum. The convolution forces constant $C_1$
throughout the past. Then $w'=T-1$ contradicts bounded w.
The minimum is handled by the reversed inequalities. Therefore
$Z=T=C_1=1$, and $pP\ge\xi-l_0>0$ as required.


## A slow coordinate that absorbs the reverse exchange rate

Use the [reaction coordinates](07_reaction_coordinates.md) in flux
time and write $\mathcal B,\mathcal C,\mathcal D,\mathcal F$ for
the kinetic rates B,C,D,F divided by f. All but $\mathcal B=b/z$
are confined to compact positive ranges. Put
\[
 \delta=\frac{\mathcal B(\mathcal D+\mathcal F)}
              {\mathcal C\mathcal F}=1/\alpha,\quad
 V_0=(1-\tau)U_1+\tau U_2,\quad s_0=x+\delta(V_0-U_6).
\]
This last coordinate is well defined on the quotient. Since
$V_0'+\mu V_0=\mathcal C(1-\tau) zZ$ we have
\[
            s_0'+\mu s_0=q A_1-\delta gH+\mu E.
\]
Its difference equation thus has coefficients $O(q+1/h)$ in the
new coordinates, apart from the displayed dilution. Indeed
\[
 zZ=s_0+U_4+\delta U_6-U_1-\delta V_0,\qquad
 aA_1=E-s_0+\delta V_0+(1-\delta)U_6-U_5 .
\]

To keep all large coupling coefficients nonnegative let
$\sigma_1\le\sigma_2$ be the positive roots in $\sigma$ of
\[
 (\mathcal C+\mathcal B-\sigma)(\mathcal D+\mathcal F-\sigma)
                -\mathcal C\mathcal D=0 .
\]
They are uniformly separated from zero and straddle
$\mathcal D+\mathcal F$. Put
$W=U_2+\mathcal F(U_1-U_2)/\sigma_1$.
Then $V_0$ is a convex combination of W and $U_2$ with W coefficient
$\sigma_1/(\mathcal D+\mathcal F)$. Direct substitution gives
\[
 \begin{aligned}
 W'+\mu W&=\sigma_2\big((s_0+U_4+\delta U_6)/(1+\delta)-W\big),\\
 U_2'+\mu U_2&=\sigma_1(W-U_2).
 \end{aligned}
\]
For example the second-order equation for $U_2$ has the two
shifted factors with these roots and forcing
$\mathcal C\mathcal F(s_0+U_4+\delta U_6)$.

For differences of two trajectories, use diameter on
$(W,U_2,U_3,U_4,U_5,U_6)$. The matrices have zero row sums after
removing dilution and the $s_0$ input. The latter has uniformly
bounded coefficients since Y is bounded. Use arithmetic means
for the product differences as before. The only possibly negative
off-diagonal entry is from 6 to 5, with rate
$n/h+(1-\delta)(k/f)y\bar Y$ where k is the binding rate.
Since $\delta\le1+o(1)$ its negative part is $o(1)$.
Replace that entry by its positive part, adjusting the diagonal,
and treat the difference as a perturbation of vanishing norm.

The remaining generator mixes uniformly in diameter. Start its
evolution at the sixth basis vector, so entry 6 stays uniformly
positive over a unit interval by bounded loss. Use the same scalar
comparison on successive positive-length subintervals as in
[the fast-binding proof](24_small_regulator.md).

* If b stays bounded below, reach W directly from 6, then 2.
  Row 3 has inputs from 2 and 6 at rates $(1+i+\mu c)\bar R/p$
  and $(1+i+\mu c)\bar P/r$ and from 4 at bounded rate $i/c$.
  The first two rates together are bounded below. Indeed at a
  minimum of R its equation gives a positive lower bound if H
  is bounded below there. When H is small, $aA_1$ is large by
  bounded x, so $rR$ is large by the regulator identity. Alternatively
  $\mu h$ stays bounded below here, and the minimum equation at
  $R\le1$ alone suffices. Thus reach 3 even for unbounded incoming
  rates, then 4 at fixed positive rate. For 5 the input from 4
  has rate $(k/f)a\bar A_1$ bounded below: at a minimum tending
  to zero, $H\to1$ and the $nH$ term in the $A_1$ equation rules
  this out. All other losses of 5 are bounded.
* If $b\to0$, the preceding section gives bounded $rR$ and P
  bounded below. In row 3 the share from 6 is then bounded below
  because $r\bar R$ is bounded, and its rate is bounded below
  since r is bounded above. Thus reach 3 directly, then 4, W
  and 2. The same argument from 4 reaches 5.

This gives a uniform common sixth column. Finally apply the weighted
past supremum argument of the reaction-coordinate test. Explicitly
let $P_*,R_*$ be those suprema for diameter and absolute difference
in $s_0$, using weight $\exp((\mu+\lambda/2)t_{\rm time})$ on
negative times, with $\lambda>0$ the uniform mixing exponent.
Variation of constants forward from the past in the quotient
and backward from zero in the scalar equation gives
\[
 P_*\le K R_*+o(1)P_*,\qquad
 R_*\le|\Delta s_0(0)|+o(1)(P_*+R_*).
\]
Consequently projection onto $s_0$ has Lipschitz inverse on the
omega set. Its two extrema are equilibria by scalar uniqueness,
contradicting the choice of set. This proves the theorem.
