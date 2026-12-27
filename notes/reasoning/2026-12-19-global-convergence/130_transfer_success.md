# Convergence with nearly certain catalytic transfer

**Theorem.** Use the [physical rates](04_execution_trace.md)
and put
\[
 K=N+O,\quad \beta=O/K,\quad \alpha=CF/(B(D+F)),\quad
 L_0=A\alpha/\beta .
\]
Assume
\[
 \begin{gathered}
 B\ge5K,\quad D\ge5K/2,\quad C\le K/2,\quad F\le O,
       \qquad O+J\le A\le B,\\
 J\le\min(O,K/4),\qquad N\ge J+L_0,\qquad
                         I\ge FK/D .                         \tag{1}
 \end{gathered}
\]
There is global convergence for all $E,R,b,k>0$ and all $m\ge0$
with the closed boundary convention of 04 and the exponential
estimate of [129](129_nine_rays.md) at positive growth on the
prescribed totals.

At zero growth a transfer complex delivers phosphate with probability
$J/(I+J)$. In 129 this was at most one half. Here take
$N=O=C=1$, $B=10$, $A=2$, $J=1/2$, and $0<I\le1$.
One may take $D=5$ and $F=I$, or keep $F=1$ and take
$D=\max(5,2/I)$. Either family permits transfer success arbitrarily
close to one. The second retains the autophosphorylation rate
of ATP-bound EnvZ while making that state shorter lived. Neither
guarantees a large flux of phosphate. Both reduce the effective
supply $CF/(D+F)$ as I tends to zero.

## A larger ball

Keep the coordinates, base generator $M_L$, W, and three binding
steps from 129. The proof there of $0<L=ky_*\le L_0$ applies
since $J\le A$ and $CF\le BO$. We give a different norm.
Write $x=(a,z,t)$, with the remaining coordinates $h,w,c$,
where $w=c+r$. Let
\[
 d=K/D,\quad b_0=1+F/D,\quad
 \gamma=\frac{b_0J}{B-4K/3},\quad
 \sigma=\frac{C\gamma}{D+F-K},\quad
 \theta=D/(D+F),\qquad \rho=1+I/J .
\]
The following bounds will be used:
\[
\begin{gathered}
 d\le2/5,\quad Fd\le\min(I,O),\quad b_0\le7/5,\quad
 \sigma\le\gamma/3,\quad
 \gamma\le(21/55)\min(\beta,1/4),\\
 B\gamma\le(21/11)J\le K,\qquad
 2(\gamma+\theta\sigma)\le\beta .
\end{gathered}
\]
For the last inequality, when $\beta$ is small use the sharper
$b_0\le1+2\beta/5$. If $\beta\le1/2$ this gives
$\gamma\le(18/55)\beta$. If $\beta>1/2$ use $\gamma\le21/220$.
Also
\[
 B(1-d)\ge K,\qquad D+F-K\ge (1-d)\max(C/d,L_0)
\]
by $C\le K/2$, $L_0\le N$ and $D\ge5K/2$.

Take the signed convex hull of the following vectors divided by
their costs. As in 129 the lifts of a family mean that we may
use the two endpoints and interpolate.

* The five base rays $e_a,e_z,e_t,e_h-\gamma e_z-\sigma e_t,e_w$
  have cost W evaluated on them. Lift them over the enlarged interval
  \[
                    -b_0(a+z+h)-t\le c\le w .               \tag{2}
  \]
* Let $\mathcal T$ be the part of the unit simplex in three
  coordinates cut out by $t\le d$. For $u\in\mathcal T$ use
  $(x,h,w)=(u,-1,1)$ with cost one.
* For v in the full unit simplex use both
  \[
        (-v,0,1),\qquad (u-v,-1,1)\quad(u\in\mathcal T)
  \]
  with cost $\rho$. The lift for these and the preceding family
  is $0\le c\le1$.
* Include the pure c direction $(x,h,w,c)=(0,0,0,1)$ at cost one.
  In species coordinates this changes c and r oppositely.

These are finite lists since it suffices to take all combinations
of corners. The base lifts alone span the space. For later use,
a nonnegative sum of the two families of cost $\rho$ can specify
the positive u and negative v parts separately. If their masses
are $0\le U\le V$ with $V>0$, pair the normalized v with the
normalized u over mass U, and use the same normalized v alone
over mass $V-U$. The cost is $\rho V$ and the available c interval
is $[0,V]$.

Both c replacements in 129 preserve the ball. In (2) this uses
$a+z+h\ge0$ on every base ray. In the simplex families the
two replacements set c to zero or one. The output binding step
sends $(-v,0,1)$ to $(e_a-v,-1,1)$ and $e_w$ to $(e_a,-1,1)$.
It fixes all the remaining generators except the tilted h ray.
That image is $e_a-\gamma e_z-\sigma e_t$ at unchanged c.
Taking all three lower lifts of the signed sum realizes exactly
the lower lift in (2), and zero lifts give its upper lift.
The cost comparison is $2(\gamma+\theta\sigma)\le\beta$.

## Base rays and pure c

We check small positive Euler steps of $M_L$ as in 129.
The five cone coefficients are still $a,z+\gamma h,t+\sigma h,h,w$.
At $e_a$ the z derivative is at least $A-b_0J\ge0$, and at
$e_t$ it is at least $D-J\ge0$. All other zero coefficients
on the four coordinate rays have nonnegative derivatives directly.
At the tilted ray the only new lower bound required is
\[
 (z+\gamma h)'\ge
 (B+C+b_0J-K)\gamma-(D-J)\sigma-b_0J\ge0
\]
because $(D-J)\sigma-C\gamma=(K-F-J)\sigma\le K\gamma/3$.
The a derivative is $K-B\gamma\ge0$, the $t+\sigma h$
derivative is zero and $w'\ge O$.

At the upper lift $r'=Oh+Ic\ge0$. For the lower lift differentiate
the slack in (2). The choice $(b_0-1)D=F$ cancels the t term:
\[
 (c+b_0(a+z+h)+t)'=-(I-(b_0-1)J)c-(b_0-1)Cz .
\]
This is nonnegative on the lower lifts since $I\ge(b_0-1)K$,
$K-J\ge C$, and at $e_z$ one has $-c=b_0$.
Thus the stepped vectors lie in the lifted cone with cost W,
which cannot increase.

For the pure c vector, the Euler step retains coefficient
$1-\epsilon(I+J)$ and adds $\epsilon J(e_z-e_w)$ with c
coordinate zero. The added direction is the negative of the
first cost-$\rho$ family at $v=e_z$. This fits exactly since
$J\rho=I+J$.

## The cost-one simplex

Consider $(u,-1,1)$ at $c=0,1$. As in 129 put
\[
 l=K+La,\qquad q=Jc-Ft,\qquad j=N+La-Jc\ge0.
\]
After subtracting $\epsilon(qe_z+je_w)$ from the step in
$(x,h,w)$ the remainder is $1-\epsilon l$ times another member
of the same family, by the trapezoid inequalities checked above
and the calculation in 129. At $c=0$ choose all c coordinates
zero. The costs fit since $Ft\le O$.

At $c=1$ take the z contribution at c zero and the w
contribution at c one before multiplying by the coefficients.
The remainder has c capacity $1-\epsilon l$. Add a pure c
term of size $\epsilon(O-I)_+$ to cover any shortfall since
$l-I-J-j=O-I$. The cost condition is
\[
                |J-Ft|+(O-I)_+\le O+J ,
\]
which holds since $Ft\le\min(O,I)$.

## The two families of cost $\rho$

Write the linear nucleotide dynamics as
\[
 \Pi x=(Bz-Aa,\ Aa+Dt-(B+C)z,\ Cz-(D+F)t).
\]
Its coordinate sum is $-Ft$. In the following decompositions
all unspecified c coordinates can be set to zero if the starting
c is zero.

For $(-v,0,1)$ write $v_a,v_z,v_t$ for its simplex parameters.
Use negative part
\[
                    v+\epsilon(\Pi v-Jc\,e_z)
\]
of mass $V=1-\epsilon(Fv_t+Jc)$ and positive part
$\epsilon L v_a e_a$ of mass $U=\epsilon L v_a$.
The negative part stays nonnegative since at $v_z=0$,
$Av_a+Dv_t\ge J$. The other boundaries are immediate.
Add $\epsilon Fv_t e_w$. This gives exactly the required
$(x,h,w)$ step at cost at most $\rho$. When $c=1$ the c
capacity $V+\epsilon Fv_t=1-\epsilon J$ suffices for the
target $1-\epsilon(I+J)$.

Finally start at $(u-v,-1,1)$ and put
\[
       l=K+L(u_a-v_a),\qquad \omega=O+Jc,\qquad
       q=O+F(u_t-v_t).
\]
Here $l\ge\omega$ by $N\ge J+L_0$ and $0\le q\le O+Fd$
by $F\le O$. Use positive and negative parts respectively
\[
\begin{aligned}
 u_+&=u+\epsilon(\Pi u-l e_a+F u_t e_z),\\
 v_+&=v+\epsilon(\Pi v-(\omega-Fv_t)e_z).
\end{aligned}
\]
Their masses are $U=1-\epsilon l\le V=1-\epsilon\omega$.
The negative part remains nonnegative since
$A,D+F\ge O+J$. The positive part lies in $U\mathcal T$.
At $u_a=0$ use $B(1-d)\ge K\ge l$, and at $u_t=d$ use
$Cu_z+dL u_a\le d(D+F-K)$. At $u_z=0$ or $u_t=0$ the
respective derivatives are nonnegative.

Subtract $\epsilon q e_z$ from this mixture. Indeed the
resulting z correction is
$Fu_t+\omega-Fv_t-q=Jc$, as required. For starting $c=1$
the c target exceeds V by $\epsilon(O-I)$. The signed z
term can supply any amount between zero and $\epsilon q$
by (2). Fill any remaining shortage by pure c. Consequently
the total cost is at most
\[
 \rho(1-\epsilon\omega)+\epsilon\max(q,O-I)
 \le \rho(1-\epsilon\omega)+\epsilon(O+I)\le\rho
\]
since $Fd\le I$, $J\le O$ and $\omega\ge O$. This estimate
also covers $c=0$.

All required small steps preserve the ball. The norm decay and
the closed-system face and kernel argument of 129 now apply
unchanged. In particular the extra directions affect the norm
only, leaving the six-dimensional error equation intact.

## Lean verification

[Success.rate_order](lean/SuccessOrder.lean) proves convergence and stability
using the physical inequalities above. The common
[certificate theorem](lean/NineOrder.lean) treats both growth regimes.
[Decay](lean/NineGlobal.lean) applies to the certificate
`(Success.ordered …).cert` on the prescribed totals.
[The examples](lean/SuccessExamples.lean) give both parameter paths
for every positive tolerance in the success probability.

The [rate bounds](lean/SuccessRates.lean) use
$K\gamma\le 3O/10$, obtained from $FJ/D\le O/10$.
The [ball](lean/SuccessBody.lean) uses whole lifted simplexes.
[Mixtures](lean/SuccessMix.lean), [binding projections](lean/SuccessProject.lean)
and [Euler steps](lean/SuccessBase.lean) are checked for all lifts,
including intermediate values of c. The [paired correction](lean/SuccessPair.lean)
uses the [allocation lemma](lean/SuccessCost.lean).

After building LeanTheory, run `bash lean/check_nine.sh --success`
from this directory to rebuild both certificates and check the axiom reports.
