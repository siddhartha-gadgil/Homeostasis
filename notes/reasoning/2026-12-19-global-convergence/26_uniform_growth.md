# Uniform global convergence for a large dephosphorylation complex

In the [balanced-growth normalization](21_growth_filter.md), fix
compact positive ranges for $a,z,t,p,c,y,d,i,n$. For **all sufficiently
large h**, global convergence holds uniformly in
\[
               q>0,\qquad r>0,\qquad 0\le\mu<1/(y+h).
\]
As usual at positive dilution this covers all nonnegative starts.
At zero dilution take the class of the specified positive equilibrium,
except for the stationary boundary point. This concerns the **equilibrium
amount** h with the specified compactness assumptions. It does not say
that an arbitrary increase in the total enzyme at fixed rates necessarily
realizes these scalings.

By [the result with exchange bounded below](24_small_regulator.md)
and [the bounded free regulator theorem](25_bounded_free.md) it remains
to exclude a sequence of failures with
$h,r\to\infty$ and $q\to0$. Keep notation from the latter proof,
especially $b=q+\mu(a+h)$ and $D=x'$. We give the changes needed
in that proof and in the [closed periodic-orbit argument](17_periodic.md).
All bounds apply on compact invariant sets in the interior, uniformly
also for possible periodic orbits.

## Preliminary bounds when r is unbounded

We still have
\[
 x=O(1),\qquad A_1Y=O(1),\qquad q\max A_1=O(b+\sqrt q),
 \qquad Y=O(1/b).
\]
Here are details because the earlier regulator estimate on Y is
no longer directly available.

In the active-mass proof let $M=\max x\to\infty$ as there.
The bound on $A_1Y$ by $K(1+M)$ did not use the bound on r.
The two integral estimates for $C_1$ only need the **final** value
of Y. In the first, $A_1=B\ge1$ at the endpoint. In the second,
$A_1\ge\kappa' b M/q$ there, also sufficient. The term
$\mu y\int Y$ is controlled on both intervals by the same product
bound and their positive lower bounds on $A_1$.
Thus the proof through $Z(0)=o(M)$, and the construction of a
point near the maximum with $R=o(1)$, still apply.

At that point the second S identity now yields
$\max S\ge r+(1+\alpha)M-o(r+M)$.
Put $J_*=r+M$. At a maximum of S and throughout the preceding
unit interval, $yY\ge J_*/2$, $A_1=O(1)$, $Z,T,C_1=o(J_*)$
by exactly the same argument using $S'\le K$ on this region.
The comparison giving $A_1(0)\le o(b)+o(H(0))$ uses decay
$\kappa J_*$ instead of $\kappa M$. If $H(0)\to0$ we have
$h=O(M)$ as before, and the rest of that contradiction is unchanged
with $yY(0)\ge J_*/2$. This proves bounded x and hence the next
two estimates by the same product and maximum arguments.

If $\max Y\gg1/b$ in the sense that $b\max Y\to\infty$, a maximum
of S also has $bY(0)\to\infty$, by bounded x and the product estimate
at a maximum of Y. Throughout the preceding unit interval Y is large:
while $S\ge S(0)/2$ the product bound gives $A_1=o(1)$ and
$S'\le K$. Now $H(0)\to1$, contradicting $S'(0)=0$ in the
formula with $\gamma$ in the bounded free regulator proof.
This proves all four bounds.

If b stays bounded below, apply the last section of the
[bounded free regulator proof](25_bounded_free.md) directly.
Y is bounded and at a minimum of $R\le1$ the input $\mu h$
is bounded below, so R is bounded below regardless of r.
The common column argument for b bounded below therefore applies.
From here on take $b\to0$.

## Two slow coordinates and the variational graph

Put $\epsilon=1/r,\ \nu=1/h,\ k_0=1+n-\mu y$.
Use $w=a(A_1-1)-y(Y-1)$ and write
$v=(zZ,tT,pP,c C_1)^\top$, renaming the vector b from the
[periodic-orbit proof](17_periodic.md). Then
\[
\begin{aligned}
 H&=1-\nu(a(A_1-1)+x-l),&
 R&=1+\epsilon(w+x-l-c(C_1-1)),\\
 D&=q(A_1-1)-b(Z-1)-\mu(x-l),&
 aA_1'&=-D+k_0(H-A_1Y),\\
 w'&=(1-\mu y)(H-1)-(C_1-1)-D+\mu y(Y-1),&
 v'&=\mathcal M(R)v+e_1D+\mu \mathcal N(R)v .
\end{aligned}
\]
Here $\mathcal M$ is exactly the earlier Markov generator, and
$\mathcal N$ has column sums zero. To specify it, its last three
entries on v are
\[
 (p+c+t)(Z-T),\qquad (p+c)T-pP-c PR,\qquad c(PR-C_1).
\]
The first is determined by the zero sum.

We have $D=o(1)$, $\mu Y=O(\nu)$, and $A_1+Y$ uniformly bounded
below by the same minimum argument as before. Also $PR=O(1)$:
at its maximum use the two-input equation in the
[fast-binding proof](24_small_regulator.md), where
$\mu r|R-1|\le K\mu(1+A_1+Y)=O(b+\nu)$ by the totals.
Consequently $R'=O(\epsilon)$ and the uniform zero-sum exponential
estimate for $\mathcal M$ applies. It applies to
$\mathcal M+\mu\mathcal N$ too. Indeed the change of the possibly
unbounded transition $3\to4$ is a relative $O(\mu)$, so first
include it in the Markov generator, keeping the diagonal consistent.
The remaining change on the zero-sum space is uniformly $O(\mu)$,
absorbed by variation of constants. The first column stays bounded.

Let $l_R=z+t+c+p/R$ and $\phi=x/l_R$.
As before $v=v_*(x,R)+o(1)$ uniformly, with
$v_*=(z,t,p/R,c)^\top\phi$, extended continuously at zero.
Indeed $\mu\mathcal N v=O(\mu)$, and the derivative of the stationary
vector tends uniformly to zero. In particular $C_1,Z,T=\phi+o(1)$.
R stays bounded away from zero. Otherwise at a minimum of
$rR+cC_1$ we have $R\to0$ and thus $C_1\to0$.
The regulator identity forces $Y\to\infty$, hence $A_1\to0$ and
$H\to1$. But there $C_1=gH+\mu(yY+hH)$, a contradiction.


Repeat the projection and variational graph construction of
[the closed proof](17_periodic.md). For clarity the changes in the
estimates are as follows. The fast scalar decay and forcing from w
are
\[
 L=\frac{q+k_0(\nu+Y+aA_1/y)}a,\qquad M=\frac{k_0 A_1}{ay},
\]
using arithmetic means for differences. The remaining forcing in
this scalar equation is $b\,\Delta Z/a+(\mu-k_0\nu)\Delta x/a$.
The vector equation uses the perturbed zero-sum estimate above
and the forcing from R replaces $1+i$ by $1+i+\mu c$.
Thus the same weighted past integrals give
\[
\begin{aligned}
 U_v&\le K(U_x+\epsilon(U_w+U_x+U_v)),\\
 U_A&\le K(U_w+bU_v+\nu U_x),\\
 U_x&\le|\Delta x(0)|+K(qU_A+bU_v+\mu U_x),\\
 U_w&\le|\Delta w(0)|+K((q+\nu)U_A+U_v+\nu U_x+\mu U_w).
\end{aligned}
\]
Here the first inequality uses the zero-sum variable $v-e_1x$
so the D forcing cancels. The two-by-two contraction for constructing
the graph now works with norm $U_x+\sqrt b\,U_w$. In particular
the graph coefficients are bounded, and for the w column the first
and third bounds improve this to $U_x=O(q+b\epsilon)$ and
$U_v=O(q+\epsilon)$. Projection is injective on each compact
invariant set and an equilibrium-free such set contains a periodic
orbit. The exponential decay on the quotient by the graph is
unchanged: in the zero-sum residual equation the added coefficients
on the fast residuals are $O(b+\epsilon)$ and $O(q+\epsilon\nu)$,
and the scalar residual has decay L up to $o(1)$ and bounded forcing
from the other residual. These bounds follow by subtracting the
graph equations, with the R variation contributing $O(\epsilon)$.
Thus only the sign of the mean graph trace on periodic orbits remains.

## Leading terms in the trace

Use subscripts x,w on $A_1$ (written $A_x,A_w$) and v for the
two columns of the variational graph. Let $T_{ij}$ be the induced
matrix on the two slow variables x,w, in that order. Directly
\[
 \begin{aligned}
 T_{11}&=q A_x-b(v_x)_1/z-\mu,&
 T_{12}&=q A_w-b(v_w)_1/z,\\
 T_{21}&=-(1-\mu y)\nu-g a\nu A_x-(v_x)_4/c-T_{11},&
 T_{22}&=-g a\nu A_w-(v_w)_4/c-T_{12}-\mu.
 \end{aligned}
\]
In $T_{21}$ we used $1-\mu y-\mu h=g$.
Write $\rho=b+\epsilon$. Then $T_{22}=O(\nu+\rho)$ and
$T_{12}=q A_w+o(\rho)$. The equation
\[
 A_w'=-(L+T_{22})A_w+M+b(v_w)_1/(az)-A_xT_{12}
\]
gives $A_w\ge-O(\rho)$ by integration from the past.
Thus the contribution $-g a\nu A_w$ to the trace is bounded above
by $o(\rho)$.

In the vector equation we have uniformly
\[
 v_x=\partial_x v_*+o(1),\qquad
 v_w=\epsilon\,\partial_R v_*+u,\qquad u=O(\rho).
\]
For the first assertion differentiate the graph. The zero-sum
difference satisfies the stable equation with generator
$\mathcal M+\mu\mathcal N$ and $o(1)$ forcing:
the graph correction is $(e_1-v_x)T_{11}-v_wT_{21}$, the
R contribution is $O(\epsilon)$, $\mu\mathcal N\partial_x v_*=O(\mu)$
and the time derivative of $\partial_x v_*$ is $O(\epsilon)$.
For the second assertion the same differentiation as in the closed
proof gives
\[
              u'=(\mathcal M+\mu\mathcal N)u
                  +(e_1-\partial_x v_*)q A_w+o(\rho).             \tag{1}
\]
Indeed the R contribution is
$(1+i+\mu c)P(e_4-e_3)\epsilon(1-(v_w)_4)$, canceling the
leading term from $\epsilon\mathcal M\partial_R v_*$
by the differentiated stationary equation. The derivative of
$\partial_R v_*$ is $o(1)$, and $\mathcal N\partial_R v_*$
is bounded even at large R by its formula. The remaining graph
term $-v_w T_{22}$ is $o(\rho)$.

Use ordinary period means denoted by brackets. From $[S']=0$
we get $[A_1]\le K$ because $\mu/\gamma=O(b)$ and $Y=O(1/b)$.
Consequently $[|H-1|]=o(1)$ and $[C_1]=1+o(1)$ by the w equation.
Moreover $R\le1+K\epsilon(1+A_1)$ so the fraction of time
with $R>2$ tends to zero. Thus
\[
 \left[\frac1{l_R}\right]\ge\kappa,\qquad
 \left[\partial_R\phi\right]
   =\left[\frac{xp}{(p+(z+t+c)R)^2}\right]\ge\kappa
\]
for some $\kappa>0$, since $R$ is bounded below and $[x]$ is
bounded below by $c[C_1]$. If $q=o(\rho)$, (1) gives
$u=o(\rho)$, proving strict negativity of the mean trace.


## When q is comparable to the trace scale

We may now assume $\rho=O(q)$. Then $\max A_1=O(1/\sqrt q)$,
$R\le1+o(1)$ uniformly, and $\gamma$ is bounded below.
The S equation gives $[A_1]=1+o(1)$, since $\mu Y=O(\nu)$.
We first prove
\[
              [(C_1-1)^2]\longrightarrow0,\qquad [|R-1|]\to0 .
\]

As in [the tracking argument](16_tracking.md), set
$\Phi(x,R)=(x-l_R)^2/(2l_R)$ so $\Phi_x=\phi-1$ and
$\Phi_R$ has the sign of $\phi-1$. We have
\[
 R'=\epsilon(1-\phi+e),\qquad [|e|]=o(1).
\]
Indeed $rR'=gH+\mu(yY+hH)-C_1-cC_1'$ and $C_1'=o(1)$
uniformly by tracking and the bounded range of R.
Consequently $[D(\phi-1)]=-[\Phi_R R']\ge-o(q)$.
Since $[|D|]=O(q)$ and $C_1,Z$ are uniformly close to $\phi$,
\[
        [A_1(C_1-1)]\ge (b/q)[(C_1-1)^2]-o(1).                 \tag{2}
\]

For the reverse estimate use $w_+=\max(w,0)$.
By $[w_+ w']=0$, $H\le1+O(\nu)$, $-D\le Kb$,
$\mu Y=O(\nu)$ and $[w_+]=O(1)$ we have
$[w_+(C_1-1)]\le o(1)$. The function $A_1-w_+/a$ is uniformly
bounded by the product bound. We claim
\[
                   [(A_1-w_+/a)(C_1-1)]\to0 .
\]
To prove it, first restrict to $|w|\le K_1$ for a fixed large
$K_1$. On that region $A_1,Y$ are bounded, $H=1+o(1)$ and
$w'=1-C_1+o(1)$. For a smooth nondecreasing bounded function F
whose derivative has compact support and is one on this interval,
average the derivative of $F(w)(C_1-1)$. The same estimates on
the support of $F'$ and uniform $C_1'=o(1)$ show that
$[F'(w)(C_1-1)^2]=o(1)$. The region $w>K_1$ has measure
$O(1/K_1)$ by the mean bound. On $w<-K_1$, $A_1=O(1/K_1)$ by
the product bound. Letting $K_1\to\infty$ proves the claim.
Together with (2) this proves the first limit.

It follows that $[|R'|]=o(q)$ and $[DR]=-[xR']=o(q)$.
In addition $[A_1|R-1|]=o(1)$ by the regulator identity,
$A_1Y=O(1)$ and $\epsilon\max A_1=o(1)$. Substituting D and
using $Z\to1$ in mean and bounded R proves $[R]\to1$ and hence
the second limit, since $R\le1+o(1)$.

## Freezing the coefficients in period mean

Here write $\simeq$ for a difference tending to zero in mean
absolute value. Put $L_*=k_0(Y+a A_1/y)/a$ and
\[
             \theta=M/L_*,\qquad \lambda=\theta/L_* .
\]
These quantities are uniformly bounded except possibly $L_*$ itself,
which is bounded below. We claim
\[
 A_w\simeq\theta,\quad A_x\simeq\lambda/l,\quad
          \frac{u_4}{qc}\simeq-\frac{K}{l^2}\theta ,
 \qquad K=z(u_0+p+c)+t(p+c)+p v_0,\quad
 u_0=t/(1+d),\quad v_0=c/(1+i).
                                                               \tag{3}
\]

Here are details of the limiting argument. Outside a fraction of
the period tending to zero, $R,C_1$ approach one locally uniformly
about the time in question. More precisely, choose thresholds tending
to zero sufficiently slowly that both deviations at time zero after
translation are below threshold on a set of relative measure tending
to one. Their derivatives tend to zero uniformly. It suffices to
verify the assertions on every subsequence of such time origins,
passing to further subsequences as needed, since the quantities
compared are uniformly bounded. Let the compact parameters converge.

If w stays bounded at the origin, the bounded derivative and product
bounds give bounded $A_1,Y$ on each fixed time window. Extract a
complete limit by compactness. Then $H=1$, w is constant and
$aA_1'=(1+n)(1-A_1Y)$. On the line of constant w there is only
one nonnegative complete solution satisfying the product bound,
namely the constant solution with $A_1Y=1$. This follows by scalar
monotonicity and backward continuation. If w diverges to either
infinity, on each fixed window one of $A_1,Y$ diverges uniformly
and the other tends uniformly to zero. In particular $\theta$
tends to a constant (zero or $1/a$) and $\lambda\to0$ there.

In both cases the graph equation for $A_w$ above yields the first
limit in (3) locally uniformly by exponential loss of the past:
subtract the limiting constant and bound the residual forcing
divided by $L+T_{22}$ on any fixed window. Next
\[
 A_x'=-(L+T_{11})A_x-A_w T_{21}
       +b(v_x)_1/(az)+(\mu-k_0\nu)/a .
\]
Here $T_{21}\to-1/l$ locally uniformly, giving the second limit by
the same reasoning. Equation (1) divided by q likewise tends on
fixed windows to a stable constant equation on the zero-sum space.
Its bounded solution is the stationary correction to the active
vector for a unit rate of increase of x, multiplied by the limiting
$\theta$. To check the coefficient directly, at $R=1$ take
$v=\partial_x v_*\,t_{\rm time}+v_{\rm corr}$ with input $D=1$.
Then $\mathcal M(1)v_{\rm corr}=\partial_x v_*-e_1$ and
$\mathbf 1^\top v_{\rm corr}=0$. The [four-stage identities](15_four_stage.md)
give $x=l C_1+K C_1'$ for these affine signals, since the higher
derivatives vanish. Thus $(v_{\rm corr})_4/c=-K/l^2$.
This proves (3), including the sign.

Finally $K/l^2\le3/8$ by summing pairwise products of $z,t,p,c$.
On the bounded-w limits,
\[
             \lambda=\frac{(a/y)A_1}{k_0(Y+(a/y)A_1)^2}
                        \le\frac{1}{4k_0Y}
                        =\frac{A_1}{4k_0}.
\]
On the unbounded-w limits $\lambda$ vanishes. Hence
$[\lambda]\le1/4+o(1)$ by the same subsequence argument applied
to the bounded positive part of $\lambda-A_1/4$, using $[A_1]\to1$.
Substitute (3) into the trace, using $[|R-1|]\to0$:
\[
 [T_{11}+T_{22}]
 \le -b/l+q/(4l)-\epsilon[\partial_R\phi]
       -q(1-K/l^2)[\theta]+o(q)<0 .
\]
This uses $q\le b$ and $\theta\ge0$. The two regimes exhaust
subsequences. By the [multiplier and connectedness argument](17_periodic.md)
every possible periodic orbit would attract a relative neighborhood,
which excludes any such orbit coexisting with the attracting
equilibrium. This finishes the proof.
