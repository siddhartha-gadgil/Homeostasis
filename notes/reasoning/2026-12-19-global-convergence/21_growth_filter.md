# Large dephosphorylation complex under balanced growth

At the positive equilibrium write $a,z,t,p,r,c,y,h$ for amounts.
Rescale time by $f=Jc$, and define
\[
 q=Aa/f,\quad d=Dt/f,\quad i=Ic/f,\quad n=Nh/f,
 \qquad \mu=m/f,\quad g=Oh/f=1-\mu(y+h).
\]
Fix compact positive ranges for $a,z,t,p,c,y,d,i,n$ and positive
lower bounds for q and r. Then for **all sufficiently large h**,
global convergence holds at every admissible dilution. At positive m
all nonnegative initial points converge to the positive equilibrium.
At zero m use the fixed-total class with the stationary boundary
exception. The result permits $g\to0$ and unbounded q and r.
It is a condition on the equilibrium, and in particular requires
$\mu<1/(y+h)$. It does not assert uniformity at fixed unscaled
concentrations as dilution grows indefinitely.

We give the changes needed in the
[nonlinear filter argument](20_nonlinear_filter.md). Work along
hypothetical failures with $h\to\infty$, using ratios
$A_1,Z,T,P,R,C_1,Y,H$ as in the [four-stage proof](15_four_stage.md).
Write $E=a+z+t+p+c+h$, $x=zZ+tT+pP+cC_1$, $U=PR$,
$V=A_1Y$, $b_0=\mu(a+h)$, $F_0=1+\mu(c+p)$.
Equilibrium balances give
\[
 Bz/f=q+b_0,\quad Ft/f=F_0,\quad Cz/f=d+F_0+\mu t,
 \quad k ay/f=n+g+\mu h,\quad bpr/f=1+i+\mu c .
\]
All primes below refer to rescaled time.

## Two a priori bounds

First let $M=\max(a A_1+x)$ on the compact omega set. We prove
$M=O(1)$ and $Y=O(1)$, with uniform constants. Use
$\tau,\alpha,\beta$ from the [boundary proof](04_execution_trace.md).
Here
$\alpha=(d+F_0+\mu t)F_0/((q+b_0)(d+F_0))$, hence $\alpha$
and $q\alpha$ are bounded. Define
\[
 S=yY-a A_1-zZ-\tau tT+\alpha x.
\]
Differentiating, or subtracting $\beta hH$ from the shifted drift
coordinate, gives exactly
\[
 S'=(q+\mu a)\alpha A_1-
       (g+\mu h(1-\alpha))H
       -\mu((1-\tau)tT+pP+cC_1+yY).
\]
The H coefficient in parentheses is uniformly positive for late
members, since it is $1-\mu y-\mu h\alpha$ and q is bounded below.
The other useful identity from the two totals is
\[
 S=r+y-a-z-t-p-rR+(1+\alpha)x-zZ-\tau tT-cC_1 .
\]

Here is an observation about a time zero maximizing S. It is impossible
along a subsequence that $Y(0)\ge\kappa(M+1)$ with $Y(0)\to\infty$,
for a fixed $\kappa>0$, and that
\[
              a A_1(0)+zZ(0)+tT(0)+cC_1(0)=o(Y(0)).
\]
We justify this in the two uses below. In either use there is a fixed
short interval $[-\delta,0]$ on which $Y\ge Y(0)/2$ and
$a A_1+zZ+tT+cC_1=o(Y(0))$ uniformly. Then the equation
\[
 (a A_1+zZ)'= (n+g)H-(n+g+\mu h)V+
          dT+C_1+\mu E-(d+F_0+\mu t)Z-\mu(a A_1+zZ)
\]
implies $\int_{-\delta}^0 A_1=o(1)$, because $\mu E=O(1)$.
On this interval $H+\mu yY$ is bounded below away from zero.
Indeed if $\mu h$ stays bounded below, either $M=o(h)$ and
$H\to1$, or $M$ is comparable with h and $\mu yY$ suffices.
If $\mu h\to0$ then $\beta=g/(g+n)$ stays positive and
$s=A\alpha/(k\beta)$ is bounded. Positivity of the
[shifted weight](06_logarithm.md) gives
\[
 yY\le s+(1+\alpha)a A_1+zZ+\tau tT+(\alpha+\beta)hH .
\]
Thus either $M=o(h)$ and $H\to1$, or again H is bounded below.
These alternatives suffice by subsequences. Integrating the S
equation now contradicts maximality.

First, $Y=O(1+M)$. Otherwise the maximum of S has
$Y(0)/(1+M)\to\infty$. Since $S'\le K A_1\le K M$,
throughout the preceding unit interval $Y/Y(0)\to1$ uniformly.
The observation applies.

Second, suppose $M\to\infty$. On an interval of duration $L=\sqrt M$
ending at a maximum of $a A_1+x=E-hH$, the latter expression stays
at least $M-O(L)$ since its upper derivative is uniformly bounded.
The identity $(yY+hH)'=C_1-gH-\mu(yY+hH)$ gives an integral of
$C_1$ bounded by $O(M+L)$. Integrating the equations for
$pP+cC_1$, T, $a A_1+hH$ and $C_1$ successively gives the same
estimate for T, Z, $A_1$ and U. For the $A_1$ bound use $q\ge q_0$
and cancellation of the constant h in endpoint differences.
Thus at some time on this interval
$pP=M-o(M)$ and $U=o(M)$, with $a A_1+zZ+tT+cC_1=o(M)$.
Hence $R=o(1)$, and $r=O(M)$ by the regulator total and the
already established bound on Y. It follows from the second S
identity that
\[
                  \max S\ge r+(1+\alpha)M-o(M).
\]
Translate now to a maximum of S. Since $S'\le KM$ this lower bound
with an additional loss $K\delta M$ holds on $[-\delta,0]$.
By the first S identity $yY\ge M-o(M)-K\delta M$ there, and
$yY(0)=O(M)$. Choose $\delta>0$ small and fixed. Integrating the
$a A_1+zZ$ equation first gives $\int_{-\delta}^0 A_1=O(1)$.
Thus the loss in the lower bound for S is only $O(1)$.
The second S identity and $x+a A_1\le M$ now force
$a A_1+zZ+tT+cC_1=o(M)$ uniformly there, using a uniform positive
lower bound for $\tau$. They also give $yY(0)=r+M+o(M)$ and
$yY\ge r+M-o(M)$ throughout. The observation applies again, a
contradiction.

## Averaged inequalities

Use the same normalized averages as in the four-stage proof. Now
$H-1=O(1/h)$ pointwise and in norm, R is bounded above and bounded
away from zero. For the latter use
\[
 rR'=gH+iC_1-(1+i+\mu c)U+\mu(I_R-rR),\qquad I_R=r+c+y+h .
\]
The combined positive input $gH+\mu(I_R-r)$ tends to one and
$\mu r$ may be large. Comparison at a minimum below one gives
the lower bound since the extra term $\mu r(1-R)$ is nonnegative.
The Y norm bound follows by multiplying its subtracted equation by
$\widetilde Y$ and using bounded Y as before. In particular
$\|r\widetilde R\|=O(1)$ by the totals.

Set $D=q\widetilde A_1-(q+b_0)\widetilde Z$. Subtracting the
equilibrium gives, up to errors of vanishing norm,
\[
\begin{aligned}
 a A_1'&\simeq-D+(1+n)(H-V),&
 yY'&\simeq C_1+nH-(1+n)V,\\
 zZ'&\simeq D+C_1-Z+d(T-Z),&
 tT'&=(d+F_0+\mu t)(Z-T),\\
 pP'&\simeq T+iC_1-(1+i)U,&
 c C_1'&=(1+i+\mu c)(U-C_1),\\
 rR'&\simeq1+i C_1-(1+i)U .
\end{aligned}
\]
The reciprocal test uses a potentially unbounded $1/Y$.
In fact Y stays uniformly positive: at its minimum $nH$ is bounded
below and $A_1$ bounded above in the exact Y equation.
Thus pairing the errors with $1/Y-1$ is legitimate.

For bounded r the [nonlinear stage](20_nonlinear_filter.md)
argument is unchanged up to vanishing errors: $X'=1-C_1+o(1)$
both pointwise and in norm, with $X=rR+c C_1$.
All error factors after centering multiply terms of bounded norm.
For unbounded r use instead the two stable filters with $P_0,C_0$
of the [two-large-pools proof](19_two_large_pools.md), with vanishing
errors by $\|\widetilde R\|\to0$. Equivalently,
$\|U-P\|\to0$ gives $[(T-U)g_1(U)]\ge-o(1)$ directly from the
P equation for every Lipschitz nondecreasing $g_1$ vanishing at one.
Indeed $\|P'\|$ is bounded and $[P'g_1(P)]=0$.
Thus the four-step chain estimate holds in either case.

Write $g_1=F-1$ with the scalar function F from the two-large-pools
proof, and $\varphi(v)=v+1-2F(v)$. The reciprocal estimate gives
\[
 2[A_1g_1(C_1)]-[C_1-1]+[\widetilde A_1 D]\le o(1).
\]
Substitute $\widetilde A_1=(1+b_0/q)\widetilde Z+D/q$.
The left side becomes, up to $o(1)$,
\[
 (1+b_0/q)\big\{[\widetilde Z^2-Z\varphi(C_1)]
                    +d[\widetilde Z(Z-T)]\big\}
 +(b_0/q)[\varphi(C_1)]
 +q^{-1}\big(\|D\|^2+2[Dg_1(C_1)]\big).
\]
The extra term is nonnegative since $F(v)\le\sqrt v$.
The chain proof and the scalar equality analysis now give
vanishing deviations of $Z,T,C_1,U$. As in the preceding proof
the Z equation paired with $\widetilde A_1/q$ gives vanishing
deviation of $A_1$. The Y equation and the totals then give
vanishing deviations of Y and P, using the lower bound on R.
This contradicts normalization.
