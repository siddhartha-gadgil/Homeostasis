# Energy using the transfer complex as an extra coordinate

Scale time so that $J=1$. Let $0.9\le C,D,F\le1.1$, $O\ge1$,
and allow arbitrary positive $b,I,k,N$. Either of these conditions
gives global convergence for all sufficiently large **both** totals:

| Product bound | Dilution range | Release rate |
|---|---|---|
| $BO\le1/5$ | $m\ge2/3$ | $A\ge1$ |
| $BO\le1/2$ | $m\ge3/4$ | $A\ge3$ |

The minimum size can be chosen uniformly on compact positive sets of
the kinetic constants within this region. It is not asserted to be
uniform over unbounded rates. The ratio of the totals is unrestricted.
In particular the result applies along the entire family
$A=O=n\ge1,\ B=1/(6(n+1)),\ C=D=F=J=1$. It overcomes the loss of
the earlier numerical test as n increases in [50](50_static.md).
In this family the double transition equation of 48 reduces to
$(m-1)(m^2+(n+4)m-2n)=0$. For $n\ge3$ both positive roots exceed
$2/3$ (evaluate the second factor there). Hence for fixed $n\ge3$
any failures at large comparable totals must have macroscopic
oscillations at every dilution by [48](48_fourth_row.md).

## Coordinates

Take a bounded entire normalised limiting solution as in
[49](49_frozen.md). In this note lowercase species variables are signed
deviations. Put
\[
 x=a+h,\quad v=a-y,\quad q=Ox-c,\quad u=Aa,\quad s=\partial_t+m .
\]
The kinetic term $u$ is a fixed nondecreasing Lipschitz function of v
vanishing at zero. Put $o=1/O$, $d=BO$. Then
\[
 x=o(q+c),\quad p=-x-z-t-c,\quad r=-x+v-c,\quad pr\le0.
\]
We use c as an extra coordinate in the energy even though its value is
already determined by the two totals and the graphs. Set $H=sc$.
The equations become
\[
\begin{aligned}
 sq&=dz-Ou-H,& sv&=q+Bz-(1+O/A)u,\\
 sz&=u+Dt+c-(B+C)z,& st&=Cz-(D+F)t,\\
 H&=\lambda(Ft-c-mp)+(1-\lambda)(q-Oa-mr),\qquad 0\le\lambda\le1 .
\end{aligned}
\]
For the last row, $p$ is a nondecreasing function of $p-r$ with slopes
in $[0,1]$. Thus $c'=\lambda(p+c)'+(1-\lambda)(r+c)'$ almost
everywhere by the chain rule, taking one minus the slope for $\lambda$.
At a point where the difference has derivative zero, p has derivative
zero as well. Where the difference has nonzero derivative one can use
the ratio of derivatives of p and the difference at points of simultaneous
differentiability. Substitution gives the row since $s(r+c)=Oh-c=q-Oa$.
In particular the contribution from free a in this last expression
must be retained.

## Oscillator energy

Write $w=Oa$, $u(v)=Aa$. The energy is
\[
 \mathcal E=\tfrac12 S+O\int_0^v u(\xi)\,d\xi,\qquad
 S=q^2+w_c c^2+w_z z^2+w_t t^2+w_v v^2.
\]
This choice comes from viewing the equation for v as a damped oscillator.
The potentially large product $-Oqu$ cancels exactly. The remaining
terms from the primitive include
\[
        -Ou(u+w)=-O u^2-A w^2 .
\]
This permits treating u and w as independent in an upper bound without
imposing any restriction on their ratio. Dropping nonpositive terms
in $vu,vw$ gives $\mathcal E'\le L_m$ where, for the lower bound
$A_0$ in the table,
\[
\begin{aligned}
 L_m={}&-mS+(w_c c-q)H+d(q+u)z-u^2-A_0w^2+w_v v(q+Bz)\\
       &+w_z z(u+Dt+c-(B+C)z)+w_t t(Cz-(D+F)t).
\end{aligned}
\]
This bound uses $O\ge1$. For $m=m_0+\Delta$ with the threshold from
the table,
\[
 L_m=L_{m_0}+\Delta L_\infty,\qquad
 L_\infty=-S-(w_c c-q)(\lambda p+(1-\lambda)r).
\]

## Finite certificate

Use
$T=pr-(o-1/2)^2(q+c)^2\le0$.
The square subtraction cancels the quadratic coefficient in o.
For each row of the table, the [rational checker](computations/verify_lift.py)
proves that $L_{m_0}-\mu T$ and $L_\infty-\eta T$ are strictly
negative definite on the seven and first five coordinates of
$(q,c,z,t,v,u,w)$ respectively. In hundredths the choices are

| Row | $w_c,w_z,w_t,w_v$ | $\mu(0),\mu(1)$ | $\eta(0),\eta(1)$ |
|---|---|---|---|
| 1 | 42,101,295,75 | 28,24 | 74,73 |
| 2 | 36,91,217,81 | 23,25 | 70,71 |

Interpolate multipliers linearly in $\lambda$. Each tested matrix is
separately affine in $\lambda,o,C,D,F$ and jointly affine in $(B,d)$.
Take the endpoints of the five intervals and the three vertices of
$0\le B\le d\le d_{\max}$. For the second matrix only $\lambda,o$
are needed. These are the 96 and 4 leading-minor tests per row.
All interpolated matrices retain the strict signs by convexity.

This proves $\mathcal E'\le-\epsilon S$ almost everywhere. The graph
bound $|u|\le A|v|$ gives $\tfrac12S\le\mathcal E\le K S$ for finite
K at fixed limiting rates. Exponential decay from the infinite past
forces a bounded entire trajectory to be zero, since all coordinates
are recovered from the five in S. Now [40](40_diameter.md) bounds
dilution on any attempted sequence of failures with compact rates,
and [45](45_two_pools.md) extracts a nonzero limiting trajectory.
This proves the result.

The derivative formula for c uses only the slope bounds, and the
primitive uses that u is a single-valued function of v. The proof
applies to the limiting graphs including curved graphs and translated
positive parts. The original finite-concentration reaction equations
have nonzero lag at both binding steps, so the transfer of this
conclusion to large totals here uses compactness.
