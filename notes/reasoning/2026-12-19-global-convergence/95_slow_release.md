# Slow catalytic release relative to effective phosphorylation

Keep compact positive ranges for $A,B,N,O$, a positive lower
bound on $D+F$, and a finite upper bound on $C/(D+F)$ as in
[94](94_two_correlations.md). There is a common $\delta>0$ such
that
\[
                f=CF/(D+F)<\delta,\qquad J/f<\delta
\]
imply global convergence at all growth rates for all positive
$b,k,I,E,R$, with the closed classification in 04.
Thus even arbitrarily slow dissociation from the transfer complex
is allowed when catalytic release is sufficiently slow relative
to phosphorylation. Together with 92 through 94, any failure
sequence at low f must now have positive $m/f\to0$, $J/f$
bounded above and away from zero, and $I/f$ bounded above.

Suppose failures occur as $f,J/f\to0$. By the references above
we need only consider $m/f\to0$ and bounded $I/f$. Set $E=1$
and use the compact support from [36](36_transverse.md), including
the equilibrium separately in absolute bounds. As in 93 let
$Z=a+h+z+t,\ u=y+h,\ Q=\max Z,\ j=Jc$.

## First dispose of large output binding on the active scale

We give a useful reduction valid for **bounded** $J/f$.
As in 93, $j\le K fQ$ from the bound $Ft\le2f Z$ and integration
of $Z'=j-Ft+m(1-Z)$ over a future interval of length $1/f$.
The same integration gives $m(1-Q)\le 2fQ+fQ$, so $m\le KfQ$
and $|Z'|\le K fQ$. Here and below K denotes uniform constants.

Suppose $kQ/f\to\infty$. Then $u=o(Q)$.
Otherwise from $u'\le j$ there is a preceding interval of
length $c_0/f$ with $u\ge c_0 Q$ for some fixed $c_0>0$.
The shifted weight of 90 gives $u\le K(Q+f/k)\le K'Q$ and
$u\le K(Z+f/k)$ pointwise. The u and h equations bound both
$\int h/Q$ and $\int kay/Q$ by constants there. On the part
with $h<c_0Q/2$ we have $ky\ge c_0 kQ/2$ and its complement
has bounded length. Therefore $\int a/Q\le K(1+1/(kQ))=o(1/f)$.
Integrating the $a+h$ and t equations gives the same estimate
for z and t in units of Q. This contradicts the shifted bound.

Let $M=\max(\|\Delta Z\|_\infty,\|\Delta u\|_\infty)>0$
for deviations from equilibrium. We claim
$\Delta u,\Delta h=o(M)$ uniformly. This follows unless
$M/Q\to0$ after extraction. In that case $Z/Q\to1$ uniformly,
$h=o(Q)$, and $a/Q$ is bounded below by the stationary tracking
of 90, since $|Z'|\le KfQ$. Use the weighted two-state estimate
in 93 and 94 with $ka\ge c_1 kQ$, $ky_*\le K f$ by equilibrium
balance, and $|\Delta c|\le M$. It gives
\[
 \|\Delta u\|_\infty+\|\Delta h\|_\infty
 \le \frac{Kf}{\min(kQ,1)}(M+\|\Delta h\|_\infty)=o(M)
\]
after absorption. The fast nucleotide equations now give
$\Delta t/r_0=\zeta\Delta Z+o(M)$ as in 93, with
$r_0=C/(D+F),\ \zeta=(1+B/A+r_0)^{-1}$.
In the two-row reset equation (3) of 93 the only change is
additional damping m of both rows. Its contribution is $o(fM)$
on the deterministic solution, so absorb it into the prescribed
errors, one for each row. Alternatively keep the common damping
and multiply the two propagation coefficients by $e^{-mh}$ for
elapsed time h, with the same bound on the common error integral.
The required reset bound holds immediately since
$\Delta Z-\Delta u=\Delta Z+o(M)$. The last-event contradiction
of 93 applies.

## A common area estimate at bounded output binding

Now assume $kQ/f$ bounded. Use time $f t_{\rm physical}$.
In this section $J,I,m,b$ denote the corresponding rates divided
by f, so $J\to0$ and $I,m$ are bounded. Write
\[
 q=ky/f,\quad w=ka/f,\quad g=br,\quad v=bp,\qquad
 \Lambda=I+J+m+g+v ,
\]
with physical k. The shifted bound gives $q,w\le K$.
There is no upper bound on g,v.

Take tangent rows $X=\delta Z,\ C_1=\delta c,\ H=\delta h$,
$U=\delta u-\beta H$, $x=\delta(a+h),T=\delta t/r_0$.
Let $\pi=(B/A)\zeta$ and $R=(x-\pi X,T-\zeta X,H)^\top$,
using R just for these three rows. Then
\[
\begin{aligned}
 X'&=-(\zeta+m)X+JC_1-R_2,\\
 U'&=-(m+\beta w)U+JC_1-\beta q\pi X+\ell R,\\
 C_1'&=-\Lambda C_1-gX-vU-\beta v H,\\
 R'&=F_0R/f+B_R R+B_X X+B_U U+J B_C C_1 .
\end{aligned}                                                   \tag{1}
\]
Here $\ell R=-\beta qR_1+\beta(q+(1-\beta)w)H$,
all B matrices are uniformly bounded and $|B_U|\le K w$.
Indeed $H'=q(x-H)+w(U-(1-\beta)H)-((N+O)/f+m)H$.
The nucleotide residuals use the block
\[
 F_0=\begin{pmatrix}
 -A-B&-Br_0&A\\
 -L&-L(1+r_0)&0\\
 0&0&-N-O
 \end{pmatrix},\qquad L=D+F
\]
in physical units. The large constant terms in X cancel by
the definition of the stationary fractions. The upper two-row
block has uniform exponential decay by 90, hence so does $F_0$
by triangularity. Its exterior square has the same property.
Use uniformly equivalent norms giving upper right derivative
at most $-c/f$ times the norm under the fast evolution.
For example take $\sup_{s\ge0}e^{cs}|e^{s F_0}r|$ with c below
the uniform decay exponent, and likewise for the exterior square.

### Areas omitting the transfer row

Use the determinants of two variations. Group all entries not
involving $C_1$ into
\[
        Y=X\wedge U,\qquad
        D_0=(X\wedge R,U\wedge R,R\wedge R)
\]
with distinct pairs in the last term. Let
$S=U\wedge C_1,\ P=X\wedge C_1,\ W=R\wedge C_1$.
By (1) the upper right derivatives satisfy
\[
\begin{aligned}
 D^+|Y|&\le-\zeta |Y|+K|D_0|+KJ(|P|+|S|),\\
 D^+|D_0|&\le-(c/f)|D_0|+K(|Y|+|D_0|)
                       +KJ(|P|+|S|+|W|).
\end{aligned}
\]
Use a sum of the fast norms. In particular for a sufficiently
small fixed positive $\epsilon$, $D_*=|Y|+\epsilon|D_0|$ satisfies
\[
       D^+ D_*\le-c_2 D_*+KJ(|S|+|P|+|W|) .                    \tag{2}
\]
Here and below constants may depend on the fixed norm weights.

### Areas containing the transfer row

The same equations give
\[
\begin{aligned}
 D^+|S|&\le-(\Lambda+m+\beta w)|S|+K(|P|+|W|)
                                  +K\Lambda D_*,\\
 D^+|P|&\le-(\Lambda+\zeta+m)|P|+K|W|+K\Lambda D_*,\\
 D^+|W|&\le-(\Lambda+c/f)|W|+K(|W|+|P|+w|S|)
                                  +K\Lambda D_* .
\end{aligned}
\]
In particular every entry from differentiating $C_1$ besides
its own damping is bounded by $K\Lambda D_*$. The factor w in
the last row is essential when all slow rates are tiny.

Choose $B_*=|S|+K_1|P|+\epsilon_1|W|$. First take $K_1$
large enough to absorb the first row's $|P|$ term by the
second row's $\zeta$ damping, then $\epsilon_1>0$ small enough
to absorb its contributions in $|P|$ and $w|S|$. The fast
damping absorbs all fixed multiples of $|W|$ for late members.
This leaves
\[
                    D^+B_*\le-\Lambda B_*+K_2\Lambda D_* .     \tag{3}
\]
Use the maximum of $B_*$ and $K_3D_*$ for fixed $K_3>2K_2$.
When the first is active, (3) gives decay at rate at least
$\Lambda/2\ge J/2$. When the second is active, (2) gives decay
at rate at least $c_2/2$ for sufficiently small J. These bounds
include ties. Thus areas contract exponentially on the support
for each late member, contradicting the basin boundary criterion
of [36](36_transverse.md). This completes the proof.
