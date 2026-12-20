# Slow autophosphorylation with arbitrary transfer association

In [87](87_slow_autophosphorylation.md) **drop the bound on bE**.
For $A,B,C,D,I,J,N,O$ in compact positive ranges and kE bounded
above, sufficiently small F gives global convergence for all
$b,E,R,m$ in the physical ranges subject only to that kE bound.
The closed classification and stationary exception are unchanged.
Thus the amount of unphosphorylated OmpR and its rate of binding
to phosphorylated EnvZ can both vary without bound. The required
slowness of autophosphorylation is independent of both.

We use the same topological obstruction to failure as in 87 but
replace freezing the transfer derivatives by a maximum argument on
oriented areas. We need to know the shape of two tangent vectors
only at times when a determinant first reaches a large value.

## Free output

Use the normalization and variables of 87 and a sequence of failures.
We need only treat $b\to\infty$. Still $q=ky=o(1)$ uniformly on the
compact supports of [36](36_transverse.md). For $k\to0$ this follows
directly from the shifted weight in 87. Otherwise pass to a positive
limit of k, so u is bounded. If limiting m is positive use $mu\le F$.
For $m\to0$ take arbitrary time translations. Both P and u have
bounded derivatives. With $W=R-u$ the nonnegative gap
$e=\min(P,W)-c$ satisfies almost everywhere
\[
                   e'\le K-b e^2
\]
by the c equation, with K independent of R. Thus $e\le\sqrt{K/b}$
by scalar comparison from the past. All enzyme species, u and y
have locally uniform subsequential limits, with $c=\min(P,R-u)$
for finite limiting R and $c=P$ for infinite limiting R.

In this limit $P'=-Jc$, so c tends to zero at the past end by
uniform continuity and integrability there. As in 87, $u'=Jc-Oh$
gives a past limit for u, necessarily zero by the h equation and
shifted weight. If limiting R is positive, including infinity,
the formula for c now forces P to have past limit zero and hence
to vanish throughout. At R zero both c and u vanish directly.
Thus $u=0$ throughout in either case, proving the uniform assertion.
Also $h=o(1)$ by its stable scalar equation, including for $k\to0$.

## Four rows and two stable coordinates

In the [reaction coordinates](40_diameter.md) fix $u_2=0$ and
write $d_i=u_i$ for $i=3,4,5,6$. Write $x=\delta(a+h)$,
$t_1=\delta t$, $a_1=x-d_5+d_6$ and $z_1=d_4-x-t_1$.
Apart from the common dilution shift, the tangent equations are
\[
\begin{aligned}
 d_3'&=I(d_4-d_3)+v(d_6-d_3)-g d_3-Ft_1,\\
 d_4'&=J(d_3-d_4)-Ft_1,\\
 d_5'&=N(d_6-d_5)+w(d_4-d_5)+q a_1-Ft_1,\\
 d_6'&=O(d_5-d_6)-Ft_1,\\
 x'&=Bz_1-Aa_1,\qquad t_1'=Cz_1-(D+F)t_1 .
\end{aligned}
\]
Recall $g=br,v=bp,w=ka$ along the actual trajectory. In particular
w is bounded. For two vectors take determinants of rows, writing
$D_{ij}=d_i\wedge d_j$. Weight all determinants by $\exp(\rho t)$
with $\rho=F^2$, retaining their names. This adds $\rho-2m$ on
the diagonal of the displayed system's undiluted area equation.

The mixed determinants involving a fast row x or $t_1$, and the
fast pair, are bounded on any forward interval by a uniform
constant times the initial area norm plus the supremum of the six
$|D_{ij}|$. Indeed at zero feedback from fast rows the four-row
propagator has maximum norm at most one by the row signs, for
arbitrary g,v. The fast block
\[
              H_F=\begin{pmatrix}-A-B&-B\\-C&-C-D-F\end{pmatrix}
\]
is uniformly exponentially stable by its trace and determinant.
The homogeneous mixed block is the tensor product of these
propagators with the scalar weight and dilution. The fast pair
decays by the trace with the same shift. The mixed block receives
bounded forcing coefficients from the six determinants and the
fast pair receives bounded forcing coefficients from the mixed
block. The omitted feedback perturbs all these equations by
$O(F+\sup q)$, independently of g,v. Integrating the stable blocks
and absorbing this small multiple of the joint supremum proves
the bound.

By 36 the weighted propagators are unbounded for each fixed
failure, since the velocity on the support is bounded above and
away from zero and at every duration some transverse direction
does not shrink. We can therefore take arbitrarily late first
records of the six absolute determinants relative to initial area.
Translate and normalize so the past intervals grow to infinite
length, the initial area tends to zero, $|D_{ij}|\le1$, and at
time zero one signed determinant is one with nonnegative derivative.
All weighted entries are bounded by the estimate just proved.

## Propagation of equality backwards

The pairs 34 and 56 cannot attain the record. Pair 34 has loss
$I+J+g+v$ with only v times $D_{64}$ as a potentially large input.
Pair 56 has loss $N+O+w$ with input w times $D_{46}$.
All additional terms besides the diagonal shift are uniformly
$o(1)$. In fact $|D_{56}|\le1-\epsilon$ for some fixed positive
$\epsilon$ throughout the interval by comparison, since w is bounded
and the initial area is small.

Reverse orientation if necessary. The record is now a cross entry
$D_{ij}=1$ with $i=3,4$ and $j=5,6$. We claim that on every compact
subinterval of the open past **all four cross entries tend uniformly
to one**, and
\[
                       \int (g+v+w+m)\,dt=o(1)                  \tag{1}
\]
on each such interval.

Here are details allowing unbounded spikes in g and v. In the cross
equations the fixed clocks I,J exchange the first index, N,O the
second. Each contributes its positive rate times the neighbouring
entry minus that rate times the current one. All other copy inputs
have value at most one. Specifically g supplies zero on row 3,
v supplies $D_{6j}$ there, and w supplies $D_{i4}$ on column 5.
For a deficit $d=1-D_{ij}$ smaller than $\epsilon/2$ the g and v
terms in its derivative on row 3 are at least
$\epsilon(g+v)/2$. The w term is bounded below by $-wd$,
and for entry 45 it equals $w(1-d)$. Hence for small d
\[
 d'\ge -K d+c_0\!\sum_{\rm neighbours}d_{\rm neighbour}
     +m+c_0{\bf1}_{i=3}(g+v)+c_0{\bf1}_{ij=45}w-o(1)
\]
with uniform $c_0>0$. Integrating backwards from a vanishing
deficit keeps it uniformly small on any fixed preceding interval
by Gronwall, and makes the displayed nonnegative inputs small in
integral. For each neighbour choose a time with vanishing deficit
in an arbitrarily short fixed interval before the endpoint and
repeat. The square of neighbours is connected, proving the claim
away from zero. For the record entry itself these conclusions
extend through zero, including the g,v integral if $i=3$.

Consequently $D_{34},D_{56}$ tend to zero on compact subintervals
of the open past by their stable equations and (1), integrating
from arbitrarily far back. The limiting four-row areas are precisely
those of two equal rows $d_3=d_4=L$ and two equal rows $d_5=d_6=M$
with $L\wedge M=1$. In the mixed and fast equations the limiting
bounded past solution is unique by the stable blocks above.
Indeed (1) makes the variable coefficient terms vanish in integral
on compact subintervals, giving convergence by variation of
constants and the uniform bounds. The solution is obtained by
using these constant rows and
\[
           x=\pi_a L,\quad t_1=\pi_t L,\qquad
           \pi=(B/A,1,C/D)/(1+B/A+C/D)
\]
at the limiting rates. This follows by direct substitution in
the two fast equations with F zero.


## The derivative at the record

All entries not involving row 3 have bounded derivatives, so
their limits extend to zero by taking arbitrarily short final
intervals. If the record uses row 3 the same holds for every
entry, since then the integral of $g+v$ tends to zero up to the
endpoint. In particular for the record pair
\[
        t_1\wedge d_j+d_i\wedge t_1\longrightarrow\pi_t>0,\qquad
        d_i\wedge a_1\longrightarrow0,\qquad D_{i4}\to0 .
\]

We also have $q(0)\le K(F+w(0))$. Indeed on compact subintervals
of the open past (1) gives vanishing integral of p since $v=bp$
and $b\to\infty$. Take locally uniform limits of the bounded
Lipschitz P through time zero. The limit satisfies $P'=-JP$ on
the open past since $c=P-p$ and $m\to0$. Boundedness forces
$P=0$. With h uniformly small the nucleotide chain therefore has
limiting total one and vanishing transfer input in integral.
More explicitly, $a+h,z,t$ are uniformly Lipschitz with the
linear equations of [71](71_small_pools.md), and their bounded
past limit is the stationary distribution $\pi$. Thus actual
$a(0)\to\pi_a>0$. The shifted weight gives $q\le K(F+k)$,
which proves the required bound at zero.

At the record the fixed copy terms are nonpositive, as are the
g,v terms. For $j=5$ the w term is $w(-1+o(1))$ and the q term
is $o(F+w)$ by the previous paragraph. Both terms are absent
for $j=6$. The common subtraction of $Ft_1$ contributes
$-F(\pi_t+o(1))$. Consequently
\[
 0\le D_{ij}'(0)\le F^2-2m-F(\pi_t+o(1))
                   -{\bf1}_{j=5}w(0)(1+o(1))<0
\]
for late members. This excludes the remaining sequence of failures.
