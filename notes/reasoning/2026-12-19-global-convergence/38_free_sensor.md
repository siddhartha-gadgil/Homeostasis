# Global convergence with a large equilibrium pool of free sensor

Use the [balanced flux normalization](21_growth_filter.md), but
denote equilibrium amounts by stars and use lowercase letters for
actual concentrations. Thus time is chosen so that $Jc_*=1$.
Use [physical rate names](04_execution_trace.md) for rates in this
time unit. Fix compact positive ranges for
\[
 a_*,t_*,p_*,r_*,c_*,y_*,h_*,q,d,i,n .
\]
Write $R=r_*+c_*+y_*+h_*$ and $L=N+O+m$.
For **all sufficiently large $z_*$** there is global convergence if
\[
                         kR\le 8(L+ka_*) .
\]
Equivalently $Rh_*\le8a_*(y_*+h_*)$ by the h balance.
This includes all remaining equilibrium amounts one. It is uniform
over $0\le m<1/(y_*+h_*)$ and allows $O\to0$. As usual positive growth
allows all nonnegative starts, while at zero growth we use the specified
class with the stationary boundary exception.

This varies free sensor abundance **at equilibrium**. The rates B and C
leaving free sensor tend to zero, with $Bz_*,Cz_*$ bounded above and
away from zero by the equilibrium equations. Other rates remain in
compact positive ranges except O which may tend to zero. The assertion
is distinct from [large total enzyme at fixed rates](12_large_enzyme.md).
The proof uses two sign estimates on opposite sides of the shared
regulator balance. They are inspired by the
[passivity approach](https://arxiv.org/abs/0705.3188) and the
[constant-species argument](34_any_species.md).

## Frozen input estimates

The two scalar algebra steps are checked by [frozenSector and frozenTransfer](lean/Observability.lean). The dynamical proof is analytical.

Consider the limiting equations with the two inputs Bz and Ft fixed
at their equilibrium values. Put $w=r+c=R-y-h$. Then
\[
\begin{aligned}
 (a+h)'&=Bz_*-Aa-m(a+h),& h'&=ka(R-w-h)-Lh,\\
 (p+c)'&=Ft_*-Jc-m(p+c),& c'&=bp(w-c)-(I+J+m)c,\\
 w'&=Oh-Jc+m(R-w).
\end{aligned}                                                   \tag{1}
\]
We take expectations on compact invariant sets, and use a tilde for
deviation from the designated equilibrium, not the mean.

**Dephosphorylation.** Write $u=\tilde a+\tilde h$. Then
$u'=-A\tilde a-mu$ gives $[u\tilde a]\le0$ and therefore
$[\tilde h\tilde a]\le-[\tilde a^2]$. Since $0\le y\le R$,
\[
 [y\tilde h\tilde a]
 \le (R/2)(-\|\tilde a\|^2+\|\tilde h\|\|\tilde a\|)
 \le (R/8)\|\tilde h\|^2 .
\]
Multiply the h balance by $\tilde h$, using
$ay-a_*y_*=y\tilde a-a_*(\tilde w+\tilde h)$. This proves
\[
 k a_*[\tilde h\tilde w]\le
 -(L+ka_*-kR/8)\|\tilde h\|^2.                                \tag{2}
\]
The coefficient on the right can be made strictly negative even in the
equality case. Indeed y is strictly positive on the support. At a zero
the y balance forces h and c zero, while the p input forces p positive
and $r=R$ then contradicts the c balance. Thus $|y-R/2|$ can be
bounded by a strictly smaller constant on that support (also $h>0$
since a is positive by the constant input). This strictly improves
the square completion.

**Phosphotransfer.** This estimate has no rate restriction. We claim
\[
                      [\tilde c\tilde w]\ge\|\tilde c\|^2.       \tag{3}
\]
The free amount p is positive by its constant input $Ft_*>0$.
Set $g=\tilde p+\tilde c$, $\lambda=m/J$, $v=g'/J$. Then
$\tilde c=-\lambda g-v$ and $p=p_0+v$ where
$p_0=p_*+(1+\lambda)g$. At the minimum of g on the support $v=0$,
so $p_0>0$ everywhere. Also $p_*+g>0$. The p balance gives
\[
 br=(Ft_*+Ic)/p-m-(\log p)' .
\]
Subtract its equilibrium value and pair with $\tilde c$. The I term
$I[\tilde c^2/p]$ is nonnegative. The derivative term contributes
$[c'\log p]=[g'\log(p/p_0)]\ge0$, using integration by parts and
$p'=g'-c'$. Finally
\[
 [\tilde c(1/p-1/p_*)]=
 \left[\frac{\lambda(1+\lambda)g^2}{p_*p_0}
      +\frac{(p_*+g)v^2}{p\,p_0^2}\right]\ge0 .
\]
Indeed use $1/p=1/p_0-v/p_0^2+v^2/(p\,p_0^2)$ on the term
$-\lambda g$ and $1/p=1/p_0-v/(p\,p_0)$ on $-v$.
Terms linear in v with coefficients depending on g have zero mean.
Thus $[\tilde c\tilde r]\ge0$, proving (3).

Pairing the w equation with $\tilde w$ now forces $\tilde c=0$ and
$m\tilde w=0$. When $O>0$ it also forces $\tilde h=0$.
If $O=0$ then $m>0$ and (2) gives the same conclusion.
The stable u equation gives $\tilde a=0$, then the h equation gives
$\tilde w=0$ since $a_*>0$. The c equation gives $\tilde p=0$.
Consequently the only invariant probability on the physical compact
sets of (1) is at the designated equilibrium.

**Local attraction.** The frozen equilibrium is Hurwitz even when
$O=0$. For an eigenvalue with nonnegative real part use complex
amplitudes and real parts of Hermitian products. The u estimate still
applies, with y replaced by the constant $y_*$. Also
$\Re(g\overline{\tilde c})\le0$ by the g equation, whence
$\Re(\tilde p\,\overline{\tilde c})\le-|\tilde c|^2$.
The linearized c equation yields
$b p_*\Re(\tilde r\,\overline{\tilde c})\ge
(I+J+m+br_*)|\tilde c|^2$. The w argument forces all amplitudes
zero as before. A t input satisfying the decoupled stable t equation
adds only a negative eigenvalue.


## Ruling out escape into free phospho-EnvZ

Assume failures with $z_*\to\infty$ and take compact interior omega
sets disjoint from equilibrium by the [boundary and basin arguments](04_execution_trace.md).
Pass to convergent subsequences of all bounded parameters including
$Bz_*,Cz_*$. The ratio $Z=z/z_*$ is at most $1+O(1/z_*)$ by the
enzyme total. The t equation and the $(a+h)$ equation with $h\le R$
bound t and a uniformly on complete trajectories. Only p might be
unbounded among the remaining variables.

Suppose its maximum diverges. Through a minimum of Z take a complete
trajectory, putting $\ell=Z(0)>0$. Then $p(0)\to\infty$ since
$p=z_*(1-Z)+O(1)$. At that minimum the z equation gives
\[
 Aa(0)+Dt(0)+Jc(0)+m(E-z(0))=(Bz_*+Cz_*)\ell .
\]
Thus $m\to0$. Throughout the past,
\[
              Z(t)\le \ell\exp(K|t|/z_*)                      \tag{4}
\]
because $z'\ge-(B+C)z$. Here and below K denotes a uniform constant.
Pass to $\ell\to l\in[0,1]$.

We justify that on each fixed past interval the amounts a,h,t,r,c
are $O(\ell)$, with one common limiting bound after division by
$\ell$, and $r/\ell\to0$ uniformly. First a,h form a stable driven
pair. For a small fixed $\rho>0$ the derivative of $a+(1+\rho)h$
is at most $Bz-\sigma(a+(1+\rho)h)$ with $\sigma>0$ uniform, by
$A-\rho kR>0$ and the h loss rate. Integrating from the past with
(4) bounds a,h by $K\ell\exp(K|t|/z_*)$, and the stable t equation
does the same for t.

For $l>0$, the regulator amounts are bounded and p diverges uniformly
on each fixed past interval by the bounded forcing of $p+c$ and its
linear decay. Hence $r/\ell\to0$ by
$r'=Oh+Ic+mR-(bp+m)r$, integrating over one preceding time unit.
For $l=0$, p is at least $z_*/2$ on $[-\sqrt{z_*},0]$ for late
members by (4). We record a lower bound for $\ell$ to handle the
transient at the left endpoint. The [W barrier](04_execution_trace.md)
gives $W\ge\delta>0$ uniformly. Indeed the closed set point for the
current rates tends to the limiting $y_*$ by the equilibrium balances
as $m\to0$, and $R-y_*$ stays positive. The closed formula uses only
the ratio $C/B$ of the two vanishing rates. At a minimum below a
small fixed barrier $W'=k\beta a(y-S)+m(E+R-W)>0$ is impossible,
where S denotes this closed set point. At time zero $a,h,t,c=O(\ell)$
by the preceding estimates and the minimum identity, and $r=o(1)$
by the r equation over the last unit interval. All W coefficients
remain bounded, so $z_*\ell$ is bounded away from zero.

On this growing interval $m R=O(\ell/z_*)$ by the same minimum
identity. For fixed small $\rho>0$ with $\rho I<J/2$,
\[
 ((1+\rho)r+c)'\le (1+\rho)(Oh+mR)
                        -\rho bp r-(J-\rho I)c .
\]
This gives $r+c=O(\ell)$ throughout the last half of the interval,
since the exponentially small transient is $o(\ell)$. Integrating
the r equation once more over a preceding unit interval proves
$r/\ell\to0$ on every fixed past interval.

## Limit at the minimum

On each fixed past interval, $Z/\ell\to1$ by (4) and minimality.
The scaled amounts $(a,h,t,w)/\ell$ have bounded derivatives there,
using $mR/\ell\to0$ and the bounds just proved. Take a limit by
compactness on all such intervals. Denote the limiting signals by
$\hat a,\hat h,\hat t,\hat w$ and use limiting rate constants and
starred quantities below. Then $c/\ell\to\hat w$ and
$\hat t=t_*$ by boundedness into the past. The limiting past orbit
is bounded and satisfies
\[
 (\hat a+\hat h)'=A(a_*-\hat a),\qquad
 \hat h'=k\hat a(R-l(\hat w+\hat h))-L\hat h,\qquad
 \hat w'=O\hat h-J\hat w .
\]
Here $O>0$ since $m\to0$. Its equilibrium has
\[
 \hat a_e=a_*,\qquad
 \hat h_e=h_*\,\frac R{y_*+l(c_*+h_*)},\qquad
 \hat w_e=c_*\,\frac R{y_*+l(c_*+h_*)}.
\]
Every invariant probability on the backward limit set is supported
there, **without the condition on kR**. To prove this drop hats
temporarily. If $l=0$ the system is affine and stable (the a,h block
has negative trace and positive determinant). Otherwise put
$Y=R/l-w-h$. It is positive on the support, because
$Y'=Jw+Nh-lkaY$ and a zero would force $w=h=0$.
Write $v=w'$. The two linear equations yield
\[
 [a v]=-\frac1O\left[\left(\frac{\partial_t+J}{\partial_t+A}v\right)v\right]
 \le -\frac{\min(1,J/A)}O[v^2].
\]
Indeed the transfer has real part $(AJ+\omega^2)/(A^2+\omega^2)$,
or pair $(\partial_t+J)b$ with $(\partial_t+A)b$ for the bounded
filter $b=(\partial_t+A)^{-1}v$.

Conversely $h=(v+Jw)/O$ and $Y=R/l-(1+J/O)w-v/O$ give
\[
 lk[a v]=[(Jw+Nh)v/Y]-(O+J)[v\log Y]\ge0 .
\]
Here $-[(\log Y)'v]=[(\log Y)v']$ gives the second term.
At fixed w the first coefficient $(Jw+Nh)/Y$ increases with v and
$\log Y$ decreases. Their values at zero velocity integrate to zero
against v and are defined by the extrema of w, exactly as in the
[constant c proof](34_any_species.md). Thus $w'=0$, and the balances
give the stated equilibrium. For local attraction use the preceding
linear eigenvector argument with $\tilde w' = O\tilde h-J\tilde w$
and constant output coefficient $R-l(\hat w_e+\hat h_e)$ in the
h linearization. In detail the linearized h equation pairs against
$\tilde h$ to give a nonpositive real product with $\tilde w$ and
strict loss $L|\tilde h|^2$, while the w equation gives a nonnegative
product. This forces both amplitudes and then the a amplitude to vanish.
The backward limit set therefore
contains an attracting equilibrium, forcing the past orbit itself
to be constant by Lyapunov stability and visits arbitrarily far in
the past.

But $J\hat w_e>Jc_*=1$ because $R=y_*+c_*+h_*+r_*$.
Dividing the minimum identity by $\ell$ and dropping the nonnegative
growth term gives
\[
 A a_*+Dt_*+J\hat w_e\le \lim (Bz_*+Cz_*)=A a_*+Dt_*+1 ,
\]
a contradiction. This proves uniform boundedness of p.

## Conclusion

Now $Z\to1$ uniformly. In coordinates $(a,h,t,p,c,w)$ the fields
on bounded sets converge in $C^1$ to (1) driven by the independent
equation $t'=(D+F+m)(t_*-t)$ with Ft in place of $Ft_*$.
Indeed $z=E-a-h-t-p-c$ and both B,C vanish. Any limit of the
invariant probabilities on the failing sets must be supported at the
limiting equilibrium by the frozen estimates. But local attraction
is uniform there by the limiting Hurwitz property and a common small
quadratic Lyapunov ellipsoid centred at each moving equilibrium.
The disjoint omega sets cannot meet that neighbourhood, contradicting
weak convergence. This completes the proof.
