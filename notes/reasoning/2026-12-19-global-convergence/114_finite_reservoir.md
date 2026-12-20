# A sensor allocation test retaining free phosphorylated EnvZ

**Theorem.** Use the assumptions of [68](68_four_shift.md), with
a finite positive limiting capture rate $\xi$ for $bR$. Keep E,
k and the first-order rates fixed and take the limiting amounts
\[
 Bz=Aa,\quad Cz=(D+F)t,\quad Ft=Jj=Oh=f,\quad
 \xi p=(I+J)j,\quad kay=(N+O)h,\quad a+z+t+p+j+h=E.
\]
If
\[
                       a\ge6(z+t+p+j),
\]
there is global convergence for all sufficiently large R, all $bR$
sufficiently close to $\xi$ and all sufficiently small $m\ge0$.
Use the usual boundary convention of 04.

The sensor can wait an appreciable time to capture regulator.
The stronger allocation condition here counts this free phosphorylated
sensor among the recycling forms. As with [113](113_reservoir.md),
the condition can be evaluated by ratios alone. This is a sufficient
test in a limiting regime. It does not estimate the biological
abundances at which the conclusion starts to apply.

## Uniform positivity for a four-state recycling chain

Use $q=Aa/f$, $d=Dt/f$, $i=Ij/f$ and $l=z+t+p+j$.
Rescale the amounts to $l=1$, using flux time as in 68.
Write
\[
 u=t/(1+d),\qquad b_1+b_2=p+j,\qquad b_1 b_2=pj/(1+i),
\]
with $b_1,b_2>0$. In the notation of 68 let
\[
 T_0=(1+b_1s)(1+b_2s),\quad Z_0=(1+us)T_0,\quad
 B=zZ_0+tT_0+b_1+b_2+b_1b_2s .
\]
Here B denotes a polynomial only. We prove that if $a\ge6$
and $q\le1/6$, then
\[
                K=\frac{q Z_0+(q/a)B}{sB+q Z_0+(q/a)B}       \tag{1}
\]
has a nonnegative impulse response of integral one.

Consider the conservative four-state chain with stationary masses
$\pi=(z,t,p,j)$ and stationary directed fluxes
$1+d,1,1+i,1$ around the cycle and reverse fluxes $d,0,i,0$.
Thus the rate of a transition is the indicated flux divided by the
stationary mass at its source. Denote its column generator by G,
its semigroup by P and the first coordinate vector by e. In this
proof times are written as v or T. Put
$D_{mn}(v)=P_{mn}(v)/\pi_m$.

Two estimates uniform in all those masses and reverse fluxes are
\[
 \int_0^T D_{mn}(v)\,dv\le T+1,\qquad
 |D_{mn}(T)-1|\le4\exp(1-2T)\quad(T\ge1/2).                  \tag{2}
\]
Indeed for a probability vector with densities w relative to
$\pi$, the derivative of its variance $V=\sum\pi_i(w_i-1)^2$
is minus the sum of fluxes times squared density differences.
The unit directed cycle alone bounds this dissipation below by
the squared range of w, by summing along the two paths between
maximum and minimum and using Cauchy–Schwarz. This also holds
for the reversed chain.

For fixed target m let $H_i$ be the mean hitting time of m
starting at i, with $H_m=0$. First-step conditioning and stationarity
give $G^\top H=\pi_m^{-1}e_m-\mathbf1$. In cyclic order let
$f_i$ denote the extra reversible flux on edge $i\to i+1$ and
$\Delta_i=H_i-H_{i+1}$. Then for $i\ne m$,
\[
                  (1+f_i)\Delta_i=\pi_i+f_{i-1}\Delta_{i-1}.
\]
Sum from just after m up to just before m, using $\Delta_m\le0$,
or iterate this identity with positive parts to obtain
$\sum_{i\ne m}(\Delta_i)_+\le\sum_{i\ne m}\pi_i\le1$.
Hence $0\le H_i\le1$. Integrating the generator identity gives
the first estimate of (2).

For the second estimate, $V\le\max w-1$ and V is at most one
quarter of the squared range. Hence $V'\le-\max(V^2,4V)$.
At time $1/4$ we have $V\le4$, and subsequently
$V(v)\le4\exp(1-4v)$. Split at half the time. The density at m
starting from n is the stationary inner product of the forward
density starting from n and the reversed density starting from m
at this half time. Subtract one and apply Cauchy–Schwarz.

Let $P^q$ be the same semigroup killed at rate $q/z$ in state
one. Its path weight is $\exp(-q L_T)$ where $L_T$ is time
spent at one divided by z. This representation follows also by
conditioning over one infinitesimal time interval. For $T=5/2$
we claim
\[
                     P^q_{mn}(T)/\pi_m>1/8 .                  \tag{3}
\]
Indeed $D_{mn}(T)>9/10$, and $D_{ij}(v)<2$ for $v\ge T/2$,
by (2). Conditional on the endpoint m, the expected value of
$L_T$ from n is
\[
 \frac{\int_0^T D_{m1}(T-v)D_{1n}(v)\,dv}{D_{mn}(T)}
                 < \frac{4(1+T/2)}{9/10}=10 .
\]
Use (2) on each half. By Jensen the killed density exceeds
$(9/10)\exp(-10/6)>1/8$.

Now let b be a four-vector of amount perturbations, unrelated
to the association rate, $x=\mathbf1^\top b$ and $Z=b_1^{\rm state}/z$
where the numerator is its first entry. Consider
\[
                b'=Gb-q e(Z+x/a),\qquad x'=-q(Z+x/a).
\]
Start a block of length T at any nonnegative b of mass one.
The unforced killed solution $P^q(v)b(0)$ has surviving mass
at least $\exp(-q(1+T))$ by Jensen and (2).
While $0\le x\le1$, variation of constants subtracts from this
solution
\[
             (q/a)\int_0^v P^q(v-s)e\, x(s)\,ds .
\]
Thus $x\ge\exp(-7/12)-T/36>9/20$.
The first density Z is bounded below by
$-(1-\exp(-7/12))/a$ since the integral of the killed density
at one from one times q equals the lost mass. Consequently
$Z+x/a>0$ since $\exp(-7/12)>11/20$. By continuation these bounds hold throughout the
block. At its end every density is strictly positive by (2),(3),
since the correction in each density is at most
$(1+T)/36<1/8$. By homogeneity the argument repeats indefinitely.

Start in particular at $b(0)=e$. The last three equations give
$\widehat Z=Z_0\widehat C$ and $\widehat x=B\widehat C$
for C the last density, as in 68. Thus (1) is the transform
of $-x'$. The denominator is stable by the conservative
five-state argument of 68. This proves the claimed positivity
and the mass follows at zero.

## Covering the remaining rates

Write $k_0=1/q$, $\beta=O/(N+O)$, $\eta=\beta h$ and
$M=aZ_0+B+a k_0sB$. When $k_0\ge6$, (1) gives the logarithmic
estimate of 68 with $\theta=1$, by [11](11_kernel.md) since
$1-K=a k_0 sB/M$. We may therefore use the last inequality of
68 with
\[
                     \gamma=\beta+(1-\beta)h/(a+1+h).
\]
If $\eta>3a$ then
$1-\gamma<\beta(1-\beta)(a+1)/(3a)\le7/72$.
This suffices, since $h>18$ and
\[
 k_0(\gamma-27/32)>
       (11/10)(3/4-2\gamma/3)+1/(27h).
\]
Thus it remains to cover $k_0<6$ or $\eta\le3a$.

Use the derivative multiplier of [23](23_derivative.md) with
$D_0=sB,\ A_0=Z_0+k_0D_0$. Its nonlinear proof is unchanged:
the replacement of 68 makes Z a probability convolution of the
ADP-bound sensor ratio, both the sum balance and its derivative
hold up to vanishing normalized errors, and all seven retained concentrations
are bounded with strictly positive limiting lower bounds as
in 68 (including free p by its equation). In particular the
logarithm and Fisher information inequalities in 23 apply.
The linear output identity is the same with $X_0=B$.
We need strict positivity of
\[
 Q=(A_0,1)+(1-\beta)(A_0,D_0)
   +(a|A_0|^2+(A_0,B))/h
   +\eta\big((s A_0,1+D_0)+a|s A_0|^2\big),
\]
where $s=\mathrm i\omega$, $(X,Y)=\Re(X\bar Y)$.
Here Q has degree five in $v=\omega^2$ with positive leading
coefficient. This supplies the same norm control through order
five by integration by parts as in 23.

Put $w=t-u$, $S=u^2+b_1^2+b_2^2$, $L=ub_1b_2$ and
$P=1+D_0=Z_0+zsZ_0+wsT_0$. As in 68, P is a product of four
linear factors with positive times summing to one. Denote their
second and third elementary symmetric functions by $e_2,e_3$,
so $e_2\le3/8$. The needed expansions are
\[
\begin{aligned}
 (A_0,1)&=1-(u(b_1+b_2)+b_1b_2+k_0e_2)v+k_0zub_1b_2v^2,\\
 (Z_0,D_0)&=|Z_0|^2-\Re Z_0+wu v|T_0|^2,\\
 (A_0,D_0)&=(Z_0,D_0)+k_0|D_0|^2,\\
 (A_0,B)&=1+z(|Z_0|^2-1)+w(|T_0|^2-1)-Lv,\\
 (sA_0,P)&=v(z|Z_0|^2+w|T_0|^2)+k_0(-v+e_3v^2).
\end{aligned}
\]
Also $|D_0|^2$ has nonnegative coefficients and linear coefficient
one by 68. Thus $|A_0|^2$ has nonnegative coefficients and
linear coefficient at least $S+k_0^2$.
Since $u(b_1+b_2)+b_1b_2\le S\le1$ and $L\le S$, we have
\[
 Q_1\ge -\beta S+(5/8-\beta)k_0+\eta(a-k_0),
 \qquad Q_0 Q_2\ge a(\eta+\beta(a+1))(S+k_0^2).
\]
All higher coefficients are nonnegative. By Cauchy–Schwarz,
\[
 2\sqrt{Q_0Q_2}\ge
 \sqrt{2a\beta(a+1)S}+
 \left(\sqrt{2a\eta}+\sqrt{a\beta(a+1)}\right)k_0 .
\]
The first term strictly covers $\beta S$ and the last square
root covers any deficit from $5/8-\beta$. For $k_0<6$ this
suffices since $a\ge6$. When $\eta\le3a$ instead, reserve the
larger fraction $3/4$ of the $\eta$ term for compensating
$-\eta k_0$: by the same Cauchy–Schwarz bound one may replace
$\sqrt{2a\eta}$ by $\sqrt{3a\eta}$ provided
$\sqrt{a\beta(a+1)}$ is replaced by
$\sqrt{a\beta(a+1)/2}$. The latter still suffices.
Hence $Q_1+2\sqrt{Q_0Q_2}>0$ throughout the remaining region.
This completes the proof.
