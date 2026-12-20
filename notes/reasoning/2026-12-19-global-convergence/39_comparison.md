# A second large-free-sensor theorem and a finite comparison test

Use the [physical notation and flux time of 38](38_free_sensor.md).
Retain its compactness assumptions. Replace the condition on total
regulator by
\[
               AN\ge O(N+ky_*) .                              \tag{1}
\]
This also gives global convergence for all sufficiently large $z_*$.
In particular the simpler condition
\[
                   q\ge a_*/h_*+1+1/n
\]
suffices simultaneously at all admissible dilutions. Indeed $Oh_*\le1$,
$ky_*=(N+O+m)h_*/a_*$ and $(O+m)h_*\le1$. There is no inequality
on regulator total here. The lower bound needed on $z_*$ may still
depend on the compact parameter ranges. For example with
$a_*=t_*=p_*=c_*=y_*=h_*=d=i=n=1$, $q=3$ and $r_*=100$,
this covers every growth rate, whereas the amount test in 38 fails.

The argument returns to [reaction coordinates](07_reaction_coordinates.md)
with a change that permits a direct maximum principle on the limiting
system. It also gives a separate explicit test at finite parameters.

## The transformation

Write deviations from the designated positive equilibrium with tildes,
and use
\[
 u_3=-\tilde p,\quad u_4=-\tilde p-\tilde c,\quad
 u_6=u_3+\tilde r,\quad u_5=u_6+\tilde h=u_4-\tilde y,\quad
 x=\tilde a+\tilde h,\quad u_7=u_6+\lambda x .
\]
Here $\lambda=ky_* /(N+ky_*)$. Let $s=m+\partial_t$.
Use $pr-p_*r_*=r_*\tilde p+p\tilde r$ and
$ay-a_*y_*=a\tilde y+y_*\tilde a$. Then
\[
\begin{aligned}
 su_3&=-br_*u_3+bp(u_6-u_3)+I(u_4-u_3)-F\tilde t,\\
 su_4&=J(u_3-u_4)-F\tilde t,\\
 su_5&=ka(u_4-u_5)+(N+ky_*)(u_7-u_5)-F\tilde t,\\
 su_6&=O(u_5-u_6)-F\tilde t,\\
 su_7&=(O+\lambda A)(u_5-u_7)+(A-O-\lambda A)(u_6-u_7)
                    +\lambda B\tilde z-F\tilde t .
\end{aligned}                                                 \tag{2}
\]
Indeed $s x=B\tilde z-A(x-u_5+u_6)$. The last off-diagonal coefficient
is nonnegative precisely under (1).

## The limiting problem

In the constant-input system of 38 the $\tilde z,\tilde t$ forcings
vanish. Take a maximum of the absolute values of all five coordinates
on a compact invariant set. If positive, reverse the sign of the
coordinates if needed so the maximizing entry is positive, retaining
the actual p and a as coefficients. Its derivative vanishes. The
strict loss $br_*$ precludes row 3. Equality at row 4 forces row 3
to have the same maximum, and equality at row 5 forces row 4 since
$a>0$ by the free sensor input. Row 7 forces row 5. Row 6 forces row
5 when $O>0$, and when $O=0$ its loss m is strictly positive.
This proves that the set consists of the equilibrium alone.

The exclusion of escape into p in [38](38_free_sensor.md) was proved
without a restriction on kR, and its linear eigenvector proof needs no
such restriction either. Consequently the same compactness proof gives
the assertion, since (1) is closed under the parameter limits used there.

## A test without taking any limit

For any finite parameters with a positive equilibrium, let $E,R$
denote the two totals. Fix positive weights $d_3,\ldots,d_7$. Set
\[
 H=d_4+(d_6+d_7)/\lambda,\quad
 T=CH/(m+C+D+F),\qquad Z=H+T .
\]
Choose bounds $0\le a_-\le a\le a_+\le E$ and $0\le p\le p_+\le E$
on the compact sets in question. Always one may take
$a_+=p_+=E$ and
\[
          a_-=\frac{B m E}{(B+C+m)(A+kR+m)} ,
\]
by comparison for z then a on complete orbits. Write $v_+=\max(v,0)$
when applied to a parenthesized difference. Under (1) it suffices that
\[
\begin{aligned}
 (m+br_*)d_3&> b p_+(d_6-d_3)_+ +I(d_4-d_3)+FT,\\
 m d_4&>J(d_3-d_4)+FT,\\
 m d_5&> k\max_{a=a_-,a_+}a(d_4-d_5)+(N+ky_*)(d_7-d_5)+FT,\\
 m d_6&>O(d_5-d_6)+FT,\\
 m d_7&>(O+\lambda A)(d_5-d_7)+(A-O-\lambda A)(d_6-d_7)
                       +\lambda B Z+FT .
\end{aligned}                                                 \tag{3}
\]
Indeed take the maximum M of $|u_j|/d_j$ over an interior omega set.
The totals give $\tilde z+\tilde t=u_4-x$, so
$|\tilde z+\tilde t|\le HM$. The stable t equation then gives
$|\tilde t|\le TM$ and $|\tilde z|\le ZM$. At a maximizing coordinate
choose the sign as above. Substitution in (2) contradicts the
corresponding strict inequality if $M>0$. If $M=0$ all deviations
vanish. This is a linear feasibility test after splitting maxima.
It suffices for unrestricted starts at positive growth and in the
positive class (with the boundary exception) at zero growth.
