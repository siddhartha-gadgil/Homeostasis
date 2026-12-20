# A low-output switching obstruction with slow delivery

Why not take the fixed ball away from the set point in
[144](144_quarter.md) all the way down to slow delivery?
There is an obstruction even if J is fixed within each test.

**Proposition.** For every $0<l\le1$ and every sufficiently
small fixed $J>0$ there is no common nonexpanding norm for
the flows of $M_{J,L}$ at $L=0,l$ and the resets $1+Q,1+H$.
The obstruction persists with strictly positive output endpoints
and small positive growth, capture and dissociation. In fact
one can obtain a finite product with spectral radius greater
than one, as in [136](136_capture_gap.md).

Use the rows and coordinates of [143](143_output_rows.md).
Begin with the unit c vector, thus $w=c+r=1$. First take the
limit $J=0$ for two finite-time phases. Reset H and keep H
applied continuously for time T. More precisely, for
$P_H=1+H$ take the limit of n repetitions of
$P_H\exp(TM_{0,0}/n)P_H$ on its range. The restriction of
each factor is the identity plus $T P_H M_{0,0}P_H/n$
up to $O(n^{-2})$, so the limit solves the projected equation.
Here $c=1$, $h=-w$, $w=e^{-t}$, and $x=(a,z,t_{\rm ATP})^\top$
satisfies
\[
 x'=Sx-e^{-t}e_a,\qquad x(0)=e_a,\qquad
 S=\begin{pmatrix}-1&1&0\\1&-2&1\\0&1&-2\end{pmatrix}.
\]
Indeed the balance of $a+h$ gives the first row. The quadratic
form of $-S$ is $(a-z)^2+(z-t_{\rm ATP})^2+t_{\rm ATP}^2$.
Its smallest eigenvalue $\lambda$ is simple with a positive
eigenvector by irreducibility, and $0<\lambda\le1/3$ by the
constant trial vector. The projection onto a positive unit
eigenvector b is
\[
 b^\top x=b_a(e^{-t}-\lambda e^{-\lambda t})/(1-\lambda).
\]
Every other mode is $o(e^{-\lambda t})$ by the same convolution.
Consequently at some finite T we have
\[
                         w+h/2+l u x<0 ,
\]
where u is restricted to its first three entries.

Release H and flow with $M_{0,l}$. The last displayed quantity
is conserved. The sensor block is a transient compartment system
with exit from the ATP state, accessible from every state. Thus
the four sensor entries vanish in the limit and w approaches a
strictly negative value. At some finite duration the row $r+h/2$
therefore evaluates to less than $-1$, since $c=1$. Fix both
durations and then take n finite and large enough to retain
that strict inequality. The resulting product B still satisfies
$(r+h/2)B e_c<-1$ when both phases use the **same** small
positive J by continuity.

Finally flow with $M_{J,0}$ and then reset Q. As duration tends
to infinity this last operation tends to $e_c(r+h/2)$ since h
decays at rate two, c at rate J, and $r'=h$. Composing with B
gives a limiting rank-one product with a simple eigenvalue
below $-1$. This persists at finite duration and under small
perturbations of the generators. The resets themselves are
limits of flows of their generators, so large finite binding
coefficients for short times also suffice.

This concerns independent switches. The equilibrium output
parameter L of a single autonomous system cannot change between
these phases. The construction gives no autonomous counterexample.
