# One nucleotide-exchange threshold for every transfer rate

**Theorem.** At zero growth fix compact positive ranges for
$B/A,C/D,F,O$ in [physical notation](04_execution_trace.md).
For all sufficiently large $\min(A,D)$ there is global convergence
for **all** $I,J,b,k,E,R>0$ and
\[
                              N\ge4O .
\]
Keep the boundary classification of 04. In particular there is
no lower or upper bound on J. Before transfer, any fraction of
complex exits can deliver phosphate. On the removal side the
sufficient test asks that at most one fifth of exits remove the
phosphate. The removal complex can form repeatedly and no
restriction is imposed on its equilibrium occupancy.

The [rapid-transfer result](119_rapid_closed.md) and
[117](117_transfer_faster.md) already give a common threshold
when $J\ge O$. Here we treat $0<J\le O$, including arbitrarily
slow release. The [independent switching obstruction](118_storage.md)
prevents direct use of the four-row area method throughout this
region. We use displacements from equilibrium, which keep the
closed set point in one coefficient of the binding law. The
argument separates two relaxation rates. Only the slower one
needs an estimate for the time since a transfer input.

## Corrected equations

Argue by contradiction along failures as $A,D\to\infty$.
Use the notation and estimates of [119](119_rapid_closed.md),
in particular $O=E=1$, $K=N+1$, $\beta=1/K$, and the normalized
deviations $X,U,H,x,T,P$ from equilibrium. The argument for
$K\to\infty$ in 119 already covers $J\to0$ as well. Thus pass
to limits with $0<\beta\le1/5$ and $f=F\pi_t>0$. In formulas
with exact identities use the current parameters before taking
limits.

Put $S=-P$, $\bar X=X+\psi,\ \bar G=\bar X-U$, and
$V=X-U+\beta H+\chi$, with $\psi,\chi=o(1)$ as in 119.
Then with $w=ka,\ g=br,\ v=bp_*$ one has
\[
 \bar X'=-f(X-H)-JS,\qquad \bar G'=H-f(X-H),\qquad
 V'=\beta w(U-H),\qquad
 S'=g(X-S)+v(U-S)-(I+J)S.                                    \tag{1}
\]
All signals are uniformly bounded, including S. The coefficients
$g,v,w$ can become unbounded along the sequence.

There is a unique $q\in(0,1)$ satisfying
\[
             f=\frac{q}{(1-q)(1+\beta q)}
\]
by strict increase from zero to infinity. Write
\[
 W=\bar X-q\bar G,\quad Z_1=\bar G+\beta q\bar X,\quad
 s=\frac q{1+\beta q},\quad R_1=\frac1{\beta(1-q)} .
\]
Substitution of $\beta H=V-\bar G+\psi-\chi$ gives
\[
\begin{aligned}
 W'&=-s(W+qV)-JS+s((1-q)\psi+q\chi),\\
 Z_1'&=R_1(V-Z_1)-\beta q JS+R_1((1+\beta q)\psi-\chi).
\end{aligned}                                                   \tag{2}
\]
Define $c_0=1/(1+\beta q^2)$. The two inputs X,U to S are
$k_1 W\pm l_1 Z_1+o(1)$ with respective coefficients
\[
      (k_1,l_1)=c_0(1,q),\qquad c_0(1+\beta q,1-q).
\]
At an absolute maximum of V, $U=H$ since $w>0$. There
\[
 V=\beta\bar X+(1-\beta)\bar G+\chi-\psi
   =d_1 W+a_1 Z_1+o(1),
 \quad d_1=\beta c_0(1-q+\beta q),\quad a_1=c_0(1-\beta+\beta q).
                                                                    \tag{3}
\]

## A choice of bounds

Use limiting parameters from now on for constants in bounds. Put
\[
 L=1+\frac{\beta q(1-q)}2,\qquad
 D=\min\left(1+q,\frac{1-q+q^2-(4+q)q(1-q)/10}{1-q+q/5}\right).
\]
D here is a dimensionless bound, distinct from the ATP release
rate. For both input pairs let $A_1=k_1D+l_1L$. Then
\[
\begin{gathered}
 D>q,\quad d_1D+a_1 L\le1,\quad k_1D>l_1 L,\\
 A_1<2D,\qquad q+A_1/3<D,\qquad \beta A_1<1/2 .              \tag{4}
\end{gathered}
\]
The [checker](computations/verify_modal.py) clears denominators
and checks coefficient signs on four subintervals in q. It
checks the upper bound in the first line at the second entry
of the minimum by dividing the slack by $1-5\beta$, with the
endpoint following by continuity. For the last test use the
first entry. The other linear inequalities in D hold for both
entries.

Divide all normalized deviations including the corrections by
the maximum of $\|W\|/D,\|Z_1\|/L,\|V\|$. Here and below norms
are suprema on the selected support. This divisor is bounded
below because W and $Z_1$ recover $\bar X,U$, while the maximum
of the original X,U norms is one. Now all three bounds hold and
one must be attained. The scalar S equation gives
$\|S\|\le\max A_1+o(1)$, so (2) gives
\[
      \|Z_1\|\le1+\beta^2 q(1-q)\max A_1+o(1)<L
\]
with a uniform strict margin since $J\le1$. By (3) and (4)
$\|V\|<1$ also. Hence $\|W\|=D$.

## The last transfer input

Use the [reset representation](98_fast_output_exchange.md)
on W,S with the other signals of (2) prescribed. At rate g replace
S by $k_1 W+l_1 Z_1-\psi$ and at rate v replace S by
$k_1 W-l_1 Z_1$ using the respective current pairs. Between
these events S decays at rate $I+J$. The expectations satisfy
(1) and (2) by linearity. Over age h write
\[
 E_h=e^{-sh},\qquad B_h=\int_0^h Je^{-(I+J)t}e^{-s(h-t)}\,dt.
\]
At a time of maximal absolute W, conditioning on the last event
of age h gives conditional mean with absolute value bounded by
\[
 |E_h-k_1 B_h|D+l_1 B_h L+q(1-E_h)
                  +o(1)(B_h+1-E_h).                           \tag{5}
\]
Indeed the pre-event conditional mean equals the deterministic
value because the future event times are independent of the
past. The forcing errors cost $o(1)(1-E_h)$ by (2). Use the
current s inside $E_h,B_h$.

If $E_h\ge k_1 B_h$, the gap below D before errors is
$(D-q)(1-E_h)+(k_1D-l_1 L)B_h$. Otherwise the chord bound
$B_h\le E_h+(1-E_h)/3$ proved in 98 gives a gap at least
\[
 (2D-A_1)E_h+(D-q-A_1/3)(1-E_h).
\]
Thus (4) gives a strict inequality for every positive age on
all sufficiently late systems. There is no need for a common
lower bound on J or on the frequency of the resets. For each
fixed system let the starting time tend to the infinite past:
the probability of no event tends to zero since $v>0$, and the
corresponding conditional mean stays bounded by the same
between-event formulas. Averaging (5) contradicts attainment of D.
This proves the theorem.
