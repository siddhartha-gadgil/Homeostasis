# A four-step upper bound for the rise of total OmpR-P

Use physical notation as in 04 and write U for transfer dissociation
and I for total OmpR as in the paper. Take prescribed totals and
$P=y+h$. All rates can vary continuously with time, including growth,
with the usual balanced sources. No convergence assumption is needed.

**Theorem.** Put $g=bI$, $L=\partial+m$, and define the four rows
$X=t+p+c+P,\ W=p+c+P,\ V=c+P,\ P$. Then
\[
 LX\le C(E-X+P)-D(X-W),\quad LW\le F(X-W),
\quad LV\le g(W-V)-U(V-P),\quad LP\le J(V-P).
\]
Solving the equality system from the same initial data gives upper
bounds on each row at every time, including for time-dependent rates.

Indeed the omitted nonnegative losses are respectively
$C(a+h)+Oh, Oh, b(I-r)p+Oh, Oh$. The equality matrix has nonnegative
off-diagonal entries, so variation of constants proves comparison.
The equality system corresponds to sending every available sensor
through ATP binding, autophosphorylation, capture at the maximum rate
and transfer, with the two reverse reactions retained. It ignores
ADP occupancy and phosphate removal.

For fixed rates, zero initial rows (free EnvZ and unphosphorylated
free regulator), and time $\tau$ after the start, we get
\[
 P(\tau)\le E C F b I J\,\tau^4/24 .
\]
In fact the equality system describes nonnegative sensor populations
$E-X+P,X-W,W-V,V-P$ summing to E. These satisfy the four-state
cyclic mass-action system with reset at rate m to free sensor.
In turn ATP-bound sensor is at most $CE\tau$, free phosphorylated
sensor at most $FCE\tau^2/2$, transfer complex at most
$gFCE\tau^3/6$. Integrate its delivery rate. The coefficient is
sharp at startup by Taylor expansion of the original equations.
Reaching a fraction $\phi$ requires at least
$(24\phi/(ECFbJ))^{1/4}$ units of time, independently of regulator
abundance. This cancellation uses the maximum capture rate bI.

For $m>0$ the equality matrix is a row subgenerator shifted by
$-m$, so every initial condition gives the same asymptotic ceiling
\[
 \limsup P\le
 \frac{ECFgJ}{Q_1Q_2-CFgJ}.
\]
For $s=m$ put
$Q_1=(s+C)(s+F)+Ds,\ Q_2=(s+g)(s+J)+Us$.
The denominator is $Q_1 Q_2-CFgJ$. Indeed at stationarity
$Q_1 W=CF(E+P)$ and $Q_2 P=gJW$.
