# A global convergence threshold independent of both binding rates and totals

Use the [physical rate notation](04_execution_trace.md). For arbitrary
positive rates and protein totals, all nonnegative starts converge to
the unique equilibrium whenever
\[
                   m\ge \max\{B,C,O,O+C-B\}.                   \tag{1}
\]
Here B and C are the two transitions from free EnvZ to its nucleotide
complexes, and O is the catalytic release rate of the dephosphorylation
complex. In particular if the three rates are one, growth at rate one
or above suffices, with all other rates and totals completely free.
The [earlier fast-dilution bound](04_execution_trace.md) involves both
association rates and the geometric mean of the protein totals. Neither
bound dominates the other. This is a sufficient condition, with no
assertion of instability below it.

## Tunable version

Let $y_*$ be the equilibrium free output and choose any
$\lambda\ge ky_* /(N+ky_*)$. In particular every $\lambda\ge1$
works without knowing the equilibrium. Put
\[
 d=O-B+(\lambda-1)A,\qquad
 P=\lambda B+d_+,\qquad Q=C/\lambda,\qquad
 S=(\lambda B-C)_++(d+Q)_+ ,
 \qquad M=\max(P,Q,S),
\]
where $v_+=\max(v,0)$. The assertion holds for $m\ge M$.
At $\lambda=1$, $P=\max(B,O)$ and
$S=(B-C)_++(O-B+C)_+$, giving (1).

## Proof

[Lean checks](lean/Diameter.lean) verify the three scalar maximum inequalities, including ties. The [dynamical argument](283_width.md) is now formalized through global stability, including equality. The separate exponential rate at the end remains analytical here.

On a compact omega set take differences from the positive equilibrium
on the same class. The [reaction coordinates](07_reaction_coordinates.md)
combined with [the seventh coordinate](39_comparison.md) give
\[
 \begin{aligned}
 x&=(u_7-u_6)/\lambda,&
 \tilde z&=u_4-u_1-x,& \tilde t&=u_1-u_2,&
 \tilde p&=u_2-u_3,\\
 \tilde c&=u_3-u_4,&\tilde r&=u_6-u_3,&
 \tilde y&=u_4-u_5,&\tilde h&=u_5-u_6,&
 \tilde a&=x+u_6-u_5 .
 \end{aligned}
\]
Here $x=\tilde a+\tilde h$. The inverse is unique up to adding a
constant vector, meaning a multiple of the all-ones vector.
One can start with $u_2=0$ and recover the other six by these formulas.
The equations are $u'=H-mu$ modulo the same freedom, with
\[
\begin{aligned}
 H_1&=C(u_4-u_1)+D(u_2-u_1)-Q(u_7-u_6),\\
 H_2&=F(u_1-u_2),\\
 H_3&=br_*(u_2-u_3)+bp(u_6-u_3)+I(u_4-u_3),\\
 H_4&=J(u_3-u_4),\\
 H_5&=ka(u_4-u_5)+(N+ky_*-ky_*/\lambda)(u_6-u_5)
                          +(ky_*/\lambda)(u_7-u_5),\\
 H_6&=O(u_5-u_6),\\
 H_7&=\lambda B(u_4-u_1)+(O+\lambda A)(u_5-u_7)+d(u_7-u_6).
\end{aligned}
\]
Indeed $H_7=H_6+\lambda(B\tilde z-A\tilde a)$, and taking differences
gives the eight concentration equations using
$pr-p_*r_*=r_*\tilde p+p\tilde r$ and
$ay-a_*y_*=a\tilde y+y_*\tilde a$.

Take a point on the set of maximal diameter $\max u_j-\min u_j$.
If the diameter is positive, translate and divide by it so the
instantaneous range is $[0,1]$. Evaluate H with the original a,p at
this point throughout. For **every** upper index i and lower index j,
\[
                            H_i-H_j=m .                       \tag{2}
\]
In fact each fixed difference attains a maximum on a complete orbit
there and has zero derivative. Translation has no effect and H with
coefficients fixed is homogeneous. We may replace u by $1-u$ if
needed, since this just reverses all differences and signs of H.

Rows 2 through 6 are nonpositive at the top and nonnegative at the
bottom. Row 1 at the top is at most Q and row 7 at the top is at most
P. If only one exceptional row occurs in a chosen pair, put it at
the top. Equality with its bound is necessary by (2). But this
requires $u_4=1$ in both cases, so the regular row 4 also attains
the top and has nonpositive H. By (2) all top rows have identical H,
a contradiction since the regular bottom row has nonnegative H and
$m>0$.

For the remaining pair put $u_7=1,u_1=0$. Then
\[
 H_7-H_1=(\lambda B-C)u_4+(d+Q)(1-u_6)
                    -(O+\lambda A)(1-u_5)-D u_2\le S .
\]
Equality forces $u_5=1$, so $H_7=H_5\le0$. Consequently
$H_1\le-m\le-Q$. Equality with the lower bound $-Q$ for row 1
requires $u_4=0$. But then $H_1=H_4\ge0$. This final contradiction
proves diameter zero even at equality in the threshold.
All concentrations on the omega set therefore equal equilibrium.

For $m>M$ the same pair bounds on the upper right derivative give
exponential decay of diameter with rate at least $m-M$ on the fixed
class. For arbitrary initial totals only convergence was claimed.
