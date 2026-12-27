# A chemical coefficient removes the dissociation floor

**Theorem.** Keep the assumptions of [130](130_transfer_success.md)
except for the lower bound on transfer dissociation I. In its
place use the following test at a positive equilibrium:
\[
 I+b p_*\ge V_0,\qquad
 V_0=\max\left\{\frac{F(J+C)}{D+C},\frac{JFK}{DO}\right\}.
                                                               \tag{1}
\]
Here $p_*$ is free phosphorylated EnvZ, $K=N+O$, and b is
the transfer association constant. Then global convergence holds,
with the closed classification of [04](04_execution_trace.md)
and exponential norm bound on prescribed totals of
[129](129_nine_rays.md). At or below the closed threshold 04
applies directly. Both entries in the maximum are at most $FK/D$.

The proof keeps the exact coefficient of the free regulator
deviation in the binding equation. The extra term $bp_*$ has
units of inverse time. It measures how strongly transfer binding
responds to a change in free OmpR at equilibrium. It does not
increase the rate at which a molecule exits the complex. This
distinction allows transfer success arbitrarily close to one at
**fixed** phosphate supply, other reaction rates and totals.

## Tests without an equilibrium calculation

For a given m put
\[
 T_m=\frac1F+\frac{(1+B/A)(D+F+m)}{CF}.
\]
A sufficient test for (1) is
\[
 E\ge R+\big(1+T_m(bR+m)\big)(V_0-I)_+/b .                    \tag{2}
\]
Indeed $Ft_*=(J+m)c_*+mp_*\le (bR+m)p_*$,
$Cz_*=(D+F+m)t_*$ and $Aa_*\le Bz_*$. Use $h_*+c_*\le R$
in the sensor total. Taking $m=(J+O)/4$ in (2) suffices for
global convergence at **every** growth rate by monotonicity
and [65](65_catalytic.md). The latter argument gives no additional
norm estimate above this cutoff.

At zero growth with $R>S=L_0/k$, a different sufficient test is
\[
 E\ge \left(1+JT_0+J/O\right)(R-S)+(V_0-I)_+/b .              \tag{3}
\]
Here $c_*<R-S$ and
$E=p_*+(1+JT_0+J/O)c_*$ by the closed balances.

Use the fixed rates from [131](131_switch_floor.md):
$N=O=C=F=1$, $B=10$, $A=2$, $J=1/2$, $D=5$, with $b=1$.
Then $V_0=1/4$. With $E=24$, $R=k=1$, (2) at $3/8$
holds even with I replaced by zero since
$1+(1+39.25\cdot1.375)/4<24$. Thus every positive I works
at all growth rates. This example reverses the abundance imbalance
observed in MC4100. For a closed example in the other direction
take $E=1,R=35,k=1/(15\cdot34.99)$. Then $S=34.99$ and
$p_*=1-20c_*>0.8$. This second example requires nearly complete
phosphorylation, far above the fractions discussed in the paper.
Neither example is a calibration.

## Retain the equilibrium part of the association

Use the exact error equation in 129. In the transfer association
difference
\[
       b\Delta(pr)=br\,\Delta p+b p_*\,\Delta r
\]
the first coefficient uses actual free OmpR. Put $v_0=bp_*$,
$i=I+v_0$. Move $v_0 Q$ into the base generator, where Q is
the generator for replacing c by w. In deviation coordinates
$(a,z,t,h,w;c)$ only the final row changes:
\[
             c'=-(i+J)c+v_0 w .
\]
In particular the drift of W is unchanged. We can still test both
binding replacements. The isolated base generator $M_L$ is no
longer required to preserve the ball, which avoids the obstruction
in 131 even though we test the full interval of L.

Keep the ball in 130 with exactly two changes to its parameters
and the resulting changes to $\gamma,\sigma$:
\[
             b_0=1+\delta,\qquad \delta=F/(D+C),
                     \qquad \rho=1+i/J .
\]
The upper bounds on $b_0,\gamma,\sigma$ still hold. Instead of
$Fd\le I$ use
\[
 d=K/D,\qquad Fd\le O,\qquad \rho O\ge O+Fd,\qquad
 i\ge\delta(J+C).
\]
The third and fourth inequalities are exactly the two tests in
(1). The binding step checks are unchanged.

## Checking the modified drift

On the five base rays all cone coefficient tests and the upper
lift test are unchanged, since the added generator vanishes at
$c=w$. At the lower lift the derivative of its slack is
\[
 (c+b_0(a+z+h)+t)'=
 -(i-\delta J)c+v_0 w-\delta Cz+(\delta D-F)t .
\]
Here $\delta D-F=-\delta C$. On the z and t rays respectively
$c=-b_0,-1$ so $i-\delta J\ge\delta C$ suffices. On the
tilted h ray both z and t are negative and $c<0$. On the two
other rays the sign is immediate. On the pure c vector the cost
of the added direction fits since $J\rho=i+J$.

In all three simplex families at the lower lift $c=0$ the
new c target for an Euler step of size $\epsilon$ is
$\epsilon v_0$ since $w=1$. This fits inside the main remaining
simplex mass, which tends to one. At the upper lift $c=1$
the new term $v_0(w-c)$ vanishes. All five-coordinate
decompositions of 130 remain valid.

There is one change to the signed lifts at the upper endpoint
of the cost-one simplex. Recall the z coefficient $q=J-Ft$
and w coefficient $j=N+La-J\ge0$. First use the w lift at
one, as in 130. A negative z contribution can supply up to
$\epsilon(-q)_+$ of the missing c coordinate by lifting
$e_z$ anywhere between $-1$ and zero before applying its sign.
Supply any remaining shortage by pure c. The cost test is now
\[
              |q|+(O-I-(-q)_+)_+\le O+J .
\]
For $q\ge0$ use $q\le J$. For $q<0$ the left side is
$\max(-q,O-I)$, at most O since $Ft\le O$.

For the single negative simplex of cost $\rho$ the proof uses
only $\rho\ge1$ and $I\ge0$. On the mixed family the last cost
in 130 is bounded by
\[
       \rho(1-\epsilon\omega)+\epsilon(O+Fd)\le\rho
\]
by $\omega\ge O$ and (1), including the lower lift.
Thus all the small Euler steps preserve the ball. The error
equation itself has not changed, so the norm decay and the
closed kernel argument of 129 finish the proof.

## Lean verification

The [rate comparisons](lean/ChemicalRates.lean), [cone estimate](lean/ChemicalCone.lean)
and [allocation for the cost-one simplex](lean/ChemicalCost.lean) are verified.
Run `bash lean/check_chemical.sh` after building LeanTheory.
The formal cone argument retains the tilt from 130 and narrows the lower
lift using $\eta=F/(D+C)$. Since $a+z+h\ge0$, this puts each starting
vector in the old cone. Its first five derivatives are independent of
the transfer dissociation rate, so the old comparison at $FK/D$ suffices
for these coordinates. The two lift inequalities use the true rates.
The [cost-one step](lean/ChemicalStep.lean) and
[both additional families](lean/ChemicalPair.lean) give the
[adjusted base step](lean/ChemicalBase.lean).
[Global stability and the decay bound](lean/ChemicalGlobal.lean) hold
under (1). The [total concentration tests](lean/ChemicalTotals.lean)
give (2) and (3), including existence of the positive equilibrium.

## A direct growth cutoff from the same norm

Under the comparisons of this note write
\[
 B_* = 1+F/D,\quad r=(V_0-I-bp_*)_+,\quad M=B_*(V_0-I)_+ .
\]
The prescribed-total decay estimate holds at rate $m-B_*r$.
When this rate is positive we obtain global asymptotic stability,
including convergence for arbitrary nonnegative initial totals.
In particular this holds for every $m>0$ with $m\ge M$ since
$bp_*>0$. A single check of (2) at $M$ therefore suffices at every
growth rate, with the usual closed-system boundary convention.
Indeed the right hand side of (2) increases with m.

Use the ball above at $v_0=bp_*+r$. The key estimate is
$|c-w|\le B_*$ on the ball. On the base cone use
$1+\eta\le B_*$ and $B_*\theta=1$ to bound $w-c$ by
$B_* W$. All other generators have $|c-w|\le1$ before
division by their costs. Thus $P:x\mapsto (c-w)e_c/B_*$
maps the ball into itself. For the exact secant operator S the
shift $S-rB_*\mathrm{Id}$ is the operator with the inflated
coefficient plus $rB_*(P-\mathrm{Id})$. Both summands admit
nonexpanding Euler steps. The weighted-flow argument now applies
with exponent $m-rB_*$.

For the comparison $M\le(J+O)/4$, put $j=J/K$. The first
entry of $B_*V_0$ is at most
$(J+O)(1-j)(j+1/2)(1+2(1-j)/5)/3$, using $O+J\le K$,
$C\le K/2$ and $D\ge 5K/2$. The factor multiplying $J+O$
is at most $1/4$ since $1-10j+32j^2-8j^3\ge (1-5j)^2$
on $[0,1/4]$. The second entry is at most
$2J/5+4JO/(25K)\le 2J/5+O/25\le (J+O)/4$.

The [norm estimate](lean/ChemicalNorm.lean),
[shifted decay theorem](lean/ChemicalLoss.lean) and
[cutoff comparison](lean/ChemicalBound.lean) are checked in Lean.
The [examples](lean/ChemicalExamples.lean) include the closed case
above and the all-growth case with the smaller threshold $E\ge13.86$
at $R=1$, using $M\le 0.3$.
