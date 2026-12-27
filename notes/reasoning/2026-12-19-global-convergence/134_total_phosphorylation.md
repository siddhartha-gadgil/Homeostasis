# A growth-dependent reserve and the range of total phosphorylation

Use [133](133_regulator_capture.md), with $m>0$. Fix the rates
except k and fix the totals. Write $u=y_*+h_*$ and
\[
 T=1/F+(1+B/(A+m))(D+F+m)/(CF).
\]

**Global convergence for every k.** A sufficient condition is
\[
 b\left[R-\frac{E(J+m)}{m[1+T(J+m)]}\right]\ge G.
\]
Indeed, suppressing stars, the balances give
\[
 Jc=Oh+mu,\quad Ft=(J+m)c+mp,\quad
 E=c+p+T Ft+Ah/(A+m).
\]
Hence $u+c\le (J+m)c/m$ and $E\ge[1+T(J+m)]c$. Substitute
in $r=R-u-c$ and use 133. The subtracted term is decreasing
in m since its reciprocal is $(m/(J+m)+mT)/E$ and $mT$
increases. This is a lower bound on free OmpR obtained from
limited phosphate supply even when binding of OmpR-P is weak.

**Exact output test.** For $E<u<R$ put
\[
 c_0=mu/J,\quad p_0=(I+J+m)c_0/[b(R-u-c_0)],\quad
 E_0(u)=c_0+p_0+T[(J+m)c_0+mp_0].
\]
There is exactly one positive k realizing u if $c_0<R-u$
and $E_0(u)<E$, and none otherwise. This part only requires
$CF\le BO$. If also $b(R-u-E)\ge G$ under the hypotheses on
first-order rates of 133, this output attracts every initial
mixture by $c<E$.

To prove the test, vary h from zero keeping u fixed. Set
\[
 c=(Oh+mu)/J,\quad p=(I+J+m)c/[b(R-u-c)],\quad
 t=((J+m)c+mp)/F,\quad z=(D+F+m)t/C,\quad a=(Bz-mh)/(A+m).
\]
Here $Bz>mh$ since $Ft\ge Oh$ and $CF\le BO$.
The sensor cost above increases strictly from $E_0(u)$ and
diverges as $r\downarrow0$ or exceeds E by $h=u$ if this
endpoint comes first, since the cost includes h. Thus precisely
under the stated test it equals E at a unique $0<h<u$ before
any pole. Set $k=(N+O+m)h/[a(u-h)]$. This restores the remaining
balance. Conversely any equilibrium must have this form.

The feasible outputs above E, if any, form an interval since
$E_0$ increases continuously to infinity at the pole. On it
$k(u)$ is continuous by strict increase of the cost in h and
injective by uniqueness of equilibrium for fixed k. It tends to
zero at the upper endpoint where $E_0=E$ and $h\to0$, so it is
strictly decreasing.

## Comparison with a phosphorylation assay

Use the last example in 133, now with $I=1/100$, $m=1/1000$
and k variable. Then $T>36.98$ and the lower bound on r is
greater than 9. Thus every k works for convergence here and
at every larger m. Direct substitution gives
$0.314<E_0(8.05)<0.315$ and $0.369<E_0(9.45)<0.370$.
Hence every total phosphorylated fraction from 23% to 27%
can occur at this positive growth rate by varying k alone.
These endpoints correspond to mean fractions reported for two
different treatments by [Barbieri, Wu and Stock](https://pmc.ncbi.nlm.nih.gov/articles/PMC3646996/).
This is a compatibility calculation. It does not infer that the
treatments change k or that the rates fit the cells.

## Lean coverage and strict ordering

[RegulatorReserve](lean/RegulatorReserve.lean) proves the reserve and its
growth dependence. [OutputExact](lean/OutputExact.lean) proves the exact
feasibility and uniqueness test. [OutputRange](lean/OutputRange.lean)
proves downward feasibility and the stable interval of assay fractions.
Run `bash lean/check_chemical.sh` from this directory to check these results.

[OutputMono](lean/OutputMono.lean) proves a stronger ordering directly.
Compare any two positive equilibria with the same totals, growth rate
and rates other than k. Assume positive growth. No ordering of the
reaction rates or lower bound on the output is needed.

For $u_1<u_2$, if $h_1\le h_2$ then $c_1<c_2$, $r_1>r_2$ and
$p_1<p_2$, contradicting the common sensor budget. Thus $h_2<h_1$.
If $r_1\le r_2$ then $c_2<c_1$ and $p_2<p_1$, again impossible.
So $r_2<r_1$ and $y_1<y_2$. Dividing the phosphate balance by h
shows that $c/h$ strictly increases, and hence so do $p/h$, $t/h$,
$z/h$ and $a/h$. The binding balance gives
$k=(N+O+m)/[(a/h)y]$, proving $k_2<k_1$. Lean uses cross multiplication.

[OutputFormula](lean/OutputFormula.lean) constructs the continuous inverse
on the attainable range using the smaller root of the quadratic obtained
by multiplying the sensor budget by $R-u-c$. At the upper endpoint the
same formula gives zero binding and is continuous there.
[OutputEndpoint](lean/OutputEndpoint.lean) proves that the floor cost
increases strictly up to the pole. After clearing the positive denominator,
the endpoint equation has opposite signs at zero and at the pole
$JR/(J+m)$. Its unique positive solution below that pole cuts out exactly
the feasible interval. The equivalence with physical attainment requires
$u>E$ and $CF\le BO$ as above.
