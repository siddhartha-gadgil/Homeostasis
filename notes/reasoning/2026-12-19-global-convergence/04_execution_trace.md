# Global convergence results for the ADP-dependent EnvZ–OmpR system

The principal application is the square-root crossover. Fix positive reaction
rates and enzyme total and let the regulator total be $s+d\sqrt m$ with d
in any bounded interval. The near-threshold theorem gives one positive upper
bound on m valid throughout that interval, since $|d|\sqrt m$ tends uniformly
to zero. At each such positive m the output at long times is consequently
the equilibrium output from every nonnegative initial state. No uniform
time-to-equilibrium estimate as m tends to zero is implied. At unit rates
and unit totals the last proof removes the small-m qualification entirely.

## Reduction and boundary

Use [the eight equations](../../../LeanTheory/Design/EnvZGrowth.lean) and the
[local proof](../2026-12-19-growth-stability/05_final_manuscript.md) notation.
Here $I_R$ denotes the regulator total and $I=k_6$. Write $b=k_5$ and $k=k_8$.
The two totals tend to their prescribed values at rate m for positive m.
At m zero use the initial totals, assumed positive. Nonnegativity follows
from the inward signs at zero, and positivity persists since each negative
term contains the corresponding species. Bounded totals thus give global existence.
On the omega limit set the totals equal E and $I_R$ and every point lies on
a complete trajectory in this compact set, by translating time, extracting a
subsequence on every bounded time interval and using the ODE.

At a zero of a component of a complete nonnegative trajectory its derivative
vanishes, forcing every production term to vanish. At positive m, z and r
are positive from the sources, then a and t, then p, c, y and h in succession.
At zero m the only possible boundary point is

    P₀ = (0,0,0,E,0,0,I_R,0).

Indeed zero a forces z and h zero, zero z forces a,t,c zero, and zero t forces
z zero. In any of these cases p=E, hence zero c forces zero r.
Zero p forces t zero, zero r forces h,c zero, zero y forces c,h zero and
zero c forces p or r zero. In the r case, either a or y must vanish because
h vanishes, and y is positive by the regulator total. Finally zero h forces
a or y zero. These implications prove the assertion, and P₀ is stationary.

## Sharp undiluted boundary classification

Define

    τ = D/(D+F),    α = CF/(B(D+F)),    β = O/(N+O),    s = Aα/(kβ),
    W = (1+α)a + z + τt + c + (1+α+β)h + r.

At zero dilution $W'=kβa(y-s)$ by direct summation, also
[checked in Lean](lean/Boundary.lean). Thus for $I_R≤s$ it is nonincreasing.
On any complete trajectory in the class, its backward limit set is nonempty
and W is constant there. If that set contains an interior point, then the
derivative there is strictly negative since $y<I_R$, a contradiction.
Thus W tends to zero in backward time and the entire trajectory equals P₀.
Applying this to every complete trajectory in an omega limit set proves
convergence to P₀, even at equality.

If $I_R>s$ then $W≤(I_R-s)/2$ implies $y≥I_R-W>s$ and $W'≥0$.
Consequently W stays above the smaller of its initial value and this positive
barrier for every trajectory other than P₀. Its omega limit set is interior.
A positive equilibrium is unique in this case. The balances give $y=s$,
$z=Aa/B$, $t=Cz/(D+F)$, $c=Ft/J$, $h=Jc/O$, $r=I_R-s-c-h$ and
$p=(I+J)c/(br)$. The sum $a+z+t+p+c+h$ increases continuously from zero
to infinity on the interval of a where $a,r>0$.

## Uniform global convergence near the threshold

For any compact set of strictly positive rates and enzyme totals, there is an
$ε>0$ such that for $0≤m<ε$ and $|I_R-s|<ε$ there is global convergence.
For positive dilution the limit is the unique positive equilibrium for every
nonnegative start. At zero dilution the preceding classification applies,
with convergence to the positive equilibrium above threshold except at P₀.

Proof by contradiction. From a sequence of failures with $m→0$ and $I_R-s→0$
take a subsequence whose rates and enzyme totals converge inside the positive
domain. The corresponding omega limit sets shrink to the limiting P₀ in the
sense that their maximum distance to it tends to zero. Otherwise translating
complete trajectories through offending points and using uniform bounds from
their fixed totals yields a complete nonnegative trajectory at the limiting
threshold distinct from P₀, which was just excluded.

Use the six coordinates $x=(a,z,t,c,h,r)$, substituting
$p=E-a-z-t-c-h$ and $y=I_R-r-c-h$ on the limiting sets. At the limiting
parameters the Jacobian K at zero is Metzler. Its directed graph contains
the cycle $z→a→h→r→c→z$ and $z↔t$, with strictly positive coefficients.
The positive row defining W annihilates K by the drift identity.
Thus zero is simple and all other eigenvalues have negative real parts
by Perron–Frobenius applied to K plus a sufficiently large identity multiple
(the resulting nonnegative irreducible matrix has positive diagonal).
Choose fixed real coordinates $(u,v)$ splitting the zero direction and the
stable complement. Choose a norm on the latter with
$\|e^{tK_s}\|≤M e^{-λt}$ for $t≥0$, with $λ>0$.

For each sufficiently late member of the sequence the equations on a ball
containing the projected omega set have form

    u' = f(u,v),      v' = K_s v + g(u,v),

with f,g of arbitrarily small Lipschitz constant δ in the sum norm by
continuity of the derivative. This needs no bound on constant terms.
Compare any two complete orbits in the set, writing d for their difference
and $L=\sup_{t≤0}e^{λt/2}(|d_u(t)|+\|d_v(t)\|)$. Integrate the first
equation backward from zero and the stable one forward from minus infinity.
The boundedness of the orbits kills the homogeneous term and gives

    L ≤ |d_u(0)| + 2δ(1+M)L/λ.

Choose δ so that the last coefficient is less than one half. Projection to
u is then injective on the set, with Lipschitz inverse. Hence the two extrema
of u on this compact invariant set are equilibria. In detail, the projected
field is Lipschitz on its image, the derivative at an extremum is zero along
a complete orbit, and uniqueness by Grönwall forces that orbit to be constant.
At positive m the equilibrium is unique by [EnvZOptimum](../../../LeanTheory/Design/EnvZOptimum.lean).
At zero m the boundary classification and uniqueness above give at most one
equilibrium in any one omega limit set. The extrema coincide. A singleton
omega limit set implies convergence by compactness, contradicting failure.

The same proof covers small positive dilution uniformly over compact parameter
sets below threshold with positive regulator totals. At a strictly subthreshold
limit K is Hurwitz since the W row times K is nonpositive with a strictly
negative a entry, and the Perron right vector is positive. Use just the stable
estimate with no u coordinate.

## An explicit fast-dilution region

Put $K=\max(b,k)$. If $m>K\sqrt{E I_R}$, global convergence holds for every
nonnegative initial condition. Work on a complete trajectory of the omega limit
set with the prescribed totals. Compare it to the positive equilibrium.
Let U and V be the 1-norms of the differences of the enzyme list
$(a,z,t,p,c,h)$ and regulator list $(r,y,c,h)$ respectively, counting each shared
complex in both lists. Each list has zero total difference, so each component
difference is bounded by half its list norm.

For prescribed r and y the enzyme subsystem has linear part a column Markov
generator minus m times identity, plus constant supply. The transitions include
p to c at rate br and a to h at rate ky. In the difference equation use the
trajectory's generator acting on the difference and the difference of generators
acting on the equilibrium. A column Markov generator contributes nonpositively
to the upper derivative of the 1-norm by the triangle inequality, including at
zero components. The two differing transitions contribute at most
$2(bp_*|r-r_*|+ka_*|y-y_*|)≤(bp_*+ka_*)V$.
The regulator list similarly uses r to c at rate bp and y to h at rate ka.
Consequently, with $P=bp_*+ka_*$ and $Q=br_*+ky_*$,

    D⁺U ≤ −mU + PV,     D⁺V ≤ −mV + QU.

The weighted sum $\sqrt{Q}U+\sqrt{P}V$ decays at least at rate
$m-\sqrt{PQ}$, positive even under the weaker test $m^2>PQ$.
On a bounded complete orbit integrate from the distant past to get U=V=0.
Singleton omega limit sets again suffice for arbitrary initial totals.

## A uniform small-enzyme theorem, all dilution rates

Use $X=(a,z,t,p,c,h)$ and $u=y+h$ on a fixed-total set. Then
$r=I_R-u-c$, $y=u-h$, and

    X' = (L(r,y) − m Id) X + m E e_z,       u' = Jc − Oh − m u,

where L is the undiluted enzyme Markov generator. Write $K=\max(b,k)$,
$D_0=(J+O)/2$. Choose any $T_0>0$. Put

    R₀ = max(A+k I_R, B+C, D+F, b I_R, I+J, N+O),
    η = exp(−R₀ T₀) min(1, F T₀, C F T₀²/2, A C F T₀³/6,
                        J C F T₀³/6, (N+O) A C F T₀⁴/24),
    C₀ = 1/(1−η),    λ = −log(1−η)/T₀,    γ = λ/2.

For any m including zero, convergence holds with the limits described above if

    2 K E C₀ (D₀/γ + 1/2) < λ−γ.

In particular this covers sufficiently small enzyme totals uniformly on compact
sets of positive rates and bounded regulator totals. The numerical bound can be
very conservative.

Indeed the time-dependent Markov evolution for L has its p row bounded below
by η in every column over each interval of length $T_0$. Add $R_0$ times the
identity to L and expand the evolution by iterated integrals. All terms are
nonnegative. Keep one path per initial state, using the empty path for p,
t to p, z to t to p, a or c to z to t to p, and h to a to z to t to p.
Removing the shift gives exactly the displayed lower bound. Subtracting the
common p-row mass gives 1-norm contraction by $1-η$ on zero-sum vectors.
Iteration gives norm at most $C_0 e^{-λt}$ on that subspace over duration t.

Compare complete orbits on one omega limit set. Define X₀ and U₀ as the suprema
over $t≤0$ of $e^{(m+γ)t}$ times the enzyme difference norm and absolute u
difference respectively. The enzyme difference equation with the first
generator has extra zero-sum forcing bounded in 1-norm by
$2KE(|δu|+\|δX\|_1/2)$ since the enzyme totals agree. Variation of constants
from the distant past and the preceding contraction give

    X₀ ≤ 2 K E C₀ (U₀ + X₀/2)/(λ−γ).

The u difference equation integrated backward from zero gives
$U₀≤|δu(0)|+D_0 X₀/γ$. The exponential weights cancel dilution in both estimates.
The strict test therefore gives $X₀≤C_1|δu(0)|$ with finite constant $C_1$.
Projection to u has Lipschitz inverse. The extremum argument above proves the
claim.

## Large enzyme at fixed positive dilution

For fixed positive m, rates and regulator total, convergence also holds for
all sufficiently large E. The following estimates give an explicit test.
Use the sup norm in time on a complete omega trajectory, subtracting the
positive equilibrium, and write $R=\max(\|δr\|_∞,\|δy\|_∞)$.
Since $u=y+h$ satisfies

    u' = J I_R − (J+O+m) u − Jr + Oy,

integration from minus infinity gives $\|δu\|_∞≤R$. Thus both c and h
have deviations of size at most 2R. The vector $(a+h,z,t,p+c)$ evolves by
a fixed column Markov generator (transitions a to z, z to a, z to t,
t to z, t to p with the original rates) minus m identity, with extra forcing

    (Ah, −Ah + Jc, 0, −Jc) + (0,mE,0,0).

The 1-norm of the deviation of this forcing is bounded by $4(A+J)R$.
Integration yields deviations of a and p bounded by $L_0 R$ where
$L_0=2+4(A+J)/m$.

Along the entire complete trajectory scalar comparison from the past gives

    z ≥ z₀ = mE/(B+C+m),
    a ≥ a₀ = Bz₀/(A+m+k I_R),     t ≥ t₀ = Cz₀/(D+F+m),
    p ≥ p₀ = Ft₀/(m+b I_R).

The r difference obeys
$δr'=-(m+bp)δr-br_*δp+Iδc+Oδh$ and similarly
$δy'=-(m+ka)δy-ky_*δa+Jδc+Nδh$. Therefore R vanishes if

    b I_R L₀ + 2(I+O) < m + b p₀,      k I_R L₀ + 2(J+N) < m + k a₀.

Both hold eventually as E grows. The other deviations then vanish by the
same bounds. This argument is for fixed positive dilution.

## Exact global certificate at unit rates, E=1 and $0<I_R≤1$

This includes the original unit-total benchmark for **all** positive dilution.
For $m>1$ use the fast-dilution proof and for $m=0$ the boundary proof.
For $0<m≤1$ take the vector d of differences from equilibrium in the order
$(a,z,t,c,h,r)$ on the fixed-total set. Write $G=p_*$, $M=a_*$, $L=y$, $H=r$.
Exactly, without a Taylor remainder,

    pr − p_*r_* = G δr − H(δa+δz+δt+δc+δh),
    ay − a_*y_* = L δa − M(δr+δc+δh).

Thus $d'=(J(G,H,L,M)-m\,Id)d$ with J the matrix in
[verify_unit.py](computations/verify_unit.py). One triangle is $L,H≥0$, $L+H≤1$.
For the other, the balances give $h_*≤a_*/2$,
$a_*≤z_*≤(1+m+m/(2+m))a_*≤5a_*/2$,
$t_*=z_* /(2+m)≤a_*$ and $c_*≤t_*$. Therefore
$2M≤1-G≤6M$. Thus $(G,M)$ lies in the triangle with vertices
$(1,0),(0,1/6),(0,1/2)$.

The executable certificate (Python with SymPy, assertions enabled) specifies
a rational symmetric positive definite Q. It checks by leading principal
minors that $-(QJ+J^TQ)$ is positive definite at eight of the nine vertex
pairs. At the last vertex it has null vector $(2,2,1,1,1,2)$ and positive
definite leading five-dimensional block, hence is positive semidefinite.
Affineness gives the latter bound throughout the product of triangles.
Thus $d^TQd$ decays at rate at least $2m$ on the fixed-total set.
As before, applying the estimate to bounded complete omega trajectories
proves convergence even for mismatched initial totals.
