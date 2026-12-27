# 333. Three growing equilibria reveal hidden EnvZ pools and certify global stability

Suppose three positive steady states have the same positive kinetic rates
and growth m>0. The totals may vary. Read E, R, P=y+h, c and h at each.
Thus free OmpR-P y=P−h and free OmpR r=R−P−c are known. The aim is to
certify stability at the first setting without assaying nucleotide states
of EnvZ or timing any reaction. This still requires distinguishing the two
complexes and assuming the perturbations preserve rates and growth.

Require c₁h₂≠c₂h₁ and y₁≠y₂. As in [226](226_growing.md), compute

    o = (P₁c₂−P₂c₁)/(c₁h₂−c₂h₁) = O/m,
    v = y/h,    L = o + ((E₁+y₁)v₁−(E₂+y₂)v₂)/(y₁−y₂).

**Reconstruction theorem.** Suppose the columns h, h/y and c/r are
independent. Fit the three coefficients in

    S = E−c−h = δ h + λ h/y + g c/r.

Then the donor p, ADP-bound EnvZ a and normalized ADP release at the
first setting are exactly

    Q = E+y+oh,   p = g c/r,   a = [L(S−p)−δQ]/(L−δ),
    H = Aa/m = (Q−a)/L−a−h.

Indeed the complex balances give a=γ h/y, γ=(N+O+m)/k, and
g=(I+J+m)/b. For U=(1+A/m)a+h, the other balances give
z+t=δU with δ=m(1+C/(D+F+m))/B and Q=a+LU with
L=(m+C(F+m)/(D+F+m))/B>δ>0. Thus λ=γ[1+δ(1+A/m)] and elimination
gives the formulas. No phosphorylation band is needed here.

**Fixed EnvZ.** At common E>0 independence follows if the three y
values are pairwise distinct and c₁h₂≠c₂h₁. Indeed (E+y)v is affine
in y by [226](226_growing.md), and Jc=Oh+mP gives v₁≠v₂. If v were
affine at those same three points, multiplying by E+y would produce
a genuine quadratic agreeing with a line there. Yet dependence
would force the determinant with columns h, h/y, S to vanish.
Multiplying each row by v gives columns y, 1, Sv. This contradicts

    J Sv = (J+m)E v − (J+O+m)y − m(E+y)v.

**Stability theorem.** In addition assume E>0, R≥35E and
0.24R≤P≤0.30R at the first setting only. Put D₀=(Q−a)/(E−a−h−p).
Global asymptotic stability for all nonnegative starts, with convergence
uniform on compact sets, follows at this setting if either

    16h ≤ a,    or    D₀ ≤ o and D₀(a+h)+oh ≤ H.

The first alternative is [274](274_free_contrast.md). For the second
put W=m(Q−a)=mz+(F+m)t. The balances imply W≥Jc and
W(C+D+F)/(CF)≥z+t. Thus WT≥z+t+c=E−a−h−p, so M=mD₀
meets MT≥1 in [332](332_release_flux.md). The two tests imply M≤O
and Aa≥M(a+h)+Oh.

**Exact example.** Vary only R at m=E=1. Free outputs are 8.95, 8,
8.5. At R=35, P=9, a=h=1/20, H=5/2 and D₀=109/8. The second
alternative succeeds despite L=109/26>2, o=20<29 and failure of the
first alternative. This is a model example. Exact recovery gives
no error guarantee near singular readings or for small L−δ.

Lean in GlobalEnvZ.Residence

- [panel_line](lean/ResidencePanels.lean), [identify](lean/ResidencePanelFit.lean)
- [curved](lean/ResidencePanelCurve.lean), [fixed_rank](lean/ResidencePanelRank.lean)
- [measured_delay](lean/ResidencePanelDelay.lean), [panel_global](lean/ResidencePanelGlobal.lean)
- [sample_valid and sample_test](lean/ResidencePanelExample.lean)
