import ResidencePanelFit
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.GrowingPair
noncomputable section
variable {k : Fin 11 → ℝ} {m E R U V W Z : ℝ} {x z w : State}

def measuredRate (a b c : Panel) :=
  (a.load (exitRate a.data b.data)-predictedADP a b c)/
    (a.data.E-predictedADP a b c-a.data.h-predictedDonor a b c)

theorem delay_bound (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hx : Growth.PositiveSteady k m E R x) :
    x 1+x 2+x 5 ≤ (m*(E+x 6-x 0)+k 10*x 7)*delay k := by
  let L := m*(E+x 6-x 0)+k 10*x 7
  have tx : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun (equilibrium_totals hm x hx.2) 0
  have a := hx.2 2
  have b := hx.2 3
  have c := hx.2 5
  norm_num [envz_field] at a b c
  have u : k 7*x 5 ≤ L := by
    unfold L
    linarith only [flux hx,congrArg (fun t => m*t) tx,mul_pos hm (hx.1 1),mul_pos hm (hx.1 2),
      mul_pos hm (hx.1 3),mul_pos hm (hx.1 5)]
  have l : L = m*x 1+(k 4+m)*x 2 := by
    unfold L
    linarith only [b,c,flux hx,congrArg (fun t => m*t) tx]
  have v : x 1+x 2 ≤ L*((k 2+k 3+k 4)/(k 2*k 4)) := by
    rw [l,← mul_div_assoc,le_div_iff₀ (mul_pos (hk 2) (hk 4))]
    linarith only [congrArg (fun t => k 4*t) a,
      mul_pos (mul_pos hm (hx.1 1)) (add_pos (add_pos (hk 2) (hk 3)) (hk 4)),
      mul_pos (mul_pos hm (hx.1 2)) (add_pos (hk 2) (hk 3))]
  have j : x 5 ≤ L*(1/k 7) := by
    rw [mul_one_div,le_div_iff₀ (hk 7),mul_comm]
    exact u
  rw [delay,mul_add]
  exact add_le_add v j

theorem measured_delay {b c : Panel} (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hx : Growth.PositiveSteady k m E R x) (id : Identified k m x (panel E R x) b c) :
    0 < m*measuredRate (panel E R x) b c ∧ 1 ≤ m*measuredRate (panel E R x) b c*delay k := by
  have tx : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun (equilibrium_totals hm x hx.2) 0
  have den : E-x 0-x 7-x 3 = x 1+x 2+x 5 := by linarith only [tx]
  have p := add_pos (add_pos (hx.1 1) (hx.1 2)) (hx.1 5)
  have num : m*(E+x 6-x 0)+k 10*x 7 > 0 :=
    add_pos (mul_pos hm (by linarith only [tx,p,hx.1 3,hx.1 7,hx.1 6])) (mul_pos (hk 10) (hx.1 7))
  have eq : m*measuredRate (panel E R x) b c =
      (m*(E+x 6-x 0)+k 10*x 7)/(x 1+x 2+x 5) := by
    rw [measuredRate,id.exit,id.adp,id.donor]
    simp only [Panel.load,panel,observe,Reading.free,add_sub_cancel_right,den]
    field_simp
    ring
  rw [eq]
  refine ⟨div_pos num p,?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ p,one_mul]
  exact delay_bound hk hm hx

#print axioms delay_bound
#print axioms measured_delay
end
end GlobalEnvZ.Residence
