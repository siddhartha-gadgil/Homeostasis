import ResidenceDemandPool
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

theorem demand_test (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    {g : ℝ} (hg : 0 ≤ g)
    (spare : productive k*E ≤ m*(x 6+x 7)+g*min (k 1) (k 9+k 10)*E) :
    stockTest k x g := by
  have b := hk 1
  have c := hk 2
  have d := hk 3
  have f := hk 4
  have j := hk 7
  have q : 0 < productive k := by unfold productive; positivity
  have h : part x*productive k ≤ g*min (k 1) (k 9+k 10) := by
    apply (mul_le_mul_iff_left₀ he).mp
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (min_le_right _ _) q.le) he.le).trans ((demand_stock hk hm hx tx).trans
      (by linarith only [spare]))
  constructor
  · have eq : Sensor.ratio k*k 1 = productive k := by
      unfold Sensor.ratio productive
      field_simp
    apply (mul_le_mul_iff_left₀ b).mp
    rw [mul_assoc,eq]
    exact h.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hg)
  have ht : 1 ≤ productive k*delay k := by
    unfold productive delay
    field_simp
    linarith only [mul_pos c j,mul_pos c f]
  apply (mul_le_mul_iff_left₀ q).mp
  have p := mul_nonneg hg (add_pos (hk 9) (hk 10)).le
  linarith only [h.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hg),
    mul_le_mul_of_nonneg_left ht p]

theorem demand_band (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    {P Z : ℝ} (hp : x 6+x 7 = P) (ab : 35*E ≤ R)
    (lo : (Z = 2 ∧ 0.20*R ≤ P) ∨ (Z = 2.4 ∧ 0.24*R ≤ P)) (hi : P ≤ 0.30*R)
    (spare : productive k*E ≤ m*P+(Z*R/70)*min (k 1) (k 9+k 10)) :
    Cut.ClassGlobal k m E R := by
  let g := Z*R/70/E
  have hr : 0 < R := by linarith
  have hz : 0 < Z := by rcases lo with h|h <;> linarith [h.1]
  have pg : 0 ≤ g := by unfold g; positivity
  have eq : g*E = Z*R/70 := div_mul_cancel₀ _ he.ne'
  refine stock_scale hk hm he hx tx (S := R/35) (Z := Z) (by linarith) (by linarith)
    ?_ (by linarith) pg (by linarith only [eq]) (.inr (demand_test hk hm he hx tx pg ?_))
  · rcases lo with h|h
    · exact Or.inl ⟨h.1,by linarith [h.2]⟩
    exact Or.inr ⟨h.1,by linarith [h.2]⟩
  rw [hp,mul_right_comm g,eq]
  exact spare

#print axioms demand_test
#print axioms demand_band
end
end GlobalEnvZ.Residence
