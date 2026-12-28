import NetSlowCoreLocal
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

set_option maxHeartbeats 1600000 in
theorem local_signs {hi : ℝ} (hk : ∀ i, 0 < k i) (phi : 0 < hi) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y j < R) →
      j 8*E ≤ hi → j 7 < δ → ¬ Cut.ClassGlobal j m E R →
      ∀ S, Core j m E R S → (m = 0 → ∀ z ∈ S, 0 < Critical.W j z) → ¬ S.Subsingleton →
      ∃ L b g d β : ℝ, 0 < L ∧ PlaneBound S L ∧ Signs j m E R b g d β S ∧
        Topology.IsEmbedding (fun x : S => chart j b g d β x) := by
  obtain ⟨η,L,pη,pL,graph⟩ := plane_local hk phi
  let P := poolSize k hi
  have pp : 0 < P := (growth_pools hk phi).1
  let K := L*(1/P+1)
  have pK : 0 < K := by unfold K; positivity
  obtain ⟨A,C,H,pa,pc,ph,scale⟩ := uniform_scale hk phi
  let d := 1/k 0
  let g := k 1*d/k 2
  let b := k 3*g/k 4
  let β := k 10/(k 9+k 10)
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h9 := hk 9
  have h10 := hk 10
  have pd : 0 < d := by unfold d; positivity
  have pg : 0 < g := by unfold g; positivity
  have pb : 0 < b := by unfold b; positivity
  have pβ : 0 < β := by unfold β; positivity
  let s := max K (shiftCost A H K (b+g+d))
  let B := errorCost A C H K (b+g+d) (k 10)
  have ps : 0 < s := pK.trans_le (le_max_left _ _)
  have pB : 0 < B := by unfold B errorCost; positivity
  let ε := min (1/hi) (min (1/(2*s)) (1/(8*B)))
  have pe : 0 < ε := by unfold ε; positivity
  obtain ⟨δ,pδ,lim⟩ := local_limit hk phi (lt_min pη pe)
  refine ⟨δ,pδ,?_⟩
  intro j hj eq E R m he hr hm hy cap small fail S hs hw ns
  obtain ⟨F,pF,r,a,pairs⟩ := lim j hj eq E R m he hr hm hy cap small fail S hs hw ns
  have proj : PlaneBound S (K*j 7) := by
    have u : m ≤ 1/P*j 7 := by
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ pp,mul_comm]
      exact (mul_le_mul_of_nonneg_left (le_max_left m (j 5*E)) pp.le).trans a
    intro x hx y hy'
    apply (graph j hj eq E R m he hm cap F pF (le_min_iff.mp r).1 S hs hw pairs x hx y hy').trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold K
    linarith only [mul_le_mul_of_nonneg_left u pL.le]
  have lim' := (le_min_iff.mp r).2
  simp only [ε,le_min_iff] at lim'
  obtain ⟨u,v,w⟩ := lim'
  have sc := scale j hj eq E R m he hm cap (by linarith only [u,pF,hj 6]) a S hs hw
  have e0 : j 0 = k 0 := congrFun eq 0
  have e1 : j 1 = k 1 := congrFun eq 1
  have e2 : j 2 = k 2 := congrFun eq 2
  have e3 : j 3 = k 3 := congrFun eq 3
  have e4 : j 4 = k 4 := congrFun eq 4
  have e9 : j 9 = k 9 := congrFun eq 9
  have e10 : j 10 = k 10 := congrFun eq 10
  have sg : Signs j m E R b g d β S := by
    refine signs hj he hr hm hs pb pg pd pβ ?_ ?_ ?_ ?_ ?_ sc proj ps.le
      (le_max_left _ _) (le_max_right _ _) ?_ ?_ ?_
    · unfold β; rw [div_le_one (add_pos h9 h10)]; linarith only [h9]
    · rw [e0]; unfold d; field_simp
    · rw [e2,e1]; unfold g; field_simp
    · rw [e4,e3]; unfold b; field_simp
    · rw [e9,e10]; unfold β; field_simp
    · have z : j 7 ≤ 1/(2*s) := by linarith only [v,pF,hm,hj 6]
      linarith only [(le_div_iff₀ (by positivity : 0 < 2*s)).mp z]
    · have z : 2*F ≤ 1/(2*s) := by linarith only [v,hm,hj 6,hj 7]
      intro x hx y hy'
      linarith only [(le_div_iff₀ (by positivity : 0 < 2*s)).mp z,
        mul_le_mul_of_nonneg_right (pairs x hx y hy') ps.le]
    rw [e10]
    have z : j 7 ≤ 1/(8*B) := by linarith only [w,pF,hm,hj 6]
    change B*j 7 ≤ _
    linarith only [(le_div_iff₀ (by positivity : 0 < 8*B)).mp z]
  exact ⟨_,b,g,d,β,mul_pos pK (hj 7),proj,sg,chart_embedding hs proj sg⟩

#print axioms local_signs
end
end GlobalEnvZ.Crossing.Net.SlowCore
