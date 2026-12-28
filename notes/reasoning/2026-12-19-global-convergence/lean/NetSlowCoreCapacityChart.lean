import NetSlowCoreLarge
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}

set_option maxHeartbeats 2000000 in
theorem capacity_chart (hk : ∀ i, 0 < k i) (pm : 0 < M) :
    ∃ δ A C H K D : ℝ, 0 < δ ∧ 0 < A ∧ 0 < C ∧ 0 < H ∧ 0 < K ∧ 0 < D ∧
    ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y j < R) →
      j 8*capacity j E R ≤ M*j 7 → j 7 < δ → ¬ Cut.ClassGlobal j m E R →
      ∀ S, Core j m E R S → (m = 0 → ∀ z ∈ S, 0 < Critical.W j z) → ¬ S.Subsingleton →
        (∀ z ∈ S, Scale j m A C H z) ∧ PlaneBound S (K*j 7) ∧ j 5*(R+E) ≤ D*j 7 := by
  obtain ⟨σ,B,pσ,pB,syn⟩ := linear_rate hk pm
  let C := M+B
  let H := k 8*ceiling k+1
  have pc : 0 < C := add_pos pm pB
  have ph : 0 < H := add_pos (mul_pos (hk 8) (ceiling_pos hk)) zero_lt_one
  let U := 4*(C+H)+2*(1+C)
  obtain ⟨η,pη,known⟩ := no_floor hk (show 0 < U by unfold U; positivity)
  let f := 1/(k 9+k 10)
  let d := (1+k 8*ceiling k*f)/k 0
  let g := (1+k 1*d)/k 2
  let b := (1+k 3*g)/k 4
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h5 := hk 5
  have h6 := hk 6
  have h7 := hk 7
  have h8 := hk 8
  have h9 := hk 9
  have h10 := hk 10
  have hc := ceiling_pos hk
  have pf : 0 < f := by unfold f; positivity
  have pd : 0 < d := by unfold d; positivity
  have pg : 0 < g := by unfold g; positivity
  have pb : 0 < b := by unfold b; positivity
  let A := (b+g+d+f)*(b+g)*(C+C)/b
  have pa : 0 < A := by unfold A; positivity
  let Q := 1/(2*(b+g+d+f))
  let T := (4*(b+g)+2*(2*(b+g+d)+f)*A)/Q
  let q := 8+4*T*k 10/b
  have pQ : 0 < Q := by unfold Q; positivity
  have pT : 0 < T := by unfold T; positivity
  have pq : 0 < q := by unfold q; positivity
  let δ := min (min σ η) (min (min (1/C) (1/A)) (min (b/T) (Q/(80*q))))
  refine ⟨δ,A,C,H,T/b,8*q,by unfold δ; positivity,pa,pc,ph,by positivity,by positivity,?_⟩
  intro j hj eq E R m he hr hm hy cap small fail S hs hw ns
  have pj := hj 7
  simp only [δ,lt_min_iff] at small
  obtain ⟨⟨s₁,s₂⟩,⟨s₃,s₄⟩,s₅,s₆⟩ := small
  have env : U < j 8*E := lt_of_not_ge fun h => fail (known j hj eq E R m he hr hm hy h s₂)
  have big : 4*(C+H) ≤ j 8*E := (le_add_of_nonneg_right (by positivity : 0 ≤ 2*(1+C))).trans env.le
  have en : 2*(1+C) ≤ j 8*E := (le_add_of_nonneg_left (by positivity : 0 ≤ 4*(C+H))).trans env.le
  have mB := syn j hj eq E R m he hr hm cap s₁ fail
  have e0 : j 0 = k 0 := congrFun eq 0
  have e1 : j 1 = k 1 := congrFun eq 1
  have e2 : j 2 = k 2 := congrFun eq 2
  have e3 : j 3 = k 3 := congrFun eq 3
  have e4 : j 4 = k 4 := congrFun eq 4
  have e9 : j 9 = k 9 := congrFun eq 9
  have e10 : j 10 = k 10 := congrFun eq 10
  have scale : j 8*ceiling j = k 8*ceiling k := by
    rw [← scaled_ceiling hj,eq,scaled_ceiling hk]
  have hf : (j 9+j 10)*f=1 := by rw [e9,e10]; unfold f; field_simp
  have hd : j 0*d=1+j 8*ceiling j*f := by rw [e0,scale]; unfold d; field_simp
  have hg : j 2*g=1+j 1*d := by rw [e2,e1]; unfold g; field_simp
  have hb : j 4*b=1+j 3*g := by rw [e4,e3]; unfold b; field_simp
  have sc := scaled_state (C := C) (A := A) (H := H) hj he hm hs hw pb pg pd pf hf hd hg hb
    (mB.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left pm.le) pj.le))
    (cap.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right pB.le) pj.le))
    (by unfold A; rw [mul_div_cancel₀ _ pb.ne'])
    (by rw [mul_comm]; exact ((lt_div_iff₀ pc).mp s₃).le)
    (by rw [mul_comm]; exact ((lt_div_iff₀ pa).mp s₄).le) en pc (by rw [scale])
  have cost : Q*T = 4*(b+g)+2*(2*(b+g+d)+f)*A := by unfold T; field_simp
  refine ⟨fun z hz => (sc z hz).2.1,?_⟩
  rw [mul_assoc (8:ℝ)]
  refine large_chart hj he hr hm hs hw ns pb pg pd pf hf hd hg hb sc big pT pq pQ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [mul_comm]; exact ((lt_div_iff₀ pT).mp s₅).le
  · unfold Q; apply le_of_eq; field_simp
  · rw [cost]; exact le_add_of_nonneg_right (by positivity)
  · unfold q; exact le_add_of_nonneg_right (by positivity)
  · rw [e10]
    unfold q
    rw [add_mul,div_mul_cancel₀ _ pb.ne']
    exact le_add_of_nonneg_left (by positivity)
  · rw [cost]; exact le_add_of_nonneg_left (by positivity)
  linarith only [(lt_div_iff₀ (by positivity : 0 < 80*q)).mp s₆]

#print axioms capacity_chart
end
end GlobalEnvZ.Crossing.Net.SlowCore
