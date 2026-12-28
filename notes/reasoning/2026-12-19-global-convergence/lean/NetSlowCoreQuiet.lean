import NetSlowCoreTiltCollapse
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

set_option maxHeartbeats 1600000 in
theorem quiet (hk : ∀ i, 0 < k i) (pl : 0 < L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → j 7 < δ → j 8*capacity j E R < δ →
      ¬ Cut.ClassGlobal j m E R →
      ∀ S, Core j m E R S → (m = 0 → ∀ z ∈ S, 0 < Critical.W j z) →
      (∀ z ∈ S, j 8*mobile z ≤ 1) ∧ (∀ z ∈ S, j 8*z 6 ≤ k 8*ceiling k) ∧
      ∀ M : ℝ, (∀ x ∈ S, ∀ y ∈ S, mag5 (x-y) ≤ M) →
        ∀ x ∈ S, ∀ y ∈ S, size (x-y) ≤ L*M := by
  obtain ⟨σ,B,pσ,pB,syn⟩ := linear_scale hk zero_lt_one
  let C := 1+B
  have pc : 0 < C := add_pos zero_lt_one pB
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
  let ε := b*L/((b+g+d+f)*((b+g)+(2*(b+g+d)+f)))
  have pe : 0 < ε := by unfold ε; positivity
  let δ := min (min σ (1/C)) (min (min (1/A) (ε/A)) ε)
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro j hj eq E R m he hr hm slow cap fail S hs hw
  let s := max (j 7) (j 8*capacity j E R)
  have pj : j 7 ≤ s := le_max_left _ _
  have ps := (hj 7).trans_le pj
  have lt : s < δ := max_lt slow cap
  simp only [δ,lt_min_iff] at lt
  obtain ⟨⟨s₁,s₂⟩,⟨s₃,s₄⟩,s₅⟩ := lt
  have bound : j 8*capacity j E R ≤ 1*s := by rw [one_mul]; exact le_max_right _ _
  have mB := syn j hj eq E R m he hr hm s pj bound s₁ fail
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
  have syn' := mB.trans (mul_le_mul_of_nonneg_right (show B ≤ C from le_add_of_nonneg_left zero_le_one) ps.le)
  have cap' := bound.trans (mul_le_mul_of_nonneg_right (show 1 ≤ C from le_add_of_nonneg_right pB.le) ps.le)
  have one : C*s ≤ 1 := by rw [mul_comm]; exact ((lt_div_iff₀ pc).mp s₂).le
  have out := capped hj he hm (syn'.trans one) (cap'.trans one) hs hw (fun _ hx => flux hj hm hs hx)
  rw [show headroom j 1 = ceiling j by unfold headroom; ring] at out
  have mob (z : Species) (hz : z ∈ S) : j 8*mobile z ≤ A*s :=
    scaled_mass ps hj hm hs hz pb pg pd pf hf hd hg hb out syn' cap'
      (by unfold A; rw [mul_div_cancel₀ _ pb.ne'])
  refine ⟨fun z hz => (mob z hz).trans (by rw [mul_comm]; exact ((lt_div_iff₀ pa).mp s₃).le),
    fun z hz => (mul_le_mul_of_nonneg_left (out z hz) (hj 8).le).trans scale.le,?_⟩
  intro M bd x hx y hy
  refine sensor_swing hj hm hs hx hy bd pb pg pd pf hf hd hg hb out ?_ (pj.trans s₅.le) ?_
  · intro z hz
    have n := hs.nonneg z hz
    have l : z 0 ≤ mobile z := by unfold mobile; linarith only [n 1,n 2,n 7]
    exact ((mul_le_mul_of_nonneg_left l (hj 8).le).trans (mob z hz)).trans
      (by rw [mul_comm]; exact ((lt_div_iff₀ pa).mp s₄).le)
  unfold ε
  rw [mul_div_cancel₀ _ (by positivity : (b+g+d+f)*((b+g)+(2*(b+g+d)+f)) ≠ 0)]

#print axioms quiet
end
end GlobalEnvZ.Crossing.Net.SlowCore
