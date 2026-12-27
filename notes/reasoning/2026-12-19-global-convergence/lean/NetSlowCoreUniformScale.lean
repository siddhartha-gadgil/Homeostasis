import NetSlowCoreSigns
import LeanTheory.Design.EnvZFilterScaling
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace SlowCore

open Critical AllCapture
open Critical.Cut
variable {b g d f w q t H C D Q T h lo hi : ℝ}
variable {B V β : ℝ}
variable {A K : ℝ}

set_option maxHeartbeats 1900000 in
theorem uniform_scale (hk : ∀ i, 0 < k i) (phi : 0 < hi) :
    ∃ A C H : ℝ, 0 < A ∧ 0 < C ∧ 0 < H ∧
      ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 ≤ m → j 8*E ≤ hi → m+j 7 ≤ 1/hi →
      poolSize k hi*max m (j 5*E) ≤ j 7 →
      ∀ S, Core j m E R S → (m = 0 → ∀ z ∈ S, 0 < Critical.W j z) →
      ∀ x ∈ S, Scale j m A C H x := by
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
  let C := (b+g+d+f)*(b+g)/b
  have pc : 0 < C := by unfold C; positivity
  let P := poolSize k hi
  have pp : 0 < P := (growth_pools hk phi).1
  let B := hi+1/P
  have pb' : 0 < B := by unfold B; positivity
  refine ⟨C*(B+1)*hi,B,k 8*ceiling k+hi,by positivity,pb',by positivity,?_⟩
  intro j hj eq E R m he hm cap slow bd S hs hw x hx
  have e0 : j 0 = k 0 := congrFun eq 0
  have e1 : j 1 = k 1 := congrFun eq 1
  have e2 : j 2 = k 2 := congrFun eq 2
  have e3 : j 3 = k 3 := congrFun eq 3
  have e4 : j 4 = k 4 := congrFun eq 4
  have e9 : j 9 = k 9 := congrFun eq 9
  have e10 : j 10 = k 10 := congrFun eq 10
  have scale : j 8*ceiling j = k 8*ceiling k := by
    rw [← scaled_ceiling hj,eq,scaled_ceiling hk]
  have ph := add_pos_of_nonneg_of_pos hm (hj 7)
  have supply : j 8*E*(m+j 7) ≤ 1 :=
    (mul_le_mul_of_nonneg_right cap ph.le).trans (by rw [mul_comm]; exact (le_div_iff₀ phi).mp slow)
  have le : j 7 ≤ m+j 7 := by linarith only [hm]
  have p := mul_pos (hj 8) he
  have ml : j 8*(m*E) ≤ 1 := by
    linarith only [supply,mul_le_mul_of_nonneg_left (show m ≤ m+j 7 by linarith only [hj 7]) p.le]
  have jl : j 8*capacity j E R ≤ 1 := by
    have u : capacity j E R ≤ j 7*E :=
      (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (hj 7).le)
    linarith only [supply,mul_le_mul_of_nonneg_left le p.le,mul_le_mul_of_nonneg_left u (hj 8).le]
  have out := capped hj he hm ml jl hs hw (fun _ hx => flux hj hm hs hx)
  rw [show headroom j 1 = ceiling j by unfold headroom; ring] at out
  have mob : mobile x ≤ C*(m+j 7)*E := by
    refine mobile_upper hj hm he hs hx rfl pb pg pd pf ?_ ?_ ?_ ?_
      (by unfold C; exact le_of_eq (mul_div_cancel₀ _ pb.ne').symm) out
    · rw [e9,e10]; unfold f; field_simp
    · rw [e0,scale]; unfold d; field_simp
    · rw [e2,e1]; unfold g; field_simp
    · rw [e4,e3]; unfold b; field_simp
  have mB : m ≤ B*j 7 := by
    have u : m ≤ 1/P*j 7 := by
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ pp,mul_comm]
      exact (mul_le_mul_of_nonneg_left (le_max_left m (j 5*E)) pp.le).trans bd
    unfold B
    linarith only [u,mul_pos phi (hj 7)]
  have n := hs.nonneg x hx
  have a : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun (hs.totals x hx) 0
  have c : x 5 ≤ E := by linarith only [a,n 0,n 1,n 2,n 3,n 7]
  have h : x 7 ≤ E := by linarith only [a,n 0,n 1,n 2,n 3,n 5]
  refine ⟨?_,?_,?_,mB⟩
  · linarith only [mul_le_mul_of_nonneg_left mob (hj 8).le,
      mul_le_mul_of_nonneg_left cap (mul_pos pc ph).le,
      mul_le_mul_of_nonneg_left mB (mul_pos pc phi).le]
  · unfold Cut.total
    linarith only [scale,cap,mul_le_mul_of_nonneg_left (out x hx) (hj 8).le,
      mul_le_mul_of_nonneg_left h (hj 8).le]
  exact ((mul_le_mul_of_nonneg_left c (hj 8).le).trans cap).trans
    (le_add_of_nonneg_right (by positivity))

#print axioms uniform_scale
end SlowCore
end
end GlobalEnvZ.Crossing.Net
