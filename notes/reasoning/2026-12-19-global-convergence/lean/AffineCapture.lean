import AffineCheck

namespace GlobalEnvZ.Priced
open Nine Set
noncomputable section

/-- The fourth and fifth coordinates here are w = c + r and c (zero-based).
The first three operators reset c to w, c to zero, and h to -w.
The last two are Euler steps with duration 1/40 at the capture endpoints. -/
def target (lo hi j : ℕ) (s : Bool) (x : Row) : Row :=
  let a := x 0
  let z := x 1
  let t := x 2
  let h := x 3
  let w := x 4
  let c := x 5
  let transfer := -(if j = 3 then (lo:ℤ) else (hi:ℤ))*(a+z+t+h+c)
  let binding := if s then 0 else 4*a
  match j with
  | 0 => ![2400*a,2400*z,2400*t,2400*h,2400*w,2400*w]
  | 1 => ![2400*a,2400*z,2400*t,2400*h,2400*w,0]
  | 2 => ![2400*(a+h+w),2400*z,2400*t,-2400*w,2400*w,2400*c]
  | _ => ![2280*a+600*z-binding+120*h,1740*z+120*a+300*t+30*c,
      2040*t+60*z,binding+2280*h,2400*w+60*h-30*c,2370*c+transfer]

namespace Data
variable (d : Data) (s : ℝ)

def verified (lo hi : ℕ) : Prop :=
  ∀ i, i < d.n → ∀ j, j < 5 → ∃ p,
    d.good i 2400 (target lo hi j false (d.v i)) (target lo hi j true (d.v i)) p = true

theorem preserve_pair (hp : d.priceOK = true) (hs : s ∈ Icc (0:ℝ) 1)
    (hb : Flow.Body (d.ball s)) {m : ℕ} (hm : 0 < m) (f : Bool → Row → Row)
    (hc : ∀ i, i < d.n → ∃ p, d.good i m (f false (d.v i)) (f true (d.v i)) p = true)
    (T : X →L[ℝ] X)
    (ht : ∀ v : Row, T (lift v) =
      (1-s) • ((m:ℝ)⁻¹ • lift (f false v)) +
      s • ((m:ℝ)⁻¹ • lift (f true v))) :
    ∀ x ∈ d.ball s, T x ∈ d.ball s := by
  have images : ∀ x ∈ d.corners s, T x ∈ d.ball s := by
    rintro _ ⟨⟨i,hi'⟩,rfl⟩
    obtain ⟨p,hw⟩ := hc i hi'
    have h := d.check s hp hs hb hm hw
      (smul_inv_smul₀ (by positivity : (m:ℝ) ≠ 0) _)
      (smul_inv_smul₀ (by positivity : (m:ℝ) ≠ 0) _)
    have pi := d.positive s hp hs hi'
    rw [← hb.compact.isClosed.closure_eq,← gauge_le_one_iff_mem_closure hb.cv hb.neighborhood]
    change gauge (d.ball s) (T (d.point s i)) ≤ 1
    rw [point,map_smul,ht,gauge_smul_of_nonneg (inv_pos.mpr pi).le,smul_eq_mul,
      inv_mul_le_iff₀ pi,mul_one]
    exact h
  suffices d.ball s ⊆ T ⁻¹' d.ball s from fun _ hx => this hx
  apply convexHull_min
  · intro y hy
    rcases hy with h|h
    · exact images _ h
    · have h' := d.neg_mem s (images (-y) h)
      rw [map_neg,neg_neg] at h'
      exact h'
  · exact hb.cv.linear_preimage T.toLinearMap

theorem preserve (hp : d.priceOK = true) (hs : s ∈ Icc (0:ℝ) 1)
    (hb : Flow.Body (d.ball s)) {lo hi : ℕ} (hc : d.verified lo hi)
    (j : ℕ) (hj : j < 5) (T : X →L[ℝ] X)
    (ht : ∀ v : Row, T (lift v) =
      (1-s) • ((2400:ℝ)⁻¹ • lift (target lo hi j false v)) +
      s • ((2400:ℝ)⁻¹ • lift (target lo hi j true v))) :
    ∀ x ∈ d.ball s, T x ∈ d.ball s := by
  exact d.preserve_pair s hp hs hb (m := 2400) (by norm_num) (target lo hi j)
    (fun i hi' => hc i hi' j hj) T ht

#print axioms preserve
end Data
end
end GlobalEnvZ.Priced
