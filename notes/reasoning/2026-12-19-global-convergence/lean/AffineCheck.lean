import AffineTerms

namespace GlobalEnvZ.Priced
open Nine Set
noncomputable section

/-- The two decompositions use the same positive denominator. -/
structure Proof where
  den : ℕ
  left : Terms
  right : Terms

theorem interpolate {s a b c d u v : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (ha : a ≤ u) (hd : d ≤ v) (h : b+c ≤ u+v) :
    mix s (mix s a b) (mix s c d) ≤ mix s u v := by
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg (1-s)),
    mul_le_mul_of_nonneg_left hd (sq_nonneg s),
    mul_le_mul_of_nonneg_left h (mul_nonneg (sub_nonneg.mpr hs.2) hs.1)]

namespace Data
variable (d : Data) (s : ℝ)

def rowOK (a m : ℕ) (y : Row) (w : Terms) : Bool :=
  d.valid w && (List.finRange 6).all fun j => (m:ℤ)*d.total w j == (a:ℤ)*y j

def good (i m : ℕ) (x y : Row) (p : Proof) : Bool :=
  0 < p.den && d.rowOK p.den m x p.left && d.rowOK p.den m y p.right &&
    d.bill false p.left ≤ (p.den:ℤ)*d.price false i &&
    d.bill true p.right ≤ (p.den:ℤ)*d.price true i &&
    d.bill true p.left + d.bill false p.right ≤ (p.den:ℤ)*(d.price false i+d.price true i)

theorem row_estimate (hp : d.priceOK = true) (hs : s ∈ Icc (0:ℝ) 1)
    (hb : Flow.Body (d.ball s)) {a m : ℕ} {y : Row} {w : Terms} {x : X}
    (hm : 0 < m) (hw : d.rowOK a m y w = true) (hx : (m:ℝ) • x = lift y) :
    (a:ℝ)*gauge (d.ball s) x ≤ mix s (d.bill false w) (d.bill true w) := by
  simp only [rowOK,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at hw
  have he : lift (d.total w) = (a:ℝ) • x := by
    ext j
    have e : (m:ℝ)*lift (d.total w) j = (a:ℝ)*lift y j := by
      unfold lift
      exact_mod_cast hw.2 j (by simp)
    rw [← hx,Pi.smul_apply,smul_eq_mul,mul_left_comm] at e
    exact mul_left_cancel₀ (by positivity : (m:ℝ) ≠ 0) e
  have h := d.estimate s hp hs hb hw.1
  rw [he,gauge_smul_of_nonneg (Nat.cast_nonneg _)] at h
  exact h

theorem check (hp : d.priceOK = true) (hs : s ∈ Icc (0:ℝ) 1)
    (hb : Flow.Body (d.ball s)) {i m : ℕ} {x y : Row} {p : Proof} {u v : X}
    (hm : 0 < m) (hw : d.good i m x y p = true) (hu : (m:ℝ) • u = lift x)
    (hv : (m:ℝ) • v = lift y) :
    gauge (d.ball s) ((1-s) • u+s • v) ≤ d.cost s i := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨⟨ha,hl⟩,hr⟩,h₁⟩,h₂⟩,h₃⟩ := hw
  have pl := d.row_estimate s hp hs hb hm hl hu
  have pr := d.row_estimate s hp hs hb hm hr hv
  have he := interpolate hs
    (show (d.bill false p.left:ℝ) ≤ (p.den:ℝ)*(d.price false i:ℝ) by exact_mod_cast h₁)
    (show (d.bill true p.right:ℝ) ≤ (p.den:ℝ)*(d.price true i:ℝ) by exact_mod_cast h₂)
    (show (d.bill true p.left:ℝ)+(d.bill false p.right:ℝ) ≤
      (p.den:ℝ)*d.price false i+(p.den:ℝ)*d.price true i by
      rw [← mul_add]; exact_mod_cast h₃)
  apply le_trans (gauge_add_le hb.cv hb.absorbs _ _)
  rw [gauge_smul_of_nonneg (sub_nonneg.mpr hs.2),gauge_smul_of_nonneg hs.1,smul_eq_mul,smul_eq_mul]
  apply le_of_mul_le_mul_left _ (by exact_mod_cast ha : 0 < (p.den:ℝ))
  unfold cost mix
  unfold mix at he pl pr
  linarith only [he,mul_le_mul_of_nonneg_left pl (sub_nonneg.mpr hs.2),
    mul_le_mul_of_nonneg_left pr hs.1]

#print axioms check
end Data
end
end GlobalEnvZ.Priced
