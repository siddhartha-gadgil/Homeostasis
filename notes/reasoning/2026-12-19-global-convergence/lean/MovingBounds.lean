import MovingHull

namespace GlobalEnvZ.Priced.Moving
open Nine Flow Set
noncomputable section

def Below (x y : X) := (∀ k : Fin 6, k ≠ 5 → x k = y k) ∧ x 5 ≤ y 5

theorem sandwich {S : Set X} (cv : Convex ℝ S) {x y z : X} (hx : x ∈ S) (hz : z ∈ S)
    (a : Below x y) (b : Below y z) : y ∈ S := by
  rcases a.2.eq_or_lt with he|he
  · have eq : x = y := by
      ext i
      by_cases hi : i = 5
      · simpa [hi] using he
      exact a.1 i hi
    rwa [← eq]
  have hp := sub_pos.mpr (he.trans_le b.2)
  let t := (y 5-x 5)/(z 5-x 5)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr he.le) hp.le
  have hu : t ≤ 1 := (div_le_one hp).mpr (by linarith [b.2])
  convert cv hx hz (sub_nonneg.mpr hu) ht (by ring) using 1
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases hi : i = 5
  · subst i
    linarith only [show t*(z 5-x 5) = y 5-x 5 from div_mul_cancel₀ _ hp.ne']
  rw [a.1 i hi,← b.1 i hi]
  ring

namespace Frame
variable (p : Frame) {s : ℝ} {w : Terms}

theorem fixed_sum (c : p.certified) (hw : (p.data false).valid w = true)
    (k : Fin 6) (hk : k ≠ 5) :
    (p.data false).total w k = (p.data true).total w k := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨i,n⟩ := a
    simp only [Data.valid,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hw
    simp only [Data.total,ih hw.2]
    exact congrArg (fun z => n*z+(p.data true).total w k) (p.same (c i hw.1).1 k (.inl hk))

def goal (s : ℝ) (i j : ℕ) :=
  (100:ℝ)⁻¹ • blend s (lift (p.image i j false)) (lift (p.image i j true))

def candidate (s : ℝ) (v : Proof) :=
  (v.den:ℝ)⁻¹ • blend s (p.sum s v.left) (p.sum s v.right)

theorem side_estimate (hc : p.certified) (hb : Body (p.ball s)) (hs : s ∈ Icc (0:ℝ) 1)
    {i j : ℕ} {low : Bool} {v : Proof} (h : p.side i j low v = true) :
    p.candidate s v ∈ p.ball s ∧
    (if low then Below (p.candidate s v) (p.goal s i j)
            else Below (p.goal s i j) (p.candidate s v)) := by
  simp only [side,reach,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨hd,⟨⟨vl,bl⟩,hl⟩⟩,⟨⟨vr,br⟩,hr⟩⟩,cross⟩ := h
  have pd : 0 < (v.den:ℝ) := by exact_mod_cast hd
  have vr' : (p.data false).valid v.right = true := vr
  have bills (w : Terms) : (p.data false).bill false w = (p.data true).bill false w := by
    induction w with
    | nil => rfl
    | cons a w ih => simp only [Data.bill,ih]; rfl
  rw [← bills] at br
  have inside {w : Terms} (hw : (p.data false).valid w = true)
      (cost : (p.data false).bill false w ≤ v.den) :
      (v.den:ℝ)⁻¹ • p.sum s w ∈ p.ball s := by
    rw [← hb.compact.isClosed.closure_eq,← gauge_le_one_iff_mem_closure hb.cv hb.neighborhood,
      gauge_smul_of_nonneg (inv_pos.mpr pd).le,smul_eq_mul,inv_mul_le_iff₀ pd,mul_one]
    exact (p.estimate s hb hw).trans (by exact_mod_cast cost)
  constructor
  · convert hb.cv (inside vl bl) (inside vr' br) (sub_nonneg.mpr hs.2) hs.1 (by ring) using 1
    unfold candidate blend
    module
  have cancel (k : Fin 6) :
      lift ((p.data false).total v.left) k + lift ((p.data true).total v.right) k =
      lift ((p.data true).total v.left) k + lift ((p.data false).total v.right) k := by
    unfold lift
    by_cases hk : k = 5
    · subst k; exact_mod_cast cross
    rw [p.fixed_sum hc vl k hk,p.fixed_sum hc vr' k hk]
  have eq (k : Fin 6) :
      (v.den:ℝ)*p.candidate s v k =
      (1-s)*lift ((p.data false).total v.left) k + s*lift ((p.data true).total v.right) k := by
    simp only [candidate,blend,sum,Pi.smul_apply,Pi.add_apply,smul_eq_mul,mul_inv_cancel_left₀ pd.ne']
    linarith only [congrArg (fun u => (s-s^2)*u) (cancel k)]
  have coord (k : Fin 6) (hk : k ≠ 5) : p.candidate s v k = p.goal s i j k := by
    have l := hl k (by simp)
    have r := hr k (by simp)
    simp [hk] at l r
    have l' : 100*lift ((p.data false).total v.left) k = (v.den:ℝ)*lift (p.image i j false) k := by
      unfold lift; exact_mod_cast l
    have r' : 100*lift ((p.data true).total v.right) k = (v.den:ℝ)*lift (p.image i j true) k := by
      unfold lift; exact_mod_cast r
    apply mul_left_cancel₀ pd.ne'
    rw [eq]
    simp only [goal,blend,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    linarith only [congrArg (fun u => (1-s)*u) l',congrArg (fun u => s*u) r']
  specialize hl 5 (by simp)
  specialize hr 5 (by simp)
  cases low <;> simp at hl hr ⊢
  · refine ⟨fun k hk => (coord k hk).symm,?_⟩
    apply le_of_mul_le_mul_left _ pd
    rw [eq]
    simp only [goal,blend,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    have a : (v.den:ℝ)*lift (p.image i j false) 5 ≤ 100*lift ((p.data false).total v.left) 5 := by
      unfold lift; exact_mod_cast hl
    have b : (v.den:ℝ)*lift (p.image i j true) 5 ≤ 100*lift ((p.data true).total v.right) 5 := by
      unfold lift; exact_mod_cast hr
    linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hs.2),mul_le_mul_of_nonneg_left b hs.1]
  · refine ⟨coord,?_⟩
    apply le_of_mul_le_mul_left _ pd
    rw [eq]
    simp only [goal,blend,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    have a : 100*lift ((p.data false).total v.left) 5 ≤ (v.den:ℝ)*lift (p.image i j false) 5 := by
      unfold lift; exact_mod_cast hl
    have b : 100*lift ((p.data true).total v.right) 5 ≤ (v.den:ℝ)*lift (p.image i j true) 5 := by
      unfold lift; exact_mod_cast hr
    linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hs.2),mul_le_mul_of_nonneg_left b hs.1]

theorem contains (hc : p.certified) (hb : Body (p.ball s)) (hs : s ∈ Icc (0:ℝ) 1)
    {i j : ℕ} (h : p.rows i j) : p.goal s i j ∈ p.ball s := by
  obtain ⟨a,b,ha,hb'⟩ := h
  obtain ⟨left,le⟩ := p.side_estimate hc hb hs ha
  obtain ⟨right,ge⟩ := p.side_estimate hc hb hs hb'
  exact sandwich hb.cv left right le ge

#print axioms contains
end Frame
end
end GlobalEnvZ.Priced.Moving
