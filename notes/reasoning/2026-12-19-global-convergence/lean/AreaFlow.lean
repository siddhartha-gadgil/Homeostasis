import AreaWedge
namespace GlobalEnvZ.Area
open Nine Flow Set Priced.Delivery
noncomputable section

def Controls (S : Set Space) (f : X → X) :=
  ∃ g : Space → Space, Safe S g ∧ (∀ (c : ℝ) x, g (c • x) = c • g x) ∧
    ∀ x y, g (wedge x y) = changes f x y

variable {S : Set Space} {f g : X → X} {a b : ℝ}

theorem Controls.scale (hf : Controls S f) (ha : 0 ≤ a) : Controls S (a • f) := by
  obtain ⟨u,h,hc,he⟩ := hf
  refine ⟨a • u,h.scale ha,?_,?_⟩
  · intro c x
    rw [Pi.smul_apply,hc,smul_comm,Pi.smul_apply]
  · intro x y
    rw [Pi.smul_apply,he,Area.scale]

theorem Controls.add (hf : Controls S f) (hg : Controls S g) (hb : Body S) :
    Controls S (f+g) := by
  obtain ⟨u,h,hc,he⟩ := hf
  obtain ⟨v,k,kc,ke⟩ := hg
  refine ⟨u+v,Safe.add hb.cv h k,?_,?_⟩
  · intro c x
    rw [Pi.add_apply,hc,kc,Pi.add_apply,smul_add]
  · intro x y
    rw [Pi.add_apply,he,ke,Area.add]

theorem Data.control (d : Data) (j : ℕ) (hj : j < 8) (h : d.Verified (image j)) :
    Controls d.ball (mode j) :=
  ⟨act j,d.safe h (transpose j hj),homogeneous j hj,exterior j hj⟩

theorem base (hb : Body S) (h : ∀ j, j < 8 → Controls S (mode j))
    {L J : ℝ} (hl : L ∈ Icc (0:ℝ) 2) (hj : J ∈ Icc (0:ℝ) (1/20)) :
    Controls S (B L + J • Z) := by
  have e : B L = (1-L/2) • B 0 + (L/2) • B 2 := by
    funext x
    ext i
    fin_cases i <;> simp [B,vec] <;> ring!
  have z : 0 ≤ 1/20-J := sub_nonneg.mpr hj.2
  have u := ((h 4 (by norm_num)).scale z).add ((h 5 (by norm_num)).scale hj.1) hb
  have v := ((h 6 (by norm_num)).scale z).add ((h 7 (by norm_num)).scale hj.1) hb
  have s : 0 ≤ 1-L/2 := by linarith only [hl.2]
  convert (u.scale s).add (v.scale (div_nonneg hl.1 (by norm_num : (0:ℝ) ≤ 2))) hb using 1
  rw [e]
  simp only [mode]
  module

theorem wedge_deriv {x y : ℝ → X} {t m : ℝ}
    (hx : HasDerivAt x (f (x t) - m • x t) t)
    (hy : HasDerivAt y (f (y t) - m • y t) t) :
    HasDerivAt (fun s => wedge (x s) (y s))
      (changes f (x t) (y t) - (2*m) • wedge (x t) (y t)) t := by
  rw [hasDerivAt_pi] at hx hy ⊢
  intro i
  convert ((hx (left i)).mul (hy (right i))).sub ((hx (right i)).mul (hy (left i))) using 1
  · rfl
  simp [wedge,changes]
  ring

theorem decay (hb : Body S) {F : ℝ → X → X} {x y : ℝ → X} {m : ℝ}
    (hab : a ≤ b) (hc : ∀ t ∈ Icc a b, Controls S (F t))
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (F t (x t) - m • x t) t)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (F t (y t) - m • y t) t) :
    Real.exp (2*m*b) * gauge S (wedge (x b) (y b)) ≤
      Real.exp (2*m*a) * gauge S (wedge (x a) (y a)) := by
  let p := fun t => Real.exp (2*m*t) • wedge (x t) (y t)
  have hp (t) (ht : t ∈ Icc a b) : ∃ v : Space → Space,
      Safe S v ∧ (∀ (c : ℝ) z, v (c • z) = c • v z) ∧ HasDerivAt p (v (p t)) t := by
    obtain ⟨v,hv,hh,he⟩ := hc t ht
    refine ⟨v,hv,hh,?_⟩
    have hd : HasDerivAt (fun s => Real.exp (2*m*s)) (Real.exp (2*m*t)*(2*m)) t := by
      simpa using ((hasDerivAt_id' t).const_mul (2*m)).exp
    have step := hd.smul (wedge_deriv (hx t ht) (hy t ht))
    rw [← he,smul_sub,mul_smul (Real.exp _) (2*m),sub_add_cancel,← hh] at step
    exact step
  have c : ContinuousOn p (Icc a b) := by
    intro t ht
    obtain ⟨_,_,_,h⟩ := hp t ht
    exact h.continuousAt.continuousWithinAt
  have e := nonincrease hb hab c (by
    intro t ht
    obtain ⟨v,hv,hh,hd⟩ := hp t (Ico_subset_Icc_self ht)
    exact ⟨v,hv,hh,hd.hasDerivWithinAt⟩)
  simpa only [p,gauge_smul_of_nonneg (Real.exp_pos _).le,smul_eq_mul] using e

#print axioms decay
end
end GlobalEnvZ.Area
