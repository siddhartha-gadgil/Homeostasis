import DeliverySlow

namespace GlobalEnvZ.Priced.Delivery
open Nine Flow Set Filter Topology
noncomputable section

def adjust (r : ℝ) : X →L[ℝ] X :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => vec (x 0) (x 1) (x 2) (x 3) (x 4) (r*x 5)
    map_add' := by intro x y; ext i; fin_cases i <;> simp [vec,mul_add]
    map_smul' := by intro c x; ext i; fin_cases i <;> simp [vec]; ring }

theorem adjust_apply (r : ℝ) (x : X) :
    adjust r x = vec (x 0) (x 1) (x 2) (x 3) (x 4) (r*x 5) := rfl

variable {S : Set X} {L G J I : ℝ}

theorem pull_body (h : Body S) (hg : 0 < G) : Body (adjust G⁻¹ ⁻¹' S) := by
  refine ⟨h.cv.linear_preimage (adjust G⁻¹).toLinearMap,?_,?_⟩
  · have t := (adjust G⁻¹).continuous.tendsto 0
    rw [map_zero] at t
    exact t h.neighborhood
  · have eq : adjust G⁻¹ ⁻¹' S = adjust G '' S := by
      ext x
      constructor
      · intro hx
        refine ⟨_,hx,?_⟩
        ext i
        fin_cases i <;> simp [adjust_apply,vec,hg.ne']
      · rintro ⟨y,hy,rfl⟩
        change adjust G⁻¹ (adjust G y) ∈ S
        convert hy using 1
        ext i
        fin_cases i <;> simp [adjust_apply,vec,hg.ne']
    rw [eq]
    exact h.compact.image (adjust G).continuous

theorem pull {T : X →L[ℝ] X} {f g : X → X} (h : Safe S f)
    (he : ∀ x, T (g x) = f (T x)) : Safe (T ⁻¹' S) g := by
  obtain ⟨e,pe,step⟩ := h
  refine ⟨e,pe,fun x hx => ?_⟩
  change T _ ∈ S
  rw [map_add,map_smul,he]
  exact step _ hx

structure Control (L J G I : ℝ) where
  ball : Set X
  body : Body ball
  h : Safe ball H
  q : Safe ball Q
  base : Safe ball (drift (min L 1) J G I)
  excess : 1 < L → Safe ball D

def fromSlow (hL : 0 ≤ L) (hg : 0 ≤ G) (hj : 1 ≤ J) (hi : 0 ≤ I)
    (test : (G-1)*(J-1) ≤ I) : Control L J G I := by
  have hl : min L 1 ∈ Icc (0:ℝ) 1 := ⟨le_min hL zero_le_one,min_le_right _ _⟩
  by_cases hu : G ≤ 1
  · let p := slow hl ⟨hg,hu⟩
    exact ⟨_,p.body,p.h,p.q,p.safe hj hi,fun _ => p.d⟩
  let p := slow hl ⟨zero_le_one,le_rfl⟩
  have gp : 0 < G := by linarith
  have h1 : 1 ≤ G := by linarith
  have h2 : 1 ≤ G*J := one_le_mul_of_one_le_of_one_le h1 hj
  have h3 : 0 ≤ I-(G-1)*(J-1) := sub_nonneg.mpr test
  refine ⟨_,pull_body p.body gp,pull p.h ?_,?_,pull (p.safe h2 h3) ?_,fun _ => pull p.d ?_⟩
  · intro x; ext i; fin_cases i <;> simp [adjust_apply,H,vec]
  · have r : 0 ≤ 1-G⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ h1)
    apply pull (Safe.add p.body.cv (p.q.scale (inv_pos.mpr gp).le) (p.u.scale r))
    intro x
    ext i
    fin_cases i <;> simp [adjust_apply,Q,U,vec]
    ring
  · intro x
    ext i
    fin_cases i <;> simp [adjust_apply,drift,B,Z,P,U,vec,-mul_eq_zero] <;>
      field_simp
    ring
  · intro x; ext i; fin_cases i <;> simp [adjust_apply,D,vec]
    ring

#print axioms fromSlow
end
end GlobalEnvZ.Priced.Delivery
