import Diameter
import AreaPeak
namespace GlobalEnvZ.Width
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
abbrev V := Fin 7 → ℝ

structure Budget where
  B : ℝ
  C : ℝ
  D : ℝ
  Q : ℝ
  K : ℝ
  d : ℝ
  m : ℝ
  b : 0 < B
  c : 0 < C
  dd : 0 ≤ D
  q : 0 < Q
  k : 0 < K
  first : Q ≤ m
  last : B + max d 0 ≤ m
  pair : max (B-C) 0 + max (d+Q) 0 ≤ m

structure Peak (w : Budget) (u : V) (a b : ℝ) : Prop where
  lo : ∀ i, 0 ≤ u i
  hi : ∀ i, u i ≤ 1
  top : ∃ i, u i = 1
  bot : ∃ i, u i = 0
  gap : a-b = w.m
  up : ∀ i : Fin 7, i ≠ 0 → i ≠ 6 → u i = 1 → a ≤ 0
  down : ∀ i : Fin 7, i ≠ 0 → i ≠ 6 → u i = 0 → 0 ≤ b
  f : u 0 = 1 → a = w.C*(u 3-1)+w.D*(u 1-1)-w.Q*(u 6-u 5)
  g : u 0 = 0 → b = w.C*u 3+w.D*u 1-w.Q*(u 6-u 5)
  r : u 6 = 1 → a = w.B*(u 3-u 0)+w.K*(u 4-1)+w.d*(1-u 5)
  s : u 6 = 0 → b = w.B*(u 3-u 0)+w.K*u 4-w.d*u 5

variable {w : Budget} {u : V} {a b : ℝ}
theorem Peak.flip (h : Peak w u a b) : Peak w (fun i => 1-u i) (-b) (-a) := by
  obtain ⟨i,hi⟩ := h.top
  obtain ⟨j,hj⟩ := h.bot
  refine ⟨fun i => sub_nonneg.mpr (h.hi i), fun i => sub_le_self _ (h.lo i),
    ⟨j,by simp [hj]⟩,⟨i,by simp [hi]⟩,by linarith [h.gap],?_,?_,?_,?_,?_,?_⟩
  · intro l x y z; exact neg_nonpos.mpr (h.down l x y (by linarith))
  · intro l x y z; exact neg_nonneg.mpr (h.up l x y (by linarith))
  · intro e; linarith only [h.g (by linarith)]
  · intro e; linarith only [h.f (by linarith)]
  · intro e; linarith only [h.s (by linarith)]
  · intro e; linarith only [h.r (by linarith)]

theorem Peak.upper (h : Peak w u a b) : a < w.m := by
  obtain ⟨i,hi⟩ := h.top
  by_cases x : i = 0
  · subst i
    rw [h.f hi]
    exact (firstRowStrict _ _ _ _ _ _ _ w.c w.dd w.q (h.hi 1) (h.hi 3)
      (h.hi 5) (h.lo 6) (fun e => h.f hi ▸ h.up 3 (by norm_num) (by norm_num) e)).trans_le w.first
  by_cases y : i = 6
  · subst i
    rw [h.r hi]
    exact (seventhRowStrict _ _ _ _ _ _ _ w.b w.k (h.lo 0) (h.hi 3)
      (h.hi 4) (h.lo 5) (h.hi 5)
      (fun e => h.r hi ▸ h.up 3 (by norm_num) (by norm_num) e)).trans_le w.last
  exact (h.up i x y hi).trans_lt (w.q.trans_le w.first)

theorem Peak.paired (h : Peak w u a b) (x : u 6 = 1) (y : u 0 = 0) : False := by
  have r := h.r x
  have g := h.g y
  rw [y,sub_zero] at r
  rw [x] at g
  have z := pairedRowsStrict _ _ _ _ _ _ _ _ _ _ _ w.k w.c w.dd w.q
    (h.lo 1) (h.lo 3) (h.hi 3) (h.hi 4) (h.lo 5) (h.hi 5) w.first w.pair
    (fun e => r ▸ h.up 4 (by norm_num) (by norm_num) e)
    (fun e => g ▸ h.down 3 (by norm_num) (by norm_num) e)
  linarith only [z,r,g,h.gap]

theorem Peak.impossible (h : Peak w u a b) : False := by
  have pos : 0 < a := by linarith only [h.flip.upper,h.gap]
  have neg : b < 0 := by linarith only [h.upper,h.gap]
  obtain ⟨i,hi⟩ := h.top
  obtain ⟨j,hj⟩ := h.bot
  have x : i = 0 ∨ i = 6 := or_iff_not_imp_left.mpr fun e =>
    Classical.byContradiction fun f => pos.not_ge (h.up i e f hi)
  have y : j = 0 ∨ j = 6 := or_iff_not_imp_left.mpr fun e =>
    Classical.byContradiction fun f => neg.not_ge (h.down j e f hj)
  rcases x with rfl|rfl <;> rcases y with rfl|rfl
  · linarith
  · exact h.flip.paired (by simp [hj]) (by simp [hi])
  · exact h.paired hi hj
  · linarith

end
end GlobalEnvZ.Width
