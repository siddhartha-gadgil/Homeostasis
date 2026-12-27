import FaceStep
import DualBox
namespace GlobalEnvZ.Priced.Face
open Nine Flow Set Moving Delivery
noncomputable section

structure Core (L J G : ℝ) where
  ball : Set X
  body : Body ball
  h : Safe ball H
  q : Safe ball Q
  u : Safe ball U
  base : Safe ball (B L + J • Z + G • P)

variable {s L J G : ℝ} {p : Frame}

theorem full (p : Frame) (s : ℝ)
    (hn : p.fixed ≤ p.n) (hp : 0 < p.fixed)
    (ha : ∀ i : Fin 6, ∃ a w, p.base.axis i a w = true)
    (same : (List.range p.fixed).all (fun i => (List.finRange 6).all
      (fun j => p.start i j == p.finish i j)) = true) : Body (p.ball s) := by
  apply p.body_of_fixed s _ hn hp ha
  intro i hi
  ext j
  exact beq_iff_eq.mp (List.all_eq_true.mp
    (List.all_eq_true.mp same i (List.mem_range.mpr hi)) j (by simp))

def corner (n : ℕ) (p : Frame) (j g l : ℕ) :=
  Valid p ⟨n,j,g,n,0,0,0⟩ ⟨n,j,g,l,0,0,0⟩

theorem point {n : ℕ} (hn : n = 400 ∨ n = 800) {j g l : ℕ} (hb : Body (p.ball s)) (hs : s ∈ Icc (0:ℝ) 1)
    (eq : L = 1-s+s*((l:ℝ)/n)) (h : corner n p j g l) :
    Safe (Dual.polar (p.ball s)) (B L + ((j:ℝ)/n) • Z + ((g:ℝ)/n) • P) := by
  have e : B L = B 0 + L • bind := by
    funext x
    ext i
    fin_cases i <;> simp [B,bind,vec] <;> ring
  rcases hn with rfl|rfl
  · convert (safe hb hs h).scale (by norm_num : (0:ℝ) ≤ 1/400) using 1
    rw [e,eq]
    norm_num [field]
    module
  · convert (safe hb hs h).scale (by norm_num : (0:ℝ) ≤ 1/800) using 1
    rw [e,eq]
    norm_num [field]
    module

def box (n : ℕ) (hn : n = 400 ∨ n = 800) (p : Frame) (j k g f l : ℕ) (hb : Body (p.ball s)) (hs : s ∈ Icc (0:ℝ) 1)
    (eq : L = 1-s+s*((l:ℝ)/n))
    (hj : J ∈ Icc ((j:ℝ)/n) ((k:ℝ)/n)) (hg : G ∈ Icc ((g:ℝ)/n) ((f:ℝ)/n))
    (h : Valid p ⟨0,0,0,0,80000,0,0⟩ ⟨0,0,0,0,80000,0,0⟩)
    (q : Valid p ⟨0,0,0,0,0,80000,0⟩ ⟨0,0,0,0,0,80000,0⟩)
    (u : Valid p ⟨0,0,0,0,0,0,80000⟩ ⟨0,0,0,0,0,0,80000⟩)
    (a : corner n p j g l) (b : corner n p j f l) (c : corner n p k g l) (d : corner n p k f l) :
    Core L J G := by
  have bh := Dual.body hb
  refine ⟨_,bh,?_,?_,?_,?_⟩
  · convert (safe hb hs h).scale (by norm_num : (0:ℝ) ≤ 1/80000) using 1
    norm_num [field]
    module
  · convert (safe hb hs q).scale (by norm_num : (0:ℝ) ≤ 1/80000) using 1
    norm_num [field]
    module
  · convert (safe hb hs u).scale (by norm_num : (0:ℝ) ≤ 1/80000) using 1
    norm_num [field]
    module
  · have left := Dual.blend bh G hg (point hn hb hs eq a) (point hn hb hs eq b)
    have right := Dual.blend bh G hg (point hn hb hs eq c) (point hn hb hs eq d)
    rw [add_right_comm] at left right ⊢
    exact Dual.blend bh J hj left right

#print axioms box
end
end GlobalEnvZ.Priced.Face
