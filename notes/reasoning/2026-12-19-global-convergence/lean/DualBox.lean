import DualStep
namespace GlobalEnvZ.Priced.Dual
open Nine Flow Set Delivery
noncomputable section
variable {S : Set X} {J G I a b : ℝ}

theorem blend (hs : Body S) {v w : X → X} (x : ℝ) (hx : x ∈ Icc a b)
    (ha : Safe S (v+a • w)) (hb : Safe S (v+b • w)) : Safe S (v+x • w) := by
  obtain ⟨u,t,hu,ht,e,h⟩ := (segment_eq_Icc (hx.1.trans hx.2)).symm ▸ hx
  rw [smul_eq_mul,smul_eq_mul] at h
  convert Safe.add hs.cv (ha.scale hu) (hb.scale ht) using 1
  rw [smul_add,smul_add,smul_smul,smul_smul,add_add_add_comm,← add_smul,← add_smul,e,h,one_smul]

abbrev corner (p : Delivery.Family) (j g : ℕ) :=
  Valid p.data ⟨8,j,g,0,0,0,0⟩

theorem point (p : Delivery.Family) {j g : ℕ} (c : corner p j g) :
    Safe (ball p) (B 1 + ((j:ℝ)/8) • Z + ((g:ℝ)/8) • P) := by
  convert (safe p c).scale (by norm_num : (0:ℝ) ≤ 1/8) using 1
  norm_num [field]
  module

def box (p : Delivery.Family) (j k g f : ℕ)
    (hj : J ∈ Icc ((j:ℝ)/8) ((k:ℝ)/8)) (hg : G ∈ Icc ((g:ℝ)/8) ((f:ℝ)/8))
    (hi : 0 ≤ I)
    (h : Valid p.data ⟨0,0,0,0,0,800,0⟩)
    (q : Valid p.data ⟨0,0,0,0,800,0,0⟩)
    (u : Valid p.data ⟨0,0,0,800,0,0,0⟩)
    (a : corner p j g) (b : corner p j f) (c : corner p k g) (d : corner p k f) :
    Control 1 J G I := by
  have bh := full p
  refine ⟨_,bh,?_,?_,?_,fun e => absurd e (lt_irrefl _)⟩
  · convert (safe p h).scale (by norm_num : (0:ℝ) ≤ 1/800) using 1
    norm_num [field]
    module
  · convert (safe p q).scale (by norm_num : (0:ℝ) ≤ 1/800) using 1
    norm_num [field]
    module
  · have su : Safe (ball p) U := by
      convert (safe p u).scale (by norm_num : (0:ℝ) ≤ 1/800) using 1
      norm_num [field]
      module
    have left := blend bh G hg (point p a) (point p b)
    have right := blend bh G hg (point p c) (point p d)
    rw [add_right_comm] at left right
    rw [min_self,drift,add_right_comm (B 1)]
    exact Safe.add bh.cv (blend bh J hj left right) (su.scale hi)

#print axioms box
end
end GlobalEnvZ.Priced.Dual
