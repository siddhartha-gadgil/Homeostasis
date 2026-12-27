import RadiiFive
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d : ℝ} {x p : Species} {S : Set Species}

abbrev Five := {i : Fin 6 // i ≠ 4}

theorem five_gap (hk : ∀ i, 0 < k i) (r : Rates) (u : Six)
    {X s t : ℝ} (ps : 0 < s) (pt : 0 < t)
    (xs : |X| ≤ t) (hs : |u 4-u 5| < s)
    (cost : k 2*t+k 10*s ≤ m*s)
    (i j : Five) (mx : ∀ a b : Five, u a-u b ≤ s) (eq : u i-u j = s) :
    flow k r u X i-flow k r u X j < m*s := by
  have side (a : Five) (d : ℝ) (top : ∀ b : Five, d*(u b-u a) ≤ 0)
      (h : d*(u 4-u 5) < s) (x : -(d*X) ≤ t) :
      (a.val = 5 → d*flow k r u X a < k 10*s) ∧
      (a.val ≠ 5 → d*flow k r u X a ≤ k 2*t) ∧
      (a.val ≠ 5 → a.val ≠ 0 → d*flow k r u X a ≤ 0) := by
    have e0 := top ⟨0,by simp⟩
    have e1 := top ⟨1,by simp⟩
    have e2 := top ⟨2,by simp⟩
    have e3 := top ⟨3,by simp⟩
    have e5 := top ⟨5,by simp⟩
    obtain ⟨_,g,v,l,_⟩ := r.positive
    have z := mul_pos (hk 2) pt
    rcases a with ⟨a,ha⟩
    fin_cases a <;> simp [flow] at e0 e1 e2 e3 e5 ha ⊢
    · linarith only [mul_le_mul_of_nonneg_left e3 (hk 2).le,
        mul_le_mul_of_nonneg_left e1 (hk 3).le,mul_le_mul_of_nonneg_left x (hk 2).le]
    · constructor <;> linarith only [z,mul_le_mul_of_nonneg_left e0 (hk 4).le]
    · constructor <;> linarith only [z,mul_le_mul_of_nonneg_left e1 g,
        mul_le_mul_of_nonneg_left e5 v,mul_le_mul_of_nonneg_left e3 l]
    · constructor <;> linarith only [z,mul_le_mul_of_nonneg_left e2 (hk 7).le]
    · linarith only [mul_lt_mul_of_pos_left h (hk 10)]
  obtain ⟨xl,xu⟩ := abs_le.mp xs
  obtain ⟨hl,hu⟩ := abs_lt.mp hs
  obtain ⟨a,b,c⟩ := side i 1 (fun q => by linarith only [eq,mx q j]) (by linarith) (by linarith)
  obtain ⟨d,e,f⟩ := side j (-1) (fun q => by linarith only [eq,mx i q]) (by linarith) (by linarith)
  have ne : i.val ≠ j.val := by intro q; rw [q,sub_self] at eq; linarith
  by_cases l : i.val = 5
  · linarith only [a l,e (by exact fun v => ne (l.trans v.symm)),cost]
  by_cases n : j.val = 5
  · linarith only [d n,b l,cost]
  have o := mul_pos (hk 10) ps
  by_cases q : i.val = 0
  · linarith only [b l,f n (by exact fun v => ne (q.trans v.symm)),cost,o]
  linarith only [c l q,e n,cost,o]

#print axioms five_gap
end
end GlobalEnvZ.Width.Radii
