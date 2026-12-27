import RadiiFive
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d : ℝ} {x p : Species} {S : Set Species}

def blend (q l : ℝ) (u : Six) : Six := fun i =>
  if i = 0 then u 1 + l*(u 0-u 1) else if i = 4 then u 5 + q*(u 4-u 5) else u i

theorem blend_gap (hk : ∀ i, 0 < k i) (r : Rates) (u : Six)
    {X s t q l : ℝ} (ps : 0 < s) (pt : 0 < t) (xs : |X| < t)
    (pq : 0 < q) (uq : q ≤ 1) (rh : 0 < r.h)
    (pl : 0 < l) (kin : k 4 ≤ l*(k 3+k 4+k 2*(1-l)))
    (cancel : q*(r.n+k 10+r.h) = k 10)
    (cost : (l*k 2+q*r.h)*t ≤ m*s)
    (i j : Fin 6) (mx : ∀ a b, blend q l u a-blend q l u b ≤ s)
    (eq : blend q l u i-blend q l u j = s) :
    blend q l (flow k r u X) i-blend q l (flow k r u X) j < m*s := by
  have side (a : Fin 6) (d : ℝ) (top : ∀ b, d*(blend q l u b-blend q l u a) ≤ 0)
      (x : -(d*X) < t) (y : d*X < t) :
      (a = 4 → d*blend q l (flow k r u X) a < q*r.h*t) ∧
      (a ≠ 4 → d*blend q l (flow k r u X) a < l*k 2*t) ∧
      (a ≠ 4 → a ≠ 0 → d*blend q l (flow k r u X) a ≤ 0) := by
    have e0 := top 0
    have e1 := top 1
    have e2 := top 2
    have e3 := top 3
    have e4 := top 4
    have e5 := top 5
    obtain ⟨_,g,v,ri,_,b,_⟩ := r.positive
    have z := mul_pos (mul_pos pl (hk 2)) pt
    fin_cases a <;> simp [blend,flow] at e0 e1 e2 e3 e4 e5 ⊢
    · have hh : 0 ≤ d*(u 0-u 1) := by
        apply nonneg_of_mul_nonneg_right _ pl
        linarith only [e1]
      linarith only [mul_le_mul_of_nonneg_left e3 (mul_pos pl (hk 2)).le,
        mul_le_mul_of_nonneg_right kin hh,mul_lt_mul_of_pos_left x (mul_pos pl (hk 2))]
    · have hh : d*(u 0-u 1) ≤ 0 := by
        apply nonpos_of_mul_nonpos_right _ pl
        linarith only [e0]
      constructor <;> linarith only [z,mul_le_mul_of_nonneg_left hh (hk 4).le]
    · constructor <;> linarith only [z,mul_le_mul_of_nonneg_left e1 g,
        mul_le_mul_of_nonneg_left e5 v,mul_le_mul_of_nonneg_left e3 ri]
    · constructor <;> linarith only [z,mul_le_mul_of_nonneg_left e2 (hk 7).le]
    · have hh : 0 ≤ d*(u 4-u 5) := by
        apply nonneg_of_mul_nonneg_right _ pq
        linarith only [e5]
      have m3 : d*(u 3-u 4) ≤ 0 := by linarith only [e3,mul_le_mul_of_nonneg_right uq hh]
      linarith only [mul_le_mul_of_nonneg_left m3 (mul_nonneg pq.le b),
        congrArg (fun w => w*(d*(u 4-u 5))) cancel,mul_lt_mul_of_pos_left y (mul_pos pq rh)]
    · have hh : d*(u 4-u 5) ≤ 0 := by
        apply nonpos_of_mul_nonpos_right _ pq
        linarith only [e4]
      constructor <;> linarith only [z,mul_le_mul_of_nonneg_left hh (hk 10).le]
  obtain ⟨xl,xu⟩ := abs_lt.mp xs
  obtain ⟨a,b,c⟩ := side i 1 (fun l => by linarith only [eq,mx l j]) (by linarith) (by linarith)
  obtain ⟨d,e,f⟩ := side j (-1) (fun l => by linarith only [eq,mx i l]) (by linarith) (by linarith)
  have ne : i ≠ j := by intro z; rw [z,sub_self] at eq; linarith
  by_cases l : i = 4
  · linarith only [a l,e (fun v => ne (l.trans v.symm)),cost]
  by_cases n : j = 4
  · linarith only [d n,b l,cost]
  have o := mul_pos (mul_pos pq rh) pt
  by_cases z : i = 0
  · linarith only [b l,f n (fun v => ne (z.trans v.symm)),cost,o]
  linarith only [c l z,e n,cost,o]

#print axioms blend_gap
end
end GlobalEnvZ.Width.Radii
