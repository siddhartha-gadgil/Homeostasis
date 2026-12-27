import NetProfilePhysical
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Profile

/-- The weights can be normalized by their strictly positive sum.
The mixed derivative detects what the three separate tests miss. -/
theorem atom_balance :
    (∀ i, 0 < massRow i) ∧
    (∑ i, massRow i * outputRow i) = 0 ∧
    (∑ i, massRow i * transferRow i) = 0 ∧
    (∑ i, massRow i * removalRow i) = 0 ∧
    (∑ i, massRow i * mixedRow i) < 0 := by
  constructor
  · intro i; fin_cases i <;> norm_num [massRow]
  norm_num [Fin.sum_univ_succ,massRow,outputRow,transferRow,removalRow,mixedRow]

def rateTest (g b d t : ℝ → ℝ) (f : Fin 3 → Species → ℝ) (q : Species) :=
  let v := drift q
  g (V q)*V v + b (V q)*((q 5-3)*v 5) + d (V q)*((q 7-1)*v 7) +
    t (V q)*((q 7-1)*v 5+(q 5-3)*v 7) +
    f 0 q*X v + f 1 q*Y v + f 2 q*U v

theorem atom_integral (g b d t : ℝ → ℝ) (f : Fin 3 → Species → ℝ) :
    (∑ i, massRow i * rateTest g b d t f (atoms i)) =
      t 780 * ∑ i, massRow i * mixedRow i := by
  obtain ⟨_,ho,hc,hh,_⟩ := atom_balance
  calc
    _ = g 780 * (∑ i, massRow i * outputRow i) +
        b 780 * (∑ i, massRow i * transferRow i) +
        d 780 * (∑ i, massRow i * removalRow i) +
        t 780 * ∑ i, massRow i * mixedRow i := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      obtain ⟨_,hv,hx,hy,hu,hv',hc',hh',hm⟩ := atom_rows i
      simp only [rateTest,hv,hx,hy,hu,hv',hc',hh',hm]
      ring
    _ = _ := by rw [ho,hc,hh]; ring

#print axioms atom_balance
#print axioms atom_integral

/-- At this single output level a nonpositive test needs a positive
mixed coefficient or loses all four output and complex terms. -/
theorem physical_limit (g b d t : ℝ → ℝ) (f : Fin 3 → Species → ℝ)
    (h : ∀ q, physical q → rateTest g b d t f q ≤ 0) :
    0 < t 780 ∨ (t 780 = 0 ∧ g 780 = 0 ∧ b 780 = 0 ∧ d 780 = 0) := by
  obtain ⟨hw,_,_,_,hm⟩ := atom_balance
  have nonpos (i : Fin 4) : massRow i * rateTest g b d t f (atoms i) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hw i).le (h _ (atom_rows i).1)
  have le := Finset.sum_nonpos (s := Finset.univ) (fun i _ => nonpos i)
  rw [atom_integral] at le
  rcases lt_trichotomy 0 (t 780) with ht|ht|ht
  · exact .inl ht
  · have zero : (∑ i, massRow i * rateTest g b d t f (atoms i)) = 0 := by
      rw [atom_integral,← ht,zero_mul]
    have rows (i : Fin 4) : g 780 * outputRow i + b 780 * transferRow i +
        d 780 * removalRow i = 0 := by
      have e := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => nonpos j)).mp zero i
        (Finset.mem_univ i)
      have z := (mul_eq_zero.mp e).resolve_left (hw i).ne'
      obtain ⟨_,hv,hx,hy,hu,hv',hc',hh',_⟩ := atom_rows i
      simpa only [rateTest,hv,hx,hy,hu,hv',hc',hh',← ht,zero_mul,mul_zero,add_zero] using z
    have hg : g 780 = 0 := by
      have e := rows 0
      norm_num [outputRow,transferRow,removalRow] at e
      exact e
    have hb : b 780 = 0 := by
      have e := rows 2
      rw [hg,zero_mul,zero_add] at e
      norm_num [transferRow,removalRow] at e
      exact e
    have hd : d 780 = 0 := by
      have e := rows 3
      rw [hg,hb,zero_mul,zero_mul,zero_add,zero_add] at e
      norm_num [removalRow] at e
      exact e
    exact .inr ⟨ht.symm,hg,hb,hd⟩
  · exact False.elim ((mul_pos_of_neg_of_neg ht hm).not_ge le)

#print axioms physical_limit
/-- Even a non-strict estimate cannot dissipate any positive amount
at the first atom, where the output is moving and far from equilibrium. -/
theorem flat_witness (g b d : ℝ → ℝ) (f : Fin 3 → Species → ℝ)
    (h : ∀ q, physical q → rateTest g b d 0 f q ≤ 0) :
    ∃ q, physical q ∧ V q = 780 ∧ V (drift q) = -580 ∧
      rateTest g b d 0 f q = 0 := by
  have e := (physical_limit g b d 0 f h).resolve_left (by simp)
  obtain ⟨hp,hv,hx,hy,hu,hv',_⟩ := atom_rows 0
  refine ⟨atoms 0,hp,hv,?_,?_⟩
  · simpa [outputRow] using hv'
  · simp only [rateTest,hv,hx,hy,hu,e.2.1,e.2.2.1,e.2.2.2,
      Pi.zero_apply,zero_mul,mul_zero,add_zero]

#print axioms flat_witness
end Profile
end
end GlobalEnvZ.Crossing.Net
