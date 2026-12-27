import AreaDose
namespace GlobalEnvZ.Area
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
open Priced.Equal (rates)
noncomputable section

variable {b I J l m E R : ℝ} {S : Set Species}


variable {k : Nine.Rates} {c : ℝ} {x : Species}

theorem scale_field (c : ℝ) (k : Nine.Rates) (m E R : ℝ) (x : Species) :
    velocity (c • k) (c*m) E R x = c • velocity k m E R x := by
  ext i
  fin_cases i <;> simp [velocity,envz_field] <;> ring

theorem scale_orbit (hc : 0 < c) {y : ℝ → Species}
    (hd : ∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t) :
    ∀ s, 0 ≤ s → HasDerivAt (fun u => y (c*u)) (velocity (c • k) (c*m) E R (y (c*s))) s := by
  intro s hs
  rw [scale_field]
  simpa [Function.comp_def] using (hd (c*s) (mul_nonneg hc.le hs)).scomp s
    ((hasDerivAt_id' s).const_mul c)

theorem scale_stability (hc : 0 < c) (stable : Chemical.Stable (c • k) (c*m) E R x) :
    Chemical.Stable k m E R x := by
  have adm (z : Species) (hz : Sensor.admissible m E R z) : Sensor.admissible (c*m) E R z :=
    ⟨hz.1,fun h => hz.2 ((mul_eq_zero.mp h).resolve_left hc.ne')⟩
  refine ⟨?_,?_,?_⟩
  · intro y hy hd
    have h := stable.1 _ (by simpa using adm _ hy) (scale_orbit hc hd)
    simpa only [Function.comp_def,id_eq,mul_inv_cancel_left₀ hc.ne'] using
      h.comp (tendsto_id.const_mul_atTop (inv_pos.mpr hc))
  · intro A ha hm' ε he
    obtain ⟨T,hT,est⟩ := stable.2.1 A ha (fun z hz => adm z (hm' z hz)) ε he
    refine ⟨c*T,mul_nonneg hc.le hT,?_⟩
    intro y hy hd t ht
    have a := est _ (by simpa using hy) (scale_orbit hc hd) (t/c)
      ((le_div_iff₀' hc).mpr ht)
    rwa [mul_div_cancel₀ _ hc.ne'] at a
  intro ε he
  obtain ⟨r,hr,est⟩ := stable.2.2 ε he
  refine ⟨r,hr,?_⟩
  intro y hy ht d hd t hn
  have a := est _ (by simpa using hy)
    (fun e => by simpa using ht ((mul_eq_zero.mp e).resolve_left hc.ne'))
    (by simpa using d) (scale_orbit hc hd) (t/c) (div_nonneg hn hc.le)
  rwa [mul_div_cancel₀ _ hc.ne'] at a

theorem scale_across (hc : 0 < c) (h : Across (c • k) (c*m)) : Across k m := by
  intro E R y hy
  apply scale_stability hc
  apply h
  refine ⟨hy.1,?_⟩
  have a : velocity k m E R y = 0 := funext hy.2
  have eq := scale_field c k m E R y
  rw [a,smul_zero] at eq
  exact fun i => congrFun eq i

/-- The six non-transfer first-order rates equal the autophosphorylation
rate. Its numerical value depends on the time unit. -/
def EqualSeven (k : Nine.Rates) :=
  k 0 = k 4 ∧ k 1 = k 4 ∧ k 2 = k 4 ∧ k 3 = k 4 ∧ k 9 = k 4 ∧ k 10 = k 4

theorem normalize (hk : ∀ i, 0 < k i) (e : EqualSeven k) :
    (k 4)⁻¹ • k = rates (k 5/k 4) (k 6/k 4) (k 7/k 4) (k 8/k 4) := by
  obtain ⟨a,b,c,d,n,o⟩ := e
  ext i
  fin_cases i <;> simp [rates,a,b,c,d,n,o,inv_mul_cancel₀ (hk 4).ne',div_eq_inv_mul]

theorem physical (hk : ∀ i, 0 < k i) (hm : 0 < m) (e : EqualSeven k)
    (test : 100*k 7 ≤ 3*k 4 ∨ k 4 ≤ 4*(k 7+k 6) ∨ k 4 ≤ 54*m) :
    Across k m := by
  have f := hk 4
  apply scale_across (inv_pos.mpr f)
  rw [normalize hk e]
  apply across (div_pos (hk 5) f) (div_pos (hk 6) f) (div_pos (hk 7) f)
    (div_pos (hk 8) f) (mul_pos (inv_pos.mpr f) hm)
  rw [← add_div,← div_eq_inv_mul,div_le_iff₀ f,le_div_iff₀ f,le_div_iff₀ f]
  rcases test with a|a|a
  · left; linarith
  · right; left; linarith
  · right; right; linarith

#print axioms physical
end
end GlobalEnvZ.Area
