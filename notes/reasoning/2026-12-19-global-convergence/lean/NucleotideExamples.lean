import NucleotideGlobal
import RegulatorTotals

namespace GlobalEnvZ.Nucleotide
open Nine LeanTheory.CRN.Design
noncomputable section

variable {k : Nine.Rates} {m E R I b l G : ℝ}

theorem totals (h : RatesOK k) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hy : m = 0 → Growth.Y k < R)
    (cover : ∀ G, 0 < G → k 5*(R-E-Growth.Y k) ≤ G → G ≤ k 5*R →
      ∃ q, Works k G q) :
    ∃ x, Growth.PositiveSteady k m E R x ∧ envzCons x = ![E,R] ∧ Chemical.Stable k m E R x := by
  obtain ⟨x,hx,tx⟩ := Regulator.exists_steady h.regulator hm he hr hy
  let q := h.regulator.config (le_refl (Regulator.G k))
  have hc : k 8*x 6 ≤ Lmax k := capture h.pos hm hx q.test.old.ja q.test.old.flux
  have hl : x 6 ≤ Growth.Y k := by
    rw [setpoint q.witness]
    exact (le_div_iff₀' (h.pos 8)).mpr hc
  have t0 := congrFun tx 0
  have t1 := congrFun tx 1
  simp [envzCons] at t0 t1
  have le : R-E-Growth.Y k ≤ x 4 := by
    linarith only [t0,t1,hl,hx.1 0,hx.1 1,hx.1 2,hx.1 3]
  have ub : x 4 ≤ R := by linarith only [t1,hx.1 5,hx.1 6,hx.1 7]
  obtain ⟨_,hw⟩ := cover _ (mul_pos (h.pos 5) (hx.1 4))
    (mul_le_mul_of_nonneg_left le (h.pos 5).le) (mul_le_mul_of_nonneg_left ub (h.pos 5).le)
  exact ⟨x,hx,tx,rate_order h hm he hr hx tx hw⟩

def sample (b I l : ℝ) : Nine.Rates := ![2,10,1,5,1,b,I,1/2,l,1,1]

theorem sample_order (hb : 0 < b) (hi : 0 < I) (hl : 0 < l) :
    RatesOK (sample b I l) := by
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩,?_⟩
  · intro i
    fin_cases i <;> norm_num [sample] <;> assumption
  all_goals norm_num [sample,Config.width,d,K,cap,Lmax]

/-- Slow capture is compatible with an arbitrarily small dissociation rate. -/
theorem slow (hi : 0 < I) (hg : G ≤ 3/44+I) (h : G ≤ 1/4) :
    Works (sample b I l) G (1/2) := by
  constructor <;> norm_num [sample,f,δ] <;> linarith

theorem fast (hi : 0 < I) (hg : 212/165 ≤ G+8/3*I) (h : 4/5 ≤ G) :
    Works (sample b I l) G (8/5) := by
  constructor <;> norm_num [sample,f,δ] <;> linarith

theorem sample_global (hb : 0 < b) (hi : 0 < I) (hl : 0 < l)
    (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R) (hy : m = 0 → Growth.Y (sample b I l) < R)
    (test : 2/11 ≤ I ∨ b*R ≤ 3/44+I ∨ 212/165 ≤ b*(R-E-Growth.Y (sample b I l))+8/3*I) :
    ∃ x, Growth.PositiveSteady (sample b I l) m E R x ∧ envzCons x = ![E,R] ∧
      Chemical.Stable (sample b I l) m E R x := by
  have h := sample_order hb hi hl
  apply totals h hm he hr hy
  intro G _ low high
  change b*_ ≤ G at low
  change G ≤ b*R at high
  by_cases big : 2/11 ≤ I
  · apply h.order.all_capture
    norm_num [sample,f]
    linarith
  rcases test with hI|hG|hG
  · exact (big hI).elim
  · exact ⟨_,slow hi (by linarith) (by linarith)⟩
  · exact ⟨_,fast hi (by linarith) (by linarith)⟩

#print axioms totals
#print axioms sample_global
end
end GlobalEnvZ.Nucleotide
