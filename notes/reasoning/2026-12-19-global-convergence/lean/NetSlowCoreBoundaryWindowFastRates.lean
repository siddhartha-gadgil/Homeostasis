import NetSlowCoreBoundaryWindowExample
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace Fast
variable {q : ℝ}

structure Regime (k : Nine.Rates) (E R q : ℝ) : Prop where
  pos : ∀ i, 0 < k i
  sensor : 0 < E
  reserve : E ≤ R
  release : k 0 ≤ q
  adp : 20*q ≤ k 1
  atp : k 2 ≤ q
  turnover : k 3+k 4 ≤ 3*q
  select : 2*k 2 ≤ k 3+k 4
  phos : k 4 ≤ q
  binding : 20*q ≤ k 5*E
  off : k 6 ≤ q
  transfer : 20*q ≤ k 7
  removal : 20*q ≤ k 8*E
  diss : k 9 ≤ 40*q
  hydro : 20*q ≤ k 10

theorem Regime.scale (h : Regime k E R q) : 0 < q := (h.pos 4).trans_le h.phos

structure Comparisons (k : Nine.Rates) (q : ℝ) : Prop where
  pos : ∀ i, 0 < k i
  release : 20*k 0 ≤ k 1
  adp : 20*q ≤ k 1
  select : 2*k 2 ≤ k 3+k 4
  phos : k 4 ≤ q
  transfer : 20*q ≤ k 7
  hydro : 20*q ≤ k 10

theorem Comparisons.scale (h : Comparisons k q) : 0 < q := (h.pos 4).trans_le h.phos

theorem Regime.common (h : Regime k E R q) : Comparisons k q :=
  ⟨h.pos,by linarith [h.adp,h.release],h.adp,h.select,h.phos,h.transfer,h.hydro⟩

theorem ratio_le (h : Comparisons k q) : ratio k ≤ 1/40 := by
  have p := h.pos
  rw [ratio,div_le_iff₀ (mul_pos (p 1) (add_pos (p 3) (p 4)))]
  linarith only [mul_le_mul_of_nonneg_right h.select (p 4).le,
      mul_le_mul_of_nonneg_right (show 20*k 4 ≤ k 1 by linarith [h.adp,h.phos])
        (add_pos (p 3) (p 4)).le]

theorem branch (h : Regime k E R q) : ratio k ≤ 1/40 ∧ 1/3 ≤ β k := by
  have p := h.pos
  refine ⟨ratio_le h.common,?_⟩
  rw [β,le_div_iff₀ (add_pos (p 9) (p 10))]
  linarith [h.diss,h.hydro]

theorem level (h : Regime k E R q) :
    β k * Growth.Y k ≤ (1/40)*(E/20) ∧ Growth.Y k < R := by
  have p := h.pos
  have hs : k 8 * β k * Growth.Y k = k 0 * ratio k := by
    have h1 := p 1
    have h3 := p 3
    have h4 := p 4
    have h8 := p 8
    have h9 := p 9
    have h10 := p 10
    unfold β Growth.Y envzACRValue ratio
    field_simp
  have a := branch h
  have e : β k * Growth.Y k ≤ (1/40)*(E/20) := by
    apply le_of_mul_le_mul_left _ (p 8)
    linarith only [hs,h.removal,h.release,mul_le_mul_of_nonneg_left a.1 (p 0).le]
  exact ⟨e,by linarith only [e,h.sensor,h.reserve,
    mul_le_mul_of_nonneg_right a.2 (Growth.Y_pos p).le]⟩

theorem feed (h : Regime k E R q) :
    k 4 ≤ k 5*(3*E/20)*(1-τ k) := by
  have pos := add_pos (h.pos 3) (h.pos 4)
  rw [show 1-τ k = k 4/(k 3+k 4) by unfold τ; field_simp; ring,
    ← mul_div_assoc,le_div_iff₀ pos]
  linarith only [mul_le_mul_of_nonneg_left h.turnover (h.pos 4).le,
    mul_le_mul_of_nonneg_left h.binding (h.pos 4).le]

theorem space (h : Regime k E R q) :
    k 6*R ≤ (k 6+k 7)*(R-E/20-(1+ratio k+1/40)*E+3*E/20) := by
  have a : R/20 ≤ R-E/20-(1+ratio k+1/40)*E+3*E/20 := by
    linarith only [h.reserve,mul_le_mul_of_nonneg_right (branch h).1 h.sensor.le]
  have e : 20*k 6 ≤ k 6+k 7 := by linarith [h.off,h.transfer,h.pos 6]
  linarith only [mul_le_mul_of_nonneg_right e (h.sensor.trans_le h.reserve).le,
    mul_le_mul_of_nonneg_left a (add_pos (h.pos 6) (h.pos 7)).le]

end Fast

end Window
end Rim
#print axioms Rim.Window.Fast.space
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
