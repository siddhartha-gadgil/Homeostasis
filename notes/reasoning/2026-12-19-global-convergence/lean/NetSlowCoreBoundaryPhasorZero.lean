import NetSlowCoreBoundaryPhasorTurn
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Phasor
variable {s u v : ℂ} {A B C D F J O : ℝ}
variable {k : Nine.Rates} {a z t p r c y h : ℂ}

theorem vanish (hk : ∀ i, 0 < k i) (rs : 0 ≤ s.re) (i : s.im ≠ 0)
    (b : Balance k s a z t p r c y h) (ay : a*y = 0) (pr : p*r = 0) :
    a = 0 ∧ z = 0 ∧ t = 0 ∧ p = 0 ∧ r = 0 ∧ c = 0 ∧ y = 0 ∧ h = 0 := by
  have ec := (mul_eq_zero.mp pr).elim (no_donor hk rs i b ay) (no_accept hk rs i b ay)
  have ns : s ≠ 0 := by rintro rfl; exact i rfl
  have ng : G k s ≠ 0 := by
    have l := sector.bound i (passive hk rs).1 (show sector s s from ⟨rs,mul_self_nonneg _⟩)
    rw [add_comm] at l
    exact norm_pos_iff.mp ((norm_pos_iff.mpr ns).trans_le l)
  have l := upper hk rs i b ay
  rw [ec,mul_zero,norm_zero] at l
  have ez := (mul_eq_zero.mp (norm_le_zero_iff.mp l)).resolve_left ng
  have ea := reduced hk rs b
  rw [ez,ec,mul_zero,mul_zero,add_zero] at ea
  have za := (mul_eq_zero.mp ea.symm).resolve_left (Complex.ofReal_ne_zero.mpr (hk 0).ne')
  have et := b.third
  rw [ez,mul_zero] at et
  have zt := (mul_eq_zero.mp et).resolve_left (right rs (add_pos (hk 3) (hk 4)))
  have ep := b.donor
  rw [zt,ec,mul_zero,mul_zero,add_zero] at ep
  have zp := (mul_eq_zero.mp ep.symm).resolve_left ns
  have eh := b.first
  rw [ez,za,mul_zero,mul_zero,zero_add] at eh
  have zh := (mul_eq_zero.mp eh.symm).resolve_left ns
  have er := b.accept
  rw [zh,ec,mul_zero,mul_zero,add_zero] at er
  have zr := (mul_eq_zero.mp er.symm).resolve_left ns
  exact ⟨za,ez,zt,zp,zr,ec,by simpa [ec,zr,zh] using b.total,zh⟩

end Phasor
#print axioms Phasor.vanish
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
