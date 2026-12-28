import NetSlowCoreBoundaryRegular
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Modes
variable {z : ℝ → Species} {V : Submodule ℂ Signal}

def space (z : ℝ → Species) := Submodule.span ℂ (insert (1 : Signal) (range (X z)))

theorem xmem (z : ℝ → Species) (i : Fin 8) : X z i ∈ space z :=
  Submodule.subset_span (.inr (mem_range_self _))

theorem cmem (z : ℝ → Species) (a : ℂ) : (fun _ => a) ∈ space z := by
  have h : (1 : Signal) ∈ space z := Submodule.subset_span (.inl rfl)
  rw [show (fun _ : ℝ => a) = a • (1 : Signal) by funext; simp]
  exact (space z).smul_mem _ h

theorem creg (V : Submodule ℂ Signal) (a : ℂ) : (fun _ => a) ∈ regular V :=
  ⟨⟨‖a‖,fun _ => le_rfl⟩,0,V.zero_mem,fun _ => hasDerivAt_const _ _⟩

theorem remove {f : Signal} {a : ℝ} (ha : a ≠ 0) (h : (a:ℂ) • f ∈ V) : f ∈ V := by
  simpa only [inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr ha)] using V.smul_mem (a:ℂ)⁻¹ h

structure Path (k : Nine.Rates) (m E R : ℝ) (z : ℝ → Species) : Prop where
  rates : ∀ i, 0 < k i
  growth : 0 ≤ m
  diff : ∀ t, HasDerivAt z (velocity k m E R (z t)) t
  bound : ∀ i, bounded (X z i)

namespace Path
variable (g : Path k m E R z)
include g

theorem reg (i) : X z i ∈ regular (space z) ↔ W k m E R z i ∈ space z := by
  constructor
  · rintro ⟨_,w,hw,d⟩
    rw [show W k m E R z i = w from funext fun t => (diffX g.diff i t).unique (d t)]
    exact hw
  exact fun h => ⟨g.bound i,_,h,diffX g.diff i⟩

theorem free : X z 1 ∈ regular (space z) := by
  rw [g.reg,eq1]
  exact (space z).add_mem ((space z).add_mem ((space z).add_mem
    ((space z).sub_mem ((space z).smul_mem _ (xmem z 0)) ((space z).smul_mem _ (xmem z 1)))
    ((space z).smul_mem _ (xmem z 2))) ((space z).smul_mem _ (xmem z 5))) (cmem z _)

theorem atp : X z 2 ∈ regular (space z) := by
  rw [g.reg,eq2]
  exact (space z).sub_mem ((space z).smul_mem _ (xmem z 1)) ((space z).smul_mem _ (xmem z 2))

theorem finish (c : X z 5 ∈ regular (space z)) (h : X z 7 ∈ regular (space z)) :
    ∀ t, z t = z 0 := by
  have u := (g.reg 5).mp c
  have v := (g.reg 7).mp h
  let U := space z
  have a : X z 0 ∈ regular U := by
    rw [g.reg,← add_sub_cancel_right (W k m E R z 0) (W k m E R z 7),eq0]
    exact U.sub_mem (U.sub_mem (U.sub_mem (U.smul_mem _ (xmem z 1)) (U.smul_mem _ (xmem z 0)))
      (U.smul_mem _ (U.add_mem (xmem z 0) (xmem z 7)))) v
  have p : X z 3 ∈ regular U := by
    rw [g.reg,← add_sub_cancel_right (W k m E R z 3) (W k m E R z 5),eq3]
    exact U.sub_mem (U.sub_mem (U.sub_mem (U.smul_mem _ (xmem z 2)) (U.smul_mem _ (xmem z 5)))
      (U.smul_mem _ (U.add_mem (xmem z 3) (xmem z 5)))) u
  have r : X z 4 ∈ regular U := by
    rw [g.reg,← add_sub_cancel_right (W k m E R z 4) (W k m E R z 5),eq4]
    exact U.sub_mem (U.add_mem (U.sub_mem (U.sub_mem (U.smul_mem _ (xmem z 7))
      (U.smul_mem _ (xmem z 5))) (U.smul_mem _ (U.add_mem (xmem z 4) (xmem z 5)))) (cmem z _)) u
  have y : X z 6 ∈ regular U := by
    have l := eq5 k m E R z
    rw [g.reg]
    have e : W k m E R z 6 = ((fun _ => (m:ℂ)*↑R) -
        (m:ℂ) • (X z 4+X z 5+X z 6+X z 7)) - W k m E R z 7 -
        (W k m E R z 4+W k m E R z 5) := by rw [← l]; abel
    rw [e]
    exact U.sub_mem (U.sub_mem (U.sub_mem (cmem z _) (U.smul_mem _
      (U.add_mem (U.add_mem (U.add_mem (xmem z 4) (xmem z 5)) (xmem z 6)) (xmem z 7)))) v)
      (U.add_mem ((g.reg 4).mp r) u)
  have inc : space z ≤ regular U := by
    apply Submodule.span_le.mpr
    rintro _ (rfl|⟨i,rfl⟩)
    · exact creg U 1
    have b := g.free
    have t := g.atp
    fin_cases i <;> assumption
  let : FiniteDimensional ℂ (space z) :=
    FiniteDimensional.span_of_finite ℂ ((finite_range (X z)).insert 1)
  obtain ⟨D,d⟩ := build inc
  exact stationary g.rates g.growth g.diff (xmem z) d

end Path
end Modes
#print axioms Modes.Path.finish
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
