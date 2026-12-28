import NetSlowCoreBoundaryOrbitSign
import NetSlowCoreBoundaryOrbitRate
import NetSlowCoreBoundaryOrbitBinding
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
open Envelope
open Hex
namespace OrbitMetric

theorem descend {C : ℝ} (hc : C ∈ Icc 1 4) {x : Minor} (nx : x ≠ 0)
    {i : Fin 9} (mx : ∀ j, sizeQ C j x ≤ sizeQ C i x) :
    2*family C i x (compound C 0 0 x) < 0 ∨
      (i = 1 ∧ ∃ j, j ≠ 1 ∧ sizeQ C j x = sizeQ C i x) := by
  have l := bound hc i x
  by_cases e : i = 1
  · subst i
    have h : tax 1 (fun j => sizeQ C j x) = 130*(sizeQ C 0 x-sizeQ C 1 x) := by simp [tax]
    rw [h,show floorBound 1 x = 0 by simp [floorBound]] at l
    rcases (mx 0).lt_or_eq with a|a
    · left
      linarith only [a,l]
    exact Or.inr ⟨rfl,0,by decide,a⟩
  have t := tax_nonpos (fun j => sizeQ C j x) i mx
  rw [show floorBound i x = Hex.mass x by simp [floorBound,e]] at l
  left
  linarith only [t,l,mass_pos nx]

theorem test {C : ℝ} (hc : C ∈ Icc 1 4) (b K : ℝ) :
    priority_test (gauge C) 1 (both (Binding.linear (Wide.rates C b K))) := by
  intro u hu
  have n := minors_ne hu
  have p := lower_bound hc 0 (minors u)
  rw [transform_id] at p
  refine ⟨⟨0,(mul_pos (by norm_num : (0:ℝ) < 9) (mass_pos n)).trans_le p⟩,?_⟩
  intro i mx
  rw [linear_rate hc b K hu]
  exact descend hc n (i := i) mx

theorem binding_free {C b K : ℝ} (hc : C ∈ Icc 1 4) (pb : 0 < b) (pk : 0 < K)
    (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R) (sup : m = 0 → C/K < R) :
    Cut.ClassGlobal (Wide.rates C b K) m E R := by
  have pc : 0 < C := zero_lt_one.trans_le hc.1
  have hk : ∀ i, 0 < Wide.rates C b K i := by
    intro i
    fin_cases i <;> norm_num [Wide.rates,pb,pk,pc]
  have par : legal (Wide.rates C b K,m,E,R) := ⟨hk,hm,he,hr⟩
  have q := tie_all 1 par (good hc) (reset_p hc) (reset_r hc)
    (reset_a hc) (reset_y hc) (test hc b K)
  exact q par (by rw [Wide.level]; exact sup)

end OrbitMetric
end Rim
#print axioms Rim.OrbitMetric.binding_free
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
