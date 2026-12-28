import NetSlowCoreBoundaryInteriorProbe
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory

local notation "F₀" => velocity trialK 0 trialE trialR
local notation "J₀" => fderiv ℝ F₀
local notation "X₀" => trialX
local notation "U₀" => (trialX,direction trialV)

theorem trial_inside (c : ℝ) :
    ∃ u ∈ liftSet trialK 0 trialE trialR (pool trialE trialR),
      (∀ i, 0 < u.1 i) ∧ F₀ u.1 ≠ 0 ∧ 0 < planeRate trialK 0 trialE trialR c u := by
  obtain ⟨⟨x,v⟩,⟨⟨nn,tot⟩,one,mass,orth⟩,nf,j⟩ := trial_obstruction c
  obtain ⟨_,hp,tp,_⟩ := trial_parameters
  let y := fun t : ℝ => (1-t) • x + t • trialP
  let w := fun s => direction (strip (F₀ s) v)
  have ct : Continuous y := by unfold y; fun_prop
  have ty : Tendsto y (𝓝[>] 0) (𝓝 x) := by
    simpa only [show y 0 = x by simp [y]] using ct.continuousAt.continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  have cf := (smooth_velocity trialK 0 trialE trialR).continuous
  have tw : Tendsto (w ∘ y) (𝓝[>] 0) (𝓝 v) := (probe_near cf nf one orth).comp ty
  have twv := ty.prodMk_nhds tw
  change 0 < planeRate trialK 0 trialE trialR c (x,v) at j
  have a := ((plane_cont (k := trialK) (m := 0) (E := trialE) (R := trialR) c).continuousAt.tendsto.comp twv).eventually (lt_mem_nhds j)
  have b := (cf.continuousAt.tendsto.comp ty).eventually (isOpen_ne.mem_nhds nf)
  have nv : v ≠ 0 := by intro e; simp [e,size] at one
  have d := tw.eventually (isOpen_ne.mem_nhds nv)
  have f : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t,⟨pt,lt⟩,pos,ne,n⟩ := (f.and
    (a.and (b.and d))).exists
  have z : strip (F₀ (y t)) v ≠ 0 := by
    intro e
    apply n
    simp [w,direction,e]
  have u (i) : 0 < y t i := add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr lt.le) (nn i)) (mul_pos pt (hp.1 i))
  have r : envzCons (y t) = ![trialE,trialR] := by
    unfold y
    change envzCons x = ![trialE,trialR] at tot
    rw [map_add,map_smul,map_smul,tot,tp,← add_smul,sub_add_cancel,one_smul]
  refine ⟨(y t,w (y t)),⟨⟨fun i => (u i).le,r⟩,size_direction z,?_,?_⟩,u,ne,pos⟩
  · change envzCons v = 0 at mass
    simp [w,direction,strip,map_sub,map_smul,mass,Projection.velocity_mass]
  · exact spin_orth (F := fun _ => F₀ (y t)) (w := fun _ => v) (t := 0) ne

end Rim
#print axioms Rim.trial_inside
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
