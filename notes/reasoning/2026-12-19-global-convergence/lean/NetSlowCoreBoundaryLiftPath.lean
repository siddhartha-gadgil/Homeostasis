import NetSlowCoreBoundaryLiftSet
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
variable (q : Model k E R (region m E R))
variable (hm : 0 ≤ m) (h : Edge k m E R p S)

def track (u : Pair) (s : ℝ) : Pair :=
  (q.move s u.1,spin (fun t => velocity k m E R (q.move t u.1))
    (fun t => q.push t u.1 u.2) s)

include hm h in
theorem track_mem {u : Pair} (hu : valid k m E R S u) (t : ℝ) :
    track q u t ∈ liftSet k m E R S := by
  have a := carry q hm h hu t
  have j := nz a.2
  have l := a.2.1
  simp only [raw] at j l
  have y := (physical q hm h.minimal.1 hu.1 t).1
  have ort := spin_orth (F := fun r => velocity k m E R (q.move r u.1))
    (w := fun r => q.push r u.1 u.2) (t := t) (h.nonzero _ y)
  simp only [liftSet,mem_ofPred_eq,track]
  refine ⟨y,size_direction j,?_,ort⟩
  simp [spin,direction,strip,map_sub,map_smul,l,Projection.velocity_mass,
    h.minimal.1.1.totals _ y]

include hm h in
theorem track_rate {u : Pair} (hu : valid k m E R S u) (t : ℝ) :
    HasDerivAt (track q u) (lifted k m E R (track q u t)) t := by
  let y := fun r => q.move r u.1
  let F := velocity k m E R
  let J := fderiv ℝ F (y t)
  let w := fun r => q.push r u.1 u.2
  have a := physical q hm h.minimal.1 hu.1 t
  have d : HasDerivAt (F ∘ y) (J (F (y t))) t :=
    ((smooth_velocity k m E R).differentiable (by norm_num) (y t)).hasFDerivAt.comp_hasDerivAt t a.2
  have e : HasDerivAt w (J (w t)) t := push_rate q hm h.minimal.1 hu.1 t u.2
  have n : strip (F (y t)) (w t) ≠ 0 := by
    simpa only [raw] using nz (carry q hm h hu t).2
  have hf (s : ℝ) : (F ∘ y) s ≠ 0 := h.nonzero _ (physical q hm h.minimal.1 hu.1 s).1
  exact a.2.prodMk (spin_rate hf d e n)

end Rim
#print axioms Rim.track_mem
#print axioms Rim.track_rate
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
