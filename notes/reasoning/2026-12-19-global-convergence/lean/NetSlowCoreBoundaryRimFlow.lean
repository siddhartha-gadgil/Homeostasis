import NetSlowCoreBoundaryRimCore
import VariationForward
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
variable (q : Model k E R (region m E R))

theorem inside (hm : 0 ≤ m) (hx : x ∈ pool E R) :
    (m,x) ∈ region m E R := by
  have b := species_bound E R _ hx.2 hx.1
  exact ⟨⟨hm,(lt_add_one _).le⟩,b.1,fun i => (b.2 i).trans (by linarith)⟩

theorem forward (hm : 0 ≤ m) (o : Orbit k m E R z) (t : ℝ) (ht : 0 ≤ t) :
    q.move t (z 0) = z t := by
  have e : (m,z t) = q.flow t (m,z 0) := by
    apply eq_flowOfLipschitz_of_isIntegralCurveOn q.lip (γ := fun s => (m,z s)) (s := Ici 0)
    · intro u hu
      change HasDerivWithinAt _ (q.field (m,z u)) _ _
      rw [(q.agrees _ (inside hm (o.mem u hu))).eq_of_nhds]
      exact ((hasDerivAt_const u m).prodMk (o u hu).2.2).hasDerivWithinAt
    rw [uIcc_of_le ht]
    exact Icc_subset_Ici_self
  exact congrArg Prod.snd e.symm

theorem physical (hm : 0 ≤ m) (h : invariant k m E R S) (hx : x ∈ S)
    (t : ℝ) : q.move t x ∈ S ∧
      HasDerivAt (fun s => q.move s x) (velocity k m E R (q.move t x)) t := by
  obtain ⟨u,hu,mu,du⟩ := h.1.lift _ hx
  have mem (s) : (m,u s) ∈ region m E R :=
    inside hm ⟨h.1.nonneg _ (mu s),h.1.totals _ (mu s)⟩
  have eq : (fun s => q.move s x) = u := by
    funext s
    rw [← hu]
    exact congrArg Prod.snd (q.orbit mem du s)
  change (fun s => q.move s x) t ∈ S ∧
    HasDerivAt (fun s => q.move s x) (velocity k m E R ((fun s => q.move s x) t)) t
  rw [eq]
  exact ⟨mu t,du t⟩

end Rim
#print axioms Rim.forward
#print axioms Rim.physical
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
