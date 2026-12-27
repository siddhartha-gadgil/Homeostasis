import NetCubeExcessFlat
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Cube
open Coupled Coupled.Wide Profile

namespace Excess

def trim (w : Weights) (a : ℝ) : Weights := ⟨w.x,w.y/(1+a),w.u/(1+a)⟩

set_option maxHeartbeats 1200000 in
theorem combine_low (w : Weights) {a : ℝ} (ha : 0 ≤ a) (p : Species)
    (e j f l d r y X Y U C H : ℝ) :
    (1+a)*Profile.form p (trim w a) e j (f+a*(f+1)) l d r y X Y U C H =
    Profile.form p w e j f l d r y X Y U C H + a*Flat.form p w e j f l d r y X Y U C H := by
  have nz : 1+a ≠ 0 := by positivity
  unfold Profile.form Flat.form trim
  dsimp only
  field_simp
  ring

theorem replace_low (w : Weights) (hp : ∀ j, 0 < p j) {b : ℝ} (hb : p 3 ≤ b)
    (e o l d r y X Y U C H : ℝ) :
    Profile.form (raise p b) w e (delivery (raise p b) o) (Profile.supply (raise p b) o)
      l d r y X Y U C H =
    Profile.form p w e (delivery p o) (Profile.supply (raise p b) o)
      l d (r*p 3/b) y X Y U C H := by
  have h3 := hp 3
  have eq : delivery p o/b*(r*C*(-U-C)) = delivery p o/p 3*(r*p 3/b*C*(-U-C)) := by
    have pb := h3.trans_le hb
    field_simp
  have same : delivery (raise p b) o = delivery p o := by simp [raise,delivery]
  unfold Profile.form
  rw [same]
  simp [raise,eq]

theorem low_test {w : Weights} {b o l d r y e : ℝ}
    (hp : ∀ j, 0 < p j) (hb : p 3 ≤ b) (po : 0 < o)
    (nr : 0 ≤ r) (ny : 0 ≤ y) (le : r+y ≤ amount p)
    (t : Profile.test p (amount p) e w) (u : Flat.test p (amount p) e w)
    (cap : o ≤ 2*e) (hl : l ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1) :
    Profile.valid (raise p b) (trim w (extra p 1 o b)) e (delivery (raise p b) o)
      (Profile.supply (raise p b) o) l d r y := by
  have pr : 0 < amount p := add_pos (add_pos (add_pos (hp 4) (hp 5)) (hp 6)) (hp 7)
  obtain ⟨nr',le'⟩ := shrink hp hb nr le
  obtain ⟨ha,ef⟩ := extra_spec hp hb (by norm_num : (0:ℝ)<1) po
  have id (q : Species) : flux q 1 o = Profile.supply q o := by
    unfold flux Profile.supply
    ring
  rw [id,id] at ef
  intro X Y U C H
  rw [replace_low _ hp hb,ef]
  apply nonneg_of_mul_nonneg_right _ (show 0 < 1+extra p 1 o b by positivity)
  rw [combine_low _ ha]
  exact add_nonneg (Profile.interpolate pr nr' ny le' t po cap hl hd X Y U C H)
    (mul_nonneg ha (Flat.interpolate pr nr' ny le' u po cap hl hd X Y U C H))

#print axioms low_test
end Excess
end Cube
end
end GlobalEnvZ.Crossing.Net
