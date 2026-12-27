import NetSlowCoreGap
import LeanTheory.Design.EnvZFilterScaling
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace SlowCore

open Critical AllCapture
variable {b g d f w q t H : ℝ}
def vel (k : Nine.Rates) (m E R : ℝ) (x p : Species) :=
  velocity k m E R x-velocity k m E R p

def Forces (k : Nine.Rates) (m E R b g d f w t q : ℝ) (x p : Species) :=
  let z := x-p
  let v := vel k m E R x p
  let D := spanW b g d f w z
  |t*Cut.total z| < D →
    |t*(Cut.total v+m*Cut.total z)| ≤ q/2*D ∧
    (width b g d f z = D → support b g d f z v+m*D ≤ -q*D) ∧
    (|w*z 5| = D → w*(sg (z 5)*v 5)+m*D ≤ -q*D)

set_option maxHeartbeats 1200000 in
theorem projection (hs : Core k m E R S) (hm : 0 ≤ m) (pq : 0 < q)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f) (pw : 0 < w)
    (h : ∀ x ∈ S, ∀ p ∈ S, Forces k m E R b g d f w t q x p)
    (hx : x ∈ S) (hp : p ∈ S) :
    spanW b g d f w (x-p) ≤ |t*Cut.total (x-p)| := by
  have cont : Continuous (fun a : Species × Species => gap b g d f w t (a.1-a.2)) := by
    unfold gap spanW width read Cut.total
    fun_prop
  obtain ⟨⟨u,y⟩,⟨hu,hy⟩,mx⟩ := (hs.compact.prod hs.compact).exists_isMaxOn
    ⟨(x,p),hx,hp⟩ cont.continuousOn
  have maxpair (i : Species) (hi : i ∈ S) (j : Species) (hj : j ∈ S) :
      gap b g d f w t (i-j) ≤ gap b g d f w t (u-y) :=
    mx (a := (i,j)) ⟨hi,hj⟩
  by_contra! lt
  have lt' : 0 < gap b g d f w t (x-p) := by
    apply sub_pos.mpr
    simpa only [sq_abs] using pow_lt_pow_left₀ lt (abs_nonneg _) (by norm_num : (2:ℕ) ≠ 0)
  have pos : |t*Cut.total (u-y)| < spanW b g d f w (u-y) := by
    have a : 0 < gap b g d f w t (u-y) := lt'.trans_le (maxpair x hx p hp)
    rw [← sq_lt_sq₀ (abs_nonneg _) (span_pos _),sq_abs]
    exact sub_pos.mp a
  obtain ⟨g1,e1,c1,d1⟩ := hs.lift u hu
  obtain ⟨g2,e2,c2,d2⟩ := hs.lift y hy
  let z := fun s => g1 s-g2 s
  let v := vel k m E R u y
  have ez : z 0 = u-y := by simp [z,e1,e2]
  have dz : HasDerivAt z v 0 := by
    have e := (d1 0).sub (d2 0)
    rw [e1,e2] at e
    exact e
  have top (s) : gap b g d f w t (z s) ≤ gap b g d f w t (z 0) := by
    rw [ez]
    exact maxpair _ (c1 s) _ (c2 s)
  obtain ⟨hv,ha,hc⟩ := h u hu y hy pos
  rw [← ez] at pos hv ha hc
  rcases le_total |w*z 0 5| (width b g d f (z 0)) with l|l
  · have eq : width b g d f (z 0) = spanW b g d f w (z 0) := (max_eq_left l).symm
    apply obstruction hm pq dz top pos hv (support b g d f (z 0)) _ (support_deriv (b := b) (g := g) (d := d) (f := f) (z 0) dz)
    · exact fun a => (SlowCore.below pb pg pd pf _ a).trans (le_max_left _ _)
    · exact (touch _).trans eq
    rw [touch,eq]
    exact ha eq
  have eq : |w*z 0 5| = spanW b g d f w (z 0) := (max_eq_right l).symm
  apply obstruction hm pq dz top pos hv (fun a => w*(sg (z 0 5)*a 5)) _
    (((hasDerivAt_pi.mp dz 5).const_mul _).const_mul _)
  · intro a
    apply le_trans _ (le_max_right (width b g d f a) |w*a 5|)
    unfold sg
    split <;> simp
  · rw [AllCapture.hit,← eq,abs_mul,abs_of_pos pw]
  rw [AllCapture.hit,show w*|z 0 5| = spanW b g d f w (z 0) by rwa [abs_mul,abs_of_pos pw] at eq]
  exact hc eq

#print axioms projection
end SlowCore
end
end GlobalEnvZ.Crossing.Net
