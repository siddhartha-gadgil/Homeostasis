import NetSlowCorePoolBox
import LeanTheory.Design.EnvZFilterScaling
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace SlowCore

open Critical AllCapture
open Critical.Cut
variable {b g d f w q t H C D Q T h lo hi : ℝ}

def planeGap (b g d f t : ℝ) (z : Species) :=
  (width b g d f z)^2-(t*Cut.total z)^2-(t*z 5)^2

theorem plane_conflict {a u c v j : ℝ} (hm : 0 ≤ m) (pq : 0 < q)
    (p : 0 ≤ D) (lt : 0 < D^2-u^2-c^2)
    (ha : a+m*D ≤ -q*D) (hu : |v+m*u| ≤ q/4*D) (hc : |j+m*c| ≤ q/4*D)
    (eq : 2*D*a-2*u*v-2*c*j=0) : False := by
  have pd : 0 < D := lt_of_le_of_ne p (by rintro rfl; nlinarith [sq_nonneg u,sq_nonneg c])
  have bound (x y : ℝ) (sx : x^2 ≤ D^2) (hy : |y+m*x| ≤ q/4*D) :
      -(x*(y+m*x)) ≤ D*(q/4*D) := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    have l : |x| ≤ D := by rw [← sq_le_sq₀ (abs_nonneg _) p,sq_abs]; exact sx
    exact mul_le_mul l hy (abs_nonneg _) p
  linarith only [eq,bound u v (by linarith only [lt,sq_nonneg c]) hu,
    bound c j (by linarith only [lt,sq_nonneg u]) hc,mul_le_mul_of_nonneg_left ha p,
    mul_nonneg hm lt.le,mul_pos pq (sq_pos_of_pos pd)]

def PlaneForces (k : Nine.Rates) (m E R b g d f t q : ℝ) (x p : Species) :=
  let z := x-p
  let v := vel k m E R x p
  let D := width b g d f z
  |t*Cut.total z| ≤ D → |t*z 5| ≤ D →
    support b g d f z v+m*D ≤ -q*D ∧
    |t*(Cut.total v+m*Cut.total z)| ≤ q/4*D ∧ |t*(v 5+m*z 5)| ≤ q/4*D

set_option maxHeartbeats 1600000 in
theorem plane_projection (hs : Core k m E R S) (hm : 0 ≤ m) (pq : 0 < q)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f)
    (h : ∀ x ∈ S, ∀ p ∈ S, PlaneForces k m E R b g d f t q x p)
    (hx : x ∈ S) (hp : p ∈ S) :
    planeGap b g d f t (x-p) ≤ 0 := by
  have cont : Continuous (fun a : Species × Species => planeGap b g d f t (a.1-a.2)) := by
    unfold planeGap width read Cut.total
    fun_prop
  obtain ⟨⟨u,y⟩,⟨hu,hy⟩,mx⟩ := (hs.compact.prod hs.compact).exists_isMaxOn
    ⟨(x,p),hx,hp⟩ cont.continuousOn
  have maxpair (i : Species) (hi : i ∈ S) (j : Species) (hj : j ∈ S) :
      planeGap b g d f t (i-j) ≤ planeGap b g d f t (u-y) :=
    mx (a := (i,j)) ⟨hi,hj⟩
  by_contra! lt

  have pos := lt.trans_le (maxpair x hx p hp)
  obtain ⟨g1,e1,c1,d1⟩ := hs.lift u hu
  obtain ⟨g2,e2,c2,d2⟩ := hs.lift y hy
  let z := fun s => g1 s-g2 s
  let v := vel k m E R u y
  have ez : z 0 = u-y := by simp [z,e1,e2]
  have dz : HasDerivAt z v 0 := by
    have e := (d1 0).sub (d2 0)
    rw [e1,e2] at e
    exact e
  have top (s) : planeGap b g d f t (z s) ≤ planeGap b g d f t (z 0) := by
    rw [ez]
    exact maxpair _ (c1 s) _ (c2 s)
  let L := support b g d f (z 0)
  have der := support_deriv (b := b) (g := g) (d := d) (f := f) (z 0) dz
  have loc : IsLocalMax (fun s => (L (z s))^2-(t*Cut.total (z s))^2-(t*z s 5)^2) 0 := by
    apply Eventually.of_forall
    intro s
    dsimp only [L]
    rw [touch]
    apply le_trans _ (top s)
    exact sub_le_sub (sub_le_sub
      (by simpa using pow_le_pow_left₀ (abs_nonneg _) (below pb pg pd pf (z 0) (z s)) 2) le_rfl) le_rfl
  have eq := loc.hasDerivAt_eq_zero (((der.pow 2).sub (((Cut.total_deriv dz).const_mul t).pow 2)).sub
    (((hasDerivAt_pi.mp dz 5).const_mul t).pow 2))
  rw [← ez] at pos
  unfold planeGap at pos
  have nn := (abs_nonneg _).trans (below pb pg pd pf (z 0) (z 0))
  have forces := h u hu y hy
  unfold PlaneForces at forces
  dsimp only at forces
  rw [← ez] at forces
  obtain ⟨a,r,s⟩ := forces
    (by rw [← sq_le_sq₀ (abs_nonneg _) nn,sq_abs]; linarith only [pos,sq_nonneg (t*z 0 5)])
    (by rw [← sq_le_sq₀ (abs_nonneg _) nn,sq_abs]; linarith only [pos,sq_nonneg (t*Cut.total (z 0))])
  apply plane_conflict (v := t*Cut.total v) (j := t*v 5) hm pq nn pos a
  · rwa [show t*Cut.total v+m*(t*Cut.total (z 0))=t*(Cut.total v+m*Cut.total (z 0)) by ring]
  · rwa [show t*v 5+m*(t*z 0 5)=t*(v 5+m*z 0 5) by ring]
  simpa only [Nat.reduceSub,pow_one,Nat.cast_ofNat,touch] using eq

#print axioms plane_projection
end SlowCore
end
end GlobalEnvZ.Crossing.Net
