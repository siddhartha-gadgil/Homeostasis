import NetSlowCoreBoundaryWindowMobileActive
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace Mobile
open Excess Loose
variable {q e M : ℝ} {w : Six}

structure Data (k : Nine.Rates) (m E R q : ℝ) (S : Set Species) (v : Species) : Prop where
  kin : ∃ e, Fast.Regime k e e q
  he : 0 < E
  hm : 0 ≤ m
  core : Core k m E R S
  stock : m = 0 → ∀ u ∈ S, 0 < Critical.W k u
  ref : Ref k m E R v
  fast : 200*q ≤ k 1
  room : 120*E ≤ v 4
  out : k 8*v 6 ≤ q/5

theorem Data.hk (d : Data k m E R q S v) : ∀ j, 0 < k j := d.kin.choose_spec.pos
theorem Data.pq (d : Data k m E R q S v) : 0 < q := d.kin.choose_spec.scale

structure Bounds (S : Set Species) (v : Species) (w : Six) (M : ℝ) : Prop where
  pos : 0 < M
  limits : ∀ u ∈ S, ∀ i, |coord (u-v) i| ≤ M*w i
  first : w 0 ≤ 23
  second : w 1 ≤ 21
  sum0 : w 0+w 5 ≤ 25
  sum1 : w 1+w 5 ≤ 25
  third : w 2 = 200
  fourth : w 3 = 200
  fifth : w 4 ≤ 28
theorem Bounds.small (b : Bounds S v w M) (hu : u ∈ S) {i : Fin 6} {t : ℝ} (h : w i ≤ t) :
    |coord (u-v) i| ≤ t*M := (b.limits _ hu i).trans (by
  rw [mul_comm t]
  exact mul_le_mul_of_nonneg_left h b.pos.le)

theorem removal (b : Bounds S v w M) (hu : u ∈ S) : |u 7-v 7| ≤ 400*M := by
  have a := b.small hu b.third.le
  have c := b.small hu b.fourth.le
  have e : coord (u-v) 3 = coord (u-v) 2+(u 7-v 7) := by simp [coord]
  rw [e] at c
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp c,abs_le.mp a]

set_option maxHeartbeats 1200000 in
theorem distance_to_tilt (box : Bounds S v w M) (hu : u ∈ S)
    (tv : envzCons v = ![E,R]) (tu : envzCons u = ![E,R])
    (δ : ℝ)
    {a b g n : ℝ} (p : a ∈ Icc 0 1) (q : b ∈ Icc 0 1)
    (t : g ∈ Icc 0 1) (s : n ∈ Icc 0 (1/20)) (ba : b ≤ a) :
    |form δ a b g n u-form δ a b g n v+coord (u-v) 2+δ*(u 7-v 7)| ≤ 27*M := by
  have h := output tv tu
  have eq : form δ a b g n u-form δ a b g n v+coord (u-v) 2 =
      -δ*(u 7-v 7)+(a-b)*coord (u-v) 1+b*coord (u-v) 0+
      g*coord (u-v) 5-n*coord (u-v) 4 := by
    simp [coord,form] at h ⊢
    linarith only [h]
  let L := 25*M-|coord (u-v) 5|
  have f : |coord (u-v) 1| ≤ L := by
    unfold L
    linarith only [box.limits _ hu 1,box.limits _ hu 5,
      mul_le_mul_of_nonneg_left box.sum1 box.pos.le]
  have r : |coord (u-v) 0| ≤ L := by
    unfold L
    linarith only [box.limits _ hu 0,box.limits _ hu 5,
      mul_le_mul_of_nonneg_left box.sum0 box.pos.le]
  have e := abs_le.mp (scaled (sub_nonneg.mpr ba) le_rfl f)
  have j := abs_le.mp (scaled q.1 le_rfl r)
  have x := abs_le.mp (scaled s.1 s.2 (box.small hu box.fifth))
  have y := abs_le.mp (scaled t.1 t.2 (le_refl |coord (u-v) 5|))
  have bnd : a*L ≤ L := by simpa using mul_le_mul_of_nonneg_right p.2 ((abs_nonneg _).trans r)
  have el : L+|coord (u-v) 5| = 25*M := by unfold L; ring
  rw [eq,abs_le]
  constructor <;> linarith only [e,j,y,x,bnd,el,box.pos]

end Mobile

end Window
end Rim
#print axioms Rim.Window.Mobile.distance_to_tilt
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
