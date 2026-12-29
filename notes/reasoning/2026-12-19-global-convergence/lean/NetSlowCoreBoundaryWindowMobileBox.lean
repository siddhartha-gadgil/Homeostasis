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
variable {q M : ℝ} {w : Six}

structure Data (k : Nine.Rates) (m E R q : ℝ) (S : Set Species) (v : Species) : Prop where
  kin : Fast.Comparisons k q
  he : 0 < E
  hm : 0 ≤ m
  core : Core k m E R S
  stock : m = 0 → ∀ u ∈ S, 0 < Critical.W k u
  ref : Ref k m E R v
  reserve : Growth.Y k + 7*E ≤ R
  room : 13/2*E ≤ v 4
  extra : 27/2*E ≤ v 4 ∨ (60*k 0 ≤ k 1 ∧ 60*q ≤ k 1)
  out : 39*(k 8*v 6) ≤ q+m+k 9*((q+m)/k 10)

theorem Data.hk (d : Data k m E R q S v) : ∀ j, 0 < k j := d.kin.pos
theorem Data.pq (d : Data k m E R q S v) : 0 < q := d.kin.scale

structure Bounds (S : Set Species) (v : Species) (w : Six) (M : ℝ) : Prop where
  pos : 0 < M
  limits : ∀ u ∈ S, ∀ i, |coord (u-v) i| ≤ M*w i
  first : w 0 ≤ 239/10
  second : w 1 ≤ 21
  sum0 : w 0+w 5 ≤ 30
  sum1 : w 1+w 5 ≤ 30
  third : w 2 = 110
  fourth : 110 ≤ w 3
  fifth : w 4 ≤ 35
theorem Bounds.small (b : Bounds S v w M) (hu : u ∈ S) {i : Fin 6} {t : ℝ} (h : w i ≤ t) :
    |coord (u-v) i| ≤ t*M := (b.limits _ hu i).trans (by
  rw [mul_comm t]
  exact mul_le_mul_of_nonneg_left h b.pos.le)

set_option maxHeartbeats 1200000 in
theorem removal (d : Data k m E R q S v) (bnd : Bounds S v w M)
    (hu : u ∈ S) : |u 7-v 7| ≤ 131*M := by
  have c := d.core
  have r := d.ref
  have hm := d.hm
  have mn := bnd.pos.le
  obtain ⟨z,hz,eq,bd⟩ := at_extreme c hu (F := fun x => x 7)
    (continuous_apply _) (fun _ _ a => hasDerivAt_pi.mp a 7) v
  apply bd.trans
  have x := bnd.small hz bnd.fifth
  have hp := r.hp.2 7
  simp [velocity,envz_field] at eq hp
  have a : (k 9+k 10+m+k 8*v 6)*(z 7-v 7) =
      k 8*v 6*coord (z-v) 4+k 8*z 0*(z 6-v 6) := by
    simp [coord]
    linarith only [eq,hp]
  have hk := d.hk
  have nn := c.nonneg z hz
  have g := mul_nonneg (hk 8).le (nn 0)
  have b := mul_pos (hk 8) (r.hp.1 6)
  have p := add_pos_of_pos_of_nonneg
    (add_pos (add_pos_of_pos_of_nonneg (add_pos (hk 9) (hk 10)) hm) b) g
  have row : (k 9+k 10+m+k 8*v 6+k 8*z 0)*(z 7-v 7) =
      k 8*v 6*coord (z-v) 4+k 8*z 0*(coord (z-v) 1-coord (z-v) 2) := by
    rw [output r.tv (c.totals z hz)] at a
    simp [coord] at a ⊢
    linarith only [a]
  have l := (abs_sub _ _).trans (add_le_add (bnd.small hz bnd.second) (bnd.small hz bnd.third.le))
  have j := congrArg abs row
  rw [abs_mul,abs_of_pos p] at j
  have f := j.le.trans (abs_add_le _ _)
  rw [abs_mul,abs_of_pos b,abs_mul,abs_of_nonneg g] at f
  apply le_of_mul_le_mul_left _ p
  linarith only [f,mul_le_mul_of_nonneg_left l g,mul_le_mul_of_nonneg_left x b.le,
    mul_nonneg (hk 9).le mn,mul_nonneg (hk 10).le mn,mul_nonneg hm mn,mul_nonneg b.le mn]

set_option maxHeartbeats 1200000 in
theorem distance_to_tilt (box : Bounds S v w M) (hu : u ∈ S)
    (tv : envzCons v = ![E,R]) (tu : envzCons u = ![E,R])
    (δ : ℝ)
    {a b g n : ℝ} (p : a ∈ Icc 0 1) (q : b ∈ Icc 0 1)
    (t : g ∈ Icc 0 1) (s : n ∈ Icc 0 (1/20)) (ba : b ≤ a) :
    |form δ a b g n u-form δ a b g n v+coord (u-v) 2+δ*(u 7-v 7)| ≤ 32*M := by
  have h := output tv tu
  have eq : form δ a b g n u-form δ a b g n v+coord (u-v) 2 =
      -δ*(u 7-v 7)+(a-b)*coord (u-v) 1+b*coord (u-v) 0+
      g*coord (u-v) 5-n*coord (u-v) 4 := by
    simp [coord,form] at h ⊢
    linarith only [h]
  let L := 30*M-|coord (u-v) 5|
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
  have el : L+|coord (u-v) 5| = 30*M := by unfold L; ring
  rw [eq,abs_le]
  constructor <;> linarith only [e,j,y,x,bnd,el,box.pos]

end Mobile

end Window
end Rim
#print axioms Rim.Window.Mobile.distance_to_tilt
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
