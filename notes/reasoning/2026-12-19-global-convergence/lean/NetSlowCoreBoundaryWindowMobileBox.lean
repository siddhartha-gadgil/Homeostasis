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

structure MobileRates (k : Nine.Rates) (q : ℝ) : Prop where
  pos : ∀ i, 0 < k i
  release : 20*k 0 ≤ k 1
  capture : 40*q*k 2 ≤ k 1*(k 3+k 4)
  select : 2*k 2 ≤ k 3+k 4
  phos : k 4 ≤ q
  transfer : 20*q ≤ k 7
  hydro : 20*q ≤ k 10

theorem MobileRates.scale (h : MobileRates k q) : 0 < q := (h.pos 4).trans_le h.phos

theorem MobileRates.ratio_le (h : MobileRates k q) : ratio k ≤ 1/40 := by
  rw [ratio,div_le_iff₀ (mul_pos (h.pos 1) (add_pos (h.pos 3) (h.pos 4)))]
  linarith only [h.capture,mul_le_mul_of_nonneg_right h.phos (h.pos 2).le]

theorem standard (h : Fast.Comparisons k q) : MobileRates k q := by
  refine ⟨h.pos,h.release,?_,h.select,h.phos,h.transfer,h.hydro⟩
  linarith only [mul_le_mul_of_nonneg_right h.adp (h.pos 2).le,
    mul_le_mul_of_nonneg_left h.select (h.pos 1).le]

theorem MobileRates.flux (h : MobileRates k q) (hm : 0 ≤ m)
    (hp : Growth.PositiveSteady k m E R v) :
    39*q*v 2 ≤ (q+m)*v 0 ∧
      k 8*v 0*v 6 ≤ q*v 2+k 9*v 7 ∧ k 10*v 7 ≤ q*v 2 := by
  have a := hp.2 0
  have t := hp.2 2
  have p := hp.2 3
  have c := hp.2 5
  have y := hp.2 6
  have z := hp.2 7
  simp [envz_field] at a t p c y z
  have n := hp.1
  have d (i) := mul_nonneg hm (n i).le
  have e := mul_le_mul_of_nonneg_right h.phos (n 2).le
  have f : k 1*v 1 = k 0*v 0+m*(v 0+v 7) := by linarith only [a,z]
  have j : k 7*v 5 ≤ q*v 2 := by linarith only [p,c,d 3,d 5,e]
  refine ⟨?_,by linarith only [j,y,d 6],by linarith only [j,y,z,d 6,d 7]⟩
  · have l : 2*v 2 ≤ v 1 := by
      apply le_of_mul_le_mul_left _ (h.pos 2)
      linarith only [t,mul_le_mul_of_nonneg_right h.select (n 2).le,d 2]
    have mq : m*v 7 ≤ q*v 2 := by linarith only [j,y,z,d 6,mul_pos (h.pos 10) (n 7)]
    rcases le_total (k 0) q with lo|hi
    · have g : 40*q*v 2 ≤ k 1*v 1 := by
        apply le_of_mul_le_mul_left _ (add_pos (h.pos 3) (h.pos 4))
        linarith only [mul_le_mul_of_nonneg_right h.capture (n 1).le,
          congrArg (fun u => q*u) t,mul_nonneg h.scale.le (d 2)]
      linarith only [f,mq,g,mul_le_mul_of_nonneg_right lo (n 0).le]
    have a : 39*k 0*v 2 ≤ (k 0+m)*v 0 := by
      linarith only [f,mq,mul_le_mul_of_nonneg_right h.release (n 1).le,
        mul_le_mul_of_nonneg_left l (h.pos 0).le,mul_le_mul_of_nonneg_right hi (n 2).le]
    apply le_of_mul_le_mul_left _ (h.pos 0)
    linarith only [mul_le_mul_of_nonneg_left a h.scale.le,mul_le_mul_of_nonneg_right hi (d 0)]

structure Base (k : Nine.Rates) (m E R q : ℝ) (S : Set Species) (v : Species) : Prop where
  kin : MobileRates k q
  he : 0 < E
  hm : 0 ≤ m
  core : Core k m E R S
  stock : m = 0 → ∀ u ∈ S, 0 < Critical.W k u
  ref : Ref k m E R v
  out : 39*(k 8*v 6) ≤ q+m+k 9*((q+m)/k 10)

theorem Base.hk (d : Base k m E R q S v) : ∀ j, 0 < k j := d.kin.pos
theorem Base.pq (d : Base k m E R q S v) : 0 < q := d.kin.scale

structure Data (k : Nine.Rates) (m E R q : ℝ) (S : Set Species) (v : Species) : Prop
    extends Base k m E R q S v where
  reserve : Growth.Y k+7*E ≤ R ∨ Growth.Y k+21/20*E+3*(q+k 6*(q/k 7))/k 5 ≤ R ∨
    (3*(q+k 6*(q/k 7)) ≤ k 5*v 4 ∧ ∀ u ∈ S, 180*(k 5*u 3) ≤ 23*(k 5*v 4-4/3*(q+k 6*(q/k 7))))
    ∨ (∀ u ∈ S, 26*u 3 ≤ v 4)
  slow_adp : 20*(k 5*v 4) ≤ 39*(q+k 6*(q/k 7)) → (∀ z ∈ S, 100*k 5*z 3 ≤ k 1) ∨ 20*q ≤ k 1 ∨
    ((∀ u ∈ S, 26*u 3 ≤ v 4) ∧
      30*k 5*k 7*R ≤ (46/5*k 1-126*k 0)*(k 6+k 7))
  room : ∀ u ∈ S, u 3 ≤ v 4

theorem Data.hk (d : Data k m E R q S v) : ∀ j, 0 < k j := d.kin.pos
theorem Data.pq (d : Data k m E R q S v) : 0 < q := d.kin.scale

structure Bounds (S : Set Species) (v : Species) (w : Six) (M : ℝ) : Prop where
  pos : 0 < M
  limits : ∀ u ∈ S, ∀ i, |coord (u-v) i| ≤ M*w i
  first : w 0 ≤ 239/10
  second : w 1 ≤ 21
  sum0 : w 0+w 5 ≤ 30
  sum1 : w 1+w 5 ≤ 30
  third : w 2 ≤ 110
  fourth : w 2 ≤ w 3
  fifth : w 4 ≤ 35
theorem Bounds.small (b : Bounds S v w M) (hu : u ∈ S) {i : Fin 6} {t : ℝ} (h : w i ≤ t) :
    |coord (u-v) i| ≤ t*M := (b.limits _ hu i).trans (by
  rw [mul_comm t]
  exact mul_le_mul_of_nonneg_left h b.pos.le)

set_option maxHeartbeats 1200000 in
theorem removal_le (d : Data k m E R q S v) (bnd : Bounds S v w M)
    (hu : u ∈ S) {t : ℝ} (lim : w 2 ≤ t) (hi : 35 ≤ t) : |u 7-v 7| ≤ (21+t)*M := by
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
  have l := (abs_sub _ _).trans (add_le_add (bnd.small hz bnd.second) (bnd.small hz lim))
  have j := congrArg abs row
  rw [abs_mul,abs_of_pos p] at j
  have f := j.le.trans (abs_add_le _ _)
  rw [abs_mul,abs_of_pos b,abs_mul,abs_of_nonneg g] at f
  apply le_of_mul_le_mul_left _ p
  have th := mul_le_mul_of_nonneg_right hi mn
  linarith only [mul_le_mul_of_nonneg_left th (hk 9).le,mul_le_mul_of_nonneg_left th (hk 10).le,
    mul_le_mul_of_nonneg_left th hm,mul_le_mul_of_nonneg_left th b.le,
    f,mul_le_mul_of_nonneg_left l g,mul_le_mul_of_nonneg_left x b.le,
    mul_nonneg (hk 9).le mn,mul_nonneg (hk 10).le mn,mul_nonneg hm mn,mul_nonneg b.le mn]

theorem removal (d : Data k m E R q S v) (b : Bounds S v w M)
    (hu : u ∈ S) : |u 7-v 7| ≤ 131*M := by
  linarith only [removal_le d b hu b.third (by norm_num)]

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

def Narrow (S : Set Species) (v : Species) (w : Six) (M : ℝ) :=
  w 2 = 110 ∨ (w 2 = 70 ∧ w 5 ≤ 113/20 ∧ ∀ z ∈ S, |z 5-v 5| ≤ 3*M)

def budget (w : Six) (a M : ℝ) := if w 2 = 110 then 74*M else (59-24*a)*M

def offset (v u : Species) (j a b g n σ : ℝ) :=
  σ*(form j a b g n u-form j a b g n v+coord (u-v) 2+j*(u 7-v 7))

set_option maxHeartbeats 1800000 in
theorem shift_budget (box : Bounds S v w M) (tight : Narrow S v w M) (hu : u ∈ S)
    (tv : envzCons v = ![E,R]) (tu : envzCons u = ![E,R])
    (j : ℝ) {a b g n σ : ℝ} (hs : |σ| = 1)
    (p : a ∈ Icc 0 1) (q : b ∈ Icc 0 1) (t : g ∈ Icc 0 1) (s : n ∈ Icc 0 (1/20)) (ba : b ≤ a) :
    let L := offset v u j a b g n σ+budget w a M
    3*M ≤ L ∧ σ*coord (u-v) 0+3*M ≤ L ∧ σ*coord (u-v) 1+19*M ≤ L ∧
    L ≤ (w 2-33/10)*M := by
  have r : |coord (u-v) 0| ≤ 24*M := box.small hu (box.first.trans (by norm_num : (239/10:ℝ) ≤ 24))
  have f := box.small hu box.second
  have sg (x : ℝ) : |σ*x| = |x| := by rw [abs_mul,hs,one_mul]
  have vr := abs_le.mp ((sg _).le.trans r)
  have xf := abs_le.mp ((sg _).le.trans f)
  dsimp only [offset,budget]
  rcases tight with wide|⟨wide,wt,lim⟩
  · rw [ite_eq_left wide,wide]
    have l := distance_to_tilt box hu tv tu j p q t s ba
    have y := abs_le.mp ((sg _).le.trans l)
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [vr,xf,y,box.pos]
  rw [ite_eq_right (by rw [wide]; norm_num),wide]
  have h := output tv tu
  have eq : form j a b g n u-form j a b g n v+coord (u-v) 2+j*(u 7-v 7) =
      (a-b)*coord (u-v) 1+b*coord (u-v) 0+g*coord (u-v) 5-n*coord (u-v) 4 := by
    simp [coord,form] at h ⊢
    linarith only [h]
  have dc : |coord (u-v) 0-coord (u-v) 1| ≤ 3*M := by simpa [coord] using lim u hu
  have diff := abs_le.mp ((sg _).le.trans dc)
  have j₁ := abs_le.mp ((sg _).le.trans (scaled s.1 s.2 (box.small hu box.fifth)))
  have j₂ := abs_le.mp ((sg _).le.trans (scaled t.1 t.2 (box.small hu wt)))
  have am := mul_le_mul_of_nonneg_right p.2 box.pos.le
  have bm := mul_le_mul_of_nonneg_right ba box.pos.le
  have u₁ := mul_le_mul_of_nonneg_left xf.1 (sub_nonneg.mpr ba)
  have u₂ := mul_le_mul_of_nonneg_left xf.2 (sub_nonneg.mpr ba)
  have v₁ := mul_le_mul_of_nonneg_left vr.1 q.1
  have v₂ := mul_le_mul_of_nonneg_left vr.2 q.1
  rw [eq]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [am,bm,u₁,v₁,j₁,j₂,box.pos]
  · linarith only [mul_le_mul_of_nonneg_left vr.2 (sub_nonneg.mpr p.2),
      mul_le_mul_of_nonneg_left diff.2 (sub_nonneg.mpr ba),am,mul_nonneg q.1 box.pos.le,j₁,j₂,box.pos]
  · linarith only [mul_le_mul_of_nonneg_left xf.2 (sub_nonneg.mpr p.2),
      mul_le_mul_of_nonneg_left diff.1 q.1,am,bm,j₁,j₂,box.pos]
  linarith only [u₂,v₂,j₁,j₂,bm,box.pos]

end Mobile

end Window
end Rim
#print axioms Rim.Window.Mobile.distance_to_tilt
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
