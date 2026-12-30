import NetSlowCoreBoundaryWindowLowInputRectangleGlobal
import NetSlowCoreBoundaryWindowLowInputUniform
import NetSlowCoreBoundaryWindowLowInputScarce
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace LowInput
open Excess Loose Driven
variable {η M H δ a b g n : ℝ}

variable {σ r T : ℝ}

theorem supply_reserve (rp : 0 < r) (big : 1 ≤ T) {L t : ℝ} (lp : 0 < L) (tp : 0 < t) :
    ∃ ε q : ℝ, 0 < ε ∧ 0 < q ∧ ∀ {k : Nine.Rates} {m E R : ℝ} {S : Set Species} {v : Species},
      (∀ i, 0 < k i) → RangeData k E R r T → input k ≤ q*min 1 (k 5) →
      0 ≤ m → Core k m E R S → (m = 0 → ∀ z ∈ S, 0 < Critical.W k z) →
      Ref k m E R v →
      (∀ u ∈ S, ε*E/2 ≤ u 4 ∧ k 5*u 3 ≤ L*min 1 (k 5)) ∧ ε*E/2 ≤ v 4 ∧
      (min (k 2) (k 4) ≤ t*(k 3+k 4) ∨ 100*k 2 ≤ t*min (k 0) (k 10)) := by
  let j := min (min r 1) (min L t)
  have jp : 0 < j := lt_min (lt_min rp one_pos) (lt_min lp tp)
  obtain ⟨ε,h,σ,l,U,s,q,c⟩ := cutoffs (T:=T) jp
  refine ⟨ε,q,c.pε,c.pq,?_⟩
  intro k m E R S v hk z low hm hs hw ref
  have jr : j ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have zz : RangeData k E R j T :=
    ⟨⟨jr.trans z.sensor.1,z.sensor.2⟩,⟨jr.trans z.reg.1,z.reg.2⟩,
     (add_le_add_right jr _).trans z.gap,⟨jr.trans z.adp.1,z.adp.2⟩,
     ⟨jr.trans z.back.1,z.back.2⟩,z.offRate,⟨jr.trans z.transfer.1,z.transfer.2⟩,
     ⟨jr.trans z.release.1,z.release.2⟩,⟨jr.trans z.hydro.1,z.hydro.2⟩⟩
  rw [mul_min_of_nonneg _ _ c.pq.le,mul_one,le_min_iff] at low
  have g := uniform_gap hk jp zz c low.1 low.2
  have paths := uniform_paths hk jp zz c low.1 low.2
  have lim := uniform_limits hk jp zz c low.1 low.2
  have d : Assumptions k m E R h S v :=
    ⟨hk,hm,rp.trans_le z.sensor.1,c.pη,lim.one,lim.load,lim.exit,hs,hw,ref⟩
  have hj : h ≤ j := by linarith only [c.hη1,c.pη,mul_le_mul_of_nonneg_left big c.pη.le]
  have ht : h ≤ t := hj.trans ((min_le_right _ _).trans (min_le_right _ _))
  have lj : l ≤ j := by
    have j1 : j ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [c.hL0,c.pL,mul_le_mul_of_nonneg_left j1 c.pσ.le,c.hσ0,hj,jp]
  refine ⟨?_,spare d g,?_⟩
  · have cap := fun y hy => fast_pool d g paths lim.pool lim.bind (u:=y) hy
    intro u hu
    refine ⟨fast_floor d g paths cap lim.small hu,?_⟩
    rw [mul_comm L]
    exact (association d g paths cap lim.small lim.ul lim.cost hu).trans
      (mul_le_mul_of_nonneg_left (lj.trans ((min_le_right _ _).trans (min_le_left _ _)))
        (le_min zero_le_one (hk 5).le))
  rcases lim.weak with a|⟨a,b⟩
  · exact Or.inl (a.trans (mul_le_mul_of_nonneg_right ht (add_pos (hk 3) (hk 4)).le))
  rw [mul_min_of_nonneg _ _ tp.le]
  exact Or.inr (le_min (a.trans (mul_le_mul_of_nonneg_right ht (hk 0).le))
    (b.trans (mul_le_mul_of_nonneg_right ht (hk 10).le)))

theorem peak_smallness (he : 0 < E) (hr : 0 < r) (le : r ≤ R) (ep : 0 < η)
    (sp : 0 < σ) (sm : σ ≤ 1) (bound : 312*η*(E+R)^2 < σ^2*r*E) :
    1248*η < σ^2 ∧ 312*η*E < σ^2*r ∧ 20*η ≤ σ ∧ 52*η < σ^2 ∧ 200*η*E ≤ σ*r := by
  have h := hr.trans_le le
  have a : 1248*η < σ^2 := by
    apply lt_of_mul_lt_mul_right _ (mul_pos hr he).le
    linarith only [bound,mul_nonneg ep.le (sq_nonneg (E-R)),
      mul_le_mul_of_nonneg_left le (mul_pos ep he).le]
  have b : 312*η*E < σ^2*r := by
    apply lt_of_mul_lt_mul_right _ he.le
    linarith only [bound,mul_pos (mul_pos ep he) h,mul_pos ep (sq_pos_of_pos h)]
  have ss : σ^2 ≤ σ := by nlinarith
  exact ⟨a,b,by linarith,by linarith,by linarith [mul_le_mul_of_nonneg_right ss hr.le,mul_pos ep he]⟩
theorem target_cap_load (d : Assumptions k m E R η S v) (low : ratio k*E ≤ Growth.Y k) :
    v 6 ≤ Growth.Y k := by
  have r := d.ref
  have n := r.hp.1
  have hk := d.hk
  have hm := d.hm
  have te : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun r.tv 0
  have tr : v 4+v 5+v 6+v 7 = R := congrFun r.tv 1
  by_contra! gt
  have drift := Critical.drift (m := m) (E := E) (R := R) hk v
  rw [show velocity k m E R v = 0 from funext r.hp.2,
    show Critical.W k 0 = 0 by simp [Critical.W]] at drift
  have high : E+R ≤ Critical.W k v := by
    by_contra! lt
    have p := mul_pos (mul_pos (Critical.coeff hk).2.2.2 (n 0)) (sub_pos.mpr gt)
    linarith only [p,drift,mul_nonneg hm (sub_pos.mpr lt).le]
  have tau : τ k ≤ 1 := (div_le_one (add_pos (hk 3) (hk 4))).mpr (by linarith [hk 4])
  have b : β k ≤ 1 := (div_le_one (add_pos (hk 9) (hk 10))).mpr (by linarith [hk 9])
  unfold Critical.W at high
  linarith only [high,te,tr,low,gt,n 2,n 3,n 5,
    mul_le_mul_of_nonneg_right tau (n 2).le,mul_le_mul_of_nonneg_right b (n 7).le,

    mul_le_mul_of_nonneg_left (show v 0+v 7 ≤ E by linarith only [te,n 1,n 2,n 3,n 5]) (Critical.coeff hk).1.le]

theorem pair_bounds_sharp (d : Assumptions k m E R η S v)
    (pos : 0 < M) (all : ∀ z ∈ S, ∀ i, |z i-v i| ≤ M)
    (bind : k 5*(R+E) ≤ η*(k 6+k 7)) (clear : k 8*(E+R) ≤ η*(k 9+k 10))
    (sel : min (k 2) (k 4) ≤ η*(k 3+k 4)) (load : input k ≤ η*k 0) :
    PairBounds k η M S v := by
  have w := (drive_bounds d.hk).2.1
  refine ⟨pos,all,?_,?_,?_,(div_le_iff₀ (d.hk 10)).mpr (w.trans d.exit),
    (div_le_iff₀ (d.hk 0)).mpr (w.trans load)⟩
  · intro u hu
    obtain ⟨z,hz,eq,lim⟩ := at_extreme d.core hu (F:=fun x => x 5)
      (continuous_apply _) (fun _ _ a => hasDerivAt_pi.mp a 5) v
    have t := d.ref.hp.2 5
    have f : (k 6+k 7+m)*(z 5-v 5) = k 5*v 4*(z 3-v 3)+k 5*z 3*(z 4-v 4) := by
      simp [velocity,envz_field] at eq t
      linarith only [eq,t]
    have vt := d.ref.hp.1
    have n := d.core.nonneg _ hz
    have tr : v 4+v 5+v 6+v 7 = R := congrFun d.ref.tv 1
    have te : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (d.core.totals _ hz) 0
    have b := tiny_mul (show k 5*v 4 ∈ Icc (0:ℝ) (k 5*R) from
      ⟨(mul_pos (d.hk 5) (vt 4)).le,mul_le_mul_of_nonneg_left
        (by linarith only [tr,vt 5,vt 6,vt 7]) (d.hk 5).le⟩) (all z hz 3)
    have c := tiny_mul (show k 5*z 3 ∈ Icc (0:ℝ) (k 5*E) from
      ⟨mul_nonneg (d.hk 5).le (n 3),mul_le_mul_of_nonneg_left
        (by linarith only [te,n 0,n 1,n 2,n 5,n 7]) (d.hk 5).le⟩) (all z hz 4)
    have p := add_pos (d.hk 6) (d.hk 7)
    have a := (congrArg abs f).le.trans (abs_add_le _ _)
    rw [abs_mul,abs_of_pos (add_pos_of_pos_of_nonneg p d.hm)] at a
    apply le_of_mul_le_mul_left _ p
    linarith only [a,b,c,mul_le_mul_of_nonneg_left lim p.le,mul_le_mul_of_nonneg_right bind pos.le,
      mul_nonneg d.hm (abs_nonneg (z 5-v 5))]

  · intro x hx
    obtain ⟨w,hw,mx⟩ := d.core.compact.exists_isMaxOn ⟨x,hx⟩
      (show Continuous (fun z : Species => |z 7-v 7|) by fun_prop).continuousOn
    have basic : Basic 1 M |w 7-v 7| S v :=
      ⟨pos,abs_nonneg _,all,fun _ hz => mx hz,fun z hz => by simpa using all z hz 3,
        fun z hz => by simpa using all z hz 5⟩
    exact (mx hx).trans (light_peak d basic clear hw le_rfl)
  intro z hz
  have hk := d.hk
  have eq : (1-τ k)*(k 3+k 4) = k 4 := by
    unfold τ
    linarith only [div_mul_cancel₀ (k 3) (add_pos (hk 3) (hk 4)).ne']
  have le : k 4*|z 2-v 2| ≤ min (k 2) (k 4)*M := by
    rw [min_mul_of_nonneg _ _ pos.le]
    exact le_min (by linarith only [atp d all hz,mul_nonneg (hk 3).le (abs_nonneg (z 2-v 2))])
      (mul_le_mul_of_nonneg_left (all z hz 2) (hk 4).le)
  apply le_of_mul_le_mul_left _ (add_pos (hk 3) (hk 4))
  linarith only [le,mul_le_mul_of_nonneg_right sel pos.le,congrArg (fun a => a*|z 2-v 2|) eq]


theorem supply_opposite (d : Assumptions k m E R η S v) (pos : 0 < M)
    (all : ∀ z ∈ S, ∀ i, |z i-v i| ≤ M)
    (sp : 0 < σ) (sm : σ ≤ 1)
    (bind : k 5*(R+E) ≤ η*(k 6+k 7)) (clear : k 8*(E+R) ≤ η*(k 9+k 10))
    (sel : min (k 2) (k 4) ≤ η*(k 3+k 4)) (load : input k ≤ η*k 0)
    (floor : ratio k*E ≤ Growth.Y k) (bound : 312*η*(E+R)^2 < σ^2*v 4*E) :
    PairBounds k η M S v ∧ ∀ u ∈ S, |u 3-v 3| ≤ 2*σ*M := by
  have q := pair_bounds_sharp d pos all bind clear sel load
  refine ⟨q,?_⟩
  intro u hu
  have h := target_cap_load d floor
  have tr : v 4+v 5+v 6+v 7 = R := congrFun d.ref.tv 1
  have n := d.ref.hp.1
  obtain ⟨_,_,gap,first,room⟩ := peak_smallness d.he (n 4)
    (by linarith only [tr,n 5,n 6,n 7] : v 4 ≤ R) d.ep sp sm bound
  obtain ⟨z,hz,mx⟩ := d.core.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous (fun x : Species => |donorStock k x-donorStock k v|) by unfold donorStock; fun_prop).continuousOn
  obtain ⟨x,hx,eq,lim⟩ := at_extreme d.core hz (F:=donorStock k)
    (by unfold donorStock; fun_prop) (fun _ _ h => donor_deriv h) v
  let L := |donorStock k x-donorStock k v|
  have cap (y) (hy : y ∈ S) : |donorStock k y-donorStock k v| ≤ L := (mx hy).trans lim
  have high : L < σ*M := by
    by_contra! bad
    obtain ⟨s,sg,value⟩ : ∃ s : ℝ, |s| = 1 ∧ s*(donorStock k x-donorStock k v) = L := by
      unfold L
      rcases le_total 0 (donorStock k x-donorStock k v) with p|p
      · exact ⟨1,abs_one,by rw [abs_of_nonneg p,one_mul]⟩
      exact ⟨-1,by norm_num,by rw [abs_of_nonpos p,neg_one_mul]⟩
    have f : Face k m E R η M σ s L S v x :=
      ⟨hx,sg,bad,gap,room,eq,value,cap⟩
    exact no_face d q f h sm bind first bound
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (cap u hu),abs_le.mp (stock_error d.hk q hu),high,
    mul_le_mul_of_nonneg_right gap q.pos.le,mul_pos d.ep q.pos]


/-- The stock argument itself needs only the unit bound on the load. -/
theorem supply_scarce (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hs : Core k m E R S) (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (ref : Ref k m E R v) (small : ratio k ≤ 1) (hu : u ∈ S) :
    R-Growth.Y k-3*E ≤ u 4 ∧ R-Growth.Y k-3*E ≤ v 4 := by
  constructor
  · obtain ⟨z,hz,mx⟩ := hs.compact.exists_isMinOn ⟨u,hu⟩ (continuous_W k).continuousOn
    obtain ⟨f,hf,mem,df⟩ := hs.lift _ hz
    have loc : IsLocalMin (fun t => Critical.W k (f t)) 0 := by
      apply Eventually.of_forall
      intro t
      dsimp only
      rw [hf]
      exact mx (mem t)
    have eq := loc.hasDerivAt_eq_zero (W_deriv f _ 0 (hasDerivAt_pi.mp (df 0)))
    rw [hf] at eq
    apply reserve_of_stock hk small (hs.nonneg _ hu) (congrFun (hs.totals _ hu) 0)
    apply le_trans _ (mx hu)
    apply stock_floor hk hm he (hs.nonneg _ hz) (congrFun (hs.totals _ hz) 1) _ eq
    intro e
    subst m
    exact Core.adp hk he hs z hz (hw rfl z hz)
  have n (i) := (ref.hp.1 i).le
  apply reserve_of_stock hk small n (congrFun ref.tv 0)
  apply stock_floor hk hm he n (congrFun ref.tv 1) (fun _ => ref.hp.1 0)
  change Critical.W k (velocity k m E R v) = 0
  rw [show velocity k m E R v = 0 from funext ref.hp.2]
  simp [Critical.W]

theorem scarce_direct (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hs : Core k m E R S) (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (ref : Ref k m E R v) (small : ratio k ≤ 1) (hu : u ∈ S)
    (gap : Growth.Y k+r ≤ R) (tiny : 6*E ≤ r) : r/2 ≤ u 4 ∧ r/2 ≤ v 4 := by
  obtain ⟨a,b⟩ := supply_scarce hk hm he hs hw ref small hu
  constructor <;> linarith

/-- Pointwise bounds on the core suffice. The comparison chooses the h peak internally. -/
theorem compare_core (d : Assumptions k m E R η S v)
    (small : σ ≤ η) (ex : 100*σ*k 1 ≤ k 0)
    (all : ∀ z ∈ S, ∀ i, |z i-v i| ≤ M)
    (atMax : ∃ x ∈ S, ‖x-v‖ = M)
    (p : ∀ z ∈ S, |z 3-v 3| ≤ σ*M) (c : ∀ z ∈ S, |z 5-v 5| ≤ σ*M)
    (t : ∀ z ∈ S, (1-τ k)*|z 2-v 2| ≤ η*M)
    (alt : (Margin k η ∧ k 8*v 6 ≤ η*(k 9+k 10+m)) ∨
      ∀ z ∈ S, |z 7-v 7| ≤ M/20) : S = {v} := by
  obtain ⟨x,hx,mx⟩ := atMax
  have zero : M = 0 := by
    by_contra ne
    obtain ⟨w,hw,top⟩ := d.core.compact.exists_isMaxOn ⟨x,hx⟩
      (show Continuous (fun z : Species => |z 7-v 7|) by fun_prop).continuousOn
    have b : Basic σ M |w 7-v 7| S v :=
      ⟨lt_of_le_of_ne ((norm_nonneg _).trans mx.le) (Ne.symm ne),abs_nonneg _,all,
        fun _ hz => top hz,p,c⟩
    apply supply_compare d small ex b t _ hx mx
    rcases alt with ⟨a,l⟩|a
    · exact Or.inl ⟨a,l,w,hw,le_rfl⟩
    exact Or.inr (a w hw)
  have eq (z) (hz : z ∈ S) : z = v := by
    funext i
    exact sub_eq_zero.mp (abs_nonpos_iff.mp ((all z hz i).trans zero.le))
  exact Set.Subset.antisymm (fun z hz => eq z hz) (singleton_subset_iff.mpr (eq x hx ▸ hx))

theorem opposite_core (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hs : Core k m E R S) (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (ref : Ref k m E R v) (ep : 0 < η) (sp : 0 < σ) (sm : σ ≤ 1)
    (bind : k 5*(R+E) ≤ η*(k 6+k 7)) (clear : k 8*(E+R) ≤ η*(k 9+k 10))
    (sel : min (k 2) (k 4) ≤ η*(k 3+k 4))
    (low : input k ≤ η*min (k 0) (min (k 1) (k 10)))
    (floor : ratio k*E ≤ Growth.Y k) (bound : 312*η*(E+R)^2 < σ^2*v 4*E)
    (all : ∀ z ∈ S, ∀ i, |z i-v i| ≤ M) (hu : u ∈ S) :
    |u 5-v 5| ≤ η*M ∧ |u 7-v 7| ≤ η*M ∧ (1-τ k)*|u 2-v 2| ≤ η*M ∧ |u 3-v 3| ≤ 2*σ*M := by
  have n := ref.hp.1
  have tr : v 4+v 5+v 6+v 7 = R := congrFun ref.tv 1
  have a := (peak_smallness he (n 4)
    (by linarith only [tr,n 5,n 6,n 7] : v 4 ≤ R) ep sp sm bound).1
  rw [mul_min_of_nonneg _ _ ep.le,mul_min_of_nonneg _ _ ep.le,le_min_iff,le_min_iff] at low
  have load : ratio k ≤ η := by
    have e : ratio k*k 1 = input k := by
      have b := hk 1
      unfold ratio input
      field_simp
    exact le_of_mul_le_mul_right (e.le.trans low.2.1) (hk 1)
  have d : Assumptions k m E R η S v :=
    ⟨hk,hm,he,ep,by nlinarith,load,low.2.2,hs,hw,ref⟩
  by_cases pos : 0 < M
  · obtain ⟨q,p⟩ := supply_opposite d pos all sp sm bind clear sel low.1 floor bound
    exact ⟨q.c _ hu,q.h _ hu,q.t _ hu,p _ hu⟩
  have mz : M = 0 := le_antisymm (le_of_not_gt pos) ((abs_nonneg _).trans (all u hu 0))
  have eq : u = v := funext fun i => sub_eq_zero.mp (abs_nonpos_iff.mp ((all u hu i).trans mz.le))
  simp [eq,mz]

/-- Fix the reserve at unit tolerances, then shrink only the input cutoff. -/
theorem supply_reserve_uniform (rp : 0 < r) (big : 1 ≤ T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ L t : ℝ, 0 < L → 0 < t → ∃ q : ℝ, 0 < q ∧
    ∀ {k : Nine.Rates} {m E R : ℝ} {S : Set Species} {v : Species},
      (∀ i, 0 < k i) → RangeData k E R r T → input k ≤ q*min 1 (k 5) →
      0 ≤ m → Core k m E R S → (m = 0 → ∀ z ∈ S, 0 < Critical.W k z) →
      Ref k m E R v →
      (∀ u ∈ S, ε*E/2 ≤ u 4 ∧ k 5*u 3 ≤ L*min 1 (k 5)) ∧ ε*E/2 ≤ v 4 ∧
      (min (k 2) (k 4) ≤ t*(k 3+k 4) ∨ 100*k 2 ≤ t*min (k 0) (k 10)) := by
  obtain ⟨ε,q₀,pe,p₀,base⟩ := supply_reserve rp big one_pos one_pos
  refine ⟨ε,pe,?_⟩
  intro L t lp tp
  obtain ⟨_,q,_,pq,fine⟩ := supply_reserve rp big lp tp
  refine ⟨min q₀ q,lt_min p₀ pq,?_⟩
  intro k m E R S v hk z low hm hs hw ref
  have nn := le_min zero_le_one (hk 5).le
  have left := base hk z (low.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) nn)) hm hs hw ref
  have right := fine hk z (low.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) nn)) hm hs hw ref
  exact ⟨fun u hu => ⟨(left.1 u hu).1,(right.1 u hu).2⟩,left.2.1,right.2.2⟩

#print axioms supply_reserve_uniform
#print axioms supply_reserve
#print axioms compare_core
#print axioms scarce_direct
#print axioms opposite_core
end LowInput
end Window
end Rim
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
