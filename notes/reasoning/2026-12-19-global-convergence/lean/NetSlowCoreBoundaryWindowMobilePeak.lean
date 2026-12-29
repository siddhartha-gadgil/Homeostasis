import NetSlowCoreBoundaryWindowMobileControl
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

theorem occupancy {θ : ℝ} (hk : ∀ i, 0 < k i)
    (sel : 3*k 2 ≤ θ*(k 2+k 3+k 4)) (n : ∀ i, 0 ≤ u i)
    (te : u 0+u 1+u 2+u 3+u 5+u 7 = E)
    (eq : k 2*u 1-(k 3+k 4)*u 2-m*u 2 = 0) (hm : 0 ≤ m) :
    3*u 2 ≤ θ*E := by
  have le : u 1+u 2 ≤ E := by linarith only [te,n 0,n 3,n 5,n 7]
  apply le_of_mul_le_mul_left _ (add_pos (add_pos (hk 2) (hk 3)) (hk 4))
  have pe : 0 ≤ E := (n 1).trans (by linarith [n 2])
  linarith only [eq,mul_le_mul_of_nonneg_left le (hk 2).le,
    mul_le_mul_of_nonneg_right sel pe,mul_nonneg hm (n 2)]

theorem exit_bound {θ ε a t : ℝ} (tp : 0 < θ) (ep : 0 < ε) (pq : 0 < q)
    (ha : 0 ≤ a) (flux : s*a ≤ q*t) (occ : 3*t ≤ θ*E)
    (exit : 20*θ*q ≤ ε*s) : 60*a ≤ ε*E := by
  apply le_of_mul_le_mul_left _ (mul_pos tp pq)
  linarith only [mul_le_mul_of_nonneg_right exit ha,mul_le_mul_of_nonneg_left flux ep.le,
    mul_le_mul_of_nonneg_left occ (mul_pos ep pq).le]

theorem spare_scaled {ε : ℝ} (h : Fast.Comparisons k q) (hm : 0 ≤ m)
    (r : Ref k m E R v) (ep : 0 < ε) (lim : ratio k ≤ ε/40)
    {θ : ℝ} (tp : 0 < θ) (sel : 3*k 2 ≤ θ*(k 2+k 3+k 4))
    (jt : 20*θ*q ≤ ε*k 7) (oh : 20*θ*q ≤ ε*k 10) : R-Growth.Y k-ε*E/20 ≤ v 4 := by
  have hk := h.pos
  have n := r.hp.1
  obtain ⟨_,_,_,_,h7,_,_⟩ := Fast.raw_flux h hm r.hp
  have h5 : k 7*v 5 ≤ q*v 2 := by
    have p := r.hp.2 3
    have b := r.hp.2 5
    simp [envz_field] at p b
    linarith only [p,b,mul_nonneg hm (n 3).le,mul_nonneg hm (n 5).le,
      mul_le_mul_of_nonneg_right h.phos (n 2).le]
  have te : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun r.tv 0
  have tr : v 4+v 5+v 6+v 7 = R := congrFun r.tv 1
  have occ := occupancy hk sel (fun i => (n i).le) te (m := m) (by
    have z := r.hp.2 2
    simp [envz_field] at z
    linarith only [z]) hm
  have c := exit_bound tp ep h.scale (n 5).le h5 occ jt
  have o := exit_bound tp ep h.scale (n 7).le h7 occ oh
  have le₂ := mul_nonneg ep.le (show 0 ≤ E by linarith [n 0,n 1,n 2,n 3,n 5,n 7])
  have le₀ := mul_le_mul_of_nonneg_left (show v 0+v 7 ≤ E by
    linarith only [te,n 1,n 2,n 3,n 5]) ep.le
  rcases le_or_gt (v 6) (Growth.Y k) with le|gt
  · linarith only [le₂,mul_nonneg ep.le (n 2).le,tr,le,c,o,n 0,n 1,n 2,n 3,n 5,n 7]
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
  linarith only [high,le₂,le₀,mul_nonneg ep.le (n 2).le,te,o,n 0,n 1,n 2,n 3,n 5,n 7,(Growth.Y_pos hk),
    mul_le_mul_of_nonneg_right tau (n 2).le,mul_le_mul_of_nonneg_right b (n 7).le,
    mul_le_mul_of_nonneg_right lim (add_pos (n 0) (n 7)).le]

theorem spare (h : Fast.Comparisons k q) (hm : 0 ≤ m)
    (r : Ref k m E R v) : R-Growth.Y k-E/20 ≤ v 4 := by
  simpa using spare_scaled h hm r one_pos (Fast.ratio_le h) (θ:=1) one_pos (by linarith [h.select])
    (by simpa using h.transfer) (by simpa using h.hydro)

theorem foundation (h : Fast.Comparisons k q) (hm : 0 ≤ m) (he : 0 < E)
    (c : Core k m E R S)
    (st : m = 0 → ∀ u ∈ S, 0 < Critical.W k u) (r : Ref k m E R v) :
    Base k m E R q S v := by
  have hk := h.pos
  have n := r.hp.1
  obtain ⟨t,_,_,y,oh,_,_⟩ := Fast.raw_flux h hm r.hp
  refine ⟨h,he,hm,c,st,r,?_⟩
  have pos := add_pos_of_pos_of_nonneg h.scale hm
  have id := mul_div_cancel₀ (q+m) (hk 10).ne'
  apply le_of_mul_le_mul_right _ (mul_pos h.scale (n 2))
  linarith only [mul_le_mul_of_nonneg_left t (mul_pos (hk 8) (n 6)).le,
    mul_le_mul_of_nonneg_left y pos.le,
    mul_le_mul_of_nonneg_left oh (mul_pos (hk 9) (div_pos pos (hk 10))).le,
    congrArg (fun s => k 9*v 7*s) id]

theorem occ_supply {θ : ℝ} (sel : 3*k 2 ≤ θ*(k 2+k 3+k 4)) (d : Base k m E R q S v) (hu : u ∈ S) : 3*u 2 ≤ θ*E := by
  obtain ⟨z,hz,mx,eq⟩ := component_peak 2 d.core hu
  have n := d.core.nonneg z hz
  have te : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (d.core.totals _ hz) 0
  have occ := occupancy d.hk sel n te (m:=m) (by
    simp [velocity,envz_field] at eq
    linarith only [eq]) d.hm
  linarith only [occ,mx u hu]

theorem atp_supply (d : Base k m E R q S v) (hu : u ∈ S) : 3*u 2 ≤ E := by
  simpa using occ_supply (θ:=1) (by linarith [d.kin.select]) d hu

theorem pool_peak (d : Base k m E R q S v) (hu : u ∈ S) (a b : ℝ) :
    ∃ z ∈ S, a*velocity k m E R z 3+b*velocity k m E R z 5 = 0 ∧
      a*u 3+b*u 5 ≤ a*z 3+b*z 5 := by
  obtain ⟨z,hz,mx⟩ := d.core.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous (fun x : Species => a*x 3+b*x 5) by fun_prop).continuousOn
  refine ⟨z,hz,?_,mx hu⟩
  obtain ⟨f,hf,mem,df⟩ := d.core.lift _ hz
  have loc : IsLocalMax (fun t => a*f t 3+b*f t 5) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hf]
    exact mx (mem t)
  have j (i) := hasDerivAt_pi.mp (df 0) i
  have e := loc.hasDerivAt_eq_zero (((j 3).const_mul a).add ((j 5).const_mul b))
  rwa [hf] at e

theorem free_from_store (d : Base k m E R q S v) (hu : u ∈ S) {δ : ℝ} (bd : δ ≤ β k)
    {ε : ℝ} (ep : 0 < ε) (lim : ratio k ≤ ε/40) {θ : ℝ} (tp : 0 < θ) (sel : 3*k 2 ≤ θ*(k 2+k 3+k 4)) (hyd : 20*θ*q ≤ ε*k 10)
    (hyp : ∀ z ∈ S, L ≤ adjusted k δ z) : L-E-ε*E/24 ≤ u 4-u 3 := by
  obtain ⟨z,hz,mx⟩ := d.core.compact.exists_isMinOn ⟨u,hu⟩
    (show Continuous (fun x : Species => x 4-x 3) by fun_prop).continuousOn
  apply le_trans _ (mx hu)
  obtain ⟨f,hf,mem,df⟩ := d.core.lift _ hz
  have loc : IsLocalMin (fun t => f t 4-f t 3) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hf]
    exact mx (mem t)
  have j (i) := hasDerivAt_pi.mp (df 0) i
  have e := loc.hasDerivAt_eq_zero ((j 4).sub (j 3))
  rw [hf] at e
  simp [velocity,envz_field] at e
  have n := d.core.nonneg _ hz
  have te : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (d.core.totals _ hz) 0
  have tr : z 4+z 5+z 6+z 7 = R := congrFun (d.core.totals _ hz) 1
  have hk := d.hk
  have b : β k ≤ 1 := (div_le_one (add_pos (hk 9) (hk 10))).mpr (by linarith [hk 9])
  have tau : τ k ≤ 1 := (div_le_one (add_pos (hk 3) (hk 4))).mpr (by linarith [hk 4])
  have out : k 10*z 7 ≤ q*z 2 := by
    linarith only [e,mul_le_mul_of_nonneg_right d.kin.phos (n 2),
      mul_nonneg d.hm (show 0 ≤ R-z 4+z 3 by linarith only [tr,n 5,n 6,n 7,n 3])]
  have low := exit_bound tp ep d.pq (n 7) out (occ_supply sel d hz) hyd
  have l := hyp z hz
  unfold adjusted Critical.W at l
  dsimp only
  linarith only [l,te,n 0,n 1,n 2,n 3,n 5,n 7,low,mul_le_mul_of_nonneg_left (atp_supply d hz) ep.le,
    mul_le_mul_of_nonneg_left (show z 0+z 7 ≤ E by linarith only [te,n 1,n 2,n 3,n 5]) ep.le,
    mul_le_mul_of_nonneg_right tau (n 2),mul_le_mul_of_nonneg_right (bd.trans b) (n 7),
    mul_le_mul_of_nonneg_right lim (add_nonneg (n 0) (n 7))]

theorem room_on_core (d : Data k m E R q S v) (hu : u ∈ S) :
    R-Growth.Y k-21/20*E ≤ u 4-u 3 := by
  have pos := (Critical.coeff d.hk).2.2.1
  have a := free_from_store d.toBase hu le_rfl (ε := 1) one_pos (Fast.ratio_le d.kin) (θ:=1) one_pos (by linarith [d.kin.select])
    (by simpa using d.kin.hydro) fun _ hz =>
    Window.minimum d.hk d.he d.hm d.core d.stock pos le_rfl (Growth.Y_pos d.hk).le le_rfl hz
  linarith only [a,d.he]

set_option maxHeartbeats 1200000 in
theorem pool_occ {θ : ℝ} (sel : 3*k 2 ≤ θ*(k 2+k 3+k 4)) (d : Base k m E R q S v) (hu : u ∈ S) (ps : 0 < s)
    (floor : ∀ z ∈ S, s ≤ k 5*z 4) : 3*k 7*s*u 3 ≤ (k 6+s+k 7)*q*(θ*E) := by
  have a := add_pos (add_pos (d.hk 6) ps) (d.hk 7)
  have b := add_pos (d.hk 6) ps
  obtain ⟨z,hz,eq,bd⟩ := pool_peak d hu (k 6+s+k 7) (k 6+s)
  have n := d.core.nonneg _ hz
  have peak : u 3 ≤ z 3+z 5 := by
    apply le_of_mul_le_mul_left _ a
    linarith only [bd,mul_nonneg b.le (d.core.nonneg _ hu 5),mul_nonneg (d.hk 7).le (n 5)]
  have fl : 3*k 7*s*u 3 ≤ (k 6+s+k 7)*q*(θ*E) := by
    have low : s ≤ k 5*z 4 := floor z hz
    have t : 3*(k 4*z 2) ≤ q*(θ*E) := by
      linarith only [mul_le_mul_of_nonneg_left (occ_supply sel d hz) d.pq.le,
        mul_le_mul_of_nonneg_right d.kin.phos (n 2)]
    simp [velocity,envz_field] at eq
    linarith only [eq,mul_le_mul_of_nonneg_left t a.le,
      mul_le_mul_of_nonneg_left low (mul_nonneg (d.hk 7).le (n 3)),
      mul_le_mul_of_nonneg_left peak (mul_pos (d.hk 7) ps).le,
      mul_nonneg d.hm (mul_nonneg a.le (n 3)),mul_nonneg d.hm (mul_nonneg b.le (n 5))]
  exact fl

theorem pool_bound (d : Base k m E R q S v) (hu : u ∈ S) (ps : 0 < s)
    (floor : ∀ z ∈ S, s ≤ k 5*z 4) : 3*k 7*s*u 3 ≤ (k 6+s+k 7)*q*E := by
  simpa using pool_occ (θ:=1) (by linarith [d.kin.select]) d hu ps floor

theorem donor_flux (d : Data k m E R q S v) (hu : u ∈ S)
    (big : Growth.Y k+7*E ≤ R) :
    27/2*(k 5*u 3) ≤ q+k 6*(q/k 7)+k 5*v 4/20 := by
  let s := k 5*(9/2*E)
  have ps : 0 < s := mul_pos (d.hk 5) (mul_pos (by norm_num) d.he)
  have fl := pool_bound d.toBase hu ps fun z hz => mul_le_mul_of_nonneg_left
    (show 9/2*E ≤ z 4 by linarith only [big,room_on_core d hz,d.core.nonneg z hz 3,d.he]) (d.hk 5).le
  have cap : s ≤ k 5*v 4 := mul_le_mul_of_nonneg_left
    (by linarith only [spare d.kin d.hm d.ref,big,d.he]) (d.hk 5).le
  have l := mul_le_mul_of_nonneg_right d.kin.transfer ps.le
  have r := mul_le_mul_of_nonneg_left cap (d.hk 7).le
  have j := congrArg (fun x => k 6*E*x) (mul_div_cancel₀ q (d.hk 7).ne')
  apply le_of_mul_le_mul_left _ (mul_pos (d.hk 7) d.he)
  unfold s at fl l r
  linarith only [j,fl,mul_le_mul_of_nonneg_right l d.he.le,mul_le_mul_of_nonneg_right r d.he.le]

theorem fast_room (d : Data k m E R q S v)
    (fast : Growth.Y k+21/20*E+3*(q+k 6*(q/k 7))/k 5 ≤ R) :
    k 5*E+3*(q+k 6*(q/k 7)) ≤ k 5*v 4 := by
  have l : 3*(q+k 6*(q/k 7))/k 5 ≤ v 4-E := by linarith only [fast,spare d.kin d.hm d.ref]
  linarith only [(div_le_iff₀ (d.hk 5)).mp l]

theorem slow_room (d : Data k m E R q S v)
    (slow : 20*(k 5*v 4) ≤ 39*(q+k 6*(q/k 7))) : Growth.Y k+7*E ≤ R ∨ (∀ u ∈ S, 26*u 3 ≤ v 4) := by
  rcases d.reserve with big|fast|quant|tight
  · exact Or.inl big
  · linarith only [fast_room d fast,slow,mul_pos (d.hk 5) d.he,d.pq,mul_pos (d.hk 6) (div_pos d.pq (d.hk 7))]
  · linarith only [quant.1,slow,d.pq,mul_pos (d.hk 6) (div_pos d.pq (d.hk 7))]
  exact Or.inr tight

theorem fast_donor (d : Data k m E R q S v) (hu : u ∈ S)
    (fast : Growth.Y k+21/20*E+3*(q+k 6*(q/k 7))/k 5 ≤ R) :
    180*(k 5*u 3) ≤ 23*(k 5*v 4-3*(q+k 6*(q/k 7))) := by
  let s := 3*(q+k 6*(q/k 7))
  have ps : 0 < s := mul_pos (by norm_num) (add_pos d.pq (mul_pos (d.hk 6) (div_pos d.pq (d.hk 7))))
  have fl := pool_bound d.toBase hu ps fun z hz => by
    have j : s/k 5 ≤ z 4 := by
      unfold s
      linarith only [room_on_core d hz,fast,d.core.nonneg z hz 3]
    exact (div_le_iff₀' (d.hk 5)).mp j
  have id : 3*(q*k 6+q*k 7) = k 7*s := by
    unfold s
    linarith only [congrArg (fun t => k 6*t) (mul_div_cancel₀ q (d.hk 7).ne')]
  have p : 180*u 3 ≤ 23*E := by
    apply le_of_mul_le_mul_left _ (mul_pos (d.hk 7) ps)
    linarith only [fl,congrArg (fun t => E*t) id,
      mul_le_mul_of_nonneg_right d.kin.transfer (mul_pos ps d.he).le]
  linarith only [mul_le_mul_of_nonneg_left p (d.hk 5).le,fast_room d fast]

def smallW (ρ : ℝ) : Six := ![239/10,21,70,70+3*ρ,35,113/20]
def largeW (ρ η : ℝ) : Six := ![27/2-82/5*η,27/2,110,110+3*ρ,349/10,81/5]

theorem witness (d : Data k m E R q S v) (hx : x ∈ S) (ne : x ≠ v)
    (which : w = (smallW ((q+m)/k 10)) ∨ w = (largeW ((q+m)/k 10) (q/k 7))) :
    ∃ M, Bounds S v w M ∧ ∃ u ∈ S, ∃ i, Top k m E R v u w M i := by
  have gap := div_pos (add_pos_of_pos_of_nonneg d.pq d.hm) (d.hk 10)
  have hp := div_pos d.pq (d.hk 7)
  have hi : q/k 7 ≤ 1/20 := (div_le_iff₀ (d.hk 7)).mpr (by linarith [d.kin.transfer])
  have pw : ∀ i, 0 < w i := by
    intro i
    rcases which with rfl|rfl <;> fin_cases i <;> norm_num [smallW,largeW] <;> linarith only [gap,hp,hi]
  choose z hz s eq sign mag mx using fun i => peak d.core hx v i
  let b (i) := |coord (z i-v) i| / w i
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  have lim (u) (hu : u ∈ S) (j) : |coord (u-v) j| ≤ b i*w j :=
    (mx j _ hu).trans ((div_le_iff₀ (pw j)).mp (hi j (Finset.mem_univ j)))
  have pos : 0 < b i := by
    by_contra! n
    exact ne (separates (d.core.totals _ hx) d.ref.tv fun j =>
      abs_nonpos_iff.mp ((lim x hx j).trans (mul_nonpos_of_nonpos_of_nonneg n (pw j).le)))
  refine ⟨b i,⟨pos,lim,?_,?_,?_,?_,?_,?_,?_⟩,z i,hz i,i,
    by unfold b; rw [div_mul_cancel₀ _ (pw i).ne'],eq i⟩
  all_goals rcases which with rfl|rfl <;> norm_num [smallW,largeW] <;> linarith only [gap,hp,hi]

theorem direct (d : Data k m E R q S v) (b : Bounds S v w M) (hu : u ∈ S)
    {i : Fin 6} (top : Top k m E R v u w M i) :
    0 ≤ cost k m (k 5*v 4) (k 5*u 3) (k 8*u 0) (k 8*v 6) w i := by
  let s : ℝ := if 0 ≤ coord (u-v) i then 1 else -1
  have eq : s*coord (u-v) i = M*w i := by
    rw [← top.1]
    unfold s
    split
    · rename_i h; simp [abs_of_nonneg h]
    · rename_i h; simp [abs_of_neg (lt_of_not_ge h)]
  have p (j) : |s*coord (u-v) j| ≤ M*w j := by
    have a : |s*coord (u-v) j| = |coord (u-v) j| := by unfold s; split <;> simp
    exact a.le.trans (b.limits _ hu j)
  have hk := d.hk
  have n := d.core.nonneg _ hu
  have a := compare (m := m) (g := k 5*v 4) hk (mul_nonneg (hk 5).le (n 3))
    (mul_nonneg (hk 8).le (n 0)) (mul_pos (hk 8) (d.ref.hp.1 6)).le i eq p
  have sp : Window.split k u v (k 5*v 4) (k 5*u 3) (k 8*u 0) (k 8*v 6) := by constructor <;> ring
  rw [← dynamics (d.core.totals _ hu) d.ref.tv sp,
    show velocity k m E R v = 0 from funext d.ref.hp.2,sub_zero,top.2,mul_zero] at a
  exact nonneg_of_mul_nonneg_right a b.pos


end Mobile

end Window
end Rim
#print axioms Rim.Window.Mobile.direct
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
