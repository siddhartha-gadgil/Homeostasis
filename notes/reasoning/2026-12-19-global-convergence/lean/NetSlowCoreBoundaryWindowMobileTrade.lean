import NetSlowCoreBoundaryWindowMobileFloor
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
variable {q M ε θ ξ : ℝ} {w : Six}

theorem trade {X Q P g : ℝ} (xp : 0 < X) (qp : 0 < Q)
    (peak : 3*(X/10+4*Q)*P ≤ Q*X+(X/10+4*Q)*X/20)
    (floor : 9/20*X+4*Q ≤ g) : 180*P ≤ 23*(g-4/3*Q) := by
  have a : 3*P ≤ 17/100*X+Q := by
    apply le_of_mul_le_mul_left _ (show 0 < X/10+4*Q by positivity)
    linarith only [peak,sq_nonneg (X-35/2*Q),sq_nonneg Q]
  linarith only [a,floor,xp,qp]

set_option maxHeartbeats 1200000 in
theorem reduced_donor (lower : 1 ≤ ξ) (d : Base k m E R q S v) (r : Scale k q ε θ ξ) (reg : regime k E R q ε ξ) (hu : u ∈ S) :
    180*(k 5*u 3) ≤ 23*(k 5*v 4-4/3*(q+k 6*(q/k 7))) := by
  let Q := ξ*(q+k 6*(q/k 7))
  have ep := r.pos
  let s := ε*(k 5*E)/10+4*Q
  have p := mul_pos (d.hk 5) d.he
  have qp : 0 < Q := mul_pos (r.xp) (add_pos d.pq (mul_pos (d.hk 6) (div_pos d.pq (d.hk 7))))
  have ps : 0 < s := by unfold s; positivity
  have f := pool_occ r.sel d hu ps fun _ hz => core_floor d r reg hz
  have e : k 7*Q = ξ*(k 7*q+k 6*q) := by
    unfold Q
    linarith only [congrArg (fun t => ξ*k 6*t) (mul_div_cancel₀ q (d.hk 7).ne')]
  have big : q+k 6*(q/k 7) ≤ Q := by
    unfold Q
    exact le_mul_of_one_le_left (add_pos d.pq (mul_pos (d.hk 6) (div_pos d.pq (d.hk 7)))).le lower
  refine le_trans (trade (mul_pos ep p) qp ?_ (ref_floor d r reg)) (by linarith only [big])
  change 3*s*(k 5*u 3) ≤ Q*(ε*(k 5*E))+s*(ε*(k 5*E))/20
  have small := mul_le_mul_of_nonneg_right r.top (show 0 ≤ (k 6+k 7)*q*(k 5*E) from (mul_pos (mul_pos (add_pos (d.hk 6) (d.hk 7)) d.pq) p).le)
  apply le_of_mul_le_mul_left _ (d.hk 7)
  linarith only [mul_le_mul_of_nonneg_left f (d.hk 5).le,small,congrArg (fun t => t*ε*(k 5*E)) e,
    mul_le_mul_of_nonneg_right r.transfer (mul_pos ps p).le]

theorem occupancy_global (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hr : (1+ε/9)*Growth.Y k+ε*E/2+4*ξ*k 4*(k 6+k 7)/(k 5*k 7) ≤ R)
    (h : MobileRates k (k 4)) (r : Scale k (k 4) ε θ ξ)
    (extra : 1 ≤ ξ ∨ (Growth.Y k+7*ε*E ≤ R ∧ (24*k 5*ε*E ≤ k 1 ∨ 20*k 4 ≤ k 1 ∨ 30*k 5*k 7*R ≤ (46/5*k 1-126*k 0)*(k 6+k 7)))) : Cut.ClassGlobal k m E R := by
  have ep := r.pos
  have xp := r.xp
  have id : 4*ξ*k 4*(k 6+k 7)/(k 5*k 7) = 4*(ξ*(k 4+k 6*(k 4/k 7)))/k 5 := by
    have a := hk 5
    have b := hk 7
    field_simp
    ring
  rw [id] at hr
  have qp := add_pos (hk 4) (mul_pos (hk 6) (div_pos (hk 4) (hk 7)))
  have hy : Growth.Y k < R := by
    linarith only [hr,mul_pos ep he,mul_pos ep (Growth.Y_pos hk),div_pos (mul_pos (by norm_num : (0:ℝ) < 4) (mul_pos xp qp)) (hk 5)]
  have pr := (Growth.Y_pos hk).trans hy
  obtain ⟨v,hp,tv⟩ := steady hk hm he pr (fun _ => hy)
  apply Cut.class_global hk he pr hm (fun _ => hy)
  intro S c st x hx u hu
  have d := foundation h hm he c st (v := v) ⟨hp,tv⟩
  have reg : regime k E R (k 4) ε ξ := hr
  rcases extra with lower|⟨large,adp⟩
  swap
  · have small (z) (hz : z ∈ S) : z 3 ≤ 47/200*ε*E := by
      have n := d.core.nonneg z hz
      have tau : τ k ≤ 1 := (div_le_one (add_pos (hk 3) (hk 4))).mpr (by linarith [hk 4])
      linarith only [carry_cap d r reg hz,(carry_bounds h r n).1,
        mul_le_mul_of_nonneg_right tau (n 2),mul_nonneg (show 0 ≤ 1-ε/10 by linarith [r.one]) (n 5)]
    have tight (z) (hz : z ∈ S) : 26*z 3 ≤ v 4 := by
      linarith only [large,small z hz,
        spare_scaled h hm d.ref ep r.lim r.tp r.sel r.transfer r.hydro,mul_pos ep he]
    have data : Data k m E R (k 4) S v :=
      ⟨d,Or.inr (Or.inr (Or.inr tight)),fun _ => by
          rcases adp with bound|old
          · left
            intro z hz
            linarith only [bound,mul_le_mul_of_nonneg_left (small z hz) (hk 5).le,
              mul_pos (mul_pos (hk 5) ep) he]
          exact Or.inr (old.imp_right (fun a => ⟨tight,a⟩)),
        fun z hz => by linarith only [tight z hz,d.core.nonneg z hz 3]⟩
    rcases le_total (20*(k 5*v 4)) (39*(k 4+k 6*(k 4/k 7))) with slow|fast
    · exact (slow_rigid data hx slow).trans (slow_rigid data hu slow).symm
    exact (quick data hx fast).trans (quick data hu fast).symm
  have big := le_mul_of_one_le_left qp.le lower
  have a := ref_floor d r reg
  have p := mul_pos (hk 5) he
  have data : Data k m E R (k 4) S v := by
    refine ⟨d,Or.inr (Or.inr (Or.inl ⟨by linarith only [a,mul_pos ep p,qp,big],fun _ hz => reduced_donor lower d r reg hz⟩)),fun slow => by linarith only [a,mul_pos ep p,qp,big,slow],?_⟩
    intro z hz
    apply le_of_mul_le_mul_left _ (hk 5)
    linarith only [reduced_donor lower d r reg hz,a,mul_pos ep p,qp,big]
  have fast : 39*(k 4+k 6*(k 4/k 7)) ≤ 20*(k 5*v 4) := by linarith only [a,mul_pos ep p,qp,big]
  exact (quick data hx fast).trans (quick data hu fast).symm

theorem scaled_global (ep : 0 < ε) (one : ε ≤ 1) (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hr : (1+ε/9)*Growth.Y k+ε*E/2+4*k 4*(k 6+k 7)/(ε*k 5*k 7) ≤ R)
    (adp : 20*max (k 0) (k 4) ≤ ε*k 1) (atp : 2*k 2 ≤ k 3+k 4)
    (cat : 20*k 4 ≤ ε*min (k 7) (k 10)) : Cut.ClassGlobal k m E R := by
  rw [mul_min_of_nonneg _ _ ep.le] at cat
  obtain ⟨j,o⟩ := le_min_iff.mp cat
  have ub (i) := mul_le_of_le_one_left (hk i).le one
  have h : Fast.Comparisons k (k 4) :=
    ⟨hk,by linarith [ub 1,le_max_left (k 0) (k 4)],by linarith [ub 1,le_max_right (k 0) (k 4)],atp,le_rfl,j.trans (ub 7),o.trans (ub 10)⟩
  have lim : ratio k ≤ ε/40 := by
    rw [ratio, div_le_iff₀ (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))]
    linarith only [mul_le_mul_of_nonneg_right atp (hk 4).le,
      mul_le_mul_of_nonneg_right (show 20*k 4 ≤ ε*k 1 by linarith [le_max_right (k 0) (k 4)]) (add_pos (hk 3) (hk 4)).le]
  have prod : ratio k*k 0 ≤ ε*k 4/40 := by
    rw [ratio,div_mul_eq_mul_div,div_le_iff₀ (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))]
    linarith only [mul_le_mul_of_nonneg_right atp (mul_pos (hk 4) (hk 0)).le,
      mul_le_mul_of_nonneg_right (show 20*k 0 ≤ ε*k 1 by linarith [le_max_left (k 0) (k 4)]) (mul_pos (hk 4) (add_pos (hk 3) (hk 4))).le]
  have id : ε*(1/ε) = 1 := mul_one_div_cancel ep.ne'
  refine occupancy_global (ε:=ε) (θ:=1) (ξ:=1/ε) hk hm he ?_ (standard h) ?_ (Or.inl ((one_le_div ep).mpr one))
  · have a := hk 5
    have b := hk 7
    convert hr using 1
    field_simp
  exact ⟨ep,one,one_pos,one_div_pos.mpr ep,id.le,id.ge,by linarith,lim,by rwa [id,one_mul],
    by linarith only [prod,mul_le_mul_of_nonneg_left o ep.le],by simpa using j,by simpa using o⟩

theorem trade_global (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hr : 10/9*Growth.Y k+E/2+4*k 4*(k 6+k 7)/(k 5*k 7) ≤ R)
    (adp : 20*max (k 0) (k 4) ≤ k 1) (atp : 2*k 2 ≤ k 3+k 4)
    (cat : 20*k 4 ≤ min (k 7) (k 10)) : Cut.ClassGlobal k m E R := by
  apply scaled_global (ε := 1) one_pos le_rfl hk hm he _ _ atp _
  · rw [one_mul,one_mul]
    linarith only [hr]
  · simpa using adp
  · simpa using cat

theorem four_fifths (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hr : 4/5*E ≤ R) (hy : Growth.Y k ≤ 9/100*E)
    (eff : 20*k 4*(k 6+k 7) ≤ k 5*k 7*E)
    (adp : 20*max (k 0) (k 4) ≤ k 1) (atp : 2*k 2 ≤ k 3+k 4)
    (cat : 20*k 4 ≤ min (k 7) (k 10)) : Cut.ClassGlobal k m E R := by
  apply trade_global hk hm he _ adp atp cat
  have a : 4*k 4*(k 6+k 7)/(k 5*k 7) ≤ E/5 :=
    (div_le_iff₀ (mul_pos (hk 5) (hk 7))).mpr (by linarith only [eff])
  linarith only [a,hy,hr]

theorem excess_global {δ : ℝ} (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (pos : 0 < δ) (hr : Growth.Y k+δ ≤ R)
    (adp : 20*max (k 0) (k 4)*max δ (2/9*Growth.Y k+E) ≤ δ*k 1)
    (atp : 2*k 2 ≤ k 3+k 4)
    (cat : 20*k 4*max δ (2/9*Growth.Y k+E) ≤ δ*min (k 7) (k 10))
    (eff : 8*k 4*(k 6+k 7)*max δ (2/9*Growth.Y k+E) ≤ δ^2*k 5*k 7) :
    Cut.ClassGlobal k m E R := by
  let L := max δ (2/9*Growth.Y k+E)
  have low : δ ≤ L := le_max_left _ _
  have lp := pos.trans_le low
  have ep := div_pos pos lp
  have id : δ/L*L = δ := div_mul_cancel₀ _ lp.ne'
  apply scaled_global ep ((div_le_one lp).mpr low) hk hm he _ _ atp
  · apply le_of_mul_le_mul_right _ lp
    unfold L at id ⊢
    linarith only [cat,congrArg (fun t => t*min (k 7) (k 10)) id]
  · have a : δ/L*(2/9*Growth.Y k+E) ≤ δ :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) ep.le).trans_eq id
    have b : 4*k 4*(k 6+k 7)/(δ/L*k 5*k 7) ≤ δ/2 := by
      apply (div_le_iff₀ (mul_pos (mul_pos ep (hk 5)) (hk 7))).mpr
      apply le_of_mul_le_mul_right _ lp
      unfold L at id ⊢
      linarith only [eff,congrArg (fun t => δ*t*k 5*k 7) id]
    linarith only [a,b,hr]
  · apply le_of_mul_le_mul_right _ lp
    unfold L at id ⊢
    linarith only [adp,congrArg (fun t => t*k 1) id]

set_option maxHeartbeats 1200000 in
theorem relative_capture_global (ep : 0 < ε) (one : ε ≤ 1)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hr : (1+ε/9)*Growth.Y k+ε*E/2+4*k 4*(k 6+k 7)/(k 5*k 7) ≤ R)
    (a : 20*k 0 ≤ k 1) (cap : 40*k 4*k 2 ≤ ε*k 1*(k 3+k 4))
    (atp : 2*k 2 ≤ ε^2*(k 3+k 4))
    (cat : 20*k 4 ≤ min (k 7) (k 10)) : Cut.ClassGlobal k m E R := by
  obtain ⟨j,o⟩ := le_min_iff.mp cat
  have p := add_pos (hk 3) (hk 4)
  have e : ε^2 ≤ ε := by nlinarith
  have h : MobileRates k (k 4) :=
    ⟨hk,a,by linarith only [cap,mul_le_of_le_one_left (mul_pos (hk 1) p).le one],
      atp.trans (mul_le_of_le_one_left p.le (e.trans one)),le_rfl,j,o⟩
  have sel : 3*k 2 ≤ ε*(k 2+k 3+k 4) := by
    have aux : 0 ≤ (1-ε)*(2-ε) := mul_nonneg (by linarith) (by linarith)
    linarith only [mul_le_mul_of_nonneg_left atp (show 0 ≤ 3-ε by linarith),
      mul_nonneg aux (mul_pos ep p).le]
  have lim : ratio k ≤ ε/40 := by
    rw [ratio,div_le_iff₀ (mul_pos (hk 1) p)]
    linarith only [cap]
  have prod : ratio k*k 0 ≤ ε^2*k 4/40 := by
    rw [ratio,div_mul_eq_mul_div,div_le_iff₀ (mul_pos (hk 1) p)]
    linarith only [mul_le_mul_of_nonneg_right atp (mul_pos (hk 4) (hk 0)).le,
      mul_le_mul_of_nonneg_right a (mul_pos (sq_pos_of_pos ep) (mul_pos (hk 4) p)).le]
  refine occupancy_global (θ:=ε) (ξ:=1) hk hm he (by simpa using hr) h ?_ (Or.inl le_rfl)
  exact ⟨ep,one,ep,one_pos,by simpa using one,by simp,sel,lim,
    by linarith only [prod],
    by linarith only [prod,mul_le_mul_of_nonneg_left o (sq_nonneg ε)],
    by linarith only [mul_le_mul_of_nonneg_left j ep.le],
    by linarith only [mul_le_mul_of_nonneg_left o ep.le]⟩

theorem weak_capture_global (ep : 0 < ε) (one : ε ≤ 1)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hr : (1+ε/9)*Growth.Y k+ε*E/2+4*k 4*(k 6+k 7)/(k 5*k 7) ≤ R)
    (adp : 20*max (k 0) (k 4) ≤ k 1) (atp : 2*k 2 ≤ ε^2*(k 3+k 4))
    (cat : 20*k 4 ≤ min (k 7) (k 10)) : Cut.ClassGlobal k m E R := by
  apply relative_capture_global ep one hk hm he hr _ _ atp cat
  · linarith only [adp,le_max_left (k 0) (k 4)]
  have b : 20*k 4 ≤ k 1 := by linarith [le_max_right (k 0) (k 4)]
  have p := add_pos (hk 3) (hk 4)
  have e : ε^2 ≤ ε := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right atp (hk 4).le,
    mul_le_mul_of_nonneg_right b (mul_pos ep p).le,
    mul_le_mul_of_nonneg_right e (mul_pos (hk 4) p).le]

theorem weak_excess_global {δ : ℝ} (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (pos : 0 < δ) (hr : Growth.Y k+δ ≤ R)
    (adp : 20*max (k 0) (k 4) ≤ k 1)
    (atp : 2*k 2*(max δ (2/9*Growth.Y k+E))^2 ≤ δ^2*(k 3+k 4))
    (cat : 20*k 4 ≤ min (k 7) (k 10))
    (eff : 8*k 4*(k 6+k 7) ≤ δ*k 5*k 7) : Cut.ClassGlobal k m E R := by
  let L := max δ (2/9*Growth.Y k+E)
  have low : δ ≤ L := le_max_left _ _
  have lp := pos.trans_le low
  have ep := div_pos pos lp
  refine weak_capture_global ep ((div_le_one lp).mpr low) hk hm he ?_ adp ?_ cat
  · have a : δ/L*(2/9*Growth.Y k+E) ≤ δ :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) ep.le).trans_eq (div_mul_cancel₀ _ lp.ne')
    have b : 4*k 4*(k 6+k 7)/(k 5*k 7) ≤ δ/2 :=
      (div_le_iff₀ (mul_pos (hk 5) (hk 7))).mpr (by linarith only [eff])
    linarith only [a,b,hr]
  · rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos lp)]
    exact atp

set_option maxHeartbeats 1800000 in
theorem joint_load (ep : 0 < ε) (one : ε ≤ 1) (xp : 0 < ξ) (small : ξ ≤ 1)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hr : (1+ε/9)*Growth.Y k+ε*E/2+4*ξ*k 4*(k 6+k 7)/(k 5*k 7) ≤ R)
    (room : Growth.Y k+7*ε*E ≤ R)
    (a : 20*k 0 ≤ k 1) (load : 40*k 4*k 2 ≤ ε*k 1*(k 3+k 4))
    (b : (24*k 5*ε*E ≤ k 1 ∨ 20*k 4 ≤ k 1 ∨ 30*k 5*k 7*R ≤ (46/5*k 1-126*k 0)*(k 6+k 7)))
    (atp : 3*k 2 ≤ ε^2*ξ*(k 3+k 4))
    (cat : 20*k 4 ≤ min (k 7) (k 10)) : Cut.ClassGlobal k m E R := by
  obtain ⟨j,o⟩ := le_min_iff.mp cat
  have p := add_pos (hk 3) (hk 4)
  have tp := mul_pos ep xp
  have top := mul_le_of_le_one_right ep.le small
  have pp := mul_pos (sq_pos_of_pos ep) xp
  have sq := mul_le_of_le_one_right (sq_nonneg ε) small
  have e : ε^2*ξ ≤ ε*ξ := mul_le_mul_of_nonneg_right (by nlinarith) xp.le
  have cap := atp.trans (mul_le_mul_of_nonneg_right e p.le)
  have h : MobileRates k (k 4) :=
    ⟨hk,a,by linarith only [load,mul_le_of_le_one_left (mul_pos (hk 1) p).le one],
      by linarith only [cap,mul_le_of_le_one_left p.le (top.trans one),hk 2],le_rfl,j,o⟩
  have sel : 3*k 2 ≤ ε*ξ*(k 2+k 3+k 4) := by
    linarith only [cap,mul_pos tp (hk 2)]
  have lim : ratio k ≤ ε/40 := by
    rw [ratio,div_le_iff₀ (mul_pos (hk 1) p)]
    linarith only [load]
  have prod : ratio k*k 0 ≤ ε^2*ξ*k 4/40 := by
    rw [ratio,div_mul_eq_mul_div,div_le_iff₀ (mul_pos (hk 1) p)]
    linarith only [mul_le_mul_of_nonneg_right atp (mul_pos (hk 4) (hk 0)).le,
      mul_le_mul_of_nonneg_right a (mul_pos pp (mul_pos (hk 4) p)).le,
      mul_pos (hk 2) (mul_pos (hk 4) (hk 0))]
  refine occupancy_global (θ:=ε*ξ) hk hm he hr h ?_ (Or.inr ⟨room,b⟩)
  exact ⟨ep,one,tp,xp,top.trans one,le_rfl,sel,lim,
    by linarith only [prod],
    by linarith only [prod,mul_le_mul_of_nonneg_left o (sq_nonneg ε),mul_le_mul_of_nonneg_right sq (hk 4).le],
    by linarith only [mul_le_mul_of_nonneg_left j ep.le,mul_le_mul_of_nonneg_right top (hk 4).le],
    by linarith only [mul_le_mul_of_nonneg_left o ep.le,mul_le_mul_of_nonneg_right top (hk 4).le]⟩

theorem joint_global (ep : 0 < ε) (one : ε ≤ 1) (xp : 0 < ξ) (small : ξ ≤ 1)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hr : (1+ε/9)*Growth.Y k+ε*E/2+4*ξ*k 4*(k 6+k 7)/(k 5*k 7) ≤ R)
    (room : Growth.Y k+7*ε*E ≤ R)
    (adp : 20*max (k 0) (k 4) ≤ k 1) (atp : 3*k 2 ≤ ε^2*ξ*(k 3+k 4))
    (cat : 20*k 4 ≤ min (k 7) (k 10)) : Cut.ClassGlobal k m E R := by
  have b : 20*k 4 ≤ k 1 := by linarith [le_max_right (k 0) (k 4)]
  apply joint_load ep one xp small hk hm he hr room _ _ (Or.inr (Or.inl b)) atp cat
  · linarith only [adp,le_max_left (k 0) (k 4)]
  have p := add_pos (hk 3) (hk 4)
  have e : ε^2*ξ ≤ ε := (mul_le_of_le_one_right (sq_nonneg ε) small).trans (by nlinarith)
  linarith only [mul_le_mul_of_nonneg_right atp (hk 4).le,
    mul_le_mul_of_nonneg_right b (mul_pos ep p).le,mul_pos (hk 2) (hk 4),
    mul_le_mul_of_nonneg_right e (mul_pos (hk 4) p).le]

theorem joint_excess_global {δ : ℝ} (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (pos : 0 < δ) (hr : Growth.Y k+δ ≤ R)
    (adp : 20*max (k 0) (k 4) ≤ k 1)
    (atp : 3*k 2*(max δ (max (7*E) (2/9*Growth.Y k+E)))^2 ≤
      δ^2*min 1 (δ*k 5*k 7/(8*k 4*(k 6+k 7)))*(k 3+k 4))
    (cat : 20*k 4 ≤ min (k 7) (k 10)) : Cut.ClassGlobal k m E R := by
  let L := max δ (max (7*E) (2/9*Growth.Y k+E))
  let ξ := min 1 (δ*k 5*k 7/(8*k 4*(k 6+k 7)))
  have low : δ ≤ L := le_max_left _ _
  have lp := pos.trans_le low
  have ep := div_pos pos lp
  have dp := mul_pos (mul_pos (show (0:ℝ) < 8 by norm_num) (hk 4)) (add_pos (hk 6) (hk 7))
  have xp : 0 < ξ := lt_min one_pos (div_pos (mul_pos (mul_pos pos (hk 5)) (hk 7)) dp)
  have bound {z : ℝ} (le : z ≤ max (7*E) (2/9*Growth.Y k+E)) : δ/L*z ≤ δ :=
    (mul_le_mul_of_nonneg_left (le.trans (le_max_right _ _)) ep.le).trans_eq (div_mul_cancel₀ _ lp.ne')
  refine joint_global ep ((div_le_one lp).mpr low) xp (min_le_left _ _) hk hm he ?_ ?_ adp ?_ cat
  · have eff : ξ ≤ δ*k 5*k 7/(8*k 4*(k 6+k 7)) := min_le_right _ _
    have b : 4*ξ*k 4*(k 6+k 7)/(k 5*k 7) ≤ δ/2 :=
      (div_le_iff₀ (mul_pos (hk 5) (hk 7))).mpr (by linarith only [(le_div_iff₀ dp).mp eff])
    linarith only [bound (le_max_right _ _),b,hr]
  · linarith only [bound (le_max_left _ _),hr]
  rw [div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos lp)]
  exact atp

end Mobile
end Window
end Rim
#print axioms Rim.Window.Mobile.trade_global
#print axioms Rim.Window.Mobile.four_fifths
#print axioms Rim.Window.Mobile.scaled_global
#print axioms Rim.Window.Mobile.excess_global
#print axioms Rim.Window.Mobile.occupancy_global
#print axioms Rim.Window.Mobile.weak_capture_global
#print axioms Rim.Window.Mobile.weak_excess_global
#print axioms Rim.Window.Mobile.joint_global
#print axioms Rim.Window.Mobile.joint_excess_global
#print axioms Rim.Window.Mobile.relative_capture_global
#print axioms Rim.Window.Mobile.joint_load
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
