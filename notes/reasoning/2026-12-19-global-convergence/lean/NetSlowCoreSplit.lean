import NetSlowCoreTilt
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

theorem tilt_order (hk : ∀ i, 0 < k i) (he : 0 < E) (hm : 0 ≤ m)
    (hs : Core k m E R S) (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (hu : u ∈ S) (hv : v ∈ S) (pb : 0 < b) (pg : 0 < g) (pβ : 0 < β) (pt : 0 ≤ T)
    (hd : k 0*d=1) (hg : k 2*g=k 1*d) (hb : k 4*b=k 3*g) (be : β*(k 9+k 10)=k 10)
    (hi : IsMaxOn (tilt k b g d β T) S u) (lo : IsMinOn (tilt k b g d β T) S v)
    (pos : 0 < tilt k b g d β T u) (gap : tilt k b g d β T v < tilt k b g d β T u)
    (a : T < u 6) (c : v 6 < T) (ord : u 5 < v 5) : False := by
  have x := tilt_zero hs hu (Or.inr hi) hd hg hb be
  have y := tilt_zero hs hv (Or.inl lo) hd hg hb be
  have p := mul_pos pβ (hk 8)
  have strict : 0 < m*(tilt k b g d β T u+β*k 8*T*(b+g)*E)+β*k 8*u 0*(u 6-T) := by
    rcases hm.eq_or_lt with h|h
    · subst m
      rw [zero_mul,zero_add]
      exact mul_pos (mul_pos p (Core.adp hk he hs u hu (hw rfl u hu))) (sub_pos.mpr a)
    exact add_pos_of_pos_of_nonneg (mul_pos h (add_pos_of_pos_of_nonneg pos
      (mul_nonneg (mul_nonneg (mul_nonneg p.le pt) (add_pos pb pg).le) he.le)))
      (mul_nonneg (mul_nonneg p.le (hs.nonneg u hu 0)) (sub_nonneg.mpr a.le))
  have l : 0 < (1-β*k 8*T*(b+g))*k 7 := by
    by_contra! h
    linarith only [strict,x,mul_nonpos_of_nonpos_of_nonneg h (hs.nonneg u hu 5)]
  linarith only [x,y,mul_lt_mul_of_pos_left ord l,mul_le_mul_of_nonneg_left gap.le hm,
    mul_nonneg (mul_nonneg p.le (hs.nonneg v hv 0)) (sub_nonneg.mpr c.le),
    mul_nonneg (mul_nonneg p.le (hs.nonneg u hu 0)) (sub_nonneg.mpr a.le)]

set_option maxHeartbeats 1200000 in
theorem weighted_split {H : ℝ} (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hs : Core k m E R S) (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pβ : 0 < β) (one : β ≤ 1)
    (hd : k 0*d=1) (hg : k 2*g=k 1*d) (hb : k 4*b=k 3*g) (be : β*(k 9+k 10)=k 10)
    (cap : ∀ z ∈ S, β*k 8*Cut.total z ≤ H)
    (pG : 0 < G) (pz : 0 ≤ Z) (mob : ∀ y ∈ S, mobile y ≤ Z)
    (gz : G*Z ≤ (k 6+k 7+m)*E)
    (exit : k 6+k 7+m ≤ G/16) (small : 2*(k 5*E) ≤ G/16)
    (loss : 2*k 5*k 10*Z ≤ G*(k 6+k 7+m))
    (margin : k 5*((1+H*(b+g+d))*E) ≤ G/32) :
    (∀ y ∈ S, G/32 < available k R y) ∨ (∀ y ∈ S, available k R y < 3*G) := by
  by_contra! bad
  obtain ⟨⟨i,hi,ai⟩,⟨j,hj,aj⟩⟩ := bad
  let t := (Cut.total i+Cut.total j)/2
  have nt (z : Species) (hz : z ∈ S) : 0 ≤ Cut.total z :=
    add_nonneg (hs.nonneg z hz 6) (hs.nonneg z hz 7)
  have pt : 0 ≤ t := div_nonneg (add_nonneg (nt i hi) (nt j hj)) (by norm_num)
  have ct : β*k 8*t ≤ H := by unfold t; linarith only [cap i hi,cap j hj]
  have cont : Continuous (tilt k b g d β t) := by unfold tilt lag read Cut.total; fun_prop
  obtain ⟨x,hx,mx⟩ := hs.compact.exists_isMaxOn ⟨i,hi⟩ cont.continuousOn
  obtain ⟨y,hy,my⟩ := hs.compact.exists_isMinOn ⟨j,hj⟩ cont.continuousOn
  have lim (z : Species) (hz : z ∈ S) := weighted_tilt_margin hk hs hz pb pg pd pβ one pt ct
  have dx : Cut.total i ≤ tilt k b g d β t x+(1+H*(b+g+d))*E :=
    (lim i hi).2.trans (add_le_add (mx hi) le_rfl)
  have dy : tilt k b g d β t y ≤ Cut.total j := (my hj).trans (lim j hj).1
  have ax := (lim x hx).1
  have ay := (lim y hy).2
  unfold available at ai aj
  have mul (a b : ℝ) (h : a ≤ b) := mul_le_mul_of_nonneg_left h (hk 5).le
  have a : available k R x ≤ G/16 := by
    unfold available
    linarith only [ai,margin,mul _ _ (dx.trans (add_le_add ax le_rfl))]
  have c : 2*G ≤ available k R y := by
    unfold available
    linarith only [aj,margin,mul _ _ (ay.trans (add_le_add dy le_rfl)),pG]
  have ord := occupancy_order hk hm he hs hx hy pG pz mob gz exit small loss a c
  have high : t+E < tilt k b g d β t x := by
    apply lt_of_mul_lt_mul_left _ (hk 5).le
    unfold t
    linarith only [pG,ai,aj,margin,small,mul _ _ dx]
  have low : Cut.total y < t := by
    apply lt_of_mul_lt_mul_left _ (hk 5).le
    unfold t
    linarith only [pG,ai,aj,margin,mul _ _ (ay.trans (add_le_add dy le_rfl))]
  have mass : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun (hs.totals x hx) 0
  have n := hs.nonneg x hx
  have z : x 7 ≤ E := by linarith only [mass,n 0,n 1,n 2,n 3,n 5]
  refine tilt_order hk he hm hs hw hx hy pb pg pβ pt hd hg hb be mx my
    (by linarith only [high,he,pt]) (by linarith only [high,he,low,(lim y hy).1]) ?_ ?_ ord
  · unfold Cut.total at ax
    linarith only [ax,z,high]
  unfold Cut.total at low
  linarith only [low,hs.nonneg y hy 7]

theorem availability_split {H : ℝ} (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hs : Core k m E R S) (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pβ : 0 < β) (one : β ≤ 1)
    (hd : k 0*d=1) (hg : k 2*g=k 1*d) (hb : k 4*b=k 3*g) (be : β*(k 9+k 10)=k 10)
    (cap : ∀ z ∈ S, k 8*Cut.total z ≤ H)
    (pG : 0 < G) (pz : 0 ≤ Z) (mob : ∀ y ∈ S, mobile y ≤ Z)
    (gz : G*Z ≤ (k 6+k 7+m)*E)
    (exit : k 6+k 7+m ≤ G/16) (small : 2*(k 5*E) ≤ G/16)
    (loss : 2*k 5*k 10*Z ≤ G*(k 6+k 7+m))
    (margin : k 5*((1+H*(b+g+d))*E) ≤ G/32) :
    (∀ y ∈ S, G/32 < available k R y) ∨ (∀ y ∈ S, available k R y < 3*G) := by
  apply weighted_split hk hm he hs hw pb pg pd pβ one hd hg hb be _
    pG pz mob gz exit small loss margin
  intro z hz
  have n : 0 ≤ Cut.total z := add_nonneg (hs.nonneg z hz 6) (hs.nonneg z hz 7)
  linarith only [cap z hz,mul_le_mul_of_nonneg_right one (mul_nonneg (hk 8).le n)]

#print axioms weighted_split
#print axioms tilt_order
#print axioms availability_split
end
end GlobalEnvZ.Crossing.Net.SlowCore
