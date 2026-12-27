import AreaReturn
import FlatSignal
namespace GlobalEnvZ.Area
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species} {p : Species}

open Sensor
variable {z : ℝ → Species}

def excursion (o : Flat.Observer) (a b L s : ℝ) (z : ℝ → Species) :=
  (∃ t ∈ Icc s (s+L), o.read (z t) < a) ∧ (∃ t ∈ Icc s (s+L), b < o.read (z t))

theorem nearby_time (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : Orbit k m E R z) {t : ℝ} (ht : 0 ≤ t) {V : Set Species} (hv : V ∈ 𝓝 (z t)) :
    ∀ᶠ n in 𝓝 m, ∀ y, Orbit k n E R y → y 0 = z 0 → y t ∈ V := by
  have v : Robust.valid (k,m,E,R) := ⟨hk,hm,he,hr⟩
  have c : Continuous (fun a : ℝ => (k,a,E,R)) := by fun_prop
  obtain ⟨ε,pos,ball⟩ := Metric.mem_nhds_iff.mp hv
  filter_upwards [c.continuousAt.eventually (Robust.compare v (pool_compact E R) ht pos)]
    with n near y oy eq
  exact ball (Metric.mem_ball.mpr (near y oy.mem (fun u hu => (oy u hu).2.2) z eq.symm
    (fun u hu => (h u hu).1) (fun u hu => (h u hu).2.2)))

theorem nearby_blocks (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : Orbit k m E R z) {o : Flat.Observer} {a b L : ℝ} (hl : 0 < L)
    (swing : ∀ s, excursion o a b L s z) (N : ℕ) :
    ∀ᶠ n in 𝓝 m, ∀ y, Orbit k n E R y → y 0 = z 0 →
      ∀ i : ℕ, i < N → excursion o a b L (2*L*i) y := by
  induction N with
  | zero => exact Eventually.of_forall fun n y _ _ i hi => (Nat.not_lt_zero _ hi).elim
  | succ N ih =>
    obtain ⟨⟨u,hu,lu⟩,v,hv,lv⟩ := swing (2*L*N)
    have p : 0 ≤ 2*L*N := by positivity
    have f := nearby_time hk hm he hr h (p.trans hu.1)
      (o.continuous.continuousAt.preimage_mem_nhds (gt_mem_nhds lu))
    have g := nearby_time hk hm he hr h (p.trans hv.1)
      (o.continuous.continuousAt.preimage_mem_nhds (lt_mem_nhds lv))
    filter_upwards [ih,f,g] with n e l r y oy eq i hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with a|a
    · subst i
      exact ⟨⟨u,hu,l y oy eq⟩,v,hv,r y oy eq⟩
    exact e y oy eq i a

/-- The same preparation exhibits arbitrarily many separated excursions
on the stable side and an approximate return after them. -/
theorem long_transients (hk : ∀ i, 0 < k i) (hm : 0 < m) (hr : 0 < R)
    {b : ℝ} (hb : R ≤ b) (bad : ¬series (k,m,R)) :
    ∃ M r E x, m ≤ M ∧ 0 < r ∧ r ≤ b ∧ 0 < E ∧ x ∈ pool E r ∧
      (∀ n > M, ∀ w : ℝ, 0 < w → w ≤ b → series (k,n,w)) ∧
      ∀ o : Flat.Observer, ∃ a c L : ℝ, a < c ∧ 0 < L ∧
        ∀ N : ℕ, ∀ ε > (0:ℝ), ∃ j : ℕ, 2*L*N < j ∧
          ∀ᶠ n in 𝓝[>] M, ∃ y q, Orbit k n E r y ∧ y 0 = x ∧
            Growth.PositiveSteady k n E r q ∧ Tendsto y atTop (𝓝 q) ∧
            dist (y j) x < ε ∧ ∀ i : ℕ, i < N → excursion o a c L (2*L*i) y := by
  obtain ⟨M,r,E,p,T,hM,hz,hb',he,_,min,no,sub,_,above⟩ := last_obstruction hk hm hr hb bad
  obtain ⟨z,mz,dz,rec⟩ := sampled_recurrence min.1 (d := 1) zero_le_one
  have mp := hm.trans_le hM
  have co := min.1.1
  have orb : Orbit k M E r z := fun t _ => ⟨co.nonneg _ (mz t),co.totals _ (mz t),dz t⟩
  have x := orb.mem 0 le_rfl
  refine ⟨M,r,E,z 0,hM,hz,hb',he,x,above,?_⟩
  intro o
  obtain ⟨a,c,L,ac,hl,swing⟩ := o.recurring_signal hk mp he min sub no
  refine ⟨a,c,L,ac,hl,?_⟩
  intro N ε hε
  have f := rec.frequently (Metric.ball_mem_nhds _ hε)
  obtain ⟨j,hj,hj'⟩ := (f.and_eventually
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*L*N)))).exists
  have near := nearby_time hk mp he hz orb (Nat.cast_nonneg j)
    (Metric.isOpen_ball.mem_nhds (show z j ∈ Metric.ball (z 0) ε by simpa using hj))
  have blocks := nearby_blocks hk mp he hz orb (o := o) (a := a) (b := c) hl
    (swing z mz dz) N
  refine ⟨j,hj',?_⟩
  filter_upwards [self_mem_nhdsWithin,near.filter_mono nhdsWithin_le_nhds,
    blocks.filter_mono nhdsWithin_le_nhds] with n hn close pulses
  have pos := mp.trans (show M < n from hn)
  obtain ⟨y,eq,oy⟩ := orbit_exists hk pos.le he hz x
  obtain ⟨q,hq,st⟩ := (above n hn r hz hb').2 E he
  have lim := st.1 y ⟨(oy 0 le_rfl).1,fun e => (pos.ne' e).elim⟩
    (fun t ht => (oy t ht).2.2)
  exact ⟨y,q,oy,eq,hq,lim,close y oy eq,pulses y oy eq⟩

#print axioms long_transients

end
end GlobalEnvZ.Area
