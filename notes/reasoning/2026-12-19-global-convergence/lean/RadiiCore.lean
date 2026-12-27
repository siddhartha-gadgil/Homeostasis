import RadiiLift
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M N d L : ℝ} {x p : Species} {S : Set Species}

def ratio (k : Nine.Rates) (m M N d L : ℝ) (p x : Species) (i j : Fin 6) :=
  (node (x-p) i-node (x-p) j)/(w k m M N d L i+w k m M N d L j)

theorem maximum (h : Area.Support k m E R S) (p : Species) (M N d L : ℝ) :
    ∃ x ∈ S, ∃ i j, ∀ y ∈ S, ∀ a b, ratio k m M N d L p y a b ≤ ratio k m M N d L p x i j := by
  let f (q : Fin 6 × Fin 6) (y : Species) := ratio k m M N d L p y q.1 q.2
  have c (q : Fin 6 × Fin 6) : Continuous (f q) := by unfold f ratio node coord; fun_prop
  choose y hy best using fun q => h.compact.exists_isMaxOn h.ne (c q).continuousOn
  obtain ⟨q,hq⟩ := Finite.exists_max (fun q => f q (y q))
  exact ⟨y q,hy q,q.1,q.2,fun z hz a b => (best (a,b) hz).trans (hq (a,b))⟩

def Reserve (M N d L : ℝ) (p x : Species) :=
  x 4*(M+d-L)+p 3*(N-L) ≤ 0

theorem full_reserve (f : max (M+d) N ≤ L) (hp : 0 ≤ p) (hx : 0 ≤ x) : Reserve M N d L p x :=
  add_nonpos (mul_nonpos_of_nonneg_of_nonpos (hx 4) (sub_nonpos.mpr (max_le_iff.mp f).1))
    (mul_nonpos_of_nonneg_of_nonpos (hp 3) (sub_nonpos.mpr (max_le_iff.mp f).2))

theorem Frame.fit (a : Frame k m M N d L) (hx : 0 ≤ x) (hp : 0 ≤ p)
    (f : Reserve M N d L p x) : Fit (a.rates hx hp) M N d L := by
  unfold Reserve at f
  unfold Fit rates
  dsimp
  linarith only [mul_le_mul_of_nonneg_left f (a.pos 5).le]

theorem Frame.strict (t : Frame k m M N d L) (h : Area.Support k m E R S)
    (hp : Growth.PositiveSteady k m E R p) {s : ℝ} (ps : 0 < s)
    (bound : ∀ y ∈ S, |stock (y-p)| ≤ s)
    (mx : ∀ y ∈ S, ∀ i j, ratio k m M N d L p y i j ≤ s) (hx : x ∈ S) (fit : Reserve M N d L p x)
    (guard : Safe k m N (k 8*p 6)) :
    ∀ i j, node (x-p) i-node (x-p) j < (w k m M N d L i+w k m M N d L j)*s := by
  have xp : 0 ≤ p := fun i => (hp.1 i).le
  have tx := (h.totals _ hx).trans (Critical.equilibrium_totals t.growth p hp.2).symm
  have box (y) (hy : y ∈ S) (i j) :
      node (y-p) i-node (y-p) j ≤ (w k m M N d L i+w k m M N d L j)*s := by
    rw [mul_comm]
    exact (div_le_iff₀ (add_pos (t.wp i) (t.wp j))).mp (mx y hy i j)
  obtain ⟨l,u⟩ := abs_le.mp (bound x hx)
  apply t.no_pair (t.rates (h.nn _ hx) xp) (t.fit _ _ fit) guard _ ps l u (box x hx)
  intro i j tie
  obtain ⟨z,hz,hd,hs⟩ := h.curve x hx
  have peak : IsLocalMax (fun r => node (z r-p) i-node (z r-p) j) 0 := by
    filter_upwards [hs] with r hr
    change node (z r-p) i-node (z r-p) j ≤ node (z 0-p) i-node (z 0-p) j
    rw [hz,tie]
    exact box _ hr i j
  have diff := hasDerivAt_pi.mp (coord_deriv hd p 1)
  have e := peak.hasDerivAt_eq_zero ((diff i.castSucc).sub (diff j.castSucc))
  have f := t.rows (E := E) (R := R) (h.nn _ hx) xp tx
  have zero : velocity k m E R p = 0 := funext hp.2
  simp only [zero,sub_zero] at f
  unfold node at *
  linarith only [e,f i,f j]

theorem Frame.singleton_of_gap (t : Frame k m M N d L) (h : Area.Support k m E R S)
    (hp : Growth.PositiveSteady k m E R p)
    (fit : ∀ z ∈ S, Reserve M N d L p z) (guard : Safe k m N (k 8*p 6))
    (gap : ∀ s : ℝ, 0 < s → (∀ z ∈ S, |stock (z-p)| ≤ s) →
      (∀ z ∈ S, ∀ i j, node (z-p) i-node (z-p) j < (w k m M N d L i+w k m M N d L j)*s) →
      ∀ y ∈ S, (m+k 0+k 1)*stock (y-p) = k 1*(node (y-p) 3-node (y-p) 0)+
        k 0*(node (y-p) 4-node (y-p) 5) → |stock (y-p)| < s) : ∀ y ∈ S, y = p := by
  obtain ⟨x,hx,i,j,mx⟩ := maximum h p M N d L
  obtain ⟨y,hy,best⟩ := h.compact.exists_isMaxOn h.ne
    (show Continuous (fun y => |stock (y-p)|) by unfold stock; fun_prop).continuousOn
  let s := max (ratio k m M N d L p x i j) |stock (y-p)|
  have bound (z) (hz : z ∈ S) : |stock (z-p)| ≤ s := (best hz).trans (le_max_right _ _)
  have box (z) (hz : z ∈ S) (a b) : ratio k m M N d L p z a b ≤ s :=
    (mx z hz a b).trans (le_max_left _ _)
  have totals (z) (hz : z ∈ S) := (h.totals _ hz).trans (Critical.equilibrium_totals t.growth p hp.2).symm
  suffices ns : s ≤ 0 by
    intro z hz
    apply equal (totals z hz) (abs_nonpos_iff.mp ((bound z hz).trans ns))
    intro a b
    have q := (div_le_iff₀ (add_pos (t.wp a) (t.wp b))).mp ((box z hz a b).trans ns)
    simpa using q
  by_contra! pos
  have strict := fun z hz => t.strict h hp pos bound box (x := z) hz
    (fit z hz) guard
  have lt : ratio k m M N d L p x i j < s := by
    apply (div_lt_iff₀ (add_pos (t.wp i) (t.wp j))).mpr
    rw [mul_comm]
    exact strict x hx i j
  have eq : s = |stock (y-p)| := max_eq_right (by
    by_contra! a
    exact (lt_irrefl _ (lt.trans_le (max_le le_rfl a.le))))
  obtain ⟨z,hz,hd,hs⟩ := h.curve y hy
  have peak : IsLocalMax (fun r => |stock (z r-p)|) 0 := by
    filter_upwards [hs] with r hr
    change |stock (z r-p)| ≤ |stock (z 0-p)|
    rw [hz,← eq]
    exact bound _ hr
  have dif := hasDerivAt_pi.mp (hd.sub_const p)
  have a : HasDerivAt (fun r => stock (z r-p)) (stock (velocity k m E R y)) 0 :=
    (dif 0).add (dif 7)
  have nz : stock (z 0-p) ≠ 0 := by rw [hz]; exact abs_pos.mp (eq ▸ pos)
  have zero : stock (velocity k m E R y) = 0 := by
    rcases lt_or_gt_of_ne nz with l|l
    · have e : IsLocalMin (fun r => stock (z r-p)) 0 := by
        filter_upwards [peak] with r hr
        change |stock (z r-p)| ≤ |stock (z 0-p)| at hr
        rw [abs_of_neg l] at hr
        exact (neg_le_neg_iff.mp ((neg_le_abs _).trans hr))
      exact e.hasDerivAt_eq_zero a
    have e : IsLocalMax (fun r => stock (z r-p)) 0 := by
      filter_upwards [peak] with r hr
      change |stock (z r-p)| ≤ |stock (z 0-p)| at hr
      rw [abs_of_pos l] at hr
      exact (le_abs_self _).trans hr
    exact e.hasDerivAt_eq_zero a
  have row := stock_row (k := k) (m := m) (E := E) (R := R) (totals y hy)
  rw [show velocity k m E R p = 0 from funext hp.2,sub_zero,zero] at row
  exact (gap s pos bound strict y hy (by linarith only [row])).ne eq.symm

theorem Test.singleton (t : Test k m M N d L) (h : Area.Support k m E R S)
    (hp : Growth.PositiveSteady k m E R p) : ∀ y ∈ S, y = p := by
  apply t.singleton_of_gap h hp (fun _ hz => full_reserve t.full (fun i => (hp.1 i).le) (h.nn _ hz))
    (safe_full t.pos t.growth t.cap _)
  intro s pos _ strict y hy eq
  exact t.feedback_gap _ pos (strict y hy) eq

#print axioms Frame.singleton_of_gap
#print axioms Test.singleton
end
end GlobalEnvZ.Width.Radii
