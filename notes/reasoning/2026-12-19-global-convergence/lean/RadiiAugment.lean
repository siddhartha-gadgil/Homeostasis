import RadiiShift
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d L : ℝ} {x p : Species} {S : Set Species}

variable {N t : ℝ}

def distance (t : ℝ) (z : Species) (i : Fin 6) := delta (node z) (stock z) t i

theorem Shift.drift (a : Shift k m M N d L t) (hx : 0 ≤ x) (hp : 0 ≤ p)
    (tx : envzCons x = envzCons p) (i : Fin 6) :
    distance t (velocity k m E R x - velocity k m E R p) i =
    flow k (a.rates hx hp) (node (x-p)) (stock (x-p)) i -
    correction k (node (x-p)) (stock (x-p)) t - m * distance t (x-p) i := by
  unfold distance delta correction
  rw [a.rows hx hp tx,a.rows hx hp tx,stock_row tx]
  have e : flow k (a.rates hx hp) (node (x-p)) (stock (x-p)) 5 =
      k 10*(node (x-p) 4-node (x-p) 5) := rfl
  rw [e,← a.cancel]
  ring

theorem distance_peak (h : Area.Support k m E R S) (hx : x ∈ S) (i : Fin 6)
    (nz : distance t (x-p) i ≠ 0)
    (top : ∀ z ∈ S, |distance t (z-p) i| ≤ |distance t (x-p) i|) :
    distance t (velocity k m E R x) i = 0 := by
  obtain ⟨z,hz,hd,hs⟩ := h.curve x hx
  have diff := hasDerivAt_pi.mp (coord_deriv hd p 1)
  have dif := hasDerivAt_pi.mp (hd.sub_const p)
  have a : HasDerivAt (fun r => distance t (z r-p) i) (distance t (velocity k m E R x) i) 0 :=
    ((diff i.castSucc).sub (diff (5 : Fin 6).castSucc)).add (((dif 0).add (dif 7)).const_mul t)
  rcases lt_or_gt_of_ne nz with l|l
  · have e : IsLocalMin (fun r => distance t (z r-p) i) 0 := by
      filter_upwards [hs] with r hr
      change distance t (z 0-p) i ≤ distance t (z r-p) i
      rw [hz]
      have b := top _ hr
      rw [abs_of_neg l] at b
      exact neg_le_neg_iff.mp ((neg_le_abs _).trans b)
    exact e.hasDerivAt_eq_zero a
  have e : IsLocalMax (fun r => distance t (z r-p) i) 0 := by
    filter_upwards [hs] with r hr
    change distance t (z r-p) i ≤ distance t (z 0-p) i
    rw [hz]
    have b := top _ hr
    rw [abs_of_pos l] at b
    exact (le_abs_self _).trans b
  exact e.hasDerivAt_eq_zero a

theorem Shift.singleton (a : Shift k m M N d L t) (h : Area.Support k m E R S)
    (hp : Growth.PositiveSteady k m E R p)
    (guard : Safe k m N (k 8*p 6)) (fit : ∀ z ∈ S, Reserve M N d L p z) : ∀ y ∈ S, y = p := by
  obtain ⟨x,hx,i,j,mx⟩ := maximum h p M N d L
  let W (l) := w k m M N d L l+(t-N)
  have pw (l) : 0 < W l := add_pos (a.wp l) (sub_pos.mpr a.room)
  let f (l) (z : Species) := |distance t (z-p) l|/W l
  have c (l) : Continuous (f l) := by unfold f distance delta node stock coord; fun_prop
  choose y hy best using fun l => h.compact.exists_isMaxOn h.ne (c l).continuousOn
  obtain ⟨l,hl⟩ := Finite.exists_max (fun i => f i (y i))
  let s := max (ratio k m M N d L p x i j) (f l (y l))
  have box (z) (hz : z ∈ S) (u v) : ratio k m M N d L p z u v ≤ s :=
    (mx z hz u v).trans (le_max_left _ _)
  have bound (z) (hz : z ∈ S) (u) : |distance t (z-p) u| ≤ W u*s := by
    rw [mul_comm]
    exact (div_le_iff₀ (pw u)).mp ((best u hz).trans ((hl u).trans (le_max_right _ _)))
  have abs (z) (hz : z ∈ S) : |stock (z-p)| ≤ s := by
    have e := bound z hz 5
    change |node (z-p) 5-node (z-p) 5+t*stock (z-p)| ≤ (N+(t-N))*s at e
    have pt := a.second.trans a.room
    rw [sub_self,zero_add,abs_mul,abs_of_pos pt] at e
    apply le_of_mul_le_mul_left _ pt
    linarith only [e]
  have totals (z) (hz : z ∈ S) := (h.totals _ hz).trans (Critical.equilibrium_totals a.growth p hp.2).symm
  suffices ns : s ≤ 0 by
    intro z hz
    apply equal (totals z hz) (abs_nonpos_iff.mp ((abs z hz).trans ns))
    intro u v
    have q := (div_le_iff₀ (add_pos (a.wp u) (a.wp v))).mp ((box z hz u v).trans ns)
    simpa using q
  by_contra! pos
  have strict := fun z hz => a.strict h hp pos abs box (x := z) hz (fit z hz) guard
  have lt : ratio k m M N d L p x i j < s := by
    apply (div_lt_iff₀ (add_pos (a.wp i) (a.wp j))).mpr
    rw [mul_comm]
    exact strict x hx i j
  have eq : s = f l (y l) := max_eq_right (by
    by_contra! b
    exact lt_irrefl _ (lt.trans_le (max_le le_rfl b.le)))
  have atTop : |distance t (y l-p) l| = W l*s := by
    rw [mul_comm]
    exact (div_eq_iff (pw l).ne').mp eq.symm
  have nz : distance t (y l-p) l ≠ 0 := abs_pos.mp (atTop.symm ▸ mul_pos (pw l) pos)
  have zero := distance_peak h (hy l) l nz (fun z hz => (bound z hz l).trans atTop.ge)
  have xp : 0 ≤ p := fun i => (hp.1 i).le
  have row := a.drift (E := E) (R := R) (h.nn _ (hy l)) xp (totals _ (hy l)) l
  rw [show velocity k m E R p = 0 from funext hp.2,sub_zero,zero] at row
  exact (a.gap _ (a.fit (h.nn _ (hy l)) xp (fit _ (hy l))) guard _ pos (strict _ (hy l)) (bound _ (hy l)) l (sub_eq_zero.mp row.symm)).ne atTop

#print axioms Shift.singleton
end
end GlobalEnvZ.Width.Radii
