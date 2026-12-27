import NetSlowCoreClip
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open TauCeti
open scoped Interval
variable {γ : ℝ → ℂ} {a b r : ℝ} {p : ℂ}

def bridge (γ : ℝ → ℂ) (a b t : ℝ) := γ b+(t-b) • (γ a-γ b)
def loopArc (γ : ℝ → ℂ) (a b t : ℝ) := if t ≤ b then γ t else bridge γ a b t

theorem loop_left {t : ℝ} (h : t ≤ b) : loopArc γ a b t = γ t := ite_eq_left h

theorem loop_right {t : ℝ} (h : b ≤ t) : loopArc γ a b t = bridge γ a b t := by
  rcases h.eq_or_lt with rfl|l
  · simp [loopArc,bridge]
  exact ite_eq_right l.not_ge

theorem loop_close (h : a ≤ b) : loopArc γ a b a = loopArc γ a b (b+1) := by
  rw [loop_left h,loop_right (by linarith)]
  simp [bridge]

theorem loop_ac (h : a ≤ b) (cg : ContDiff ℝ 1 γ) :
    AbsolutelyContinuousOnInterval (loopArc γ a b) a (b+1) := by
  have h1 : AbsolutelyContinuousOnInterval (loopArc γ a b) a b :=
    (cg.contDiffOn.absolutelyContinuousOnInterval).congr (fun _ ht =>
      (loop_left ((uIcc_of_le h) ▸ ht : _ ∈ Icc a b).2).symm)
  have c : ContDiff ℝ 1 (bridge γ a b) := by unfold bridge; fun_prop
  apply h1.trans
  apply c.contDiffOn.absolutelyContinuousOnInterval.congr
  intro t ht
  rw [uIcc_of_le (lt_add_one b).le] at ht
  exact (loop_right ht.1).symm

structure Excursion (γ : ℝ → ℂ) (a b : ℝ) (p : ℂ) (r : ℝ) : Prop where
  lt : a < b
  pos : 0 < r
  inj : InjOn γ (Icc a b)
  left : dist (γ a) p ≤ r
  right : dist (γ b) p ≤ r
  out : ∀ t ∈ Icc a b, r ≤ dist (γ t) p

theorem Excursion.ends (h : Excursion γ a b p r) : γ b ≠ γ a :=
  fun e => h.lt.ne' (h.inj (right_mem_Icc.mpr h.lt.le) (left_mem_Icc.mpr h.lt.le) e)

theorem Excursion.inside (h : Excursion γ a b p r) {t : ℝ} (ht : t ∈ Ioo b (b+1)) :
    dist (bridge γ a b t) p < r := by
  have v := strictConvex_closedBall ℝ p r (Metric.mem_closedBall.mpr h.right)
    (Metric.mem_closedBall.mpr h.left) h.ends
    (show 0 < 1-(t-b) by linarith [ht.2]) (sub_pos.mpr ht.1) (by ring)
  rw [interior_closedBall p h.pos.ne'] at v
  rw [bridge,show γ b+(t-b) • (γ a-γ b)=(1-(t-b)) • γ b+(t-b) • γ a by module]
  exact Metric.mem_ball.mp v

theorem Excursion.simple (h : Excursion γ a b p r) : InjOn (loopArc γ a b) (Ico a (b+1)) := by
  have side (x y : ℝ) (hx : x ∈ Ico a (b+1)) (hy : y ∈ Ico a (b+1))
      (l : x ≤ b) (u : b < y) (e : loopArc γ a b x = loopArc γ a b y) : False := by
    rw [loop_left l,loop_right u.le] at e
    have v := h.out x ⟨hx.1,l⟩
    rw [e] at v
    exact (h.inside ⟨u,hy.2⟩).not_ge v
  intro x hx y hy e
  rcases le_or_gt x b with l|l <;> rcases le_or_gt y b with u|u
  · rw [loop_left l,loop_left u] at e
    exact h.inj ⟨hx.1,l⟩ ⟨hy.1,u⟩ e
  · exact (side x y hx hy l u e).elim
  · exact (side y x hy hx u l e.symm).elim
  rw [loop_right l.le,loop_right u.le] at e
  unfold bridge at e
  have eq := smul_left_injective ℝ (sub_ne_zero.mpr h.ends.symm) (add_left_cancel e)
  linarith only [eq]

#print axioms Excursion.simple
#print axioms loop_ac
end
end GlobalEnvZ.Crossing.Net.SlowCore
