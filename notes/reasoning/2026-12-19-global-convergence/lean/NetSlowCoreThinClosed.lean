import NetSlowCoreThinSwing
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

variable {c p r z y l a t : ℝ}

variable {e h Y P U s : ℝ}



set_option maxHeartbeats 1800000 in
theorem thin_closed (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (w : ExchangeWindow k P)
    (hs : Core k 0 E R S) (hw : ∀ z ∈ S, 0 < Critical.W k z)
    (hp : Growth.PositiveSteady k 0 E R v) (tp : envzCons v = ![E,R])
    (pd : 0 < d) (slow : speed k E R ≤ d)
    (cap : ∀ z ∈ S, mobile z ≤ d*Growth.Y k)
    (tiny : (9+2*outputLimit P)*swingCost P*d < 1) :
    S.Subsingleton := by
  have py := Growth.Y_pos hk
  have lim := (window_output hk w py.le
    (show Growth.Y k ≤ P*Growth.Y k by linarith only [mul_le_mul_of_nonneg_right w.unit py.le])).2
  have fac : Cut.factor k ≤ outputLimit P := by
    apply le_of_mul_le_mul_right _ py
    linarith only [lim,py]
  have low : k 8*v 6 ≤ P^4*(k 9+k 10) := by
    rw [closed_setpoint hk hp]
    exact setpoint_upper hk w
  have eqv (u : Species) (hu : u ∈ S) : u = v := by
    obtain ⟨a,ha,mx⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩
      (show Continuous (fun z => mag5 (z-v)) by unfold mag5 size; fun_prop).continuousOn
    let M := mag5 (a-v)
    have bd (z) (hz : z ∈ S) : mag5 (z-v) ≤ M := mx hz
    have tight : M ≤ 0 := by
      by_contra! pos
      have bounds := thin_swing hk w hs le_rfl hp tp low bd hu pd slow cap
      have c : M ≤ (9+2*Cut.factor k)*(swingCost P*(d*M)) :=
        closed_reconstruct hk he hs hw hp tp bounds ha
      linarith only [c,mul_lt_mul_of_pos_right tiny pos,
        mul_le_mul_of_nonneg_right fac (mul_pos (swing_pos w.unit) (mul_pos pd pos)).le]
    have c := nonpos_of_mul_nonpos_right ((c_peak hk le_rfl hs hp tp bd hu).trans
      (mul_nonpos_of_nonneg_of_nonpos (speed_pos hk he hr).le tight)) (hk 7)
    have l := (bd u hu).trans tight
    obtain ⟨h3,h4⟩ := pools (hs.totals u hu) tp
    unfold mag5 size at l
    have az := vanish (v := fun i => |(u-v) i|) (fun _ => abs_nonneg _) h3 h4
      (by unfold AllCapture.total; linarith only [l,c])
    ext i
    exact sub_eq_zero.mp (abs_eq_zero.mp (congrFun az i))
  exact fun a ha b hb => (eqv a ha).trans (eqv b hb).symm

theorem closed_uniform (pp : 1 ≤ P) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k : Nine.Rates} {E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k P → k 10 ≤ P →
      0 < E → 0 < R → Growth.Y k < R →
      speed k E R < δ → Cut.ClassGlobal k 0 E R := by
  have po := zero_lt_one.trans_le pp
  have op : 0 < outputLimit P := by unfold outputLimit; positivity
  let B := (9+2*outputLimit P)*swingCost P
  have bp : 0 < B := mul_pos (by positivity) (swing_pos pp)
  let Q := max P (B+1)
  have pq : P ≤ Q := le_max_left _ _
  have qp := po.trans_le pq
  obtain ⟨δ,pδ,run⟩ := thin_failure (pp.trans pq)
  refine ⟨min δ (1/Q),by positivity,?_⟩
  intro k E R hk w o he hr hy slow
  obtain ⟨s,t⟩ := lt_min_iff.mp slow
  by_contra bad
  obtain ⟨v,hp,tp⟩ := positive_reference hk he hr (le_refl 0) (fun _ => hy)
  apply bad
  apply Cut.class_global hk he hr le_rfl (fun _ => hy)
  intro S hs hw
  have r := run hk (wider_window hk w pq) (o.trans pq) he hr le_rfl (fun _ => hy) s bad S hs hw
  apply thin_closed hk he hr w hs (hw rfl) hp tp (one_div_pos.mpr qp) t.le
  · intro z hz
    rw [one_div,mul_comm,← div_eq_mul_inv,le_div_iff₀ qp,mul_comm]
    exact (r z hz).le
  · change B*(1/Q) < 1
    rw [← mul_div_assoc,div_lt_iff₀ qp]
    linarith only [show B+1 ≤ Q from le_max_right _ _]

#print axioms closed_uniform

end
end GlobalEnvZ.Crossing.Net.SlowCore
