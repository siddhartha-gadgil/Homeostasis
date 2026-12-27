import AffineHull

namespace GlobalEnvZ.Priced.Data
open Nine Set
noncomputable section

variable (d : Data) (s : ℝ)

def total : Terms → Row
  | [] => 0
  | (i,a)::w => fun j => a*d.v i j+total w j

def bill (b : Bool) : Terms → ℤ
  | [] => 0
  | (i,a)::w => |a| * d.price b i + bill b w

def valid (w : Terms) : Bool := w.all fun p => p.1 < d.n

def axis (i : Fin 6) (a : ℕ) (w : Terms) : Bool :=
  0 < a && d.valid w && (List.finRange 6).all fun j =>
    d.total w j == if j = i then (a : ℤ) else 0

theorem small_sum (hp : d.priceOK = true) (hs : s ∈ Icc (0:ℝ) 1) (hn : 0 < d.n)
    {w : Terms} (hw : d.valid w = true) : d.small s (lift (d.total w)) := by
  induction w with
  | nil =>
    simpa [total,show lift 0 = 0 by ext; simp [lift]] using
      d.small_mul s (d.small_vertex s hp hs hn) 0
  | cons p w ih =>
    obtain ⟨i,a⟩ := p
    simp only [valid,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hw
    rw [show lift (d.total ((i,a)::w)) = (a:ℝ) • lift (d.v i) + lift (d.total w) by
      ext j; simp [total,lift]]
    exact d.small_add s (d.small_mul s (d.small_vertex s hp hs hw.1) _) (ih hw.2)

theorem full (hp : d.priceOK = true) (hs : s ∈ Icc (0:ℝ) 1) (hn : 0 < d.n)
    (h : ∀ i : Fin 6, ∃ a w, d.axis i a w = true) : Flow.Body (d.ball s) := by
  apply d.body
  intro i
  obtain ⟨a,w,hw⟩ := h i
  simp only [axis,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at hw
  have ha : 0 < (a:ℝ) := by exact_mod_cast hw.1.1
  have he : (a:ℝ)⁻¹ • lift (d.total w) = Pi.single i 1 := by
    ext j
    have hj := hw.2 j (by simp)
    simp only [Pi.smul_apply,smul_eq_mul,lift,hj,Pi.single_apply]
    split <;> simp [ha.ne']
  rw [← he]
  exact d.small_mul s (d.small_sum s hp hs hn hw.1.2) _

theorem estimate (hp : d.priceOK = true) (hs : s ∈ Icc (0:ℝ) 1)
    (hb : Flow.Body (d.ball s)) {w : Terms} (hw : d.valid w = true) :
    gauge (d.ball s) (lift (d.total w)) ≤ mix s (d.bill false w) (d.bill true w) := by
  induction w with
  | nil => simp [total,bill,mix,show lift 0 = 0 by ext; simp [lift]]
  | cons p w ih =>
    obtain ⟨i,a⟩ := p
    simp only [valid,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hw
    have hi := d.positive s hp hs hw.1
    have h : gauge (d.ball s) (lift (d.v i)) ≤ d.cost s i := by
      apply gauge_le_of_mem hi.le
      exact ⟨d.point s i,d.vertex_mem s hw.1,smul_inv_smul₀ hi.ne' _⟩
    have scale : gauge (d.ball s) ((a:ℝ) • lift (d.v i)) ≤ |(a:ℝ)| * d.cost s i := by
      apply le_trans _ (mul_le_mul_of_nonneg_left h (abs_nonneg _))
      rcases le_total 0 (a:ℝ) with ha|ha
      · rw [abs_of_nonneg ha,gauge_smul_of_nonneg ha]; exact le_rfl
      · rw [abs_of_nonpos ha,← gauge_neg (fun _ => d.neg_mem s),← neg_smul,
          gauge_smul_of_nonneg (neg_nonneg.mpr ha)]
        exact le_rfl
    rw [show lift (d.total ((i,a)::w)) = (a:ℝ) • lift (d.v i) + lift (d.total w) by
      ext j; simp [total,lift]]
    refine (gauge_add_le hb.cv hb.absorbs _ _).trans ((add_le_add scale (ih hw.2)).trans_eq ?_)
    simp [cost,mix,bill]
    ring

#print axioms full
#print axioms estimate
end
end GlobalEnvZ.Priced.Data
