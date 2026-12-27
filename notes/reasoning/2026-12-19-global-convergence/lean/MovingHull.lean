import MovingData
import AffineTerms
namespace GlobalEnvZ.Priced.Moving
open Nine Flow Set
open scoped Pointwise
noncomputable section

def blend (s : ℝ) (a b : X) := (1-s) • a+s • b

namespace Frame
variable (p : Frame) (s : ℝ)

def point (i : ℕ) := blend s (lift (p.start i)) (lift (p.finish i))
def corners := range (fun i : Fin p.n => p.point s i)
def ball := convexHull ℝ (p.corners s ∪ -p.corners s)
def base : Data := ⟨p.fixed,p.start,fun _ _ => 1⟩

theorem vertex {i : ℕ} (hi : i < p.n) : p.point s i ∈ p.ball s :=
  subset_convexHull ℝ _ (.inl ⟨⟨i,hi⟩,rfl⟩)

theorem neg_mem {x : X} (hx : x ∈ p.ball s) : -x ∈ p.ball s := by
  suffices p.ball s ⊆ {y | -y ∈ p.ball s} from this hx
  apply convexHull_min
  · intro y hy
    change -y ∈ p.ball s
    apply subset_convexHull
    rcases hy with h|h
    · exact .inr (by simpa using h)
    · exact .inl h
  · intro y hy z hz a b ha hb hs
    change -(a • y + b • z) ∈ p.ball s
    rw [neg_add,← smul_neg,← smul_neg]
    exact convex_convexHull ℝ _ hy hz ha hb hs

theorem same {i : ℕ} (hi : p.matchCols i = true) (j : Fin 6) (h : j ≠ 5 ∨ i < p.fixed) :
    p.start i j = p.finish i j := by
  have a := List.all_eq_true.mp hi j (by simp)
  by_cases e : j = 5
  · simpa [e,h.resolve_left (not_not.mpr e)] using a
  simpa [e] using a

theorem body_of_fixed (fix : ∀ i, i < p.fixed → p.start i = p.finish i) (hn : p.fixed ≤ p.n) (hp : 0 < p.fixed)
    (ha : ∀ i : Fin 6, ∃ a w, p.base.axis i a w = true) : Body (p.ball s) := by
  have hf : (p.corners s).Finite := finite_range _
  refine ⟨convex_convexHull ℝ _,?_,(hf.union hf.neg).isCompact_convexHull ℝ⟩
  have h := p.base.full 0 (by simp [Data.priceOK,base]) ⟨le_rfl,zero_le_one⟩ hp ha
  have sub : p.base.corners 0 ⊆ p.corners s := by
    rintro _ ⟨⟨i,hi⟩,rfl⟩
    have hn' : i < p.n := lt_of_lt_of_le hi hn
    refine ⟨⟨i,hn'⟩,?_⟩
    have e : p.start i = p.finish i := fix i hi
    change p.point s i = p.base.point 0 i
    simp [point,blend,Data.point,Data.cost,base,mix,← e,← add_smul]
  exact Filter.mem_of_superset h.neighborhood
    (convexHull_mono (union_subset_union sub (fun _ hx => sub hx)))

theorem body (c : p.certified) (hn : p.fixed ≤ p.n) (hp : 0 < p.fixed)
    (ha : ∀ i : Fin 6, ∃ a w, p.base.axis i a w = true) : Body (p.ball s) :=
  p.body_of_fixed s (fun i hi => funext fun j =>
    p.same (c i (hi.trans_le hn)).1 j (.inr hi)) hn hp ha

def sum (w : Terms) := blend s (lift ((p.data false).total w)) (lift ((p.data true).total w))

theorem estimate (hb : Body (p.ball s)) {w : Terms} (hw : (p.data false).valid w = true) :
    gauge (p.ball s) (p.sum s w) ≤ ((p.data false).bill false w:ℝ) := by
  induction w with
  | nil => simp [sum,blend,Data.total,Data.bill,show lift 0 = 0 by ext; simp [lift]]
  | cons a w ih =>
    obtain ⟨i,n⟩ := a
    simp only [Data.valid,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hw
    have hx : gauge (p.ball s) (p.point s i) ≤ 1 := gauge_le_one_of_mem (p.vertex s hw.1)
    have scale : gauge (p.ball s) ((n:ℝ) • p.point s i) ≤ |(n:ℝ)| := by
      rcases le_total 0 (n:ℝ) with ha|ha
      · rw [abs_of_nonneg ha,gauge_smul_of_nonneg ha,smul_eq_mul]
        exact mul_le_of_le_one_right ha hx
      · rw [abs_of_nonpos ha,← gauge_neg (fun _ => p.neg_mem s),← neg_smul,
          gauge_smul_of_nonneg (neg_nonneg.mpr ha),smul_eq_mul]
        exact mul_le_of_le_one_right (neg_nonneg.mpr ha) hx
    have eq : p.sum s ((i,n)::w) = (n:ℝ) • p.point s i + p.sum s w := by
      ext j
      simp [sum,blend,point,Data.total,lift,data]
      ring
    rw [eq]
    refine (gauge_add_le hb.cv hb.absorbs _ _).trans ((add_le_add scale (ih hw.2)).trans_eq ?_)
    simp [Data.bill,data]

#print axioms body
#print axioms estimate
end Frame
end
end GlobalEnvZ.Priced.Moving
