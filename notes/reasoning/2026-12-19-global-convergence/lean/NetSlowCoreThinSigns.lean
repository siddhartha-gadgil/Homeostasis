import NetSlowCoreThinSignLimit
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


set_option maxHeartbeats 2400000 in
theorem uniform_signs (pp : 1 ≤ P) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k P → k 10 ≤ P →
      0 < E → 0 < R → 0 < m → speed k E R < δ → ¬ Cut.ClassGlobal k m E R →
      ∀ S, Core k m E R S → ¬ S.Subsingleton →
      ∃ L b g d β : ℝ, 0 < L ∧ PlaneBound S L ∧ Signs k m E R b g d β S ∧
        Topology.IsEmbedding (fun x : S => chart k b g d β x) := by
  obtain ⟨δ,pδ,lin⟩ := linear_failure pp
  obtain ⟨ε,pε,rate⟩ := local_rate pp
  obtain ⟨_,_,_,τ,pτ,lim⟩ := cone_limits pp
  obtain ⟨α,pα,graph⟩ := planar_core pp
  obtain ⟨ps,ks,pe,γ,pγ,lim'⟩ := sign_limits pp
  refine ⟨min (min δ ε) (min τ (min α γ)),by positivity,?_⟩
  intro k m E R hk w o he hr pm s bad S hs ns
  simp only [lt_min_iff] at s
  obtain ⟨⟨a,b⟩,c,d,e⟩ := s
  have pk := (planar_limits pp).2.2.1
  have pj := hk 7
  have sp := speed_pos hk he hr
  have sj : speed k E R ≤ k 7 := min_le_left _ _
  obtain ⟨ml,cap⟩ := lin hk w o he hr pm a bad
  have rr := rate hk w o he hr pm b bad S hs
  have bound (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      k 7+m+k 5*(x 4+y 3) ≤ 4*localSlope P*speed k E R := by
    linarith only [rr x hx y hy,hk 6]
  obtain ⟨x,hx⟩ : S.Nonempty := by
    by_contra empty
    exact ns (fun _ h => False.elim (empty ⟨_,h⟩))
  have h := bound x hx x hx
  have n := mul_nonneg (hk 5).le (add_nonneg (hs.nonneg x hx 4) (hs.nonneg x hx 3))
  obtain ⟨one,small,err⟩ := lim' _ sp e
  have sm : m ≤ 1 := by linarith only [one,h,n,pj]
  have jl : k 7 ≤ 4*localSlope P*speed k E R := by linarith only [h,n,pm]
  have proj : PlaneBound S (planarSlope P*k 7) := by
    intro u hu v hv
    exact ((graph hk w o he hr pm d bad S hs).1 u hu v hv).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sj pk.le) (by positivity))
  have sc (u) (hu : u ∈ S) := effective_scale hk he hr pm w o hs sm ml.le (cap S hs) hu
    (small_pool hk he pm w hs (lim _ sp c).1 (cap S hs) hu).2
  obtain ⟨B,G,D,pb,pg,pd,hd,hg,hb,dl⟩ := lag_window hk w
  obtain ⟨ss,ec⟩ := sign_costs pp (hk 10) o (add_pos (add_pos pb pg) pd) dl
  have be : Critical.β k*(k 9+k 10) = k 10 := div_mul_cancel₀ _ (add_pos (hk 9) (hk 10)).ne'
  have le : Critical.β k ≤ 1 := by
    apply le_of_mul_le_mul_right _ (add_pos (hk 9) (hk 10))
    linarith only [be,hk 9]
  have sg : Signs k m E R B G D (Critical.β k) S := by
    apply effective_signs hk he hr pm.le hs pb pg pd rfl (Critical.coeff hk).2.2.1 le hd hg hb be
      sc proj ps.le ks ss
    · linarith only [small,mul_le_mul_of_nonneg_right jl ps.le]
    · intro i hi j hj
      have l : k 5*(i 4+j 3) ≤ 4*localSlope P*speed k E R := by
        linarith only [bound i hi j hj,pj,pm]
      linarith only [small,mul_le_mul_of_nonneg_right l ps.le]
    linarith only [err,mul_le_mul_of_nonneg_right ec pj.le,mul_le_mul_of_nonneg_right jl pe.le]
  exact ⟨_,B,G,D,_,mul_pos pk pj,proj,sg,chart_embedding hs proj sg⟩

#print axioms uniform_signs
end
end GlobalEnvZ.Crossing.Net.SlowCore
