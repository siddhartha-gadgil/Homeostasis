import NetSlowCoreAxisTaper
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


open Critical.Copy Critical.Copy.Passage
variable {δ : ℝ}

structure TimeRows (k : Nine.Rates) (T ε : ℝ) (F G : ℝ → Copy.Rows) : Prop where
  pos : 0 < T
  error : 0 ≤ ε
  cont : ∀ i, Continuous (fun t => F t i)
  deriv : ∀ t ∈ Icc (-T) T, ∀ i, HasDerivAt (fun s => F s i) (G t i) t
  bound : ∀ t ∈ Icc (-T) T, ∀ i, 0 ≤ F t i ∧ F t i ≤ 2
  approx : ∀ t ∈ Icc (-T) T, ∀ i, i ≠ 5 → |G t i-Center.field k 1 0 0 (F t) i| ≤ ε
  slow : ∀ t ∈ Icc (-T) T, F t 5 ≤ F t 0 → F t 5 ≤ F t 3 → F t 5 ≤ F t 4 → -ε ≤ G t 5

variable {F G : ℝ → Copy.Rows}

theorem TimeRows.cost (h : TimeRows k T ε F G) (ht : t ∈ Icc (-T) T) (i : Copy.Row) :
    |taperRate T t*(F t i-1)| ≤ 4/T := by
  rw [abs_mul]
  have b : |F t i-1| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [h.bound t ht i]
  exact (mul_le_of_le_one_right (abs_nonneg _) b).trans (taper_bounds h.pos ht).2.2

theorem TimeRows.box (h : TimeRows k T ε F G) :
    Center.Box k 1 (4/T+ε) (timeSet T) (onTime (taperRows T F))
      (onTime (taperVelocity T F G)) := by
  have pt := h.pos
  refine time_box (add_nonneg (by positivity) h.error) ?_ ?_
    (fun _ e => taper_flat pt e) ?_ ?_
  · intro i
    have c := h.cont i
    unfold taperRows taper
    fun_prop
  · intro t ht i
    exact ((taper_deriv T t).mul ((h.deriv t ht i).sub_const 1)).const_add 1
  · intro t ht i
    obtain ⟨p,b,_⟩ := taper_bounds pt ht
    have r := h.bound t ht i
    unfold taperRows
    constructor <;> linarith only [b,mul_nonneg p r.1,mul_le_mul_of_nonneg_left r.2 p]
  intro t ht i hi
  obtain ⟨p,b,_⟩ := taper_bounds pt ht
  have eq : Center.field k 1 0 0 (taperRows T F t) i =
      taper T t*Center.field k 1 0 0 (F t) i := by
    fin_cases i <;> norm_num [Center.field,taperRows] <;> ring
  rw [eq,taperVelocity,add_sub_assoc,← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul (taper T t),abs_of_nonneg p]
  exact add_le_add (h.cost ht i) ((mul_le_of_le_one_left (abs_nonneg _) b).trans
    (h.approx t ht i hi))

#print axioms TimeRows.cost
#print axioms TimeRows.box
end
end GlobalEnvZ.Crossing.Net.SlowCore
