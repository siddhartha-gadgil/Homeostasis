import BoxInterpolate

namespace GlobalEnvZ.Box
open GlobalEnvZ.Ball
noncomputable section

variable {k : Kinetics}

def Preserves (k : Kinetics) (f : X → X) := ∀ x ∈ body k, f x ∈ body k

theorem preserves_of_vertices {f : X → X}
    (hp : ∀ n < 86, f (point k n) ∈ body k)
    (hs : ∀ (a : ℝ) x, f (a • x) = a • f x)
    (ha : ∀ x y, f (x+y) = f x + f y) : Preserves k f := by
  suffices body k ⊆ {x | f x ∈ body k} from fun _ h => this h
  apply convexHull_min
  · intro x hx
    change f x ∈ body k
    rcases hx with h|h
    · obtain ⟨i,rfl⟩ := h
      exact hp i i.isLt
    · change -x ∈ corners k at h
      obtain ⟨i,hi⟩ := h
      change point k i = -x at hi
      have hh := neg_mem (hp i i.isLt)
      rw [hi,← neg_one_smul ℝ x,hs,neg_one_smul,neg_neg] at hh
      exact hh
  · intro x hx y hy a b ha' hb hab
    change f _ ∈ body k
    rw [ha,hs,hs]
    exact convex k hx hy ha' hb hab

theorem projections (k : Kinetics) (j : Fin 3) : Preserves k (proj j) := by
  apply preserves_of_vertices
  · intro n hn
    obtain ⟨ht,hq,hu⟩ := edges n hn j
    have hh : (row ((row n).edge j)).q = (row n).q := funext fun i => eq_of_beq (hq i)
    have hu' : (row ((row n).edge j)).u = proj j (row n).u := funext fun i => eq_of_beq (hu i)
    suffices proj j (point k n) = point k ((row n).edge j) by
      rw [this]
      exact vertex_mem k ht
    have he : radius k ((row n).edge j) = radius k n := by simp [radius,hh]
    rw [point,point,he,hu']
    ext i
    fin_cases j <;> fin_cases i <;> simp [proj,lift] <;> ring!
  · intro a x
    ext i
    fin_cases j <;> fin_cases i <;> simp [proj] <;> ring!
  · intro x y
    ext i
    fin_cases j <;> fin_cases i <;> simp [proj] <;> ring!

def euler (k : Kinetics) (L : ℝ) (x : X) := x + (1/10:ℝ) • base k L x

theorem at_end (h : Rates k) {l : ℕ} (hl : l < 2) :
    Preserves k (euler k (l*cap k)) := by
  have hs (a : ℝ) (x : X) : euler k (l*cap k) (a • x) = a • euler k (l*cap k) x := by
    ext i
    fin_cases i <;> simp [euler,base,mat] <;> ring!
  refine preserves_of_vertices ?_ hs ?_
  · intro n hn
    rw [point,hs]
    apply (compact k).isClosed.closure_subset_iff.mpr (Set.Subset.refl _)
    apply (gauge_le_one_iff_mem_closure (convex k) (neighborhood h)).mp
    have hr := positive h hn
    rw [gauge_smul_of_nonneg (by positivity),smul_eq_mul,inv_mul_le_iff₀ hr,mul_one]
    exact bound h hn hl
  · intro x y
    ext i
    fin_cases i <;> simp [euler,base,mat] <;> ring!

theorem base_step (h : Rates k) {L : ℝ} (hl : 0 ≤ L) (hu : L ≤ cap k) :
    Preserves k (euler k L) := by
  have hp : 0 < cap k := by linarith [abs_le.mp (cap_error h)]
  have h₀ : Preserves k (euler k 0) := by simpa using at_end h (by norm_num : 0 < 2)
  have h₁ : Preserves k (euler k (cap k)) := by simpa using at_end h (by norm_num : 1 < 2)
  intro x hx
  have hm := convex k (h₀ x hx) (h₁ x hx)
    (sub_nonneg.mpr ((div_le_one hp).mpr hu)) (div_nonneg hl hp.le) (by ring)
  convert hm using 1
  ext i
  fin_cases i <;> simp [euler,base,mat] <;> field_simp <;> ring!

#print axioms projections
#print axioms base_step
end
end GlobalEnvZ.Box
