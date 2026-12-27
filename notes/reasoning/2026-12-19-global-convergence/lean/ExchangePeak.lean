import WidthCore
namespace GlobalEnvZ.Exchange
open Width Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R t : ℝ} {x p : Species} {S : Set Species}

def g (t : ℝ) := 1-t
def residual (k : Nine.Rates) (t : ℝ) := k 1 - t*k 2/g t
def cost (k : Nine.Rates) (t : ℝ) := max (k 10/g t) (t*k 3/g t) +
  max (residual k t+t*(k 0-k 3)) 0

def pair (k : Nine.Rates) (t : ℝ) :=
  max (k 10/g t) (t*k 3/g t-k 4) +
  max (k 4*g t+residual k t+t*(k 0-k 3)) 0

structure Bound (k : Nine.Rates) (m t : ℝ) : Prop where
  pos : ∀ i, 0 < k i
  nn : 0 ≤ t
  gap : 0 < g t
  res : 0 ≤ residual k t
  off : k 3 ≤ m
  mix : t*k 3+g t*k 0 ≤ m
  two : k 4*g t ≤ m
  nine : cost k t ≤ m
  joint : pair k t ≤ m

def rate (k : Nine.Rates) (t : ℝ) (x p : Species) (u : V) : V :=
  let Z := u 3-u 0
  let T := u 5-u 1+g t*(u 0-u 6)
  let A := u 4-t*u 0-g t*u 6
  ![(k 1+k 2)*Z-k 3*T+k 0*A,
    k 4*T,
    k 5*p 4*(u 1-u 2)+k 5*x 3*(u 5-u 2)+k 6*(u 3-u 2),
    k 7*(u 2-u 3),
    k 8*x 0*(u 3-u 4)+k 9*(u 5-u 4)+k 8*p 6*(t*u 0+g t*u 6-u 4),
    k 10*(u 4-u 5),
    residual k t*Z + (t*k 3/g t)*T + k 0*A + (k 10/g t)*(u 4-u 5)]

structure Peak (k : Nine.Rates) (m t : ℝ) (x p : Species) (u : V) (a b : ℝ) : Prop where
  bd : Bound k m t
  nx : 0 ≤ x
  np : 0 ≤ p
  lo : ∀ i, 0 ≤ u i
  hi : ∀ i, u i ≤ 1
  top : ∃ i, u i = 1
  bot : ∃ i, u i = 0
  diff : a-b = m
  upper : ∀ i, u i = 1 → a = rate k t x p u i
  lower : ∀ i, u i = 0 → b = rate k t x p u i

variable {u : V} {a b : ℝ}
theorem scale (k : Nine.Rates) (t : ℝ) (x p : Species) (u : V) (d c : ℝ) (i : Fin 7) :
    rate k t x p (fun j => (u j-d)/c) i = rate k t x p u i / c := by
  fin_cases i <;> simp [rate,div_eq_mul_inv,g] <;> ring

theorem Peak.flip (h : Peak k m t x p u a b) : Peak k m t x p (fun i => 1-u i) (-b) (-a) := by
  obtain ⟨i,hi⟩ := h.top
  obtain ⟨j,hj⟩ := h.bot
  have sc (l) : rate k t x p (fun i => 1-u i) l = -rate k t x p u l := by
    simpa [div_eq_mul_inv,sub_eq_add_neg,add_comm] using scale k t x p u 1 (-1) l
  refine ⟨h.bd,h.nx,h.np,fun i => sub_nonneg.mpr (h.hi i),fun i => sub_le_self _ (h.lo i),
    ⟨j,by simp [hj]⟩,⟨i,by simp [hi]⟩,by linarith [h.diff],?_,?_⟩
  · intro l e; rw [sc,h.lower l (by linarith)]
  · intro l e; rw [sc,h.upper l (by linarith)]

theorem Peak.regular (h : Peak k m t x p u a b) (i : Fin 7)
    (h0 : i ≠ 0) (h1 : i ≠ 1) (h6 : i ≠ 6) (hi : u i = 1) : a ≤ 0 := by
  have hk := h.bd.pos
  have f (j) := sub_nonpos.mpr (h.hi j)
  rw [h.upper i hi]
  fin_cases i <;> simp at h0 h1 h6 hi ⊢ <;> simp [rate,hi]
  · exact add_nonpos (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hk 5).le (h.np 4)) (f 1))
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hk 5).le (h.nx 3)) (f 5)))
      (mul_nonpos_of_nonneg_of_nonpos (hk 6).le (f 3))
  · exact mul_nonpos_of_nonneg_of_nonpos (hk 7).le (f 2)
  · have e : t*u 0 + g t*u 6 - 1 ≤ 0 := by
      have d : t+g t = 1 := by unfold g; ring
      linarith only [d,mul_le_mul_of_nonneg_left (h.hi 0) h.bd.nn,
        mul_le_mul_of_nonneg_left (h.hi 6) h.bd.gap.le]
    exact add_nonpos (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hk 8).le (h.nx 0)) (f 3))
      (mul_nonpos_of_nonneg_of_nonpos (hk 9).le (f 5)))
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hk 8).le (h.np 6)) e)
  · exact mul_nonpos_of_nonneg_of_nonpos (hk 10).le (f 4)
end
end GlobalEnvZ.Exchange
