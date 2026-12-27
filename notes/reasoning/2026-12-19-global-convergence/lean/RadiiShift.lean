import RadiiGlobal
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d L : ℝ} {x p : Species} {S : Set Species}

variable {N t : ℝ}

structure Shift (k : Nine.Rates) (m M N d L t : ℝ) : Prop extends Frame k m M N d L where
  cancel : t*k 0 = k 10
  room : N < t
  margin : (m+2*(k 0+k 1))*N ≤ t*(m+k 0-2*k 1*M)

def delta (u : Six) (X t : ℝ) (i : Fin 6) := u i-u 5+t*X

def correction (k : Nine.Rates) (u : Six) (X t : ℝ) :=
  t*k 1*(u 0-u 3)+(k 0+k 1)*(t*X)

theorem Shift.upper (h : Shift k m M N d L t) (r : Rates) (fit : Fit r M N d L)
    (guard : r.h*(1-slack k m N)-r.n*slack k m N < m*(N+slack k m N)) (u : Six) {X s : ℝ}
    (ps : 0 < s) (lx : -s ≤ X) (ux : X ≤ s)
    (mx : ∀ i j, u i-u j < (w k m M N d L i+w k m M N d L j)*s)
    (bound : ∀ i, delta u X t i ≤ (w k m M N d L i+(t-N))*s)
    (i : Fin 6) (tie : delta u X t i = (w k m M N d L i+(t-N))*s) :
    flow k r u X i-correction k u X t < m*delta u X t i := by
  have pt := h.second.trans h.room
  let c := u 5-t*X+(t-N)*s
  have box (j) : u j ≤ c+w k m M N d L j*s := by
    have := bound j
    unfold delta at this
    unfold c
    linarith only [this]
  have e : u i = c+w k m M N d L i*s := by unfold c; unfold delta at tie; linarith only [tie]
  have row := (h.face r fit guard u ps lx ux box).1 i e
  have a := mx 3 0
  have b := mx i 5
  change u i-u 5 < (w k m M N d L i+N)*s at b
  change u 3-u 0 < (M+inlet k m M d)*s at a
  have aa : u 3-u 0 < (M+(M+1))*s := by
    linarith only [a,mul_le_mul_of_nonneg_right h.inlet_bound.2.1 ps.le]
  have low : (t-2*N)*s < t*X := by unfold delta at tie; linarith only [tie,b]
  rw [tie]
  unfold correction
  linarith only [row,mul_le_mul_of_nonneg_right h.margin ps.le,
    mul_lt_mul_of_pos_left low (add_pos (h.pos 0) (h.pos 1)),
    mul_lt_mul_of_pos_left aa (mul_pos pt (h.pos 1))]

theorem Shift.gap (h : Shift k m M N d L t) (r : Rates) (fit : Fit r M N d L)
    (guard : r.h*(1-slack k m N)-r.n*slack k m N < m*(N+slack k m N)) (u : Six) {X s : ℝ}
    (ps : 0 < s) (mx : ∀ i j, u i-u j < (w k m M N d L i+w k m M N d L j)*s)
    (bound : ∀ i, |delta u X t i| ≤ (w k m M N d L i+(t-N))*s)
    (i : Fin 6) (eq : flow k r u X i-correction k u X t = m*delta u X t i) :
    |delta u X t i| < (w k m M N d L i+(t-N))*s := by
  have pt := h.second.trans h.room
  have x := bound 5
  change |u 5-u 5+t*X| ≤ (N+(t-N))*s at x
  obtain ⟨l,b⟩ := abs_le.mp x
  have lx : -s ≤ X := by apply le_of_mul_le_mul_left _ pt; linarith only [l]
  have ux : X ≤ s := by apply le_of_mul_le_mul_left _ pt; linarith only [b]
  apply lt_of_le_of_ne (bound i)
  intro a
  rcases le_total 0 (delta u X t i) with z|z
  · rw [abs_of_nonneg z] at a
    exact (h.upper r fit guard u ps lx ux mx (fun j => (abs_le.mp (bound j)).2) i a).ne eq
  rw [abs_of_nonpos z] at a
  have rev (j) : delta (-u) (-X) t j = -delta u X t j := by simp [delta]; ring
  have neg (j l) : (-u) j-(-u) l < (w k m M N d L j+w k m M N d L l)*s := by
    simp only [Pi.neg_apply]
    linarith only [mx l j]
  have down (j) : delta (-u) (-X) t j ≤ (w k m M N d L j+(t-N))*s := by
    rw [rev]; linarith only [(abs_le.mp (bound j)).1]
  have e := h.upper r fit guard (-u) ps (by linarith : -s ≤ -X) (by linarith) neg down i ((rev i).trans a)
  have fr : flow k r (-u) (-X) i = -flow k r u X i := by fin_cases i <;> simp [flow] <;> ring
  have cr : correction k (-u) (-X) t = -correction k u X t := by simp [correction]; ring
  rw [fr,cr,rev] at e
  linarith only [e,eq]

#print axioms Shift.gap
end
end GlobalEnvZ.Width.Radii
