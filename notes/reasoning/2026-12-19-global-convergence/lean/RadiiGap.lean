import RadiiFaces
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M N d L : ℝ} {x p : Species} {S : Set Species}

theorem Frame.no_pair (h : Frame k m M N d L) (r : Rates) (fit : Fit r M N d L)
    (guard : r.h*(1-slack k m N)-r.n*slack k m N < m*(N+slack k m N)) (u : Six) {X s : ℝ}
    (ps : 0 < s) (lx : -s ≤ X) (ux : X ≤ s)
    (mx : ∀ i j, u i-u j ≤ (w k m M N d L i+w k m M N d L j)*s)
    (eq : ∀ i j, u i-u j = (w k m M N d L i+w k m M N d L j)*s →
      flow k r u X i-flow k r u X j = m*(u i-u j)) :
    ∀ i j, u i-u j < (w k m M N d L i+w k m M N d L j)*s := by
  intro i j
  apply lt_of_le_of_ne (mx i j)
  intro e
  let c := u j+w k m M N d L j*s
  have box (a) : u a ≤ c+w k m M N d L a*s := by unfold c; linarith only [mx a j]
  have low (a) : (-u) a ≤ -c+w k m M N d L a*s := by
    change -u a ≤ _
    unfold c
    linarith only [mx i a,e]
  obtain ⟨l,el,sl⟩ := (h.face r fit guard u ps lx ux box).2 i (by unfold c; linarith only [e])
  have sj := (h.face r fit guard (-u) ps (by linarith : -s ≤ -X) (by linarith) low).1 j
    (by change -u j = _; unfold c; ring)
  have neg : flow k r (-u) (-X) j = -flow k r u X j := by
    fin_cases j <;> simp [flow] <;> ring
  have tie : u l-u j = (w k m M N d L l+w k m M N d L j)*s := by unfold c at el; linarith only [el]
  linarith only [eq l j tie,sl,sj,neg,congrArg (fun x => m*x) tie]

theorem Test.feedback_gap (h : Test k m M N d L) (u : Six) {X s : ℝ}
    (ps : 0 < s) (mx : ∀ i j, u i-u j < (w k m M N d L i+w k m M N d L j)*s)
    (eq : (m+k 0+k 1)*X = k 1*(u 3-u 0)+k 0*(u 4-u 5)) : |X| < s := by
  have a := mx 3 0
  have b := mx 4 5
  have c := mx 0 3
  have e := mx 5 4
  simp [w,slack_full (h.pos 10) h.cap] at a b c e
  have z := mul_le_mul_of_nonneg_right h.inlet_bound.2.1 ps.le
  have p : 0 < m+k 0+k 1 := add_pos (add_pos h.growth (h.pos 0)) (h.pos 1)
  have f := mul_le_mul_of_nonneg_right h.feedback ps.le
  rw [abs_lt]
  constructor <;> apply lt_of_mul_lt_mul_left _ p.le
  · linarith only [eq,f,mul_le_mul_of_nonneg_left z (h.pos 1).le,mul_lt_mul_of_pos_left c (h.pos 1),mul_lt_mul_of_pos_left e (h.pos 0)]
  linarith only [eq,f,mul_le_mul_of_nonneg_left z (h.pos 1).le,mul_lt_mul_of_pos_left a (h.pos 1),mul_lt_mul_of_pos_left b (h.pos 0)]

#print axioms Frame.no_pair
#print axioms Test.feedback_gap
end
end GlobalEnvZ.Width.Radii
