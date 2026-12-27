import RadiiFaces
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M N d : ℝ} {x p : Species} {S : Set Species}

theorem Test.no_pair (h : Test k m M N d) (r : Rates) (u : Six) {X s : ℝ}
    (ps : 0 < s) (lx : -s ≤ X) (ux : X ≤ s)
    (mx : ∀ i j, u i-u j ≤ (w M N d i+w M N d j)*s)
    (eq : ∀ i j, u i-u j = (w M N d i+w M N d j)*s →
      flow k r u X i-flow k r u X j = m*(u i-u j)) :
    ∀ i j, u i-u j < (w M N d i+w M N d j)*s := by
  intro i j
  apply lt_of_le_of_ne (mx i j)
  intro e
  let c := u j+w M N d j*s
  have box (a) : u a ≤ c+w M N d a*s := by unfold c; linarith only [mx a j]
  have low (a) : (-u) a ≤ -c+w M N d a*s := by
    change -u a ≤ _
    unfold c
    linarith only [mx i a,e]
  obtain ⟨l,el,sl⟩ := (h.face r u ps lx ux box).2 i (by unfold c; linarith only [e])
  have sj := (h.face r (-u) ps (by linarith : -s ≤ -X) (by linarith) low).1 j
    (by change -u j = _; unfold c; ring)
  have neg : flow k r (-u) (-X) j = -flow k r u X j := by
    fin_cases j <;> simp [flow] <;> ring
  have tie : u l-u j = (w M N d l+w M N d j)*s := by unfold c at el; linarith only [el]
  linarith only [eq l j tie,sl,sj,neg,congrArg (fun x => m*x) tie]

theorem Test.feedback_gap (h : Test k m M N d) (u : Six) {X s : ℝ}
    (ps : 0 < s) (mx : ∀ i j, u i-u j < (w M N d i+w M N d j)*s)
    (eq : (m+k 0+k 1)*X = k 1*(u 3-u 0)+k 0*(u 4-u 5)) : |X| < s := by
  have a := mx 3 0
  have b := mx 4 5
  have c := mx 0 3
  have e := mx 5 4
  simp [w] at a b c e
  have p : 0 < m+k 0+k 1 := add_pos (add_pos h.growth (h.pos 0)) (h.pos 1)
  have f := mul_le_mul_of_nonneg_right h.feedback ps.le
  rw [abs_lt]
  constructor <;> apply lt_of_mul_lt_mul_left _ p.le
  · linarith only [eq,f,mul_lt_mul_of_pos_left c (h.pos 1),mul_lt_mul_of_pos_left e (h.pos 0)]
  linarith only [eq,f,mul_lt_mul_of_pos_left a (h.pos 1),mul_lt_mul_of_pos_left b (h.pos 0)]

#print axioms Test.no_pair
#print axioms Test.feedback_gap
end
end GlobalEnvZ.Width.Radii
