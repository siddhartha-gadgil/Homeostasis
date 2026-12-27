import WidthGlobal
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M N d L : ℝ} {x p : Species} {S : Set Species}

abbrev Six := Fin 6 → ℝ

structure Frame (k : Nine.Rates) (m M N d L : ℝ) : Prop where
  pos : ∀ i, 0 < k i
  growth : 0 < m
  base : 0 < M
  lo : 0 < M+d
  link : M ≤ L
  hi : d ≤ 1
  kinase : k 4*(1-d) ≤ m*(M+d)
  transfer : k 7*(L-M) ≤ m*M
  removal : k 10 ≤ m*N
  second : 0 < N
  range : M ≤ N+1

structure Test (k : Nine.Rates) (m M N d L : ℝ) : Prop extends Frame k m M N d L where
  full : max (M+d) N ≤ L
  feedback : 2*(k 0*N+k 1*M) ≤ m

def w (M N d L : ℝ) : Six := ![M+1,M+d,L,M,N+1,N]

def flow (k : Nine.Rates) (r : Rates) (u : Six) (X : ℝ) : Six :=
  ![k 2*(u 3-u 0-X)+k 3*(u 1-u 0),
    k 4*(u 0-u 1),
    r.g*(u 1-u 2)+r.v*(u 5-u 2)+r.i*(u 3-u 2),
    k 7*(u 2-u 3),
    r.l*(u 3-u 4)+r.n*(u 5-u 4)+r.h*(u 5+X-u 4),
    k 10*(u 4-u 5)]

theorem Frame.wp (h : Frame k m M N d L) (i) : 0 < w M N d L i := by
  have := h.base
  have := h.second
  have := h.lo
  have := h.base.trans_le h.link
  fin_cases i <;> simp [w] <;> first | assumption | positivity

def Fit (r : Rates) (M N d L : ℝ) := r.g*(M+d-L)+r.v*(N-L) ≤ 0

theorem Frame.face (h : Frame k m M N d L) (r : Rates) (fit : Fit r M N d L) (u : Six) {X s c : ℝ}
    (ps : 0 < s) (lx : -s ≤ X) (ux : X ≤ s)
    (box : ∀ i, u i ≤ c+w M N d L i*s) :
    (∀ i, u i = c+w M N d L i*s → flow k r u X i ≤ m*w M N d L i*s) ∧
    (∀ i, u i = c+w M N d L i*s → ∃ j, u j = c+w M N d L j*s ∧ flow k r u X j < m*w M N d L j*s) := by
  obtain ⟨_,g,v,a,_,l,b,y,_⟩ := r.positive
  have z := box 0
  have t := box 1
  have p := box 2
  have q := box 3
  have f := box 4
  have o := box 5
  simp [w] at z t p q f o
  have us := mul_le_mul_of_nonneg_right h.hi ps.le
  have ms := mul_pos (mul_pos h.growth h.base) ps
  have ns := mul_pos (mul_pos h.growth h.second) ps
  have mn := mul_le_mul_of_nonneg_right h.range ps.le
  have s1 := mul_le_mul_of_nonneg_right h.link ps.le
  have s3 := mul_pos (mul_pos h.growth (h.base.trans_le h.link)) ps
  have first (e : u 0 = c+(M+1)*s) : flow k r u X 0 < m*(M+1)*s := by
    simp [flow]
    exact lt_of_le_of_lt (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (h.pos 2).le (by linarith))
      (mul_nonpos_of_nonneg_of_nonpos (h.pos 3).le (by linarith))) (by linarith [mul_pos h.growth ps])
  have third (e : u 2 = c+L*s) : flow k r u X 2 < m*L*s := by
    simp [flow]
    unfold Fit at fit
    have a1 := mul_le_mul_of_nonneg_left (show u 1-u 2 ≤ (M+d-L)*s by linarith only [t,e]) g
    have a2 := mul_le_mul_of_nonneg_left (show u 5-u 2 ≤ (N-L)*s by linarith only [o,e]) v
    have a3 := mul_nonpos_of_nonneg_of_nonpos a (show u 3-u 2 ≤ 0 by linarith only [q,e,s1])
    linarith only [a1,a2,a3,mul_le_mul_of_nonneg_right fit ps.le,s3]
  have fifth (e : u 4 = c+(N+1)*s) : flow k r u X 4 < m*(N+1)*s := by
    simp [flow]
    exact lt_of_le_of_lt (add_nonpos (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos l (by linarith))
      (mul_nonpos_of_nonneg_of_nonpos b (by linarith)))
      (mul_nonpos_of_nonneg_of_nonpos y (by linarith))) (by linarith [mul_pos h.growth ps])
  have second (e : u 1 = c+(M+d)*s) : flow k r u X 1 ≤ m*(M+d)*s ∧
      (flow k r u X 1 < m*(M+d)*s ∨ u 0 = c+(M+1)*s) := by
    simp [flow]
    have a := mul_le_mul_of_nonneg_right h.kinase ps.le
    constructor
    · linarith only [mul_le_mul_of_nonneg_left z (h.pos 4).le,congrArg (fun x => k 4*x) e,a]
    apply or_iff_not_imp_right.mpr
    intro ne
    linarith only [mul_lt_mul_of_pos_left (lt_of_le_of_ne z ne) (h.pos 4),
      congrArg (fun x => k 4*x) e,a]
  have fourth (e : u 3 = c+M*s) : flow k r u X 3 ≤ m*M*s ∧
      (flow k r u X 3 < m*M*s ∨ u 2 = c+L*s) := by
    simp [flow]
    have a := mul_le_mul_of_nonneg_right h.transfer ps.le
    constructor
    · linarith only [mul_le_mul_of_nonneg_left p (h.pos 7).le,congrArg (fun x => k 7*x) e,a]
    apply or_iff_not_imp_right.mpr
    intro ne
    linarith only [mul_lt_mul_of_pos_left (lt_of_le_of_ne p ne) (h.pos 7),congrArg (fun x => k 7*x) e,a]
  have sixth (e : u 5 = c+N*s) : flow k r u X 5 ≤ m*N*s ∧
      (flow k r u X 5 < m*N*s ∨ u 4 = c+(N+1)*s) := by
    simp [flow]
    have a := mul_le_mul_of_nonneg_right h.removal ps.le
    constructor
    · linarith only [mul_le_mul_of_nonneg_left f (h.pos 10).le,congrArg (fun x => k 10*x) e,a]
    apply or_iff_not_imp_right.mpr
    intro ne
    linarith only [mul_lt_mul_of_pos_left (lt_of_le_of_ne f ne) (h.pos 10),congrArg (fun x => k 10*x) e,a]
  constructor
  · intro i e
    fin_cases i
    · exact (first e).le
    · exact (second e).1
    · exact (third e).le
    · exact (fourth e).1
    · exact (fifth e).le
    · exact (sixth e).1
  intro i e
  fin_cases i
  · exact ⟨0,e,first e⟩
  · rcases (second e).2 with a|a
    · exact ⟨1,e,a⟩
    exact ⟨0,a,first a⟩
  · exact ⟨2,e,third e⟩
  · rcases (fourth e).2 with a|a
    · exact ⟨3,e,a⟩
    exact ⟨2,a,third a⟩
  · exact ⟨4,e,fifth e⟩
  · rcases (sixth e).2 with a|a
    · exact ⟨5,e,a⟩
    exact ⟨4,a,fifth a⟩

#print axioms Frame.face
end
end GlobalEnvZ.Width.Radii
