import WidthGlobal
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M N d L : ℝ} {x p : Species} {S : Set Species}

abbrev Six := Fin 6 → ℝ

def delivery (k : Nine.Rates) (m : ℝ) := k 2*k 4/(k 2+k 3+k 4+m)

theorem delivery_pos (hk : ∀ i, 0 < k i) (hm : 0 < m) : 0 < delivery k m := by
  have := hk 2
  have := hk 3
  have := hk 4
  unfold delivery
  positivity

theorem delivery_le (hk : ∀ i, 0 < k i) (hm : 0 < m) : delivery k m ≤ min (k 2) (k 4) := by
  have c := hk 2
  have g := hk 3
  have f := hk 4
  unfold delivery
  rw [div_le_iff₀ (by positivity)]
  rcases min_choice (k 2) (k 4) with e|e <;> rw [e] <;> nlinarith

def inlet (k : Nine.Rates) (m M d : ℝ) :=
  (k 2*(M+1)+k 3*(M+d))/(k 2+k 3+m)

structure Frame (k : Nine.Rates) (m M N d L : ℝ) : Prop where
  pos : ∀ i, 0 < k i
  growth : 0 < m
  base : 0 < M
  lo : 0 < M+d
  link : M ≤ L
  hi : d ≤ 1
  kinase : delivery k m*(1-d) ≤ m*(M+d)
  transfer : k 7*(L-M) ≤ m*M
  removal : k 10 ≤ m*N ∨ M ≤ N
  second : 0 < N
  range : M ≤ N+1

structure Test (k : Nine.Rates) (m M N d L : ℝ) : Prop extends Frame k m M N d L where
  cap : k 10 ≤ m*N
  full : max (M+d) N ≤ L
  feedback : 2*(k 0*N+k 1*M) ≤ m

theorem Frame.inlet_bound (h : Frame k m M N d L) :
    0 < inlet k m M d ∧ inlet k m M d ≤ M+1 ∧
    k 2*(M+1-inlet k m M d)+k 3*(M+d-inlet k m M d) = m*inlet k m M d ∧
    k 4*(inlet k m M d-(M+d)) ≤ m*(M+d) := by
  have c := h.pos 2
  have g := h.pos 3
  have f := h.pos 4
  have hm := h.growth
  have p := h.base
  have l := h.lo
  let Z := inlet k m M d
  have e : Z*(k 2+k 3+m) = k 2*(M+1)+k 3*(M+d) := div_mul_cancel₀ _ (by positivity)
  refine ⟨by unfold inlet; positivity,?_,?_,?_⟩
  · unfold inlet
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h.hi g.le,mul_pos hm p,hm]
  · change k 2*(M+1-Z)+k 3*(M+d-Z) = m*Z
    linarith only [e]
  have q := h.kinase
  rw [delivery,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at q
  change k 4*(Z-(M+d)) ≤ _
  apply le_of_mul_le_mul_right _ (show 0 < k 2+k 3+m by positivity)
  linarith only [q,congrArg (fun z => k 4*z) e]

def slack (k : Nine.Rates) (m N : ℝ) := min 1 (m*N/k 10)

def Safe (k : Nine.Rates) (m N y : ℝ) :=
  y*(1-slack k m N)-k 9*slack k m N < m*(N+slack k m N)

theorem slack_full (o : 0 < k 10) (cap : k 10 ≤ m*N) : slack k m N = 1 :=
  min_eq_left ((one_le_div o).mpr cap)

theorem safe_full (hk : ∀ i, 0 < k i) (hm : 0 < m) (cap : k 10 ≤ m*N) (y : ℝ) :
    Safe k m N y := by
  rw [Safe,slack_full (hk 10) cap]
  linarith only [hk 9,hk 10,hm,cap]

theorem automatic (hk : ∀ i, 0 < k i) (hm : 0 < m) (y : ℝ) :
    Safe k m (k 10/m) y :=
  safe_full hk hm (show k 10 ≤ m*(k 10/m) by rw [mul_div_cancel₀ _ hm.ne']) y

theorem Frame.space (h : Frame k m M N d L) :
    0 < slack k m N ∧ k 10*slack k m N ≤ m*N ∧ M ≤ N+slack k m N := by
  have p := h.pos 10
  have q := div_pos (mul_pos h.growth h.second) p
  have a : 0 < slack k m N := lt_min one_pos q
  refine ⟨a,?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ p).mp (min_le_right _ _)
  rcases h.removal with u|u
  · rw [slack_full p u]; exact h.range
  linarith only [u,a]

def w (k : Nine.Rates) (m M N d L : ℝ) : Six := ![inlet k m M d,M+d,L,M,N+slack k m N,N]

def flow (k : Nine.Rates) (r : Rates) (u : Six) (X : ℝ) : Six :=
  ![k 2*(u 3-u 0-X)+k 3*(u 1-u 0),
    k 4*(u 0-u 1),
    r.g*(u 1-u 2)+r.v*(u 5-u 2)+r.i*(u 3-u 2),
    k 7*(u 2-u 3),
    r.l*(u 3-u 4)+r.n*(u 5-u 4)+r.h*(u 5+X-u 4),
    k 10*(u 4-u 5)]

theorem Frame.wp (h : Frame k m M N d L) (i) : 0 < w k m M N d L i := by
  have := h.inlet_bound.1
  have := h.space.1
  have := h.base
  have := h.second
  have := h.lo
  have := h.base.trans_le h.link
  fin_cases i <;> simp [w] <;> first | assumption | positivity

def Fit (r : Rates) (M N d L : ℝ) := r.g*(M+d-L)+r.v*(N-L) ≤ 0

theorem Frame.face (h : Frame k m M N d L) (r : Rates) (fit : Fit r M N d L)
    (guard : r.h*(1-slack k m N)-r.n*slack k m N < m*(N+slack k m N)) (u : Six) {X s c : ℝ}
    (ps : 0 < s) (lx : -s ≤ X) (ux : X ≤ s)
    (box : ∀ i, u i ≤ c+w k m M N d L i*s) :
    (∀ i, u i = c+w k m M N d L i*s → flow k r u X i ≤ m*w k m M N d L i*s) ∧
    (∀ i, u i = c+w k m M N d L i*s → ∃ j, u j = c+w k m M N d L j*s ∧ flow k r u X j < m*w k m M N d L j*s) := by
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
  have mn := mul_le_mul_of_nonneg_right h.space.2.2 ps.le
  have s1 := mul_le_mul_of_nonneg_right h.link ps.le
  have s3 := mul_pos (mul_pos h.growth (h.base.trans_le h.link)) ps
  let Z := inlet k m M d
  have first (e : u 0 = c+Z*s) : flow k r u X 0 ≤ m*Z*s ∧
      (flow k r u X 0 < m*Z*s ∨ u 3 = c+M*s) := by
    simp [flow]
    have a := congrArg (fun r => r*s) h.inlet_bound.2.2.1
    change (k 2*(M+1-Z)+k 3*(M+d-Z))*s = m*Z*s at a
    have b := mul_le_mul_of_nonneg_left (show u 1-u 0 ≤ (M+d-Z)*s by linarith only [t,e]) (h.pos 3).le
    constructor
    · linarith only [a,b,mul_le_mul_of_nonneg_left
        (show u 3-u 0-X ≤ (M+1-Z)*s by linarith only [q,e,lx]) (h.pos 2).le]
    apply or_iff_not_imp_right.mpr
    intro ne
    linarith only [a,b,mul_lt_mul_of_pos_left
      (show u 3-u 0-X < (M+1-Z)*s by linarith only [lt_of_le_of_ne q ne,e,lx]) (h.pos 2)]
  have third (e : u 2 = c+L*s) : flow k r u X 2 < m*L*s := by
    simp [flow]
    unfold Fit at fit
    have a1 := mul_le_mul_of_nonneg_left (show u 1-u 2 ≤ (M+d-L)*s by linarith only [t,e]) g
    have a2 := mul_le_mul_of_nonneg_left (show u 5-u 2 ≤ (N-L)*s by linarith only [o,e]) v
    have a3 := mul_nonpos_of_nonneg_of_nonpos a (show u 3-u 2 ≤ 0 by linarith only [q,e,s1])
    linarith only [a1,a2,a3,mul_le_mul_of_nonneg_right fit ps.le,s3]
  have fifth (e : u 4 = c+(N+slack k m N)*s) : flow k r u X 4 < m*(N+slack k m N)*s := by
    simp [flow]
    have a1 := mul_nonpos_of_nonneg_of_nonpos l (show u 3-u 4 ≤ 0 by linarith only [q,mn,e])
    have a2 := mul_le_mul_of_nonneg_left (show u 5-u 4 ≤ -(slack k m N)*s by linarith only [o,e]) b
    have a3 := mul_le_mul_of_nonneg_left
      (show u 5+X-u 4 ≤ (1-slack k m N)*s by linarith only [o,e,ux]) y
    linarith only [a1,a2,a3,mul_lt_mul_of_pos_right guard ps]
  have second (e : u 1 = c+(M+d)*s) : flow k r u X 1 ≤ m*(M+d)*s ∧
      (flow k r u X 1 < m*(M+d)*s ∨ u 0 = c+Z*s) := by
    simp [flow]
    have a := mul_le_mul_of_nonneg_right h.inlet_bound.2.2.2 ps.le
    change u 0 ≤ c+Z*s at z
    change k 4*(Z-(M+d))*s ≤ m*(M+d)*s at a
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
      (flow k r u X 5 < m*N*s ∨ u 4 = c+(N+slack k m N)*s) := by
    simp [flow]
    have a := mul_le_mul_of_nonneg_right h.space.2.1 ps.le
    constructor
    · linarith only [mul_le_mul_of_nonneg_left f (h.pos 10).le,congrArg (fun x => k 10*x) e,a]
    apply or_iff_not_imp_right.mpr
    intro ne
    linarith only [mul_lt_mul_of_pos_left (lt_of_le_of_ne f ne) (h.pos 10),congrArg (fun x => k 10*x) e,a]
  have chain (e : u 0 = c+Z*s) :
      ∃ j, u j = c+w k m M N d L j*s ∧ flow k r u X j < m*w k m M N d L j*s := by
    rcases (first e).2 with a|a
    · exact ⟨0,e,a⟩
    rcases (fourth a).2 with b|b
    · exact ⟨3,a,b⟩
    exact ⟨2,b,third b⟩
  constructor
  · intro i e
    fin_cases i
    · exact (first e).1
    · exact (second e).1
    · exact (third e).le
    · exact (fourth e).1
    · exact (fifth e).le
    · exact (sixth e).1
  intro i e
  fin_cases i
  · exact chain e
  · rcases (second e).2 with a|a
    · exact ⟨1,e,a⟩
    exact chain a
  · exact ⟨2,e,third e⟩
  · rcases (fourth e).2 with a|a
    · exact ⟨3,e,a⟩
    exact ⟨2,a,third a⟩
  · exact ⟨4,e,fifth e⟩
  · rcases (sixth e).2 with a|a
    · exact ⟨5,e,a⟩
    exact ⟨4,a,fifth a⟩

#print axioms delivery_le
#print axioms Frame.inlet_bound
#print axioms Frame.face
end
end GlobalEnvZ.Width.Radii
