import ResidenceRelease
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R U L : ℝ} {x : State}

def burden (m E : ℝ) (x : State) := m*(x 6+x 7+E)/E

def releaseLoad (k : Fin 11 → ℝ) (m E L : ℝ) (x : State) : Prop :=
  k 10*x 7+burden m E x*(x 0+x 7) ≤ (L*k 0)*x 0

theorem load_cost (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hx : Growth.PositiveSteady k m E U x) (rel : releaseLoad k m E L x)
    {r : ℝ} (hr : 0 ≤ r) (le : r ≤ burden m E x) :
    r + k 8*x 6*((k 10+r)/(k 9+k 10)) ≤ (L*k 0)*(1+m/(k 9+k 10)) := by
  have h := hx.2 7
  norm_num [envz_field] at h
  have a := hx.1 0
  have g := add_pos a (hx.1 7)
  have hK := add_pos (hk 9) (hk 10)
  have b : k 10*x 7+r*(x 0+x 7) ≤ (L*k 0)*x 0 :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right le g.le)).trans rel
  field_simp
  apply le_of_mul_le_mul_right _ a
  linarith only [congrArg (fun t => (k 10+r)*t) h,
    mul_le_mul_of_nonneg_left b (add_pos_of_pos_of_nonneg hK hm).le,
    mul_nonneg (mul_nonneg hm hr) a.le]

theorem load_potential (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hx : Growth.PositiveSteady k m E U x) (tx : envzCons x = ![E,U])
    (ab : 35*E ≤ R) (lo : 0.24*R ≤ x 6+x 7)
    (scale : L*E ≤ R/35) (hl : 0 ≤ L) (exit : m ≤ k 9+k 10) (rel : releaseLoad k m E L x) :
    ∃ l : Potential (freeze k x hk hx.1) (k 10), l.rate ≤ burden m E x ∧
      l.a+l.extra ≤ L*(1+m/(k 9+k 10))+burden m E x/(k 9+k 10) := by
  let q := freeze k x hk hx.1
  have hh : x 7 ≤ E := by
    have t : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun tx 0
    linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 5]
  have pos : 0 ≤ burden m E x :=
    div_nonneg (mul_nonneg hm (add_pos (add_pos (hx.1 6) (hx.1 7)) he).le) he.le
  have hK := add_pos (hk 9) (hk 10)
  have hn : Nonempty (Potential q (k 10)) := by
    by_cases ha : competition q ≤ 2*L
    · apply equilibrium_potential k m E U x hk hm hx tx
      linarith only [mul_le_mul_of_nonneg_right ha he.le,ab,lo,he,hh,scale]
    apply potential_exists
    have h := load_cost hk hm hx rel (le_refl 0) pos
    simp only [zero_add,add_zero] at h
    rw [mul_comm L, mul_assoc (k 0)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by
      linarith only [mul_le_mul_of_nonneg_left ((div_le_one hK).mpr exit) hl,ha]) (hk 0).le)
  obtain ⟨l⟩ := hn
  have lower := (l.range (hk 10).le (le_add_of_nonneg_left (hk 9).le)
    x (fun i => (hx.1 i).le) tx).1
  have b : l.rate ≤ burden m E x := by
    apply (le_div_iff₀ he).mpr
    rw [potential_rate k m E U x hk hx l tx]
    apply mul_le_mul_of_nonneg_left _ hm
    unfold Potential.W
    linarith [hx.1 7]
  refine ⟨l,b,add_le_add ?_ ?_⟩
  · apply le_of_mul_le_mul_left _ q.hA
    rw [l.adp]
    have cost := load_cost hk hm hx rel l.nonneg b
    rw [mul_comm L,mul_assoc (k 0)] at cost
    exact cost
  apply max_le (div_nonneg pos hK.le)
  rw [sub_le_iff_le_add,← div_self hK.ne',← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [b,hk 9]) hK.le

#print axioms load_cost
#print axioms load_potential
end
end GlobalEnvZ.Residence
