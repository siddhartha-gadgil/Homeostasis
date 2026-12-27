import RadiiComplex
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d : ℝ} {x p : Species} {S : Set Species}
variable {N L g : ℝ}

theorem Frame.feedback_at (t : Frame k m M N d L) (he : 0 < E) (hr : 0 < R)
    (full : max (M+d) N ≤ L) (hp : Growth.PositiveSteady k m E R p) (guard : Safe k m N (k 8*p 6))
    (hg : 1 ≤ g) (gain : k 8*E*(M+N-g) ≤ (k 9+k 10+m)*g)
    (cost : k 1*(M+inlet k m M d-1)+k 0*(g-1) ≤ m) :
    Robust.good (k,m,E,R) := by
  apply Robust.good_of_isolated (show Robust.valid (k,m,E,R) from ⟨t.pos,t.growth,he,hr⟩)
  intro S hc x hx y hy
  have h := Area.of_core hc ⟨x,hx⟩
  suffices eq : ∀ z ∈ S, z = p from (eq x hx).trans (eq y hy).symm
  apply t.singleton_of_gap h hp (fun _ hz => full_reserve full (fun i => (hp.1 i).le) (h.nn _ hz))
    guard
  intro s ps bound strict z hz eq
  have a := t.pos 0
  have b := t.pos 1
  have u := t.pos 8
  have c := add_pos (add_pos (t.pos 9) (t.pos 10)) t.growth
  have lim (v) (hv : v ∈ S) : k 8*v 0*(M+N-g) ≤ (k 9+k 10+m)*g := by
    have nn : ∀ i, 0 ≤ v i := h.nn _ hv
    rcases le_total (M+N-g) 0 with neg|pos
    · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg u.le (nn 0)) neg).trans
        (mul_nonneg c.le (zero_le_one.trans hg))
    have e : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun (h.totals _ hv) 0
    have cap0 : v 0 ≤ E := by linarith only [e,nn 1,nn 2,nn 3,nn 5,nn 7]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cap0 u.le) pos).trans gain
  obtain ⟨lo,hi⟩ := abs_le.mp (t.complex_bound h hp ps bound strict hg lim z hz)
  have f := strict z hz 3 0
  have r := strict z hz 0 3
  simp [w] at f r
  have j := add_pos (add_pos t.growth a) b
  have cost' := mul_le_mul_of_nonneg_right cost ps.le
  rw [abs_lt]
  constructor <;> apply lt_of_mul_lt_mul_left _ j.le
  · linarith only [eq,cost',mul_le_mul_of_nonneg_left lo a.le,mul_lt_mul_of_pos_left r b]
  linarith only [eq,cost',mul_le_mul_of_nonneg_left hi a.le,mul_lt_mul_of_pos_left f b]

theorem Frame.feedback (t : Frame k m M N d L) (he : 0 < E) (hr : 0 < R)
    (full : max (M+d) N ≤ L) (cap : k 10 ≤ m*N)
    (hg : 1 ≤ g) (gain : k 8*E*(M+N-g) ≤ (k 9+k 10+m)*g)
    (cost : k 1*(M+inlet k m M d-1)+k 0*(g-1) ≤ m) :
    Robust.good (k,m,E,R) := by
  obtain ⟨p,hp,_⟩ := Growth.unique_equilibrium t.pos t.growth he hr
  exact t.feedback_at he hr full hp (safe_full t.pos t.growth cap _) hg gain cost

#print axioms Frame.feedback_at

theorem release (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (gain : k 8*E*(firstRate k m+secondRate k m-m) ≤ m*(k 9+k 10+m))
    (cost : k 1*(firstRate k m/m+inlet k m (firstRate k m/m)
      (delivery k m/(delivery k m+k 7+m))-1) ≤ m) : Robust.good (k,m,E,R) := by
  apply (frame hk hm).feedback he hr le_rfl _ (le_refl 1)
  · field_simp
    linarith only [gain]
  · simpa using cost
  rw [mul_div_cancel₀ _ hm.ne']
  exact le_max_left _ _

#print axioms Frame.feedback
#print axioms release
end
end GlobalEnvZ.Width.Radii
