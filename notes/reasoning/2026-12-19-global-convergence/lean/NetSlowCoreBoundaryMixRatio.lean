import NetSlowCoreBoundaryMixPeak
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Mixed
variable {α y : ℝ}

theorem adp (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (c : Critical.Core k m E R S) (hw : m = 0 → ∀ x ∈ S, 0 < Critical.W k x)
    (x : Species) (hx : x ∈ S) : 0 < x 0 := by
  rcases hm.eq_or_lt with e|e
  · subst m
    exact Critical.Core.adp hk he c x hx (hw rfl x hx)
  have n := c.nonneg x hx
  have vanish (i) (z : x i = 0) : velocity k m E R x i = 0 := by
    obtain ⟨f,hf,mf,df⟩ := c.lift x hx
    have mn : IsLocalMin (fun t => f t i) 0 := by
      apply Eventually.of_forall
      intro t
      dsimp only
      rw [hf,z]
      exact c.nonneg _ (mf t) i
    simpa only [hf] using mn.hasDerivAt_eq_zero (hasDerivAt_pi.mp (df 0) i)
  by_contra! a
  have z := le_antisymm a (n 0)
  have d := vanish 0 z
  simp [velocity,envz_field,z] at d
  have b : x 1 = 0 := by
    refine le_antisymm (le_of_mul_le_mul_left ?_ (hk 1)) (n 1)
    linarith only [d,mul_nonneg (hk 9).le (n 7),mul_nonneg (hk 10).le (n 7)]
  have f := vanish 1 b
  simp [velocity,envz_field,z,b] at f
  linarith only [f,mul_pos e he,mul_nonneg (hk 3).le (n 2),mul_nonneg (hk 7).le (n 5)]

theorem ratio (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (ha : 0 < α)
    {u v : Species} (pu : 0 < u 0) (pv : 0 ≤ v 7) (pos : 0 < v 0)
    (lt : v 7 < u 7) (eq : read α u = read α v)
    (du : velocity k m E R u 7 = 0) (dv : velocity k m E R v 7 = 0) :
    X α v * u 7 < X α u * v 7 := by
  have py : u 6 < v 6 := by unfold read at eq; linarith only [eq,mul_lt_mul_of_pos_left lt ha]
  have d (x : Species) (dx : velocity k m E R x 7 = 0) :
      k 8*x 0*x 6 = (k 9+k 10+m)*x 7 := by
    simp [velocity,envz_field] at dx
    linarith only [dx]
  have b := mul_pos (mul_pos (hk 8) pos) (pv.trans_lt lt)
  have l := add_pos_of_pos_of_nonneg (add_pos (hk 9) (hk 10)) hm
  apply lt_of_mul_lt_mul_left _ (mul_pos (hk 8) (show 0 < u 6 from pos_of_mul_pos_right ((d u du).trans_gt (mul_pos l (pv.trans_lt lt))) (mul_pos (hk 8) pu).le)).le
  unfold X
  linarith only [congrArg (fun t => v 7*t) (d u du),congrArg (fun t => u 7*t) (d v dv),
    mul_lt_mul_of_pos_left py b]

end Mixed
#print axioms Mixed.adp
#print axioms Mixed.ratio
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
