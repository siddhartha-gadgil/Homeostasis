import ResidenceExchange
import LeanTheory.Design.EnvZSparseRemoval
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

variable {S z : ℝ}

theorem exchange_width (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    (l : Potential (freeze k x hk hx.1) (k 10))
    (hs : E ≤ S) (hy : 6*S ≤ x 6) (hr : x 6+E ≤ R)
    (ez : z*S = 2*part x*(l.a+l.extra)*E) (hz : z ≤ 2.4) :
    Width l x E ((1+z-2*z*(max 0 (x 7-S/2)/S))*S) ∧
    ∀ T, Core k m E R T → (m = 0 → ∀ u ∈ T, l.W u < R+E) →
      ∀ v ∈ T, l.L v ≤ -E+(1+z)*S := by
  have hS := he.trans_le hs
  have t : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun tx 0
  have a := add_pos (hx.1 0) (hx.1 7)
  have b := add_pos a (hx.1 1)
  rcases le_total (1/2) ((x 0+x 7)/(x 0+x 7+x 1)) with big|small
  · rw [part,min_eq_left big] at ez
    have e : z*S = (l.a+l.extra)*E := by linarith only [ez]
    refine ⟨scaled_width l (hk 10).le (hx.1 0).le hS hs e,?_⟩
    intro T hT _ v hv
    have up := (l.range (hk 10).le (le_add_of_nonneg_left (hk 9).le)
      v (hT.nonneg _ hv) (hT.totals _ hv)).2.1
    linarith only [up,e,hs]
  have pc : 0 ≤ part x := le_min (by norm_num) (div_pos a b).le
  have eq : part x = (x 0+x 7)/(x 0+x 7+x 1) := min_eq_right small
  have bound : x 0+x 7 ≤ part x*E := by
    have e : part x*(x 0+x 7+x 1) = x 0+x 7 := by rw [eq,div_mul_cancel₀ _ b.ne']
    linarith only [e,mul_le_mul_of_nonneg_left
      (show x 0+x 7+x 1 ≤ E by linarith [hx.1 2,hx.1 3,hx.1 5]) pc]
  have h : x 7 ≤ E/2 := by
    linarith only [bound,hx.1 0,mul_le_mul_of_nonneg_right (eq.trans_le small) he.le]
  constructor
  · rw [max_eq_left (by linarith : x 7-S/2 ≤ 0),zero_div,mul_zero,sub_zero]
    right; left; right; left
    linarith only [ez,hs,mul_le_mul_of_nonneg_left bound (l.bounds (hk 10).le).1,
      mul_le_mul_of_nonneg_left (show x 7 ≤ part x*E by linarith [hx.1 0])
        (show 0 ≤ l.extra from le_max_left _ _)]
  intro T hT hb v hv
  have dh : x 7/(x 0+x 7+x 1) ≤ part x := by
    rw [eq]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (hx.1 0).le) b.le
  have cap : (part x*l.a+part x*l.extra)*E ≤ 1.2*S := by
    linarith only [ez,mul_le_mul_of_nonneg_right hz hS.le]
  have up := (scaled_peak k m E R _ _ x hk hm he hx tx l hs hy hr
    (.inr eq.symm.le) dh cap T hT hb v hv).2
  linarith only [up,ez,hs]

#print axioms exchange_width
end
end GlobalEnvZ.Residence
