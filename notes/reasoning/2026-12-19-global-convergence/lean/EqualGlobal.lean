import EqualOperators
import AffineGlobal
import AnyWitness
namespace GlobalEnvZ.Priced.Equal
open Nine Set LeanTheory.CRN.Design
open Regulator (driven driven_eq drivenMap)
noncomputable section

variable {b I J l E R m L G : ℝ} {x : Species}

theorem pos (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l) :
    ∀ i, 0 < rates b I J l i := by
  intro i
  fin_cases i <;> norm_num [rates] <;> assumption

theorem strong_safe (hL : L ∈ Icc (0:ℝ) 1) (hj : J ∈ Icc (0:ℝ) 1) (hg : 1 ≤ G) :
    Flow.Safe (Strong.cert.data.ball L) (basic J L G) := by
  have old : Flow.Safe (Strong.cert.data.ball L) (basic J L 1) :=
    Strong.cert.safe_step hL hj
  have add : Flow.Safe (Strong.cert.data.ball L) (fun x => projection 0 x-x) :=
    Strong.cert.reset hL 5 (by norm_num)
  have eq : (basic J L G : X → X) = (basic J L 1 : X → X) +
      (G-1) • (fun x => projection 0 x-x) := by
    funext z
    change matrix (rates 1 0 J 1) L z + G • (projection 0 z-z) =
      matrix (rates 1 0 J 1) L z + (1:ℝ) • (projection 0 z-z) + (G-1) • (projection 0 z-z)
    module
  rw [eq]
  exact Flow.Safe.add (Strong.cert.body hL).cv old (add.scale (sub_nonneg.mpr hg))

theorem Family.supports {strong : Bool} (p : Family strong)
    (hp : ∀ i, 0 < rates b I J l i) (hL : l*x 6 ∈ Icc (0:ℝ) 1)
    (h : Flow.Safe (p.data.ball (l*x 6)) (basic J (l*x 6) (b*x 4))) :
    Supports (rates b I J l) x := by
  refine ⟨witnessOfBody hp (p.body hL),?_⟩
  intro y hy
  have hb : 0 < b := hp 5
  have hi : 0 < I := hp 6
  have hl : 0 < l := hp 8
  have hc := (p.body hL).cv
  have h₁ := (p.reset hL 0 (by split <;> norm_num)).scale (mul_nonneg hb.le (hy 3))
  have h₂ := (p.reset hL 1 (by split <;> norm_num)).scale hi.le
  have h₃ := (p.reset hL 2 (by split <;> norm_num)).scale (mul_nonneg hl.le (hy 0))
  have eq : (oriented true (rates b I J l) x y : X → X) =
      (basic J (l*x 6) (b*x 4) : X → X) +
      (b*y 3) • (fun z => projection 1 z-z) + I • (fun z => clear z-z) +
      (l*y 0) • (fun z => projection 2 z-z) := by
    funext z
    have ec : clear z = vec (z 0) (z 1) (z 2) (z 3) (z 4) 0 := rfl
    change drivenMap (rates b I J l) (l*x 6) (b*x 4) z +
      (b*y 3) • (projection 1 z-z) + (l*y 0) • (projection 2 z-z) = _
    simp only [Pi.add_apply,Pi.smul_apply,basic,driven_eq,ec]
    ext i
    fin_cases i <;> simp [driven,vec,rates,K,-mul_eq_zero] <;> ring!
  rw [eq]
  exact Flow.Safe.add hc (Flow.Safe.add hc (Flow.Safe.add hc h h₁) h₂) h₃

theorem supports (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hm : 0 ≤ m) (hx : Growth.PositiveSteady (rates b I J l) m E R x)
    (hj' : J ≤ 1) (hg : J = 1 ∨ 1 ≤ b*x 4) :
    Supports (rates b I J l) x := by
  have hp := pos hb hi hj hl
  have hL : l*x 6 ∈ Icc (0:ℝ) 1 := by
    refine ⟨(mul_pos hl (hx.1 6)).le,?_⟩
    have hc := capture hp hm hx hj' (by norm_num [rates])
    norm_num [rates,cap] at hc
    exact hc
  rcases le_total 1 (b*x 4) with hg'|hg'
  · exact Strong.cert.supports hp hL (strong_safe hL ⟨hj.le,hj'⟩ hg')
  rcases hg with rfl|hg
  · exact Weak.cert.supports hp hL
      (Weak.cert.safe_step hL (show b*x 4 ∈ Icc (0:ℝ) 1 from ⟨(mul_pos hb (hx.1 4)).le,hg'⟩))
  exact Strong.cert.supports hp hL (strong_safe hL ⟨hj.le,hj'⟩ hg)

theorem totals (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hy : m = 0 → Growth.Y (rates b I J l) < R) (hj' : J ≤ 1)
    (hg : J = 1 ∨ 1 ≤ b*(R-E-1/l)) :
    ∃ x, Growth.PositiveSteady (rates b I J l) m E R x ∧ envzCons x = ![E,R] ∧
      Chemical.Stable (rates b I J l) m E R x ∧ Estimate (rates b I J l) m E R x := by
  have hp := pos hb hi hj hl
  obtain ⟨x,hx,tx⟩ : ∃ x, Growth.PositiveSteady (rates b I J l) m E R x ∧
      envzCons x = ![E,R] := by
    rcases hm.eq_or_lt with h|h
    · subst m
      exact closed_exists (witnessOfBody hp (Weak.cert.body (L := 0) ⟨le_rfl,zero_le_one⟩)) he (hy rfl)
    · obtain ⟨x,hx⟩ := Growth.equilibrium_exists hp h he hr
      exact ⟨x,hx,Critical.equilibrium_totals h x hx.2⟩
  have bound : J = 1 ∨ 1 ≤ b*x 4 := by
    apply hg.imp_right
    intro high
    have hc := capture hp hm hx hj' (by norm_num [rates])
    norm_num [rates,cap] at hc
    have ly : x 6 ≤ 1/l := (le_div_iff₀' hl).mpr hc
    have t0 := congrFun tx 0
    have t1 := congrFun tx 1
    simp [envzCons] at t0 t1
    exact high.trans (mul_le_mul_of_nonneg_left (by
      linarith only [t0,t1,ly,hx.1 0,hx.1 1,hx.1 2,hx.1 3]) hb.le)
  have h := supports hb hi hj hl hm hx hj' bound
  exact ⟨x,hx,tx,h.stable hm he hr hx tx,h.decay hx⟩

theorem all_speeds (hb : 0 < b) (hi : 0 < I) (hl : 0 < l)
    (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hy : m = 0 → Growth.Y (rates b I 1 l) < R) :
    ∃ x, Growth.PositiveSteady (rates b I 1 l) m E R x ∧ envzCons x = ![E,R] ∧
      Chemical.Stable (rates b I 1 l) m E R x ∧ Estimate (rates b I 1 l) m E R x :=
  totals hb hi one_pos hl hm he hr hy le_rfl (.inl rfl)

#print axioms totals
#print axioms supports
#print axioms all_speeds
end
end GlobalEnvZ.Priced.Equal
