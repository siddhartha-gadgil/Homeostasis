import FaceScale
import MovingGlobal
namespace GlobalEnvZ.Priced.Face
open Nine Flow Set Delivery
noncomputable section
variable {L J G : ℝ}

open Equal (rates)
open LeanTheory.CRN.Design
variable {b l I E R m : ℝ} {x : Species}

theorem Core.supports_scaled {r j g : ℝ} (p : Core (l*x 6) j g) (hb : 0 < b)
    (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hr : 0 < r) (hr' : r ≤ 1) (ej : J = r*j) (eg : g = r*(b*x 4))
    (test : 0 ≤ I+J+b*x 4-j-g) : Supports (rates b I J l) x := by
  have hp := Equal.pos hb hi hj hl
  have body := pull_body p.body (inv_pos.mpr hr)
  rw [inv_inv] at body
  refine ⟨witnessOfBody hp body,fun y hy => ?_⟩
  change Safe (adjust r ⁻¹' p.ball) (oriented true (rates b I J l) x y)
  have q := Safe.add p.body.cv (p.q.scale hr.le) (p.u.scale (sub_nonneg.mpr hr'))
  have h := Safe.add p.body.cv (Safe.add p.body.cv
    (Safe.add p.body.cv p.base (p.u.scale test))
    (q.scale (mul_nonneg hb.le (hy 3)))) (p.h.scale (mul_nonneg hl.le (hy 0)))
  apply pull h
  intro z
  change adjust r (frozen (rates b I J l) (l*x 6) (b*x 4) (b*y 3) (l*y 0) z) = _
  rw [frozen_apply]
  ext i
  fin_cases i <;> simp [adjust_apply,ej,eg,B,Z,P,U,Q,H,vec,Nine.base,rates,K,update,-mul_eq_zero] <;> ring_nf!

def CoverAt (n L : ℝ) := ∀ J ∈ Icc (1/n:ℝ) 1, ∀ G ∈ Icc (0:ℝ) 1,
    Nonempty (Core L J G)

def Cover (n : ℝ) := ∀ L ∈ Icc (0:ℝ) 1, CoverAt n L

theorem sufficient {n : ℝ} (hn : 1 ≤ n) (cover : l*x 6 ∈ Icc (0:ℝ) 1 → CoverAt n (l*x 6)) (hb : 0 < b) (hi : 0 < I)
    (hj : 0 < J) (hl : 0 < l) (hm : 0 ≤ m)
    (hx : Growth.PositiveSteady (rates b I J l) m E R x)
    (small : J ≤ 1) (test : max 0 (1-n*J)*(1/n-b*x 4) ≤ I) :
    Supports (rates b I J l) x := by
  have hp := Equal.pos hb hi hj hl
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have hL : l*x 6 ∈ Icc (0:ℝ) 1 := by
    refine ⟨(mul_pos hl (hx.1 6)).le,?_⟩
    have hc := capture hp hm hx small (by norm_num [rates])
    norm_num [rates,cap] at hc
    exact hc
  rcases le_total 1 (b*x 4) with big|bound
  · exact Equal.supports hb hi hj hl hm hx small (.inr big)
  have hg := mul_pos hb (hx.1 4)
  rcases le_total (1/n) J with high|low
  · obtain ⟨p⟩ := cover hL _ ⟨high,small⟩ _ ⟨hg.le,bound⟩
    exact p.supports hb hi hj hl
  have h4 : n*J ≤ 1 := (le_div_iff₀' hn0).mp low
  have h0 : 0 < n*J := by positivity
  obtain ⟨p⟩ := cover hL (1/n) ⟨le_rfl,(div_le_iff₀ hn0).mpr (by simpa using hn)⟩ (n*J*(b*x 4))
    ⟨(mul_pos h0 hg).le,(mul_le_of_le_one_left hg.le h4).trans bound⟩
  rw [max_eq_right (sub_nonneg.mpr h4)] at test
  exact p.supports_scaled hb hi hj hl h0 h4 (by field_simp) rfl (by
    have e : n*J*(1/n) = J := by field_simp
    linarith only [test,e])

theorem totals {n : ℝ} (hn : 1 ≤ n) (cover : Cover n) (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hy : m = 0 → Growth.Y (rates b I J l) < R)
    (test : max 0 (1-n*J) * (1/n-max 0 (b*(R-E-1/l))) ≤ I) :
    ∃ x, Growth.PositiveSteady (rates b I J l) m E R x ∧ envzCons x = ![E,R] ∧
      Chemical.Stable (rates b I J l) m E R x := by
  rcases le_total 1 J with fast|slow
  · obtain ⟨x,hx,tx,hs,_⟩ := Moving.every_transfer hb hi fast hl hm he hr hy
    exact ⟨x,hx,tx,hs⟩
  have hp := Equal.pos hb hi hj hl
  obtain ⟨x,hx,tx⟩ : ∃ x, Growth.PositiveSteady (rates b I J l) m E R x ∧
      envzCons x = ![E,R] := by
    rcases hm.eq_or_lt with h|h
    · subst m
      exact closed_exists (witnessOfBody hp (Equal.Weak.cert.body (L := 0) ⟨le_rfl,zero_le_one⟩)) he (hy rfl)
    · obtain ⟨x,hx⟩ := Growth.equilibrium_exists hp h he hr
      exact ⟨x,hx,Critical.equilibrium_totals h x hx.2⟩
  have hc := capture hp hm hx slow (by norm_num [rates])
  norm_num [rates,cap] at hc
  have ly : x 6 ≤ 1/l := (le_div_iff₀' hl).mpr hc
  have t0 := congrFun tx 0
  have t1 := congrFun tx 1
  simp [envzCons] at t0 t1
  have low : max 0 (b*(R-E-1/l)) ≤ b*x 4 := max_le (mul_pos hb (hx.1 4)).le
    (mul_le_mul_of_nonneg_left (by
      linarith only [t0,t1,ly,hx.1 0,hx.1 1,hx.1 2,hx.1 3]) hb.le)
  have h := sufficient hn (cover _) hb hi hj hl hm hx slow
    ((mul_le_mul_of_nonneg_left (sub_le_sub_left low (1/n)) (le_max_left _ _)).trans test)
  exact ⟨x,hx,tx,h.stable hm he hr hx tx⟩

#print axioms Core.supports_scaled
#print axioms sufficient
#print axioms totals
end
end GlobalEnvZ.Priced.Face
