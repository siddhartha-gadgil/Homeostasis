import FaceBox
import EqualGlobal
namespace GlobalEnvZ.Priced.Face
open Nine Flow Set Delivery LeanTheory.CRN.Design
open Equal (rates)
noncomputable section

variable {L J G I b l : ℝ} {x : Species}

def Core.scale {r j g : ℝ} (p : Core L j g) (hr : 0 < r) (hr' : r ≤ 1)
    (ej : J = r*j) (eg : g = r*G) (h : 0 ≤ J+G-j-g) : Core L J G := by
  have body := pull_body p.body (inv_pos.mpr hr)
  rw [inv_inv] at body
  refine ⟨_,body,pull p.h ?_,?_,pull p.u ?_,?_⟩
  · intro z
    ext i
    fin_cases i <;> simp [adjust_apply,H,vec]
  · apply pull (Safe.add p.body.cv (p.q.scale hr.le) (p.u.scale (sub_nonneg.mpr hr')))
    intro z
    ext i
    fin_cases i <;> simp [adjust_apply,Q,U,vec]
    ring
  · intro z
    ext i
    fin_cases i <;> simp [adjust_apply,U,vec]
  · apply pull (Safe.add p.body.cv p.base (p.u.scale h))
    intro z
    ext i
    fin_cases i <;> simp [adjust_apply,B,Z,P,U,vec,ej,eg,-mul_eq_zero] <;> ring!

def Core.swap (p : Core L G J) (hj : 0 < J) (h : J ≤ G) : Core L J G :=
  have hg := hj.trans_le h
  p.scale (div_pos hj hg) ((div_le_one hg).mpr h)
    (div_mul_cancel₀ _ hg.ne').symm (div_mul_cancel₀ _ hg.ne').symm (by linarith)

theorem Core.supports (p : Core (l*x 6) J (b*x 4)) (hb : 0 < b)
    (hi : 0 < I) (hj : 0 < J) (hl : 0 < l) : Supports (rates b I J l) x := by
  have hp := Equal.pos hb hi hj hl
  refine ⟨witnessOfBody hp p.body,fun y hy => ?_⟩
  change Safe p.ball (oriented true (rates b I J l) x y)
  have h := Safe.add p.body.cv (Safe.add p.body.cv
    (Safe.add p.body.cv p.base (p.u.scale hi.le))
    (p.q.scale (mul_nonneg hb.le (hy 3)))) (p.h.scale (mul_nonneg hl.le (hy 0)))
  convert h using 1
  funext z
  change frozen (rates b I J l) (l*x 6) (b*x 4) (b*y 3) (l*y 0) z = _
  rw [frozen_apply]
  ext i
  fin_cases i <;> simp [B,Z,P,U,Q,H,vec,Nine.base,rates,K,update,-mul_eq_zero] <;> ring_nf!

#print axioms Core.swap
#print axioms Core.supports
end
end GlobalEnvZ.Priced.Face
