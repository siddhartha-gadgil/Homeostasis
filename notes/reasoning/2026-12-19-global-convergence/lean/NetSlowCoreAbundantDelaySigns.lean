import NetSlowCoreAbundantRapidGlobal
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

variable {c p r z y l a t : ℝ}

variable {e h Y P U s : ℝ}


namespace Delay
variable {G C F R m B O A l τ k p h w H n b c U V : ℝ}

/-- G=D+F, R=CF, l=transfer lag, τ=transfer time, k=lτ. -/
structure Coeff (R m B O k p h w H n b c : ℝ) : Prop where
  pr : 0 < R
  pm : 0 ≤ m
  pb : 0 < B
  po : 0 < O
  pk : 0 ≤ k
  pp : 1 ≤ p
  ph : 0 ≤ h
  pw : 0 < w
  pH : R ≤ H
  pn : b ≤ n
  pos : 0 < b
  pc : 0 < c
  bc : 3*R ≤ 2*b*c
  gain : 2*R ≤ n^2-2*H
  delay : 4*k ≤ w^2
  shift : h^2-2*p*k = w^2-2*k+m^2*k^2
  phase : b*(h*k-k*w)-h*w+p*k = b*m*k^2-w^2+k

theorem coeff (pg : 0 < G) (pc : 0 < C) (pf : 0 < F) (fg : F ≤ G)
    (pb : 0 < B) (po' : 0 < O) (hm : 0 ≤ m) (pl : 0 < l) (pt : 0 ≤ τ)
    (tl : 4*τ ≤ l) (sector : 3*(C*F) ≤ 2*G*(C+G)) :
    Coeff (C*F) m B O (l*τ) (1+l*m+l*τ*m^2) (l+2*l*τ*m) (l+l*τ*m)
      (m*(m+C+G)+C*F) (2*m+C+G) (m+G) (m+C+G) := by
  refine ⟨by positivity,hm,pb,po',by positivity,?_,by positivity,by positivity,?_,?_,
    by positivity,by positivity,?_,?_,?_,by ring,by ring⟩
  · linarith only [mul_nonneg pl.le hm,mul_nonneg (mul_nonneg pl.le pt) (sq_nonneg m)]
  · exact le_add_of_nonneg_left (by positivity)
  · linarith only [hm,pc]
  · linarith only [sector,mul_nonneg hm pc.le,mul_nonneg hm pg.le,sq_nonneg m]
  · linarith only [sq_nonneg (C-G),mul_le_mul_of_nonneg_left fg pc.le,
      mul_nonneg hm pc.le,mul_nonneg hm pg.le,sq_nonneg m]
  · exact le_trans (by linarith only [mul_le_mul_of_nonneg_left tl pl.le] : 4*(l*τ) ≤ l^2)
      (pow_le_pow_left₀ pl.le (le_add_of_nonneg_right (by positivity)) _)

#print axioms coeff
end Delay
end
end GlobalEnvZ.Crossing.Net.SlowCore
