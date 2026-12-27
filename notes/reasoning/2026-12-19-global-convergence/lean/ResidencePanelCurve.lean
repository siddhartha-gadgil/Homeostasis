import ResidencePanelGlobal
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.GrowingPair
noncomputable section
variable {k : Fin 11 → ℝ} {m E R U V W Z : ℝ} {x z w : State}

def cross (a b c u v w : ℝ) := (a-b)*(w-u)-(a-c)*(v-u)

theorem curved {a b c u v w : ℝ}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (uv : u ≠ v)
    (eq : cross a b c ((E+a)*u) ((E+b)*v) ((E+c)*w) = 0) :
    cross a b c u v w ≠ 0 := by
  intro zero
  have ne := mul_ne_zero (sub_ne_zero.mpr ab) (mul_ne_zero (sub_ne_zero.mpr ac)
    (mul_ne_zero (sub_ne_zero.mpr bc) (sub_ne_zero.mpr uv)))
  apply ne
  unfold cross at *
  linarith only [congrArg (fun t => (a-b)*t) eq,congrArg (fun t => (a-b)*(E+c)*t) zero]

def invPool (x : State) := x 6/x 7

theorem curve_identity (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hx : Growth.PositiveSteady k m E R x) (hz : Growth.PositiveSteady k m E V z)
    (hw : Growth.PositiveSteady k m E Z w) :
    cross (x 6) (z 6) (w 6) ((E+x 6)*invPool x) ((E+z 6)*invPool z)
      ((E+w 6)*invPool w) = 0 := by
  unfold invPool
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,line hk hm hx,line hk hm hz,line hk hm hw]
  unfold cross
  ring

theorem pool_contrast (_hm : 0 < m) (hx : Growth.PositiveSteady k m E R x)
    (hz : Growth.PositiveSteady k m E V z) (hk : ∀ i, 0 < k i)
    (det : x 5*z 7 ≠ z 5*x 7) : invPool x ≠ invPool z := by
  intro e
  have t := (div_eq_div_iff (hx.1 7).ne' (hz.1 7).ne').mp e
  apply det
  apply mul_left_cancel₀ (hk 7).ne'
  linarith only [congrArg (fun u => u*z 7) (flux hx),congrArg (fun u => u*x 7) (flux hz),
    congrArg (fun u => m*u) t]

theorem affine_pool (hx : Growth.PositiveSteady k m E R x) :
    k 7*((panel E R x).remain*invPool x) =
      (k 7+m)*E*invPool x - (k 7+k 10+m)*x 6 - m*((E+x 6)*invPool x) := by
  have h : x 7*invPool x = x 6 := mul_div_cancel₀ _ (hx.1 7).ne'
  change k 7*((E-x 5-x 7)*invPool x) = _
  linarith only [congrArg (fun v => v*invPool x) (flux hx),
    congrArg (fun v => (k 7+k 10+m)*v) h]

#print axioms curved
#print axioms curve_identity
#print axioms pool_contrast
#print axioms affine_pool
end
end GlobalEnvZ.Residence
