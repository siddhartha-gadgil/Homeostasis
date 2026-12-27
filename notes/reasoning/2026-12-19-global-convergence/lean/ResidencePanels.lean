import ResidenceRelease
import LeanTheory.Design.EnvZGrowingPair
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.GrowingPair
noncomputable section
variable {k : Fin 11 → ℝ} {m E R U V W Z : ℝ} {x z w : State}

structure Panel where
  data : Reading
  R : ℝ

def panel (E R : ℝ) (x : State) : Panel := ⟨observe E x,R⟩
def Panel.remain (s : Panel) := s.data.E-s.data.c-s.data.h
def Panel.removal (s : Panel) := s.data.h/s.data.free
def Panel.transfer (s : Panel) := s.data.c/(s.R-s.data.P-s.data.c)
def Panel.boundPool (s : Panel) := s.data.h

def residenceZ (k : Fin 11 → ℝ) (m : ℝ) :=
  m*(1+k 2/(k 3+k 4+m))/k 1
def residenceH (k : Fin 11 → ℝ) (m : ℝ) := (k 9+k 10+m)/k 8
def residenceP (k : Fin 11 → ℝ) (m : ℝ) := (k 6+k 7+m)/k 5

theorem z_gap (hk : ∀ i, 0 < k i) (hm : 0 < m) :
    0 < residenceZ k m ∧ residenceZ k m < upper k m := by
  have b := hk 1
  have c := hk 2
  have f := hk 4
  have d := hk 3
  unfold residenceZ upper
  constructor
  · positivity
  apply (div_lt_div_iff_of_pos_right b).mpr
  field_simp
  linarith only [mul_pos c f]

theorem panel_rows (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hx : Growth.PositiveSteady k m E R x) :
    x 0 = residenceH k m*(panel E R x).removal ∧
    x 3 = residenceP k m*(panel E R x).transfer ∧
    x 1+x 2 = residenceZ k m*((1+k 0/m)*x 0+x 7) := by
  have h0 := hx.2 0
  have h2 := hx.2 2
  have h5 := hx.2 5
  have h7 := hx.2 7
  norm_num [envz_field] at h0 h2 h5 h7
  have r : x 4+x 5+x 6+x 7 = R := congrFun (equilibrium_totals hm x hx.2) 1
  have b := hk 1
  have d := add_pos (add_pos (hk 3) (hk 4)) hm
  have j := hk 5
  have t := hk 8
  have py := hx.1 6
  have pr := hx.1 4
  simp only [panel,Panel.removal,Panel.transfer,observe,Reading.free,add_sub_cancel_right,
    show R-(x 6+x 7)-x 5 = x 4 by linarith only [r]]
  refine ⟨?_,?_,?_⟩
  · unfold residenceH
    field_simp
    linarith only [h7]
  · unfold residenceP
    field_simp
    linarith only [h5]
  have e : m*((1+k 0/m)*x 0+x 7) = k 1*x 1 := by
    field_simp
    linarith only [h0,h7]
  unfold residenceZ
  rw [show m*(1+k 2/(k 3+k 4+m))/k 1*((1+k 0/m)*x 0+x 7) =
      (1+k 2/(k 3+k 4+m))*(m*((1+k 0/m)*x 0+x 7))/k 1 by ring,e]
  field_simp
  linarith only [h2]

theorem panel_line (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hx : Growth.PositiveSteady k m E R x) :
    let d := residenceZ k m
    let s := panel E R x
    s.remain = d*s.boundPool+(1+d*(1+k 0/m))*residenceH k m*s.removal+
      residenceP k m*s.transfer := by
  obtain ⟨a,p,t⟩ := panel_rows hk hm hx
  have e : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun (equilibrium_totals hm x hx.2) 0
  dsimp only [Panel.remain,Panel.boundPool,panel,observe] at *
  linarith only [e,a,p,t,congrArg (fun v => residenceZ k m*(1+k 0/m)*v) a]

#print axioms z_gap
#print axioms panel_rows
#print axioms panel_line
end
end GlobalEnvZ.Residence
