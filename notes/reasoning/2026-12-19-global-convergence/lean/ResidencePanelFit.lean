import ResidencePanels
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.GrowingPair
noncomputable section
variable {k : Fin 11 → ℝ} {m E R U V W Z : ℝ} {x z w : State}

def minor (a b c : Panel) (g h j : Panel → ℝ) :=
  g a*(h b*j c-h c*j b) - g b*(h a*j c-h c*j a) + g c*(h a*j b-h b*j a)

def rankTest (a b c : Panel) := minor a b c Panel.boundPool Panel.removal Panel.transfer
def fitZ (a b c : Panel) :=
  minor a b c Panel.remain Panel.removal Panel.transfer / rankTest a b c
def fitP (a b c : Panel) :=
  minor a b c Panel.boundPool Panel.removal Panel.remain / rankTest a b c

theorem fit_rows {a b c : Panel} {d g j : ℝ} (hd : rankTest a b c ≠ 0)
    (ha : a.remain = d*a.boundPool+g*a.removal+j*a.transfer)
    (hb : b.remain = d*b.boundPool+g*b.removal+j*b.transfer)
    (hc : c.remain = d*c.boundPool+g*c.removal+j*c.transfer) :
    fitZ a b c = d ∧ fitP a b c = j := by
  unfold fitZ fitP
  rw [div_eq_iff hd,div_eq_iff hd]
  unfold rankTest minor
  rw [ha,hb,hc]
  constructor <;> ring

def Panel.load (a : Panel) (o : ℝ) := a.data.E+a.data.free+o*a.data.h

def predictedDonor (a b c : Panel) := fitP a b c*a.transfer

def predictedADP (a b c : Panel) :=
  let L := bound a.data b.data
  let d := fitZ a b c
  let Q := a.load (exitRate a.data b.data)
  (L*(a.remain-predictedDonor a b c)-d*Q)/(L-d)

def predictedRelease (a b c : Panel) :=
  let L := bound a.data b.data
  let Q := a.load (exitRate a.data b.data)
  let t := predictedADP a b c
  (Q-t)/L-t-a.data.h

theorem panel_mass (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hx : Growth.PositiveSteady k m E R x) :
    (panel E R x).load (k 10/m) = x 0+upper k m*((1+k 0/m)*x 0+x 7) := by
  simp only [Panel.load,panel,observe,Reading.free,add_sub_cancel_right]
  field_simp
  linarith only [mass hk hm hx]

structure Identified (k : Fin 11 → ℝ) (m : ℝ) (x : State) (a b c : Panel) : Prop where
  exit : exitRate a.data b.data = k 10/m
  slope : bound a.data b.data = upper k m
  z : fitZ a b c = residenceZ k m
  donor : predictedDonor a b c = x 3
  adp : predictedADP a b c = x 0
  release : predictedRelease a b c = k 0/m*x 0

theorem identify (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hx : Growth.PositiveSteady k m E R x) (hz : Growth.PositiveSteady k m U V z)
    (hw : Growth.PositiveSteady k m W Z w)
    (det : x 5*z 7 ≠ z 5*x 7) (hy : x 6 ≠ z 6)
    (rank : rankTest (panel E R x) (panel U V z) (panel W Z w) ≠ 0) :
    Identified k m x (panel E R x) (panel U V z) (panel W Z w) := by
  let a := panel E R x
  let b := panel U V z
  let c := panel W Z w
  have ho : exitRate a.data b.data = k 10/m := exit_identity hm hx hz det
  have hl : bound a.data b.data = upper k m := bound_identity hk hm hx hz det hy
  obtain ⟨dz,dp⟩ := fit_rows rank (panel_line hk hm hx) (panel_line hk hm hz) (panel_line hk hm hw)
  obtain ⟨_,ep,et⟩ := panel_rows hk hm hx
  have pd : predictedDonor a b c = x 3 := by
    unfold predictedDonor a b c
    rw [dp,← ep]
  have rem : a.remain-x 3 = x 0+(x 1+x 2) := by
    have e : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun (equilibrium_totals hm x hx.2) 0
    change E-x 5-x 7-x 3 = _
    linarith only [e]
  have mass' : a.load (k 10/m) = _ := panel_mass hk hm hx
  have dr : fitZ a b c = residenceZ k m := dz
  obtain ⟨pos,gap⟩ := z_gap hk hm
  have ad : predictedADP a b c = x 0 := by
    simp only [predictedADP,ho,hl,dr,pd,mass',rem,et]
    rw [div_eq_iff (sub_pos.mpr gap).ne']
    ring
  change Identified k m x a b c
  refine ⟨ho,hl,dr,pd,ad,?_⟩
  simp only [predictedRelease,ho,hl,mass',ad,add_sub_cancel_left,
    mul_div_cancel_left₀ _ (pos.trans gap).ne']
  change _ - x 0 - x 7 = _
  ring

#print axioms fit_rows
#print axioms panel_mass
#print axioms identify
end
end GlobalEnvZ.Residence
