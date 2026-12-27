import NetRatioCubeTotals
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace RatioCube.Load
open Coupled Coupled.Wide Profile Cube

def lifted (L b : ℝ) := Excess.raise (base L) b
def extra (L m o b : ℝ) := Excess.extra (base L) m o b

def move (l d m M o r y a : ℝ) (v : Vec) :=
  motion l d m M o r y v + (a*((o+200*M+13*m)/5+m)) • Excess.inc d (base 1) v

theorem pos {L : ℝ} (hl : 1 ≤ L) : ∀ j, 0 < base L j := by
  intro j
  fin_cases j <;> simp [base] <;> linarith

theorem add_inc (L d a : ℝ) (v w : Vec) :
    Cube.adjust 1 0 (1-factor L) (1-factor L) w + a • Excess.inc d (base 1) (units L v) =
    Cube.adjust 1 0 (1-factor L) (1-factor L) (w + a • Excess.inc d (base L) v) := by
  ext j
  fin_cases j <;> simp [Excess.inc,units,base,Cube.adjust]

set_option maxHeartbeats 1800000 in
theorem scale {L b o : ℝ} (hl : 1 ≤ L) (hb : 10 ≤ b) (hm : 0 < m) (ho : 0 < o)
    (l d r y : ℝ) (v : Vec) :
    move l d m (m*L) o (r*10/b/L) (y/L) (extra L m o b) (units L v) =
    Cube.adjust 1 0 (1-factor L) (1-factor L) (Cube.motion (lifted L b) l d m o r y v) := by
  unfold move lifted
  rw [change_units hl,Excess.motion_raise (pos hl) hb hm ho]
  have e : Excess.flux (base L) m o = (o+200*(m*L)+13*m)/5 := by
    simp [Excess.flux,base]
    ring
  rw [e]
  exact add_inc L d (extra L m o b*((o+200*(m*L)+13*m)/5+m)) v
    (Cube.motion (base L) l d m o (r*10/b) y v)
#print axioms scale
end RatioCube.Load
end
end GlobalEnvZ.Crossing.Net
