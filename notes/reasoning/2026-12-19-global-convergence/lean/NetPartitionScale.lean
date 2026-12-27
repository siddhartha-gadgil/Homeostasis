import NetPartitionFees
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace Partition
open Coupled Coupled.Wide Profile Cube

def stretch (p : Species) (L b : ℝ) : Species :=
  ![p 0,p 1,p 2,b,L*(p 4+p 5)-p 5,p 5,L*(p 6+p 7)-p 7,p 7]

def damp (L a c i : ℝ) := 1-((L*(a+c)-c)/(L*(a+c)))*(1-i)

def frac (p : Species) (L b m o : ℝ) :=
  (F p m (m*L) o+m)/(Excess.flux (stretch p L b) m o+m)

def trim (t : ℝ) (w : Vec) : Vec := ![w 0,t*w 1,t*w 2,w 3,w 4,w 5]

theorem more {L a c : ℝ} (hl : 1 ≤ L) (ha : 0 < a) (hc : 0 < c) :
    0 < L*(a+c)-c := by nlinarith

theorem damp_mem {L a c i : ℝ} (hl : 1 ≤ L) (ha : 0 < a) (hc : 0 < c)
    (hi : i ∈ Icc (0:ℝ) 1) : damp L a c i ∈ Icc (0:ℝ) 1 := by
  have h := more hl ha hc
  have f : (L*(a+c)-c)/(L*(a+c)) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg h.le (by linarith),(div_le_one (by linarith)).mpr (by linarith)⟩
  unfold damp
  constructor <;> nlinarith [f.1,f.2,hi.1,hi.2]

theorem stretch_pos {L b : ℝ} (hp : ∀ j, 0 < p j) (hl : 1 ≤ L) (hb : p 3 ≤ b) :
    ∀ j, 0 < stretch p L b j := by
  intro j
  fin_cases j <;> simp [stretch] <;> first | exact hp _ | exact (hp 3).trans_le hb | exact sub_pos.mp (more hl (hp _) (hp _))

theorem frac_spec {L b o : ℝ} (hp : ∀ j, 0 < p j) (hl : 1 ≤ L) (hb : p 3 ≤ b)
    (hm : 0 < m) (ho : 0 < o) :
    frac p L b m o ∈ Icc (0:ℝ) 1 ∧
    frac p L b m o * (Excess.flux (stretch p L b) m o+m) = F p m (m*L) o+m := by
  have pl : 0 < L := by linarith
  have h2 := hp 2
  have h3 := hp 3
  have h5 := hp 5
  have h6 := hp 6
  have h7 := hp 7
  have h : 0 < F p m (m*L) o := by unfold F; positivity
  have le : F p m (m*L) o ≤ Excess.flux (stretch p L b) m o := by
    simp [F,Excess.flux,stretch]
    apply div_le_div_of_nonneg_right _ h2.le
    linarith only [mul_le_mul_of_nonneg_left hb hm.le]
  have q := add_pos (h.trans_le le) hm
  unfold frac
  exact ⟨⟨div_nonneg (add_pos h hm).le q.le,(div_le_one q).mpr (by linarith)⟩,
    div_mul_cancel₀ _ q.ne'⟩

theorem block {L a c : ℝ} (hl : 1 ≤ L) (ha : 0 < a) (hc : 0 < c)
    {b : ℝ} (hb : 0 < b) (j r u w v : ℝ) :
    j*(c/(b*(a+c))*(r/L*u+b*(w/L))-v) =
    ((L*(a+c)-c)/(L*(a+c)))*
      (j*c/(b*(L*(a+c)-c))*(r*u+b*(w-v))-j*v) := by
  have h := more hl ha hc
  have pl : 0 < L := by linarith
  generalize e : L*(a+c)-c = z at h ⊢
  field_simp
  rw [← e]
  ring

#print axioms frac_spec
end Partition
end
end GlobalEnvZ.Crossing.Net
