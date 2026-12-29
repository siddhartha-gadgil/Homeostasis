import NetSlowCoreBoundaryWindowLowInputRow
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace LowInput
open Excess Loose Driven
variable {η M H δ a b g n : ℝ}

structure Basic (η M H : ℝ) (S : Set Species) (v : Species) : Prop where
  pos : 0 < M
  hp : 0 ≤ H
  all : ∀ z ∈ S, ∀ i, |z i-v i| ≤ M
  h : ∀ z ∈ S, |z 7-v 7| ≤ H
  p : ∀ z ∈ S, |z 3-v 3| ≤ η*M
  c : ∀ z ∈ S, |z 5-v 5| ≤ η*M

structure Bounds (k : Nine.Rates) (η M H : ℝ) (S : Set Species) (v : Species) : Prop
    extends Basic η M H S v where
  t : ∀ z ∈ S, (1-τ k)*|z 2-v 2| ≤ η*M

theorem tiny_mul {x l r : ℝ} (ha : a ∈ Icc (0:ℝ) l) (hx : |x| ≤ r) :
    |a*x| ≤ l*r := by
  rw [abs_mul,abs_of_nonneg ha.1]
  exact mul_le_mul ha.2 hx (abs_nonneg _) (ha.1.trans ha.2)

theorem form_error (h : Assumptions k m E R η S v) (q : Bounds k η M H S v)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hg : g ∈ Icc (0:ℝ) (1-τ k)) (hn : n ∈ Icc (0:ℝ) η) (hu : u ∈ S) :
    |form δ a b g n u-form δ a b g n v+(u 4-v 4)+δ*(u 7-v 7)| ≤ 6*η*M := by
  have tr : u 4+u 5+u 6+u 7 = R := congrFun (h.core.totals _ hu) 1
  have tv : v 4+v 5+v 6+v 7 = R := congrFun h.ref.tv 1
  unfold form
  rw [abs_le]
  constructor <;> linarith only [tr,tv,abs_le.mp (tiny_mul (show 1-a ∈ Icc (0:ℝ) 1 from ⟨by linarith [ha.2],by linarith [ha.1]⟩) (q.p _ hu)),
    abs_le.mp (tiny_mul ha (q.c _ hu)),abs_le.mp (tiny_mul hb (q.c _ hu)),
    abs_le.mp ((tiny_mul hg (le_refl |u 2-v 2|)).trans (q.t _ hu)),abs_le.mp (tiny_mul hn (q.all _ hu 0)),
    abs_le.mp (tiny_mul hn (q.all _ hu 7))]

set_option maxHeartbeats 1400000 in
theorem weighted (h : Assumptions k m E R η S v) (q : Bounds k η M H S v)
    (cut : s = 0 ∨ (s = 1000*η ∧ Margin k η ∧ m ≤ 2*k 10)) :
    ∃ δ ∈ Icc (0:ℝ) (1+η), ∀ u ∈ S, |u 4-v 4+δ*(u 7-v 7)| ≤ (1-s)*H+14*η*M := by
  obtain ⟨d,a,b,g,n,hd,ha,hb,hg,hn,_,sep,dr⟩ := balance h
  refine ⟨d,hd,?_⟩
  intro u hu
  obtain ⟨z,hz,eq,high⟩ := form_peak h.core hu v d a b g n
  obtain ⟨A,B,pa,pb,p,id⟩ := dr z hz
  rw [eq] at id
  simp [coord] at id
  have tr : z 4+z 5+z 6+z 7 = R := congrFun (h.core.totals _ hz) 1
  have tv : v 4+v 5+v 6+v 7 = R := congrFun h.ref.tv 1
  have sep' : s ≤ d ∧ d ≤ 1+η-s ∧ s ≤ 1/2 := by
    rcases cut with e|⟨e,r,m'⟩
    · subst s
      exact ⟨hd.1,by simpa using hd.2,by norm_num⟩
    have a := sep r m'
    exact ⟨by linarith [a.1],by linarith [a.2,h.ep],by linarith [a.1,a.2]⟩
  have l : |d*(z 7-v 7)| ≤ (1-s)*H+η*M := by
    rw [abs_mul,abs_of_nonneg hd.1]
    linarith only [mul_le_mul_of_nonneg_right sep'.2.1 (abs_nonneg (z 7-v 7)),
      mul_le_mul_of_nonneg_left (q.h _ hz) (show 0 ≤ 1-s by linarith [sep'.2.2]),
      mul_le_mul_of_nonneg_left (q.all _ hz 7) h.ep.le]
  have j : |(d-1)*(z 7-v 7)| ≤ (1-s)*H := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr (by constructor <;> linarith [sep'.1,sep'.2.1,sep'.2.2,h.small]))
      (q.h _ hz) (abs_nonneg _) (by linarith [sep'.2.2])
  let W := z 4-v 4+d*(z 7-v 7)
  let L := (1-s)*H+2*η*M
  have aa : |W-(z 4-v 4)| ≤ L := by
    unfold W L
    rw [add_sub_cancel_left]
    linarith [mul_pos h.ep q.pos]
  have bb : |W+(z 6-v 6)| ≤ L := by
    unfold W L
    rw [abs_le]
    constructor <;> linarith only [tr,tv,abs_le.mp j,abs_le.mp (q.c z hz),mul_pos h.ep q.pos]
  have mm : |W-((z 4-v 4)-(z 3-v 3))| ≤ L := by
    unfold W L
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp l,abs_le.mp (q.p z hz)]
  have peak : |W| ≤ L := by
    apply le_of_mul_le_mul_left _ p
    rw [show (A+B+m)*|W| = |(A+B+m)*W| by rw [abs_mul,abs_of_pos p],abs_le]
    constructor <;> linarith only [id,abs_le.mp (tiny_mul (a:=A) ⟨pa,le_rfl⟩ aa),
      abs_le.mp (tiny_mul (a:=B) ⟨pb,le_rfl⟩ bb),abs_le.mp (tiny_mul (a:=m) ⟨h.hm,le_rfl⟩ mm)]
  unfold W L at peak
  have f := form_error (δ:=d) h q ha hb hg hn hz
  have e := form_error (δ:=d) h q ha hb hg hn hu
  have w : |form d a b g n z-form d a b g n v| ≤ (1-s)*H+8*η*M := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp peak,abs_le.mp f]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (high.trans w),abs_le.mp e]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.weighted
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
