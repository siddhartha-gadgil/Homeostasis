import NetSlowCoreBoundaryWindowLowInputPair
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

variable {ε U : ℝ}

theorem mild_or_growth (h : Assumptions k m E R η S v) (q : PairBounds k η M S v)
    (cap : ∀ z ∈ S, |z 3-v 3| ≤ L) :
    (∃ w ∈ Icc (1/2:ℝ) 1, ∀ u ∈ S,
      |w*(u 3-v 3)-(u 4-v 4)| ≤ w*L+20*η*M) ∨
      (0 < m ∧ k 7*k 5*v 4*E ≤ 2*m*(E+R)*(k 5*v 4+k 6+k 7+m)) := by
  obtain ⟨d,a,b,g,n,hd,ha,hb,hg,hn,alt,_,dr⟩ := balance h
  rcases alt with mild|growth
  swap
  · exact Or.inr growth
  left
  refine ⟨1-a,⟨by linarith,by linarith [ha.1]⟩,?_⟩
  have wp : 0 ≤ 1-a := by linarith
  have pm := mul_pos h.ep q.pos
  have err (x) (hx : x ∈ S) :
      |form d a b g n x-form d a b g n v-((1-a)*(x 3-v 3)-(x 4-v 4))| ≤ 8*η*M := by
    have tr : x 4+x 5+x 6+x 7 = R := congrFun (h.core.totals _ hx) 1
    have tv : v 4+v 5+v 6+v 7 = R := congrFun h.ref.tv 1
    have de : d ∈ Icc (0:ℝ) 2 := ⟨hd.1,by linarith [hd.2,h.small]⟩
    unfold form
    rw [abs_le]
    constructor <;> linarith only [tr,tv,pm,abs_le.mp (tiny_mul de (q.h x hx)),
      abs_le.mp (tiny_mul ha (q.c x hx)),abs_le.mp (tiny_mul hb (q.c x hx)),
      abs_le.mp ((tiny_mul hg (le_refl |x 2-v 2|)).trans (q.t _ hx)),
      abs_le.mp (tiny_mul hn (q.all _ hx 0)),abs_le.mp (tiny_mul hn (q.all _ hx 7))]
  intro u hu
  obtain ⟨z,hz,eq,high⟩ := form_peak h.core hu v d a b g n
  obtain ⟨A,B,pa,pb,p,id⟩ := dr z hz
  rw [eq] at id
  simp [coord] at id
  have tr : z 4+z 5+z 6+z 7 = R := congrFun (h.core.totals _ hz) 1
  have tv : v 4+v 5+v 6+v 7 = R := congrFun h.ref.tv 1
  let W := (1-a)*(z 3-v 3)-(z 4-v 4)
  let U := (1-a)*L+2*η*M
  have pp' := tiny_mul (show 1-a ∈ Icc (0:ℝ) (1-a) from ⟨wp,le_rfl⟩) (cap z hz)
  have aa : |W+(z 4-v 4)| ≤ U := by
    unfold W U
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp pp',pm]
  have bb : |W-(z 6-v 6)| ≤ U := by
    unfold W U
    rw [abs_le]
    constructor <;> linarith only [tr,tv,abs_le.mp pp',abs_le.mp (q.c z hz),abs_le.mp (q.h z hz)]
  have mm : |W+((z 4-v 4)-(z 3-v 3))| ≤ U := by
    unfold W U
    rw [abs_le]
    have a' := tiny_mul (show a ∈ Icc (0:ℝ) (1-a) from ⟨ha.1,by linarith⟩) (cap z hz)
    constructor <;> linarith only [abs_le.mp a',pm]
  have peak : |W| ≤ U := by
    apply le_of_mul_le_mul_left _ p
    rw [show (A+B+m)*|W| = |(A+B+m)*W| by rw [abs_mul,abs_of_pos p],abs_le]
    constructor <;> linarith only [id,abs_le.mp (tiny_mul (a:=A) ⟨pa,le_rfl⟩ aa),
      abs_le.mp (tiny_mul (a:=B) ⟨pb,le_rfl⟩ bb),abs_le.mp (tiny_mul (a:=m) ⟨h.hm,le_rfl⟩ mm)]
  unfold W U at peak
  have top : |form d a b g n z-form d a b g n v| ≤ (1-a)*L+10*η*M := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp peak,abs_le.mp (err z hz)]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (high.trans top),abs_le.mp (err u hu),pm]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.mild_or_growth
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
