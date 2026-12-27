import FaceRegions
import FaceReturn
import FaceProductBox

namespace GlobalEnvZ.Priced.Face
open Nine Flow Set Delivery
noncomputable section
variable {L J G : ℝ}

open Equal (rates)
open LeanTheory.CRN.Design
variable {m E R b I l : ℝ} {x : Species}

theorem both (hl : L ∈ Icc (0:ℝ) 1) (hj : J ∈ Icc (1/4:ℝ) 1)
    (hg : G ∈ Icc (1/4:ℝ) 1) : Nonempty (Core L J G) := by
  rcases le_total G (3/8) with low|high
  · exact lower hl hj ⟨hg.1,low⟩
  rcases le_total (3/8) J with high'|low
  · exact upper hl ⟨high',hj.2⟩ ⟨high,hg.2⟩
  obtain ⟨p⟩ := lower hl hg ⟨hj.1,low⟩
  exact ⟨p.swap (lt_of_lt_of_le (by norm_num) hj.1) (low.trans high)⟩

theorem slow_high (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hx : Growth.PositiveSteady (rates b I J l) m E R x) (tx : envzCons x = ![E,R])
    (small : J ≤ 3/100) (high : 3/4 ≤ l*x 6) :
    Chemical.Stable (rates b I J l) m E R x ∧ Estimate (rates b I J l) m E R x := by
  have hp := Equal.pos hb hi hj hl
  have hj' : J ≤ 1 := by linarith
  have hs : Supports (rates b I J l) x := by
    rcases le_total 1 (b*x 4) with h|h
    · exact Equal.supports hb hi hj hl hm hx hj' (.inr h)
    have hc := capture hp hm hx hj' (by norm_num [rates])
    norm_num [rates,cap] at hc
    obtain ⟨p⟩ := product ⟨high,hc⟩ ⟨hj.le,small⟩ ⟨(mul_pos hb (hx.1 4)).le,h⟩
    exact p.supports hb hi hj hl
  exact ⟨hs.stable hm he hr hx tx,hs.decay hx⟩

def NearRegion := ∀ L ∈ Icc (7/8:ℝ) 1, ∀ J ∈ Icc (1/4:ℝ) 1,
  ∀ G ∈ Icc (0:ℝ) (1/4), Nonempty (Core L J G)

theorem combine (near : NearRegion) : Cover 4 := by
  intro L hl J hj G hg
  rcases le_total (1/4) G with high|low
  · exact both hl hj ⟨high,hg.2⟩
  rcases le_total (7/8) L with high|low'
  · exact near _ ⟨high,hl.2⟩ _ hj _ ⟨hg.1,low⟩
  exact far ⟨hl.1,low'⟩ hj ⟨hg.1,low⟩

#print axioms both
#print axioms slow_high
#print axioms combine
end
end GlobalEnvZ.Priced.Face
