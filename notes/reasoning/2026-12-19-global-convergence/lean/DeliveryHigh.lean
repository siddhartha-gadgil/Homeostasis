import DeliveryPull
import DeliveryCase2
import DeliveryCase3
import DeliveryCase4

namespace GlobalEnvZ.Priced.Delivery
open Nine Set Flow
noncomputable section

variable {L G J I : ℝ}

def middlePiece (p : Family) (n : ℕ) (hL : L ∈ Icc (0:ℝ) 1)
    (hj : J ∈ Icc ((n:ℝ)/2) (((n:ℝ)+1)/2)) (hi : 0 ≤ I) (hg : I ≤ G-1)
    (h : Checked p.data ⟨0,0,0,0,0,100,0⟩)
    (q : Checked p.data ⟨0,0,0,0,100,0,0⟩)
    (f : Checked p.data ⟨0,0,100,0,0,0,0⟩)
    (u : Checked p.data ⟨0,0,50,50,0,0,0⟩)
    (a : Checked p.data ⟨2,n,2,0,0,0,0⟩)
    (b : Checked p.data ⟨2,n+1,2,0,0,0,0⟩) : Control L J G I := by
  refine ⟨_,p.body hL,?_,?_,?_,fun ht => (ht.not_ge hL.2).elim⟩
  · convert (p.safe hL h).scale (by norm_num : (0:ℝ) ≤ 1/100) using 1
    norm_num [Rule.field]
    module
  · convert (p.safe hL q).scale (by norm_num : (0:ℝ) ≤ 1/100) using 1
    norm_num [Rule.field]
    module
  · have ha : 0 ≤ ((n:ℝ)+1)/2-J := sub_nonneg.mpr hj.2
    have hb : 0 ≤ J-(n:ℝ)/2 := sub_nonneg.mpr hj.1
    have cv := (p.body hL).cv
    have main := Safe.add cv ((p.safe hL a).scale ha) ((p.safe hL b).scale hb)
    have rem := Safe.add cv ((p.safe hL f).scale (show 0 ≤ (G-1-I)/100 by linarith))
      ((p.safe hL u).scale (show 0 ≤ I/50 by linarith))
    convert Safe.add cv main rem using 1
    simp [drift,Rule.field,min_eq_left hL.2]
    module

def middle (hL : L ∈ Icc (0:ℝ) 1) (hj : J ∈ Icc (1:ℝ) 2) (hi : 0 ≤ I)
    (hg : I ≤ G-1) : Control L J G I := by
  by_cases h : J ≤ 3/2
  · exact middlePiece Case2.cert 2 hL (by constructor <;> norm_num <;> linarith [hj.1]) hi hg
      (Case2.complete 0 (by norm_num)) (Case2.complete 1 (by norm_num))
      (Case2.complete 2 (by norm_num)) (Case2.complete 3 (by norm_num))
      (Case2.complete 4 (by norm_num)) (Case2.complete 5 (by norm_num))
  · exact middlePiece Case3.cert 3 hL (by constructor <;> norm_num <;> linarith [hj.2]) hi hg
      (Case3.complete 0 (by norm_num)) (Case3.complete 1 (by norm_num))
      (Case3.complete 2 (by norm_num)) (Case3.complete 3 (by norm_num))
      (Case3.complete 4 (by norm_num)) (Case3.complete 5 (by norm_num))

def rapid (hL : 0 ≤ L) (hj : 2 ≤ J) (hi : 0 ≤ I) (hg : 1 ≤ G) (hig : I ≤ G) :
    Control L J G I := by
  have hl : min L 1 ∈ Icc (0:ℝ) 1 := ⟨le_min hL zero_le_one,min_le_right _ _⟩
  let p := Case4.cert
  have op (j : ℕ) (h : j < 8) := p.safe hl (Case4.complete j h)
  refine ⟨_,p.body hl,?_,?_,?_,fun _ => ?_⟩
  · convert (op 0 (by norm_num)).scale (by norm_num : (0:ℝ) ≤ 1/100) using 1
    norm_num [Case4.rule,Rule.field]
    module
  · convert (op 1 (by norm_num)).scale (by norm_num : (0:ℝ) ≤ 1/100) using 1
    norm_num [Case4.rule,Rule.field]
    module
  · let i := min 1 I
    have il : 0 ≤ i := le_min zero_le_one hi
    have iu : i ≤ 1 := min_le_left _ _
    have ib : i ≤ I := min_le_right _ _
    have left : 0 ≤ (G-1-I+i)/100 := by
      unfold i
      rcases min_choice 1 I with e|e <;> rw [e] <;> linarith
    have cv := (p.body hl).cv
    have main := Safe.add cv ((op 4 (by norm_num)).scale (sub_nonneg.mpr iu))
      ((op 5 (by norm_num)).scale il)
    have rem := Safe.add cv ((op 2 (by norm_num)).scale left)
      ((op 6 (by norm_num)).scale (sub_nonneg.mpr ib))
    have exit := (op 3 (by norm_num)).scale (show 0 ≤ (J-2)/100 by linarith)
    convert Safe.add cv (Safe.add cv main rem) exit using 1
    norm_num [Case4.rule,Rule.field,drift]
    module
  · simpa [Case4.rule,Rule.field] using op 7 (by norm_num)

#print axioms middle
#print axioms rapid
end
end GlobalEnvZ.Priced.Delivery
