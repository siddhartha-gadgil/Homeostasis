import WidthDrift
namespace GlobalEnvZ.Width
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R t : ℝ} {x p : Species} {S : Set Species}

def extra (k : Nine.Rates) (t : ℝ) := k 10-k 1+(t-1)*k 0

structure Test (k : Nine.Rates) (m t : ℝ) : Prop where
  pos : ∀ i, 0 < k i
  weight : 0 < t
  first : k 2/t ≤ m
  last : t*k 1 + max (extra k t) 0 ≤ m
  pair : max (t*k 1-k 2) 0 + max (extra k t+k 2/t) 0 ≤ m

def Test.budget (h : Test k m t) : Budget :=
  ⟨t*k 1,k 2,k 3,k 2/t,k 10+t*k 0,extra k t,m,mul_pos h.weight (h.pos 1),
  h.pos 2,(h.pos 3).le,div_pos (h.pos 2) h.weight,
  add_pos (h.pos 10) (mul_pos h.weight (h.pos 0)),h.first,h.last,h.pair⟩

def Test.rates (h : Test k m t) (hx : 0 ≤ x) (hp : 0 ≤ p)
    (hn : 0 ≤ k 9+k 8*p 6-k 8*p 6/t) : Rates :=
  ⟨k 4,k 5*p 4,k 5*x 3,k 6,k 7,k 8*x 0,k 9+k 8*p 6-k 8*p 6/t,k 8*p 6/t,k 10,
    (h.pos 4).le,mul_nonneg (h.pos 5).le (hp 4),mul_nonneg (h.pos 5).le (hx 3),
    (h.pos 6).le,(h.pos 7).le,mul_nonneg (h.pos 8).le (hx 0),hn,
    div_nonneg (mul_nonneg (h.pos 8).le (hp 6)) h.weight.le,(h.pos 10).le⟩

def coord (t : ℝ) (d : Species) : V :=
  ![d 2,0,-d 3,-d 3-d 5,-d 3-d 5-d 6,-d 3-d 5-d 6-d 7,
    -d 3-d 5-d 6-d 7+t*(d 0+d 7)]

theorem coord_deriv {y : ℝ → Species} {v : Species} (hd : HasDerivAt y v 0) (p : Species)
    (t : ℝ) : HasDerivAt (fun s => coord t (y s-p)) (coord t v) 0 := by
  have d := hasDerivAt_pi.mp (hd.sub_const p)
  have c := ((d 3).neg.sub (d 5)).sub (d 6)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact d 2
  · exact hasDerivAt_const _ _
  · exact (d 3).neg
  · exact (d 3).neg.sub (d 5)
  · exact c
  · exact c.sub (d 7)
  · exact (c.sub (d 7)).add (((d 0).add (d 7)).const_mul t)

theorem Test.lift (h : Test k m t) (hx : 0 ≤ x) (hp : 0 ≤ p)
    (hn : 0 ≤ k 9+k 8*p 6-k 8*p 6/t) (tx : envzCons x = envzCons p)
    (i : Fin 7) :
    coord t (velocity k m E R x - velocity k m E R p) i =
      drift h.budget (h.rates hx hp hn) (coord t (x-p)) i -
      m*coord t (x-p) i - k 4*(x 2-p 2) := by
  have a := congrFun tx 0
  have b := congrFun tx 1
  simp [envzCons] at a b
  have z : x 1 = p 0+p 1+p 2+p 3+p 5+p 7-x 0-x 2-x 3-x 5-x 7 := by linarith
  have r : x 4 = p 4+p 5+p 6+p 7-x 5-x 6-x 7 := by linarith
  have ht := h.weight
  fin_cases i <;> simp [coord,drift,budget,rates,extra,velocity,envz_field] <;>
    simp only [z,r] <;> field_simp <;> ring

end
end GlobalEnvZ.Width
