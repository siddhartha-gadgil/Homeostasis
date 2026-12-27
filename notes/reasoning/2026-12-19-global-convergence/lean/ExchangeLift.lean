import ExchangeBounds
namespace GlobalEnvZ.Exchange
open Width Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R t : ℝ} {x p : Species} {S : Set Species}

def nodes (t : ℝ) (d : Species) : V :=
  ![-d 3-d 5-d 1,0,-d 3,-d 3-d 5,-d 3-d 5-d 6,-d 3-d 5-d 6-d 7,
    (-d 3-d 5-d 6+d 0-t*(-d 3-d 5-d 1))/g t]

theorem derivative {y : ℝ → Species} {v : Species} (hd : HasDerivAt y v 0) (p : Species)
    (t : ℝ) : HasDerivAt (fun s => nodes t (y s-p)) (nodes t v) 0 := by
  have d := hasDerivAt_pi.mp (hd.sub_const p)
  have w := (d 3).neg.sub (d 5)
  have c := w.sub (d 6)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact w.sub (d 1)
  · exact hasDerivAt_const _ _
  · exact (d 3).neg
  · exact w
  · exact c
  · exact c.sub (d 7)
  · exact (((c.add (d 0)).sub ((w.sub (d 1)).const_mul t))).div_const (g t)

set_option maxHeartbeats 1200000 in
theorem Bound.lift (h : Bound k m t) (tx : envzCons x = envzCons p)
    (i : Fin 7) :
    nodes t (velocity k m E R x - velocity k m E R p) i =
      rate k t x p (nodes t (x-p)) i - m*nodes t (x-p) i - k 4*(x 2-p 2) := by
  have a := congrFun tx 0
  have b := congrFun tx 1
  simp [envzCons] at a b
  have z : x 2 = p 0+p 1+p 2+p 3+p 5+p 7-x 0-x 1-x 3-x 5-x 7 := by linarith
  have r : x 4 = p 4+p 5+p 6+p 7-x 5-x 6-x 7 := by linarith
  have ht := h.gap
  fin_cases i <;> simp [nodes,rate,residual,velocity,envz_field] <;>
    simp only [z,r] <;> field_simp <;> (try unfold g) <;> ring

theorem injective (ht : 0 < g t) (tx : envzCons x = envzCons p)
    (eq : ∀ i j, nodes t (x-p) i - nodes t (x-p) j ≤ 0) : x = p := by
  have a := congrFun tx 0
  have b := congrFun tx 1
  simp [envzCons] at a b
  have e (i) : nodes t (x-p) i = 0 := by
    have l := eq i 1
    have u := eq 1 i
    change nodes t (x-p) i - 0 ≤ 0 at l
    change 0 - nodes t (x-p) i ≤ 0 at u
    linarith
  have e0 := e 0
  have e2 := e 2
  have e3 := e 3
  have e4 := e 4
  have e5 := e 5
  have e6 := e 6
  simp [nodes,div_eq_zero_iff,ht.ne'] at e0 e2 e3 e4 e5 e6
  ext i
  fin_cases i <;> norm_num <;> linarith [congrArg (fun q => t*q) e0]

end
end GlobalEnvZ.Exchange
