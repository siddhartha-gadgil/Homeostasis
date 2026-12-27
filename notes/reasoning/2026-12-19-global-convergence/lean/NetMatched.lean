import NetBindingRay
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

def matched (k : Nine.Rates) (t v i n : ℝ) : Nine.Rates :=
  ![k 0,k 1,k 2,k 3,k 4,t*k 5,i,k 7,v*k 8,n,k 10]

variable {t v i n : ℝ}

theorem matched_steady (hk : ∀ j, 0 < k j) (hp : Growth.PositiveSteady k m E R p)
    (ht : 0 < t) (hv : 0 < v) (hi : 0 < i) (hn : 0 < n)
    (c : i+k 7+m = t*(k 6+k 7+m)) (h : n+k 10+m = v*(k 9+k 10+m)) :
    (∀ j, 0 < matched k t v i n j) ∧ Growth.PositiveSteady (matched k t v i n) m E R p := by
  have f := hp.2 5
  have g := hp.2 7
  norm_num [envz_field] at f g
  refine ⟨?_,hp.1,?_⟩
  · intro j
    fin_cases j <;> simp [matched] <;>
      first | exact hk _ | exact mul_pos ht (hk 5) | exact mul_pos hv (hk 8) | exact hi | exact hn
  unfold Growth.Steady
  rw [envz_field]
  intro j
  have old := hp.2 j
  fin_cases j <;> norm_num [envz_field,matched] at old ⊢ <;>
    linarith only [old,f,g,congrArg (fun a => t*a) f,congrArg (fun a => v*a) g,
      congrArg (fun a => a*p 5) c,congrArg (fun a => a*p 7) h]

def matchedPrices (a : Prices k p) (i n : ℝ) (ht : 0 < t) (hv : 0 < v) :
    Prices (matched k t v i n) p where
  c := a.c/t
  h := a.h/v
  cp := div_pos a.cp ht
  hp := div_pos a.hp hv
  bind := by
    change a.c/t*(t*k 5)*p 3 = k 7
    rw [← a.bind]
    field_simp
  remove := by
    change a.h/v*(v*k 8)*p 0 = k 10
    rw [← a.remove]
    field_simp

theorem matched_vertex {a : Prices k p} {b : Weights} {r y : ℝ}
    (ht : 0 < t) (hv : 0 < v)
    (c : i+k 7+m = t*(k 6+k 7+m)) (h : n+k 10+m = v*(k 9+k 10+m))
    (q : Vertex a m b r y) : Vertex (matchedPrices a i n ht hv) m b r y := by
  intro X Y U C H
  apply (q X Y U C H).trans
  apply le_of_eq
  simp [loss,Prices.first,Prices.last,matchedPrices,matched,c,h]
  field_simp

#print axioms matched_steady
#print axioms matched_vertex
end
end GlobalEnvZ.Crossing.Net
