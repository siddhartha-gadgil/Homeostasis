import PaperStability
import TauCeti.Analysis.Convex.Polyhedron.MinkowskiWeyl

namespace GlobalEnvZ.Paper
open Nine Set TauCeti LeanTheory.CRN.Design
open scoped Pointwise
noncomputable section

private abbrev Row := X →ᴬ[ℝ] ℝ
private def coord (i : Fin 6) : Row :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) i).toContinuousAffineMap
private def val (r : ℝ) : Row := ContinuousAffineMap.const ℝ X r

private theorem half (a b : Row) : IsConvexPolyhedron {x | a x ≤ b x} := by
  simpa [sub_nonpos] using isConvexPolyhedron_setOf_le (a-b)

private theorem plane (a b : Row) : IsConvexPolyhedron {x | a x = b x} := by
  convert (half a b).inter (half b a) using 1
  ext x
  simp [le_antisymm_iff]

private theorem base_poly (p : Shape) :
    IsConvexPolyhedron {x | p.base x ∧ p.W x ≤ 1} := by
  let r := coord
  have h := (half (val 0) (r 0)).inter <|
    (half (val 0) (r 1 + p.g • r 3)).inter <|
    (half (val 0) (r 2 + p.s • r 3)).inter <|
    (half (val 0) (r 3)).inter <|
    (half (val 0) (r 4)).inter <|
    (half (val 0) (p.b • (r 0+r 1+r 3)+p.l • r 2+r 5)).inter <|
    (half (r 5) (r 4)).inter <|
    half ((1+p.α) • r 0+r 1+p.θ • r 2+(1+p.α+p.β) • r 3+r 4) (val 1)
  convert h using 1
  ext x
  constructor
  · rintro ⟨⟨a,b,c,d,e,f,g⟩,h⟩
    exact ⟨a,b,c,d,e,f,g,h⟩
  · rintro ⟨a,b,c,d,e,f,g,h⟩
    exact ⟨⟨a,b,c,d,e,f,g⟩,h⟩

private theorem top_poly (p : Shape) : IsConvexPolyhedron {x | p.top x} := by
  let r := coord
  have h := (plane (r 3) (val (-1))).inter <|
    (plane (r 4) (val 1)).inter <|
    (half (val 0) (r 0)).inter <|
    (half (val 0) (r 1)).inter <|
    (half (val 0) (r 2)).inter <|
    (plane (r 0+r 1+r 2) (val 1)).inter <|
    (half (r 2) (val (p.d*1))).inter <|
    (half (val 0) (r 5)).inter <|
    half (r 5) (val 1)
  convert h using 1
  ext x
  constructor
  · rintro ⟨a,b,⟨c,d,e,f,g,h,i⟩⟩
    exact ⟨a,b,c,d,e,f,g,h,i⟩
  · rintro ⟨a,b,c,d,e,f,g,h,i⟩
    exact ⟨a,b,⟨c,d,e,f,g,h,i⟩⟩

/-- Both parts of the ball are bounded polyhedra. Replace each with its
finite generating set, reflect, then take one convex hull. -/
theorem ball_poly (p : Shape) : IsConvexPolyhedron p.ball := by
  obtain ⟨A,hA⟩ := isConvexPolyhedron_and_isBounded_iff_convexHull.mp
    ⟨base_poly p,p.body.compact.isBounded.subset (fun _ h => p.atom (.inl h))⟩
  obtain ⟨B,hB⟩ := isConvexPolyhedron_and_isBounded_iff_convexHull.mp
    ⟨top_poly p,p.body.compact.isBounded.subset (fun _ h => p.atom (.inr h))⟩
  let C := (A : Set X) ∪ (B : Set X)
  have fc : C.Finite := A.finite_toSet.union B.finite_toSet
  have eq : convexHull ℝ p.atoms = convexHull ℝ C := by
    change convexHull ℝ ({x | p.base x ∧ p.W x ≤ 1} ∪ {x | p.top x}) = _
    rw [hA,hB,convexHull_convexHull_union_left,convexHull_convexHull_union_right]
  have full : convexHull ℝ (p.atoms ∪ -p.atoms) = convexHull ℝ (C ∪ -C) := by
    rw [← convexHull_convexHull_union_left,← convexHull_convexHull_union_right,
      convexHull_neg,eq,← convexHull_neg,convexHull_convexHull_union_left,
      convexHull_convexHull_union_right]
  have poly := (fc.union fc.neg).isConvexPolyhedron_convexHull
  rw [Shape.ball,closedConvexHull_eq_closure_convexHull,full,poly.isClosed.closure_eq]
  exact poly

open LeanTheory.CRN.Design.Phase
variable {k : Nine.Rates} {m E R : ℝ} {x : Species}

def PolyhedralEstimate (k : Nine.Rates) (m E R : ℝ) (x : Species) :=
  ∃ S : Set X, Flow.Body S ∧ IsConvexPolyhedron S ∧ (∀ z ∈ S, -z ∈ S) ∧ ∀ (y : ℝ → Species) (a b : ℝ), a ≤ b →
    (∀ t ∈ Icc a b, HasDerivAt y (velocity k m E R (y t)) t) →
    (∀ t ∈ Icc a b, 0 ≤ y t) → (∀ t ∈ Icc a b, envzCons (y t) = envzCons x) →
    Real.exp (m*b) * gauge S (pick (y b-x)) ≤ Real.exp (m*a) * gauge S (pick (y a-x))

theorem ordered_polyhedral_decay (hp : ∀ i, 0 < k i)
    (hb : 4*K k ≤ k 1) (hd : 5*K k/2 ≤ k 3) (hc : k 2 ≤ K k/2)
    (hf : k 4 ≤ 4*k 10) (ha : k 0 ≤ k 1) (hu : max (k 4) (k 10) ≤ k 6)
    (hj : k 7 ≤ min (k 0) (min (k 10) (K k/2))) (hm : 0 ≤ m)
    (hx : Growth.PositiveSteady k m E R x) : PolyhedralEstimate k m E R x := by
  let q := (ordered hp hb hd hc hf ha hu hj).cert
  exact ⟨q.ball,q.body,ball_poly _,fun _ => Shape.symm_mem _,
    fun _ _ _ hab hd hn ht => Nine.decay q hm hx hab hd hn ht⟩

#print axioms ball_poly
#print axioms ordered_polyhedral_decay
end
end GlobalEnvZ.Paper
