import NetSlowCoreBoundaryFlatTotal
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Critical Sensor

def varies (g : Species → ℝ) :=
  ∀ (q : Frame) S, invariant q.1 q.2.1 q.2.2.1 q.2.2.2.1 S →
    (∀ x ∈ S, valid q x) → ∀ y : ℝ, ∃ x ∈ S, g x ≠ y

theorem observer_varies (o : Flat.Observer)
    (closed : ∀ {k : Nine.Rates} {E R : ℝ} {S : Set Species} {p : Species},
      (∀ i, 0 < k i) → 0 < E → Growth.PositiveSteady k 0 E R p →
      envzCons p = ![E,R] → Critical.Core k 0 E R S → S.Nonempty →
      (∀ x ∈ S, 0 < Critical.W k x) → p ∉ S → ∀ y, ∃ x ∈ S, o.read x ≠ y) :
    varies o.read := by
  rintro ⟨k,m,E,R,p⟩ S ⟨c,ne⟩ h y
  obtain ⟨x,hx⟩ := ne
  have ne : S.Nonempty := ⟨x,hx⟩
  obtain ⟨_,hk,hm,he,hp,tp,_⟩ := h x hx
  have out : p ∉ S := fun a => (h p a).2.2.2.2.2.2.2 rfl
  rcases (show 0 ≤ m from hm).eq_or_lt with e|e
  · subst m
    exact closed hk he hp tp c ne (fun v hv => (h v hv).2.2.2.2.2.2.1 rfl) out y
  by_contra! flat
  have sub := o.fixed (support_of_core c ne) hk e he flat
  obtain ⟨a,ha,pa⟩ := core_joint hk e.le he hp tp c ne (fun z => (e.ne' z).elim) out one_ne_zero
  obtain ⟨b,hb,pb⟩ := core_joint hk e.le he hp tp c ne (fun z => (e.ne' z).elim) out
    (s := -1) (by norm_num)
  rw [sub hb ha] at pb
  have i := (lt_min_iff.mp pa).1
  have j := (lt_min_iff.mp pb).1
  linarith only [i,j]

theorem free_varies : varies (fun x => x 6) := by
  apply observer_varies Flat.free
  intro k E R S p hk he hp tp c ne hw out y
  obtain ⟨a,ha,pa⟩ := core_output hk he hp tp c ne hw out one_ne_zero
  obtain ⟨b,hb,pb⟩ := core_output hk he hp tp c ne hw out (s := -1) (by norm_num)
  by_contra! flat
  have i : a 6 = y := flat a ha
  have j : b 6 = y := flat b hb
  linarith only [i,j,pa,pb]

theorem total_varies : varies Total.output :=
  observer_varies Flat.total (fun hk he hp tp c ne hw out => pooled_moves hk he hp tp c ne hw out)

#print axioms free_varies
#print axioms total_varies
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
