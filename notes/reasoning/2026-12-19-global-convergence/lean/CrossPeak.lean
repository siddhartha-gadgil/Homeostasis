import CrossRows
namespace GlobalEnvZ.Crossing
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


def Test (F : Species → ℝ) := Continuous F ∧
  ∀ (z : ℝ → Species) (v : Species), HasDerivAt z v 0 →
    HasDerivAt (fun t => F (z t)) (F v) 0

theorem at_top (h : Support k m E R S) {F : Species → ℝ} (d : Test F)
    (hx : x ∈ S) (mx : ∀ y ∈ S, F (s • (y-p)) ≤ F (s • (x-p))) :
    F (s • velocity k m E R x) = 0 := by
  obtain ⟨z,hz,dz,hs⟩ := h.curve x hx
  have a : IsLocalMax (fun t => F (s • (z t-p))) 0 := by
    filter_upwards [hs] with t ht
    change F (s • (z t-p)) ≤ F (s • (z 0-p))
    rw [hz]; exact mx _ ht
  exact a.hasDerivAt_eq_zero (d.2 _ _ ((dz.sub_const p).const_smul s))

theorem peak (h : Support k m E R S) {F : Species → ℝ} (d : Test F) (s : ℝ) (p : Species) :
    ∃ x ∈ S, (∀ y ∈ S, F (s • (y-p)) ≤ F (s • (x-p))) ∧ F (s • velocity k m E R x) = 0 := by
  obtain ⟨x,hx,mx⟩ := h.compact.exists_isMaxOn h.ne
    (d.1.comp (f := fun x => s • (x-p)) (by fun_prop)).continuousOn
  exact ⟨x,hx,fun _ hy => mx hy,at_top h d hx (fun _ hy => mx hy)⟩

theorem vtest : Test V :=
  ⟨by unfold V; fun_prop,fun _ _ d => (hasDerivAt_pi.mp d 6).add (hasDerivAt_pi.mp d 7)⟩
theorem dtest : Test D :=
  ⟨by unfold D V; fun_prop,fun z v d => (vtest.2 z v d).add (hasDerivAt_pi.mp d 5)⟩
theorem ttest : Test T :=
  ⟨by unfold T D V; fun_prop,fun z v d => (hasDerivAt_pi.mp d 3).add (dtest.2 z v d)⟩
theorem ztest (q : ℝ) : Test (Z q) :=
  ⟨by unfold Z T D V; fun_prop,fun z v d =>
    (ttest.2 z v d).add ((hasDerivAt_pi.mp d 2).const_mul q)⟩
theorem wtest (q a : ℝ) : Test (W q a) :=
  ⟨by unfold W Z T D V; fun_prop,fun z v d => ((ztest q).2 z v d).sub
    (((hasDerivAt_pi.mp d 0).add (hasDerivAt_pi.mp d 7)).const_mul a)⟩

def coord (b : Params k) : Fin 5 → Species → ℝ := ![V,D,T,Z b.q,W b.q b.a]
theorem coord_test (b : Params k) (i : Fin 5) : Test (coord b i) := by
  fin_cases i
  · exact vtest
  · exact dtest
  · exact ttest
  · exact ztest _
  · exact wtest _ _

theorem highest (h : Support k m E R S) (b : Params k) (s : ℝ) (p : Species) :
    ∃ x ∈ S, ∃ i, (∀ y ∈ S, ∀ j, coord b j (s • (y-p)) ≤ coord b i (s • (x-p))) ∧
      coord b i (s • velocity k m E R x) = 0 := by
  choose u mem mx z using fun i => peak h (coord_test b i) s p
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => coord b j (s • (u j-p))) Finset.univ_nonempty
  exact ⟨_,mem i,i,fun y hy j => (mx j y hy).trans (hi j (Finset.mem_univ _)),z i⟩

#print axioms highest
end
end GlobalEnvZ.Crossing
