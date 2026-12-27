import RadiiInput
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d : ℝ} {x p : Species} {S : Set Species}

theorem balanced_frame (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (g : delivery k m ≤ m*M) (fast : m*M ≤ k 10)
    (small : 2*(k 0*(k 0+k 1)+k 1*(m*M)) ≤ m^2) :
    Shift k m M M 0 M (k 10/k 0) := by
  have a := hk 0
  have b := hk 1
  have o := hk 10
  have pos := (delivery_pos hk hm).trans_le g
  have pm := pos_of_mul_pos_right pos hm.le
  refine ⟨⟨hk,hm,pm,by simpa using pm,le_rfl,zero_le_one,by simpa using g,?_,
    Or.inr le_rfl,pm,by linarith⟩,div_mul_cancel₀ _ a.ne',?_,?_⟩
  · rw [sub_self,mul_zero]; exact pos.le
  · apply lt_of_le_of_lt (show M ≤ k 10/m from (le_div_iff₀ hm).mpr (by rwa [mul_comm]))
    apply div_lt_div_of_pos_left o a
    by_contra! hi
    linarith only [small,mul_pos b pos,mul_pos a b,pow_le_pow_left₀ hm.le hi 2,sq_pos_of_pos hm]
  have c := mul_le_mul_of_nonneg_left (show M ≤ k 10/m from
    (le_div_iff₀ hm).mpr (by rwa [mul_comm])) (show 0 ≤ m+2*(k 0+k 1) by positivity)
  apply c.trans
  field_simp
  linarith only [small]

theorem input_test (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (g : delivery k m ≤ m*M)
    (slow : (k 0+m)*inputRate k m ≤ k 1*(m*M))
    (small : 2*(k 0*(k 0+k 1)+k 1*(m*M)) ≤ m^2) :
    Robust.good (k,m,E,R) := by
  rcases le_total (m*M) (k 10) with fast|low
  · have a := balanced_frame hk hm g fast small
    obtain ⟨p,hp,_⟩ := Growth.unique_equilibrium hk hm he hr
    apply Robust.good_of_isolated (show Robust.valid (k,m,E,R) from ⟨hk,hm,he,hr⟩)
    intro S h x hx y hy
    have core := Area.of_core h ⟨x,hx⟩
    have eq := a.singleton core hp (supply_guard hk hm hp fast slow)
      (fun z hz => full_reserve (by simp) (fun i => (hp.1 i).le) (core.nn _ hz))
    exact (eq x hx).trans (eq y hy).symm
  have a := hk 0
  have b := hk 1
  have j := hk 7
  have o := hk 10
  have gi := input_le hk hm
  have gm : delivery k m ≤ m := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [small,slow,mul_le_mul_of_nonneg_left gi hm.le,mul_pos a (input_pos hk hm),
      mul_pos a (add_pos a b),sq_pos_of_pos hm]
  have l := (serial_le hk hm).trans (min_le_left _ _)
  have po : k 7*k 10/(k 7+m) ≤ k 10 := by
    rw [div_le_iff₀ (add_pos j hm)]
    linarith only [mul_pos o hm]
  have pm : firstRate k m ≤ m*M := max_le (l.trans g) (po.trans low)
  have ps : firstRate k m ≤ k 10+m :=
    max_le (l.trans (by linarith)) (po.trans (by linarith))
  apply cancellation hk hm ps _ he hr
  linarith only [small,mul_le_mul_of_nonneg_left pm b.le]

theorem upstream (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : 2*(k 0*(k 0+k 1)+max (k 1*delivery k m) ((k 0+m)*inputRate k m)) ≤ m^2) :
    Robust.good (k,m,E,R) := by
  have b := hk 1
  let W := max (k 1*delivery k m) ((k 0+m)*inputRate k m)
  let M := W/k 1/m
  have e : k 1*(m*M) = W := by unfold M; field_simp
  apply input_test (M := M) hk hm he hr
  · apply le_of_mul_le_mul_left _ b
    rw [e]
    exact le_max_left _ _
  · rw [e]
    exact le_max_right _ _
  rwa [e]

#print axioms balanced_frame
#print axioms input_test
#print axioms upstream
end
end GlobalEnvZ.Width.Radii
