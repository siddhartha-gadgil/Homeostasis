import NetSlowCoreThinConePeak
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

variable {c p r z y l a t : ℝ}

variable {e h Y P U s : ℝ}


variable {weights : Fin 5 → ℝ} {ω : ℝ}

set_option maxHeartbeats 1800000 in
theorem cone_projection (hs : Core k m E R S)
    (hm : 0 ≤ m) (pq : 0 < q) (pr : ∀ i, 0 < weights i)
    (force : ∀ x ∈ S, ∀ y ∈ S, ConeForces weights ω t l m q (x-y) (vel k m E R x y))
    (hu : u ∈ S) (hv : v ∈ S) (j : Fin 5) :
    coneGap weights ω t l (u-v) j ≤ 0 := by
  have cont (i) : Continuous (fun a : Species × Species =>
      coneGap weights ω t l (a.1-a.2) i) := by
    fin_cases i <;> simp [coneGap,coneRow,six,mobile,Cut.total] <;> fun_prop
  choose p hp mx using fun i => (hs.compact.prod hs.compact).exists_isMaxOn
    ⟨(u,v),hu,hv⟩ (cont i).continuousOn
  obtain ⟨i,_,hit⟩ := Finset.exists_max_image Finset.univ
    (fun i => coneGap weights ω t l ((p i).1-(p i).2) i) Finset.univ_nonempty
  let a := (p i).1
  let b := (p i).2
  have ha : a ∈ S := (hp i).1
  have hb : b ∈ S := (hp i).2
  have top (x) (hx : x ∈ S) (y) (hy : y ∈ S) (r) :
      coneGap weights ω t l (x-y) r ≤ coneGap weights ω t l (a-b) i :=
    (mx r (a := (x,y)) ⟨hx,hy⟩).trans (hit r (Finset.mem_univ _))
  obtain ⟨g,hg,cg,dg⟩ := hs.lift a ha
  obtain ⟨f,hf,cf,df⟩ := hs.lift b hb
  let z := fun t => g t-f t
  have ez : z 0 = a-b := by simp [z,hg,hf]
  have dz : HasDerivAt z (vel k m E R a b) 0 := by
    have h := (dg 0).sub (df 0)
    rw [hg,hf] at h
    exact h
  by_contra! pos
  apply cone_obstruction dz hm pq pr _ i
  · rw [ez]
    exact pos.trans_le (top u hu v hv j)
  · intro t r
    rw [ez]
    exact top _ (cg t) _ (cf t) r
  rw [ez]
  exact force a ha b hb

#print axioms cone_projection
end
end GlobalEnvZ.Crossing.Net.SlowCore
