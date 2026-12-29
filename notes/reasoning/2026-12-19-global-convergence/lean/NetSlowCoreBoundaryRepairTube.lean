import NetSlowCoreBoundaryRepairTransport
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
open Envelope
open Hex
namespace OrbitMetric
namespace Repair
variable {C b K : ℝ}


set_option maxHeartbeats 900000

theorem cont_inner {X : Type} [TopologicalSpace X] {F : Minor → Minor → ℝ} (hh : Continuous (fun p : Minor × Minor => F p.1 p.2)) {f g : X → Minor}
    (a : Continuous f) (b : Continuous g) : Continuous (fun x => F (f x) (g x)) :=
  hh.comp (a.prodMk b)

theorem cont_tax (i : Fin 9) : Continuous (fun v => tax i v) := by
  fin_cases i <;> simp [tax] <;> fun_prop

theorem slack_cont (C : ℝ) (i : Fin 9) :
    Continuous (fun p : (Op × Nine.Rates) × Minor => slack C p.1.1 p.1.2 i p.2) := by
  have a : Continuous (fun p : (Op × Nine.Rates) × Minor => p.1.1) := continuous_fst.fst
  have b : Continuous (fun p : (Op × Nine.Rates) × Minor => op p.1.2 p.2) :=
    (op_cont.comp continuous_fst.snd).clm_apply continuous_snd
  have e (j : Fin 9) := a.clm_apply ((tr j).continuous.comp continuous_snd)
  have d : Continuous (fun p : (Op × Nine.Rates) × Minor => fun j => energyQ C p.1.1 j p.2) :=
    continuous_pi fun j => cont_inner (F := innerQ C) (icont C) (e j) (e j)
  exact ((cont_tax i).comp d).sub (continuous_const.mul
    (cont_inner (F := innerQ C) (icont C) (e i) (a.clm_apply ((tr i).continuous.comp b))))

def slice (i : Fin 9) : Set Minor := Metric.sphere 0 1 ∩ {x | i = 1 → x 13 = 0}

theorem compact_slice (i : Fin 9) : IsCompact (slice i) := by
  apply (isCompact_sphere _ _).inter_right
  by_cases e : i = 1
  · simp only [e,true_implies]
    exact isClosed_eq (continuous_apply _) continuous_const
  simp [e]

theorem tube (hc : C ∈ Icc 1 4) (i : Fin 9) :
    ∀ᶠ k in 𝓝 (base C), ∀ x ∈ slice i, 0 < slack C (adjust C k) k i x := by
  have o := isOpen_lt (continuous_const (y := (0:ℝ))) (slack_cont C i)
  have incl : {(1,base C)} ×ˢ slice i ⊆
      {p : (Op × Nine.Rates) × Minor | 0 < slack C p.1.1 p.1.2 i p.2} := by
    rintro ⟨p,x⟩ ⟨(rfl : p = (1,base C)),hx,h⟩
    change 0 < slack C 1 (base C) i x
    change i = 1 → x 13 = 0 at h
    have nx : x ≠ 0 := by rintro rfl; simp at hx
    by_cases e : i = 1
    · subst i
      apply lt_of_lt_of_le _ (gap_bound hc x)
      rw [gap,h rfl,zero_smul,sub_zero]
      exact mass_pos nx
    rw [base_slack]
    have l := bound hc i x
    rw [show floorBound i x = Hex.mass x by simp [floorBound,e]] at l
    linarith only [l,mass_pos nx]
  obtain ⟨u,v,ou,_,a,b,d⟩ := generalized_tube_lemma isCompact_singleton (compact_slice i) o incl
  have mem : (adjust C (base C),base C) ∈ u := by rw [adjust_base hc]; exact a rfl
  filter_upwards [((adjust_cont hc).prodMk continuousAt_id).eventually
    (ou.eventually_mem mem)] with k hk
  exact fun x hx => d (a := ((adjust C k,k),x)) ⟨hk,b hx⟩

end Repair
end OrbitMetric
end Rim
#print axioms Rim.OrbitMetric.Repair.tube
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
