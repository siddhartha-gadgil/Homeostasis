import NetSlowCoreAbundantJetRoots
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


namespace FiniteBinding
variable {u : AbundantPath P} {v : Fin 11 → ℝ} {q : Fin 11 → ℝ} {f : Filter ℕ}
variable {p : ℕ → AbundantPath P}

namespace PhaseJet
variable {X : Species → Vector}

open Circuit
variable {U V : ℝ}

attribute [local fun_prop] lin_cont shift_cont step_cont

set_option maxHeartbeats 2500000 in
theorem test_cont : Continuous (fun z : (Fin 11 → ℝ) × ℝ => test z.1 z.2) := by
  unfold test coefficients
  apply diagonal_cont
  · unfold left A₁ Z₁ T₁ I₁ J slow fast gap
    fun_prop
  unfold right Y₁ tailVec H₁ Z₁ T₁ I₁ J slow fast gap denom offset factor
  fun_prop

def passes (δ : ℝ) (q : Fin 11 → ℝ) (N : ℝ) : Prop :=
  δ ≤ test q N 1 ∧ ∀ i, 0 ≤ test q N i

theorem closed (δ : ℝ) :
    IsClosed {z : (Fin 11 → ℝ) × ℝ | passes δ z.1 z.2} := by
  simp only [passes,ofPred_and,ofPred_forall]
  exact (isClosed_le continuous_const ((continuous_apply 1).comp test_cont)).inter
    (isClosed_iInter fun i => isClosed_le continuous_const ((continuous_apply i).comp test_cont))

theorem pass_pos {δ : ℝ} (pd : 0 < δ) (l : passes δ q (v 9)) :
    positive q v (slow q) (fast q) := by
  unfold passes at l
  have eq := test_eq q v
  exact ⟨pd.trans_le (by rw [← eq]; exact l.1),fun i => by rw [← eq]; exact l.2 i⟩

theorem path_pass (δ : ℝ) (u : AbundantPath P)
    (h : passes δ (pooledRates u.rates u.growth u.regulator) (u.rates 9)) :
    passes δ u.params (values u 9) := by
  have eq : values u 9 = u.rates 9 := rfl
  rw [eq,AbundantPath.params]
  exact h

theorem closed_pair [f.NeBot] (W : (Fin 11 → ℝ) → ℝ → Prop)
    (cl : IsClosed {z : (Fin 11 → ℝ) × ℝ | W z.1 z.2})
    (tr : Tendsto (fun n => (p n).params) f (𝓝 q))
    (tv : Tendsto (fun n => values (p n)) f (𝓝 v))
    (b : ∀ n, W (p n).params (values (p n) 9)) : W q (v 9) :=
  cl.mem_of_tendsto (tr.prodMk_nhds (tendsto_pi_nhds.mp tv 9)) (Eventually.of_forall b)

theorem pass_limit [f.NeBot] {δ : ℝ}
    (tr : Tendsto (fun n => (p n).params) f (𝓝 q))
    (tv : Tendsto (fun n => values (p n)) f (𝓝 v))
    (b : ∀ n, passes δ (p n).params (values (p n) 9)) : passes δ q (v 9) :=
  closed_pair (passes δ) (closed δ) tr tv b

theorem finite_cutoff (pw : 1 ≤ P) (C : ℝ) {δ : ℝ} (pd : 0 < δ) :
    ∃ A : ℝ, ∀ u : AbundantTrial P, passes δ (pooledRates u.rates u.growth u.regulator) (u.rates 9) →
      A*u.sensor ≤ u.regulator → u.rates 8*u.sensor ≤ C → False := by
  by_contra! bad
  let D₀ := fun u : AbundantTrial P =>
    passes δ (pooledRates u.rates u.growth u.regulator) (u.rates 9)
  have esc : ∀ A : ℝ, ∃ u : AbundantTrial P, D₀ u ∧ A*u.sensor ≤ u.regulator ∧
      u.rates 8*u.sensor ≤ C := by
    intro A
    obtain ⟨u,h,r,k,_⟩ := bad A
    exact ⟨u,h,r,k⟩
  obtain ⟨p,f,L,q,v,x,b,nf,hf,_,tr,tv,_,h⟩ := extract pw esc
  have st := reference_limit pw (fun n => (b n).2.1) (fun n => (b n).2.2) hf tr tv
  have l := pass_limit tr tv (fun n => path_pass δ (p n) (b n).1)
  exact obstruction h pw st (times h.rates) (pass_pos pd l)

end PhaseJet
#print axioms PhaseJet.test_cont
#print axioms PhaseJet.finite_cutoff
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
