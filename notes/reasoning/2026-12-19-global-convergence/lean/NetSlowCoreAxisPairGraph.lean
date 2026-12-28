import NetSlowCoreAxisPairPath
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


open Critical.Copy
variable {ν δ : ℝ}

def TimeContracts (k : Nine.Rates) (ε : ℝ) :=
  ∃ T : ℝ, ∀ X V : ℝ → Copy.Rows, TimeCopy k T ε X V →
    (∀ i j, X (-T) i-X (-T) j ≤ 1) → ∀ i j, X 0 i-X 0 j < 1

theorem PairFrame.no_hit (fr : PairFrame k p ν B M S) (h : PairTest k m E p ν B d S)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S) (hu : u ∈ S) (hv : v ∈ S)
    (contract : TimeContracts k ε) (sp : p ≤ ε) (sd : d ≤ ε)
    (i : PairIndex) (hit : pairRead k ν B i (u-v) = normScale k M p (u-v)) : False := by
  cases i with
  | inr i => exact fr.reject h hk hm hs hu hv i hit
  | inl i =>
    obtain ⟨T,c⟩ := contract
    obtain ⟨X,V,bd,eq,copy⟩ := fr.path h hk hm hs hu hv
    have lt := c X V (copy T ε sp sd) (bd (-T)) i.1 i.2
    rw [eq,div_lt_iff₀ (fr.bound u hu v hv).pos,one_mul] at lt
    exact lt.ne hit

theorem pair_projection (h : PairTest k m E p ν B d S) (hk : ∀ i, 0 < k i)
    (hm : 0 ≤ m) (hs : Core k m E R S)
    (contract : TimeContracts k ε) (sp : p ≤ ε) (sd : d ≤ ε)
    (u v : Species) (hu : u ∈ S) (hv : v ∈ S) (i j : Copy.Row) :
    |Copy.span k u i j-Copy.span k v i j| ≤ (1/p)*|Copy.D k u-Copy.D k v| := by
  obtain ⟨l,x,hx,y,hy,n,top⟩ := pair_score_peak k p ν B hs.compact ⟨u,hu⟩
  have low : pairScore k p ν B l (x-y) ≤ 0 := by
    by_contra! pos
    have fr := frame_of_bound pos h.pp top
    exact fr.no_hit h hk hm hs hx hy contract sp sd l (pair_hit pos rfl n)
  have t := sub_nonpos.mp ((top (.inl (i,j)) u hu v hv).trans low)
  rw [← Copy.span_sub,← Copy.D_sub,one_div,inv_mul_eq_div,← abs_of_pos h.pp,← abs_div]
  exact sq_le_sq.mp t

#print axioms PairFrame.no_hit
#print axioms pair_projection
end
end GlobalEnvZ.Crossing.Net.SlowCore
