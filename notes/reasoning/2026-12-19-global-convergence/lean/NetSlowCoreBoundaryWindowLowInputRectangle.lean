import NetSlowCoreBoundaryWindowLowInputExclude
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace LowInput
open Excess Loose Driven
variable {η M H δ a b g n : ℝ}

variable {ε U : ℝ}

variable {σ r : ℝ}

structure Rectangle (k : Nine.Rates) (E R r η σ : ℝ) : Prop where
  rp : 0 < r
  sp : 0 < σ
  small : σ ≤ 1/1000
  gap : 20*η ≤ σ
  reserve : Growth.Y k+r ≤ R
  floor : η*E ≤ Growth.Y k
  room : 200*η*E ≤ σ*(r/2)
  first : 52*η < σ^2
  second : 312*η*(E+R)^2 < σ^2*(r/2)*E
  exchange : 200*σ*k 1 ≤ k 0
  bind : k 5*(R+E) ≤ η*(k 6+k 7)
  clear : 20*k 8*(E+R) ≤ η*(k 9+k 10)
  sel : min (k 2) (k 4) ≤ η*(k 3+k 4)
  drive_small : input k ≤ η*k 0
  load : input k ≤ η*k 1
  exit : input k ≤ η*k 10
  pool : 4*input k*E ≤ r*k 7
  hydro : 4*input k*E ≤ r*k 10

theorem rectangle_donor (d : Assumptions k m E R η S v) (q : PairBounds k η M S v)
    (g : Rectangle k E R r η σ) (hu : u ∈ S) : |u 3-v 3| ≤ 2*σ*M := by
  have h := target_cap d g.floor
  have tr : v 4+v 5+v 6+v 7 = R := congrFun d.ref.tv 1
  obtain ⟨j,k',b⟩ := flux d
  have c : 4*v 5 ≤ r := by
    apply le_of_mul_le_mul_left _ (d.hk 7)
    linarith only [j,b,g.pool]
  have l : 4*v 7 ≤ r := by
    apply le_of_mul_le_mul_left _ (d.hk 10)
    linarith only [k',b,g.hydro,mul_nonneg d.hm (d.ref.hp.1 7).le]
  have floor : r/2 ≤ v 4 := by linarith only [g.reserve,h,tr,c,l]
  obtain ⟨z,hz,mx⟩ := d.core.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous (fun x : Species => |donorStock k x-donorStock k v|) by unfold donorStock; fun_prop).continuousOn
  obtain ⟨x,hx,eq,lim⟩ := at_extreme d.core hz (F:=donorStock k)
    (by unfold donorStock; fun_prop) (fun _ _ h => donor_deriv h) v
  let L := |donorStock k x-donorStock k v|
  have cap (y) (hy : y ∈ S) : |donorStock k y-donorStock k v| ≤ L := (mx hy).trans lim
  have high : L < σ*M := by
    by_contra! bad
    obtain ⟨s,sg,value⟩ : ∃ s : ℝ, |s| = 1 ∧ s*(donorStock k x-donorStock k v) = L := by
      unfold L
      rcases le_total 0 (donorStock k x-donorStock k v) with p|p
      · exact ⟨1,abs_one,by rw [abs_of_nonneg p,one_mul]⟩
      exact ⟨-1,by norm_num,by rw [abs_of_nonpos p,neg_one_mul]⟩
    have f : Face k m E R η M σ s L S v x :=
      ⟨hx,sg,bad,g.gap,g.room.trans (mul_le_mul_of_nonneg_left floor g.sp.le),eq,value,cap⟩
    exact no_face d q f h (by linarith [g.small]) g.bind g.first
      (g.second.trans_le (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left floor (sq_nonneg σ)) d.he.le))
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (cap u hu),abs_le.mp (stock_error d.hk q hu),high,
    mul_le_mul_of_nonneg_right g.gap q.pos.le,mul_pos d.ep q.pos]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.rectangle_donor
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
