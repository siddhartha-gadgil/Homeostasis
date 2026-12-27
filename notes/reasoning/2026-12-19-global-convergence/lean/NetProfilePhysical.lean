import NetProfileLimit
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Profile

def fastRates := build sample 1 98 1 1 1 999800

theorem fast_realized : (∀ j, 0 < fastRates j) ∧
    Growth.PositiveSteady fastRates 1 22 800 sample := by
  apply realize
  · intro j; fin_cases j <;> norm_num [sample]
  · ext i; fin_cases i <;> norm_num [envzCons,sample]
  all_goals norm_num

def drift (x : Species) := velocity fastRates 1 22 800 x

def physical (x : Species) := (∀ i, 0 < x i) ∧ envzCons x = ![22,800]

def atoms : Fin 4 → Species :=
  ![![1,2,5,10,17,3,779,1],
    ![1/3,33001/50000,33001/20000,137742088973/7500000000,47525037991/2500000000,2474962009/2500000000,779999/1000,1/1000],
    ![101/100,10099/5000,10099/2000,618187461/62500000,1060643711/62500000,189356289/62500000,779,1],
    ![1,10001/5000,10001/2000,2497249991/250000000,4249924991/250000000,750075009/250000000,77899/100,101/100]]

def outputRow : Fin 4 → ℝ :=
  ![-580,
    2461613509/7500,
    1165026/125,
    -2619497/250]

def transferRow : Fin 4 → ℝ :=
  ![0,
    76362468051852244902851913492852475561/139921875000000000000000000000000,
    -7083490285147739125440518978181/242919921875000000000000000,
    -4532435916139760272930768599271/15546875000000000000000000000]

def removalRow : Fin 4 → ℝ :=
  ![0,
    -64872369227133/49750000,
    0,
    144471389/4975]

def mixedRow : Fin 4 → ℝ :=
  ![0,
    -43886464932024006903345605569757/18656250000000000000000000,
    54544603595198031/621875000000,
    -165020701937311283383224757/18656250000000000000000]

def massRow : Fin 4 → ℝ :=
  ![549694548408145026150190032503534088379/11398344169261039142946004318752000000,
    1,
    430785309542968966900263026047827401/23582781039850425812991733073280000,
    129770433/2890000]

set_option maxHeartbeats 4000000 in
theorem atom_rows (i : Fin 4) :
    let q := atoms i
    let v := drift q
    physical q ∧ V q = 780 ∧ X v = 0 ∧ Y v = 0 ∧ U v = 0 ∧
    V v = outputRow i ∧ (q 5-3)*v 5 = transferRow i ∧
    (q 7-1)*v 7 = removalRow i ∧
    (q 7-1)*v 5+(q 5-3)*v 7 = mixedRow i := by
  have pos : ∀ j, 0 < atoms i j := by
    intro j; fin_cases i <;> fin_cases j <;> norm_num [atoms]
  have tot : envzCons (atoms i) = ![22,800] := by
    ext j; fin_cases i <;> fin_cases j <;> norm_num [atoms,envzCons]
  refine ⟨⟨pos,tot⟩,?_⟩
  fin_cases i <;> norm_num [atoms,drift,velocity,envz_field,V,U,Y,X,fastRates,build,
    sample,outputRow,transferRow,removalRow,mixedRow]

#print axioms fast_realized
#print axioms atom_rows
end Profile
end
end GlobalEnvZ.Crossing.Net
