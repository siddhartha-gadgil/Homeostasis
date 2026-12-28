import NetSlowCoreBoundarySampleCost
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
open LeanTheory.CRN Matrix Growth.Jacobian
namespace Sample

set_option maxHeartbeats 2400000 in
theorem vertex0 : check 0 0 8 0 := by
  intro a t p c y h
  rw [← sub_nonneg]
  convert (show 0 ≤ (1/2263*2*((4526)*a+(2484)*t+(1953)*p+(2753)*c+(-844)*y+(925)*h)^2 +
      1/2715606789*10*((2400006)*t+(364405)*p+(301465)*c+(206934)*y+(614329)*h)^2 +
      1/93387656961758733*5*((77822852911)*p+(1618735219)*c+(697461933)*y+(674176498)*h)^2 +
      1/668311964466486744733861*5*((34350422245804)*c+(10468450861573)*y+(14938163920468)*h)^2 +
      1/2593351204757638702355545483*5*((301987694497633)*y+(956154185947496)*h)^2 +
      1/301987694497633*959594470168984760*((1)*h)^2)/100 by positivity) using 1
  unfold cost ell form
  ring

set_option maxHeartbeats 2400000 in
theorem vertex1 : check 0 0 8 (7/5) := by
  intro a t p c y h
  rw [← sub_nonneg]
  convert (show 0 ≤ (1/1289*1*((5156)*a+(2974)*t+(3143)*p+(3943)*c+(66)*y+(785)*h)^2 +
      1/1645100429*5*((2552522)*t+(33053)*p+(-50187)*c+(-22722)*y+(728135)*h)^2 +
      1/17230154487267183*1*((67502472015)*p+(584968891)*c+(400325611)*y+(827723612)*h)^2 +
      1/44563433018930048746677*1*((13203496609436)*c+(2389761471431)*y+(15227479310902)*h)^2 +
      1/3631771127031302218039949649*5*((1100245256074311)*y+(464941107596984)*h)^2 +
      1/1100245256074311*1265158076904825290*((1)*h)^2)/100 by positivity) using 1
  unfold cost ell form
  ring

set_option maxHeartbeats 2400000 in
theorem vertex2 : check 0 0 2 0 := by
  intro a t p c y h
  rw [← sub_nonneg]
  convert (show 0 ≤ (1/2263*2*((4526)*a+(2484)*t+(1953)*p+(2753)*c+(-844)*y+(925)*h)^2 +
      1/2715606789*10*((2400006)*t+(364405)*p+(301465)*c+(206934)*y+(614329)*h)^2 +
      1/24267311361326733*5*((20222708911)*p+(1618735219)*c+(697461933)*y+(674176498)*h)^2 +
      1/43085039571662720962861*5*((8522110417804)*c+(2546197585573)*y+(3713489944468)*h)^2 +
      1/153578391738501227741908483*5*((72084675841633)*y+(237629133175496)*h)^2 +
      1/72084675841633*223585032906664760*((1)*h)^2)/100 by positivity) using 1
  unfold cost ell form
  ring

set_option maxHeartbeats 2400000 in
theorem vertex3 : check 0 0 2 (7/5) := by
  intro a t p c y h
  rw [← sub_nonneg]
  convert (show 0 ≤ (1/1289*1*((5156)*a+(2974)*t+(3143)*p+(3943)*c+(66)*y+(785)*h)^2 +
      1/1645100429*5*((2552522)*t+(33053)*p+(-50187)*c+(-22722)*y+(728135)*h)^2 +
      1/1593269942105583*1*((6241944015)*p+(584968891)*c+(400325611)*y+(827723612)*h)^2 +
      1/362062139142205397277*1*((1160094157436)*c+(179350779431)*y+(1322007326902)*h)^2 +
      1/27162358718206038018788649*5*((93655703872311)*y+(39283586858984)*h)^2 +
      1/93655703872311*107645920471545290*((1)*h)^2)/100 by positivity) using 1
  unfold cost ell form
  ring

set_option maxHeartbeats 2400000 in
theorem vertex4 : check (1/5) 0 8 0 := by
  intro a t p c y h
  rw [← sub_nonneg]
  convert (show 0 ≤ (1/2263*2*((4526)*a+(2484)*t+(1953)*p+(2753)*c+(-799)*y+(925)*h)^2 +
      1/2715606789*10*((2400006)*t+(364405)*p+(301465)*c+(227438)*y+(614329)*h)^2 +
      1/93387656961758733*5*((77822852911)*p+(1618735219)*c+(835417787)*y+(674176498)*h)^2 +
      1/668311964466486744733861*5*((34350422245804)*c+(12553303292907)*y+(14938163920468)*h)^2 +
      1/2589875646619493584918652065*1*((1507914882726575)*y+(267161153186426)*h)^2 +
      1/301582976545315*1481580364519932924*((1)*h)^2)/100 by positivity) using 1
  unfold cost ell form
  ring

set_option maxHeartbeats 2400000 in
theorem vertex5 : check (1/5) 0 8 (7/5) := by
  intro a t p c y h
  rw [← sub_nonneg]
  convert (show 0 ≤ (1/1289*1*((5156)*a+(2974)*t+(3143)*p+(3943)*c+(111)*y+(785)*h)^2 +
      1/1645100429*5*((2552522)*t+(33053)*p+(-50187)*c+(-13)*y+(728135)*h)^2 +
      1/17230154487267183*1*((67502472015)*p+(584968891)*c+(545307351)*y+(827723612)*h)^2 +
      1/44563433018930048746677*1*((13203496609436)*c+(4215327077121)*y+(15227479310902)*h)^2 +
      1/211242721396278131083725719*5*((319979968405205)*y+(-11111818562636)*h)^2 +
      1/63995993681041*92446995608408790*((1)*h)^2)/100 by positivity) using 1
  unfold cost ell form
  ring

set_option maxHeartbeats 2400000 in
theorem vertex6 : check (1/5) 0 2 0 := by
  intro a t p c y h
  rw [← sub_nonneg]
  convert (show 0 ≤ (1/2263*2*((4526)*a+(2484)*t+(1953)*p+(2753)*c+(-799)*y+(925)*h)^2 +
      1/2715606789*10*((2400006)*t+(364405)*p+(301465)*c+(227438)*y+(614329)*h)^2 +
      1/24267311361326733*5*((20222708911)*p+(1618735219)*c+(835417787)*y+(674176498)*h)^2 +
      1/43085039571662720962861*5*((8522110417804)*c+(3053524088907)*y+(3713489944468)*h)^2 +
      1/157683068380914007477007065*1*((370056384276575)*y+(66775024904426)*h)^2 +
      1/74011276855315*363530002270464924*((1)*h)^2)/100 by positivity) using 1
  unfold cost ell form
  ring

set_option maxHeartbeats 2400000 in
theorem vertex7 : check (1/5) 0 2 (7/5) := by
  intro a t p c y h
  rw [← sub_nonneg]
  convert (show 0 ≤ (1/1289*1*((5156)*a+(2974)*t+(3143)*p+(3943)*c+(111)*y+(785)*h)^2 +
      1/1645100429*5*((2552522)*t+(33053)*p+(-50187)*c+(-13)*y+(728135)*h)^2 +
      1/1593269942105583*1*((6241944015)*p+(584968891)*c+(545307351)*y+(827723612)*h)^2 +
      1/362062139142205397277*1*((1160094157436)*c+(333083825121)*y+(1322007326902)*h)^2 +
      1/1578901744875835654392719*5*((27220234405205)*y+(-1358031020636)*h)^2 +
      1/5444046881041*7771967931548790*((1)*h)^2)/100 by positivity) using 1
  unfold cost ell form
  ring

set_option maxHeartbeats 2400000 in
theorem vertex8 : check 0 (1/5) 8 0 := by
  intro a t p c y h
  rw [← sub_nonneg]
  convert (show 0 ≤ (1/2263*2*((4526)*a+(2484)*t+(1953)*p+(2753)*c+(-844)*y+(925)*h)^2 +
      1/2715606789*10*((2400006)*t+(364405)*p+(301465)*c+(206934)*y+(614329)*h)^2 +
      1/93387656961758733*5*((77822852911)*p+(658732819)*c+(-262540467)*y+(-285825902)*h)^2 +
      1/677173917473025632664761*5*((34805915853404)*c+(10739689811973)*y+(15204745783868)*h)^2 +
      1/2520388906345665229379775383*5*((289650634904833)*y+(943445566220896)*h)^2 +
      1/289650634904833*914408950116728760*((1)*h)^2)/100 by positivity) using 1
  unfold cost ell form
  ring

set_option maxHeartbeats 2400000 in
theorem vertex9 : check 0 (1/5) 8 (7/5) := by
  intro a t p c y h
  rw [← sub_nonneg]
  convert (show 0 ≤ (1/1289*1*((5156)*a+(2974)*t+(3143)*p+(3943)*c+(66)*y+(785)*h)^2 +
      1/1645100429*5*((2552522)*t+(33053)*p+(-50187)*c+(-22722)*y+(728135)*h)^2 +
      1/17230154487267183*1*((67502472015)*p+(-436039909)*c+(-620683189)*y+(-193285188)*h)^2 +
      1/44663963763326823133977*1*((13233282405836)*c+(2382618611831)*y+(15305816051502)*h)^2 +
      1/3621894182231438123835242349*5*((1094783311095711)*y+(474170090778584)*h)^2 +
      1/1094783311095711*1240241513554941290*((1)*h)^2)/100 by positivity) using 1
  unfold cost ell form
  ring

set_option maxHeartbeats 2400000 in
theorem vertex10 : check 0 (1/5) 2 0 := by
  intro a t p c y h
  rw [← sub_nonneg]
  convert (show 0 ≤ (1/2263*2*((4526)*a+(2484)*t+(1953)*p+(2753)*c+(-844)*y+(925)*h)^2 +
      1/2715606789*10*((2400006)*t+(364405)*p+(301465)*c+(206934)*y+(614329)*h)^2 +
      1/24267311361326733*5*((20222708911)*p+(658732819)*c+(-262540467)*y+(-285825902)*h)^2 +
      1/45387868230991735293761*5*((8977604025404)*c+(2817436535973)*y+(3980071807868)*h)^2 +
      1/134097610035954144829338383*5*((59747616248833)*y+(224920513448896)*h)^2 +
      1/59747616248833*178399512854408760*((1)*h)^2)/100 by positivity) using 1
  unfold cost ell form
  ring

set_option maxHeartbeats 2400000 in
theorem vertex11 : check 0 (1/5) 2 (7/5) := by
  intro a t p c y h
  rw [← sub_nonneg]
  convert (show 0 ≤ (1/1289*1*((5156)*a+(2974)*t+(3143)*p+(3943)*c+(66)*y+(785)*h)^2 +
      1/1645100429*5*((2552522)*t+(33053)*p+(-50187)*c+(-22722)*y+(728135)*h)^2 +
      1/1593269942105583*1*((6241944015)*p+(-436039909)*c+(-620683189)*y+(-193285188)*h)^2 +
      1/371358202820754824577*1*((1189879953836)*c+(172207919831)*y+(1400344067502)*h)^2 +
      1/26234996440268039777681349*5*((88193758893711)*y+(48512570040584)*h)^2 +
      1/88193758893711*82729357121661290*((1)*h)^2)/100 by positivity) using 1
  unfold cost ell form
  ring

theorem vertices (a) (ha : a ∈ tips (1/5)) (i) (hi : i ∈ ({0,8-2} : Set ℝ))
    (j) (hj : j ∈ ({0,7/5} : Set ℝ)) : check a.1 a.2 (8-i) j := by
  rcases ha with rfl|rfl|ha <;> try rw [Set.mem_singleton_iff] at ha
  all_goals try subst a
  all_goals
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  all_goals simp only [sub_zero,sub_sub_cancel]
  · exact vertex0
  · exact vertex1
  · exact vertex2
  · exact vertex3
  · exact vertex4
  · exact vertex5
  · exact vertex6
  · exact vertex7
  · exact vertex8
  · exact vertex9
  · exact vertex10
  · exact vertex11

end Sample
end Rim
#print axioms Rim.Sample.vertices
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
