import NetRatioCubeLimitAffine
import NetRatioCubeLimitGap0
import NetRatioCubeLimitGap1
import NetRatioCubeLimitGap2
import NetRatioCubeLimitGap3
import NetRatioCubeLimitGap4
import NetRatioCubeLimitGap5
import NetRatioCubeLimitGap6
import NetRatioCubeLimitGap7
import NetRatioCubeLimitGap8
import NetRatioCubeLimitGap9
import NetRatioCubeLimitGap10
import NetRatioCubeLimitGap11
import NetRatioCubeLimitGap12
import NetRatioCubeLimitGap13
import NetRatioCubeLimitGap14
import NetRatioCubeLimitGap15
import NetRatioCubeLimitGap16
import NetRatioCubeLimitGap17
import NetRatioCubeLimitGap18
import NetRatioCubeLimitGap19
import NetRatioCubeLimitGap20
import NetRatioCubeLimitGap21
import NetRatioCubeLimitGap22
import NetRatioCubeLimitGap23
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace RatioCube.Limit
open Coupled Coupled.Wide Profile Cube

variable {l d i n z M o r y : ℝ}

theorem ordinary (h : margin l d i n z m M o r y 0) : valid l d i n z m M o r y := by
  intro v
  have e := h v
  rw [zero_mul,add_zero] at e
  exact le_trans (by positivity) e

def corners (l d i n z m M o : ℝ) :=
  valid l d i n z m M o 0 0 ∧ valid l d i n z m M o 800 0 ∧ valid l d i n z m M o 0 800

set_option maxHeartbeats 3000000 in
theorem box0 (hl : l ∈ ({0,1} : Set ℝ)) (hd : d ∈ ({0,1} : Set ℝ))
    (hi : i ∈ ({0,1} : Set ℝ)) (hn : n ∈ ({0,1} : Set ℝ)) :
    corners l d i n 0 0 0 1 ∧ corners l d i n 0 0 1 80 ∧ corners l d i n 0 1 1 80 := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hl hd hi hn
  rcases hl with rfl|rfl <;> rcases hd with rfl|rfl <;>
    rcases hi with rfl|rfl <;> rcases hn with rfl|rfl
  · exact ⟨⟨ordinary gap0,ordinary gap1,ordinary gap2⟩,
      ⟨ordinary gap3,ordinary gap4,ordinary gap5⟩,
      ⟨ordinary gap6,ordinary gap7,ordinary gap8⟩⟩
  · exact ⟨⟨ordinary gap9,ordinary gap10,ordinary gap11⟩,
      ⟨ordinary gap12,ordinary gap13,ordinary gap14⟩,
      ⟨ordinary gap15,ordinary gap16,ordinary gap17⟩⟩
  · exact ⟨⟨ordinary gap18,ordinary gap19,ordinary gap20⟩,
      ⟨ordinary gap21,ordinary gap22,ordinary gap23⟩,
      ⟨ordinary gap24,ordinary gap25,ordinary gap26⟩⟩
  · exact ⟨⟨ordinary gap27,ordinary gap28,ordinary gap29⟩,
      ⟨ordinary gap30,ordinary gap31,ordinary gap32⟩,
      ⟨ordinary gap33,ordinary gap34,ordinary gap35⟩⟩
  · exact ⟨⟨ordinary gap36,ordinary gap37,ordinary gap38⟩,
      ⟨ordinary gap39,ordinary gap40,ordinary gap41⟩,
      ⟨ordinary gap42,ordinary gap43,ordinary gap44⟩⟩
  · exact ⟨⟨ordinary gap45,ordinary gap46,ordinary gap47⟩,
      ⟨ordinary gap48,ordinary gap49,ordinary gap50⟩,
      ⟨ordinary gap51,ordinary gap52,ordinary gap53⟩⟩
  · exact ⟨⟨ordinary gap54,ordinary gap55,ordinary gap56⟩,
      ⟨ordinary gap57,ordinary gap58,ordinary gap59⟩,
      ⟨ordinary gap60,ordinary gap61,ordinary gap62⟩⟩
  · exact ⟨⟨ordinary gap63,ordinary gap64,ordinary gap65⟩,
      ⟨ordinary gap66,ordinary gap67,ordinary gap68⟩,
      ⟨ordinary gap69,ordinary gap70,ordinary gap71⟩⟩
  · exact ⟨⟨ordinary gap72,ordinary gap73,ordinary gap74⟩,
      ⟨ordinary gap75,ordinary gap76,ordinary gap77⟩,
      ⟨ordinary gap78,ordinary gap79,ordinary gap80⟩⟩
  · exact ⟨⟨ordinary gap81,ordinary gap82,ordinary gap83⟩,
      ⟨ordinary gap84,ordinary gap85,ordinary gap86⟩,
      ⟨ordinary gap87,ordinary gap88,ordinary gap89⟩⟩
  · exact ⟨⟨ordinary gap90,ordinary gap91,ordinary gap92⟩,
      ⟨ordinary gap93,ordinary gap94,ordinary gap95⟩,
      ⟨ordinary gap96,ordinary gap97,ordinary gap98⟩⟩
  · exact ⟨⟨ordinary gap99,ordinary gap100,ordinary gap101⟩,
      ⟨ordinary gap102,ordinary gap103,ordinary gap104⟩,
      ⟨ordinary gap105,ordinary gap106,ordinary gap107⟩⟩
  · exact ⟨⟨ordinary gap108,ordinary gap109,ordinary gap110⟩,
      ⟨ordinary gap111,ordinary gap112,ordinary gap113⟩,
      ⟨ordinary gap114,ordinary gap115,ordinary gap116⟩⟩
  · exact ⟨⟨ordinary gap117,ordinary gap118,ordinary gap119⟩,
      ⟨ordinary gap120,ordinary gap121,ordinary gap122⟩,
      ⟨ordinary gap123,ordinary gap124,ordinary gap125⟩⟩
  · exact ⟨⟨ordinary gap126,ordinary gap127,ordinary gap128⟩,
      ⟨ordinary gap129,ordinary gap130,ordinary gap131⟩,
      ⟨ordinary gap132,ordinary gap133,ordinary gap134⟩⟩
  · exact ⟨⟨ordinary gap135,ordinary gap136,ordinary gap137⟩,
      ⟨ordinary gap138,ordinary gap139,ordinary gap140⟩,
      ⟨ordinary gap141,ordinary gap142,ordinary gap143⟩⟩


set_option maxHeartbeats 3000000 in
theorem box1 (hl : l ∈ ({0,1} : Set ℝ)) (hd : d ∈ ({0,1} : Set ℝ))
    (hi : i ∈ ({0,1} : Set ℝ)) (hn : n ∈ ({0,1} : Set ℝ)) :
    corners l d i n 1 0 0 1 ∧ corners l d i n 1 0 1 80 ∧ corners l d i n 1 1 1 80 := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hl hd hi hn
  rcases hl with rfl|rfl <;> rcases hd with rfl|rfl <;>
    rcases hi with rfl|rfl <;> rcases hn with rfl|rfl
  · exact ⟨⟨ordinary gap144,ordinary gap145,ordinary gap146⟩,
      ⟨ordinary gap147,ordinary gap148,ordinary gap149⟩,
      ⟨ordinary gap150,ordinary gap151,ordinary gap152⟩⟩
  · exact ⟨⟨ordinary gap153,ordinary gap154,ordinary gap155⟩,
      ⟨ordinary gap156,ordinary gap157,ordinary gap158⟩,
      ⟨ordinary gap159,ordinary gap160,ordinary gap161⟩⟩
  · exact ⟨⟨ordinary gap162,ordinary gap163,ordinary gap164⟩,
      ⟨ordinary gap165,ordinary gap166,ordinary gap167⟩,
      ⟨ordinary gap168,ordinary gap169,ordinary gap170⟩⟩
  · exact ⟨⟨ordinary gap171,ordinary gap172,ordinary gap173⟩,
      ⟨ordinary gap174,ordinary gap175,ordinary gap176⟩,
      ⟨ordinary gap177,ordinary gap178,ordinary gap179⟩⟩
  · exact ⟨⟨ordinary gap180,ordinary gap181,ordinary gap182⟩,
      ⟨ordinary gap183,ordinary gap184,ordinary gap185⟩,
      ⟨ordinary gap186,ordinary gap187,ordinary gap188⟩⟩
  · exact ⟨⟨ordinary gap189,ordinary gap190,ordinary gap191⟩,
      ⟨ordinary gap192,ordinary gap193,ordinary gap194⟩,
      ⟨ordinary gap195,ordinary gap196,ordinary gap197⟩⟩
  · exact ⟨⟨ordinary gap198,ordinary gap199,ordinary gap200⟩,
      ⟨ordinary gap201,ordinary gap202,ordinary gap203⟩,
      ⟨ordinary gap204,ordinary gap205,ordinary gap206⟩⟩
  · exact ⟨⟨ordinary gap207,ordinary gap208,ordinary gap209⟩,
      ⟨ordinary gap210,ordinary gap211,ordinary gap212⟩,
      ⟨ordinary gap213,ordinary gap214,ordinary gap215⟩⟩
  · exact ⟨⟨ordinary gap216,ordinary gap217,ordinary gap218⟩,
      ⟨ordinary gap219,ordinary gap220,ordinary gap221⟩,
      ⟨ordinary gap222,ordinary gap223,ordinary gap224⟩⟩
  · exact ⟨⟨ordinary gap225,ordinary gap226,ordinary gap227⟩,
      ⟨ordinary gap228,ordinary gap229,ordinary gap230⟩,
      ⟨ordinary gap231,ordinary gap232,ordinary gap233⟩⟩
  · exact ⟨⟨ordinary gap234,ordinary gap235,ordinary gap236⟩,
      ⟨ordinary gap237,ordinary gap238,ordinary gap239⟩,
      ⟨ordinary gap240,ordinary gap241,ordinary gap242⟩⟩
  · exact ⟨⟨ordinary gap243,ordinary gap244,ordinary gap245⟩,
      ⟨ordinary gap246,ordinary gap247,ordinary gap248⟩,
      ⟨ordinary gap249,ordinary gap250,ordinary gap251⟩⟩
  · exact ⟨⟨ordinary gap252,ordinary gap253,ordinary gap254⟩,
      ⟨ordinary gap255,ordinary gap256,ordinary gap257⟩,
      ⟨ordinary gap258,ordinary gap259,ordinary gap260⟩⟩
  · exact ⟨⟨ordinary gap261,ordinary gap262,ordinary gap263⟩,
      ⟨ordinary gap264,ordinary gap265,ordinary gap266⟩,
      ⟨ordinary gap267,ordinary gap268,ordinary gap269⟩⟩
  · exact ⟨⟨ordinary gap270,ordinary gap271,ordinary gap272⟩,
      ⟨ordinary gap273,ordinary gap274,ordinary gap275⟩,
      ⟨ordinary gap276,ordinary gap277,ordinary gap278⟩⟩
  · exact ⟨⟨ordinary gap279,ordinary gap280,ordinary gap281⟩,
      ⟨ordinary gap282,ordinary gap283,ordinary gap284⟩,
      ⟨ordinary gap285,ordinary gap286,ordinary gap287⟩⟩



#print axioms box0
#print axioms box1
end RatioCube.Limit
end
end GlobalEnvZ.Crossing.Net
