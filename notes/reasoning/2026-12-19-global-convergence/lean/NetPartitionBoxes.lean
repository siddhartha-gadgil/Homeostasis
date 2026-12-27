import NetPartitionVertex
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace Partition
open Coupled Coupled.Wide Profile Cube
variable {l d i n : ℝ}

set_option maxHeartbeats 5500000 in
theorem box00 (hl : l ∈ ({0,1} : Set ℝ)) (hd : d ∈ ({0,1} : Set ℝ))
    (hi : i ∈ ({0,1} : Set ℝ)) (hn : n ∈ ({0,1} : Set ℝ)) :
    ∀ᶠ p in 𝓝 sample, box p 0 l d i n 0 := by
  simp only [box,corners,Filter.eventually_and]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hl hd hi hn
  rcases hl with rfl|rfl <;> rcases hd with rfl|rfl <;>
    rcases hi with rfl|rfl <;> rcases hn with rfl|rfl
  · exact ⟨⟨ordinary0 RatioCube.Limit.gap0,ordinary0 RatioCube.Limit.gap1,ordinary0 RatioCube.Limit.gap2⟩,
      ⟨ordinary0 RatioCube.Limit.gap3,ordinary0 RatioCube.Limit.gap4,ordinary0 RatioCube.Limit.gap5⟩,
      ⟨ordinary0 RatioCube.Limit.gap6,ordinary0 RatioCube.Limit.gap7,ordinary0 RatioCube.Limit.gap8⟩⟩
  · exact ⟨⟨ordinary0 RatioCube.Limit.gap9,ordinary0 RatioCube.Limit.gap10,ordinary0 RatioCube.Limit.gap11⟩,
      ⟨ordinary0 RatioCube.Limit.gap12,ordinary0 RatioCube.Limit.gap13,ordinary0 RatioCube.Limit.gap14⟩,
      ⟨ordinary0 RatioCube.Limit.gap15,ordinary0 RatioCube.Limit.gap16,ordinary0 RatioCube.Limit.gap17⟩⟩
  · exact ⟨⟨ordinary0 RatioCube.Limit.gap18,ordinary0 RatioCube.Limit.gap19,ordinary0 RatioCube.Limit.gap20⟩,
      ⟨ordinary0 RatioCube.Limit.gap21,ordinary0 RatioCube.Limit.gap22,ordinary0 RatioCube.Limit.gap23⟩,
      ⟨ordinary0 RatioCube.Limit.gap24,ordinary0 RatioCube.Limit.gap25,ordinary0 RatioCube.Limit.gap26⟩⟩
  · exact ⟨⟨ordinary0 RatioCube.Limit.gap27,ordinary0 RatioCube.Limit.gap28,ordinary0 RatioCube.Limit.gap29⟩,
      ⟨ordinary0 RatioCube.Limit.gap30,ordinary0 RatioCube.Limit.gap31,ordinary0 RatioCube.Limit.gap32⟩,
      ⟨ordinary0 RatioCube.Limit.gap33,ordinary0 RatioCube.Limit.gap34,ordinary0 RatioCube.Limit.gap35⟩⟩
  · exact ⟨⟨ordinary0 RatioCube.Limit.gap36,ordinary0 RatioCube.Limit.gap37,ordinary0 RatioCube.Limit.gap38⟩,
      ⟨ordinary0 RatioCube.Limit.gap39,ordinary0 RatioCube.Limit.gap40,ordinary0 RatioCube.Limit.gap41⟩,
      ⟨ordinary0 RatioCube.Limit.gap42,ordinary0 RatioCube.Limit.gap43,ordinary0 RatioCube.Limit.gap44⟩⟩
  · exact ⟨⟨ordinary0 RatioCube.Limit.gap45,ordinary0 RatioCube.Limit.gap46,ordinary0 RatioCube.Limit.gap47⟩,
      ⟨ordinary0 RatioCube.Limit.gap48,ordinary0 RatioCube.Limit.gap49,ordinary0 RatioCube.Limit.gap50⟩,
      ⟨ordinary0 RatioCube.Limit.gap51,ordinary0 RatioCube.Limit.gap52,ordinary0 RatioCube.Limit.gap53⟩⟩
  · exact ⟨⟨ordinary0 RatioCube.Limit.gap54,ordinary0 RatioCube.Limit.gap55,ordinary0 RatioCube.Limit.gap56⟩,
      ⟨ordinary0 RatioCube.Limit.gap57,ordinary0 RatioCube.Limit.gap58,ordinary0 RatioCube.Limit.gap59⟩,
      ⟨ordinary0 RatioCube.Limit.gap60,ordinary0 RatioCube.Limit.gap61,ordinary0 RatioCube.Limit.gap62⟩⟩
  · exact ⟨⟨ordinary0 RatioCube.Limit.gap63,ordinary0 RatioCube.Limit.gap64,ordinary0 RatioCube.Limit.gap65⟩,
      ⟨ordinary0 RatioCube.Limit.gap66,ordinary0 RatioCube.Limit.gap67,ordinary0 RatioCube.Limit.gap68⟩,
      ⟨ordinary0 RatioCube.Limit.gap69,ordinary0 RatioCube.Limit.gap70,ordinary0 RatioCube.Limit.gap71⟩⟩
  · exact ⟨⟨ordinary0 RatioCube.Limit.gap72,ordinary0 RatioCube.Limit.gap73,ordinary0 RatioCube.Limit.gap74⟩,
      ⟨ordinary0 RatioCube.Limit.gap75,ordinary0 RatioCube.Limit.gap76,ordinary0 RatioCube.Limit.gap77⟩,
      ⟨ordinary0 RatioCube.Limit.gap78,ordinary0 RatioCube.Limit.gap79,ordinary0 RatioCube.Limit.gap80⟩⟩
  · exact ⟨⟨ordinary0 RatioCube.Limit.gap81,ordinary0 RatioCube.Limit.gap82,ordinary0 RatioCube.Limit.gap83⟩,
      ⟨ordinary0 RatioCube.Limit.gap84,ordinary0 RatioCube.Limit.gap85,ordinary0 RatioCube.Limit.gap86⟩,
      ⟨ordinary0 RatioCube.Limit.gap87,ordinary0 RatioCube.Limit.gap88,ordinary0 RatioCube.Limit.gap89⟩⟩
  · exact ⟨⟨ordinary0 RatioCube.Limit.gap90,ordinary0 RatioCube.Limit.gap91,ordinary0 RatioCube.Limit.gap92⟩,
      ⟨ordinary0 RatioCube.Limit.gap93,ordinary0 RatioCube.Limit.gap94,ordinary0 RatioCube.Limit.gap95⟩,
      ⟨ordinary0 RatioCube.Limit.gap96,ordinary0 RatioCube.Limit.gap97,ordinary0 RatioCube.Limit.gap98⟩⟩
  · exact ⟨⟨ordinary0 RatioCube.Limit.gap99,ordinary0 RatioCube.Limit.gap100,ordinary0 RatioCube.Limit.gap101⟩,
      ⟨ordinary0 RatioCube.Limit.gap102,ordinary0 RatioCube.Limit.gap103,ordinary0 RatioCube.Limit.gap104⟩,
      ⟨ordinary0 RatioCube.Limit.gap105,ordinary0 RatioCube.Limit.gap106,ordinary0 RatioCube.Limit.gap107⟩⟩
  · exact ⟨⟨ordinary0 RatioCube.Limit.gap108,ordinary0 RatioCube.Limit.gap109,ordinary0 RatioCube.Limit.gap110⟩,
      ⟨ordinary0 RatioCube.Limit.gap111,ordinary0 RatioCube.Limit.gap112,ordinary0 RatioCube.Limit.gap113⟩,
      ⟨ordinary0 RatioCube.Limit.gap114,ordinary0 RatioCube.Limit.gap115,ordinary0 RatioCube.Limit.gap116⟩⟩
  · exact ⟨⟨ordinary0 RatioCube.Limit.gap117,ordinary0 RatioCube.Limit.gap118,ordinary0 RatioCube.Limit.gap119⟩,
      ⟨ordinary0 RatioCube.Limit.gap120,ordinary0 RatioCube.Limit.gap121,ordinary0 RatioCube.Limit.gap122⟩,
      ⟨ordinary0 RatioCube.Limit.gap123,ordinary0 RatioCube.Limit.gap124,ordinary0 RatioCube.Limit.gap125⟩⟩
  · exact ⟨⟨ordinary0 RatioCube.Limit.gap126,ordinary0 RatioCube.Limit.gap127,ordinary0 RatioCube.Limit.gap128⟩,
      ⟨ordinary0 RatioCube.Limit.gap129,ordinary0 RatioCube.Limit.gap130,ordinary0 RatioCube.Limit.gap131⟩,
      ⟨ordinary0 RatioCube.Limit.gap132,ordinary0 RatioCube.Limit.gap133,ordinary0 RatioCube.Limit.gap134⟩⟩
  · exact ⟨⟨ordinary0 RatioCube.Limit.gap135,ordinary0 RatioCube.Limit.gap136,ordinary0 RatioCube.Limit.gap137⟩,
      ⟨ordinary0 RatioCube.Limit.gap138,ordinary0 RatioCube.Limit.gap139,ordinary0 RatioCube.Limit.gap140⟩,
      ⟨ordinary0 RatioCube.Limit.gap141,ordinary0 RatioCube.Limit.gap142,ordinary0 RatioCube.Limit.gap143⟩⟩

set_option maxHeartbeats 5500000 in
theorem box01 (hl : l ∈ ({0,1} : Set ℝ)) (hd : d ∈ ({0,1} : Set ℝ))
    (hi : i ∈ ({0,1} : Set ℝ)) (hn : n ∈ ({0,1} : Set ℝ)) :
    ∀ᶠ p in 𝓝 sample, box p 0 l d i n 1 := by
  simp only [box,corners,Filter.eventually_and]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hl hd hi hn
  rcases hl with rfl|rfl <;> rcases hd with rfl|rfl <;>
    rcases hi with rfl|rfl <;> rcases hn with rfl|rfl
  · exact ⟨⟨ordinary0 RatioCube.Limit.gap144,ordinary0 RatioCube.Limit.gap145,ordinary0 RatioCube.Limit.gap146⟩,
      ⟨ordinary0 RatioCube.Limit.gap147,ordinary0 RatioCube.Limit.gap148,ordinary0 RatioCube.Limit.gap149⟩,
      ⟨ordinary0 RatioCube.Limit.gap150,ordinary0 RatioCube.Limit.gap151,ordinary0 RatioCube.Limit.gap152⟩⟩
  · exact ⟨⟨ordinary0 RatioCube.Limit.gap153,ordinary0 RatioCube.Limit.gap154,ordinary0 RatioCube.Limit.gap155⟩,
      ⟨ordinary0 RatioCube.Limit.gap156,ordinary0 RatioCube.Limit.gap157,ordinary0 RatioCube.Limit.gap158⟩,
      ⟨ordinary0 RatioCube.Limit.gap159,ordinary0 RatioCube.Limit.gap160,ordinary0 RatioCube.Limit.gap161⟩⟩
  · exact ⟨⟨ordinary0 RatioCube.Limit.gap162,ordinary0 RatioCube.Limit.gap163,ordinary0 RatioCube.Limit.gap164⟩,
      ⟨ordinary0 RatioCube.Limit.gap165,ordinary0 RatioCube.Limit.gap166,ordinary0 RatioCube.Limit.gap167⟩,
      ⟨ordinary0 RatioCube.Limit.gap168,ordinary0 RatioCube.Limit.gap169,ordinary0 RatioCube.Limit.gap170⟩⟩
  · exact ⟨⟨ordinary0 RatioCube.Limit.gap171,ordinary0 RatioCube.Limit.gap172,ordinary0 RatioCube.Limit.gap173⟩,
      ⟨ordinary0 RatioCube.Limit.gap174,ordinary0 RatioCube.Limit.gap175,ordinary0 RatioCube.Limit.gap176⟩,
      ⟨ordinary0 RatioCube.Limit.gap177,ordinary0 RatioCube.Limit.gap178,ordinary0 RatioCube.Limit.gap179⟩⟩
  · exact ⟨⟨ordinary0 RatioCube.Limit.gap180,ordinary0 RatioCube.Limit.gap181,ordinary0 RatioCube.Limit.gap182⟩,
      ⟨ordinary0 RatioCube.Limit.gap183,ordinary0 RatioCube.Limit.gap184,ordinary0 RatioCube.Limit.gap185⟩,
      ⟨ordinary0 RatioCube.Limit.gap186,ordinary0 RatioCube.Limit.gap187,ordinary0 RatioCube.Limit.gap188⟩⟩
  · exact ⟨⟨ordinary0 RatioCube.Limit.gap189,ordinary0 RatioCube.Limit.gap190,ordinary0 RatioCube.Limit.gap191⟩,
      ⟨ordinary0 RatioCube.Limit.gap192,ordinary0 RatioCube.Limit.gap193,ordinary0 RatioCube.Limit.gap194⟩,
      ⟨ordinary0 RatioCube.Limit.gap195,ordinary0 RatioCube.Limit.gap196,ordinary0 RatioCube.Limit.gap197⟩⟩
  · exact ⟨⟨ordinary0 RatioCube.Limit.gap198,ordinary0 RatioCube.Limit.gap199,ordinary0 RatioCube.Limit.gap200⟩,
      ⟨ordinary0 RatioCube.Limit.gap201,ordinary0 RatioCube.Limit.gap202,ordinary0 RatioCube.Limit.gap203⟩,
      ⟨ordinary0 RatioCube.Limit.gap204,ordinary0 RatioCube.Limit.gap205,ordinary0 RatioCube.Limit.gap206⟩⟩
  · exact ⟨⟨ordinary0 RatioCube.Limit.gap207,ordinary0 RatioCube.Limit.gap208,ordinary0 RatioCube.Limit.gap209⟩,
      ⟨ordinary0 RatioCube.Limit.gap210,ordinary0 RatioCube.Limit.gap211,ordinary0 RatioCube.Limit.gap212⟩,
      ⟨ordinary0 RatioCube.Limit.gap213,ordinary0 RatioCube.Limit.gap214,ordinary0 RatioCube.Limit.gap215⟩⟩
  · exact ⟨⟨ordinary0 RatioCube.Limit.gap216,ordinary0 RatioCube.Limit.gap217,ordinary0 RatioCube.Limit.gap218⟩,
      ⟨ordinary0 RatioCube.Limit.gap219,ordinary0 RatioCube.Limit.gap220,ordinary0 RatioCube.Limit.gap221⟩,
      ⟨ordinary0 RatioCube.Limit.gap222,ordinary0 RatioCube.Limit.gap223,ordinary0 RatioCube.Limit.gap224⟩⟩
  · exact ⟨⟨ordinary0 RatioCube.Limit.gap225,ordinary0 RatioCube.Limit.gap226,ordinary0 RatioCube.Limit.gap227⟩,
      ⟨ordinary0 RatioCube.Limit.gap228,ordinary0 RatioCube.Limit.gap229,ordinary0 RatioCube.Limit.gap230⟩,
      ⟨ordinary0 RatioCube.Limit.gap231,ordinary0 RatioCube.Limit.gap232,ordinary0 RatioCube.Limit.gap233⟩⟩
  · exact ⟨⟨ordinary0 RatioCube.Limit.gap234,ordinary0 RatioCube.Limit.gap235,ordinary0 RatioCube.Limit.gap236⟩,
      ⟨ordinary0 RatioCube.Limit.gap237,ordinary0 RatioCube.Limit.gap238,ordinary0 RatioCube.Limit.gap239⟩,
      ⟨ordinary0 RatioCube.Limit.gap240,ordinary0 RatioCube.Limit.gap241,ordinary0 RatioCube.Limit.gap242⟩⟩
  · exact ⟨⟨ordinary0 RatioCube.Limit.gap243,ordinary0 RatioCube.Limit.gap244,ordinary0 RatioCube.Limit.gap245⟩,
      ⟨ordinary0 RatioCube.Limit.gap246,ordinary0 RatioCube.Limit.gap247,ordinary0 RatioCube.Limit.gap248⟩,
      ⟨ordinary0 RatioCube.Limit.gap249,ordinary0 RatioCube.Limit.gap250,ordinary0 RatioCube.Limit.gap251⟩⟩
  · exact ⟨⟨ordinary0 RatioCube.Limit.gap252,ordinary0 RatioCube.Limit.gap253,ordinary0 RatioCube.Limit.gap254⟩,
      ⟨ordinary0 RatioCube.Limit.gap255,ordinary0 RatioCube.Limit.gap256,ordinary0 RatioCube.Limit.gap257⟩,
      ⟨ordinary0 RatioCube.Limit.gap258,ordinary0 RatioCube.Limit.gap259,ordinary0 RatioCube.Limit.gap260⟩⟩
  · exact ⟨⟨ordinary0 RatioCube.Limit.gap261,ordinary0 RatioCube.Limit.gap262,ordinary0 RatioCube.Limit.gap263⟩,
      ⟨ordinary0 RatioCube.Limit.gap264,ordinary0 RatioCube.Limit.gap265,ordinary0 RatioCube.Limit.gap266⟩,
      ⟨ordinary0 RatioCube.Limit.gap267,ordinary0 RatioCube.Limit.gap268,ordinary0 RatioCube.Limit.gap269⟩⟩
  · exact ⟨⟨ordinary0 RatioCube.Limit.gap270,ordinary0 RatioCube.Limit.gap271,ordinary0 RatioCube.Limit.gap272⟩,
      ⟨ordinary0 RatioCube.Limit.gap273,ordinary0 RatioCube.Limit.gap274,ordinary0 RatioCube.Limit.gap275⟩,
      ⟨ordinary0 RatioCube.Limit.gap276,ordinary0 RatioCube.Limit.gap277,ordinary0 RatioCube.Limit.gap278⟩⟩
  · exact ⟨⟨ordinary0 RatioCube.Limit.gap279,ordinary0 RatioCube.Limit.gap280,ordinary0 RatioCube.Limit.gap281⟩,
      ⟨ordinary0 RatioCube.Limit.gap282,ordinary0 RatioCube.Limit.gap283,ordinary0 RatioCube.Limit.gap284⟩,
      ⟨ordinary0 RatioCube.Limit.gap285,ordinary0 RatioCube.Limit.gap286,ordinary0 RatioCube.Limit.gap287⟩⟩

set_option maxHeartbeats 5500000 in
theorem box10 (hl : l ∈ ({0,1} : Set ℝ)) (hd : d ∈ ({0,1} : Set ℝ))
    (hi : i ∈ ({0,1} : Set ℝ)) (hn : n ∈ ({0,1} : Set ℝ)) :
    ∀ᶠ p in 𝓝 sample, box p 1 l d i n 0 := by
  simp only [box,corners,Filter.eventually_and]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hl hd hi hn
  rcases hl with rfl|rfl <;> rcases hd with rfl|rfl <;>
    rcases hi with rfl|rfl <;> rcases hn with rfl|rfl
  · exact ⟨⟨ordinary1 RatioCube.gap0,ordinary1 RatioCube.gap1,special RatioCube.gap2⟩,
      ⟨ordinary1 RatioCube.gap3,ordinary1 RatioCube.gap4,ordinary1 RatioCube.gap5⟩,
      ⟨ordinary1 RatioCube.gap6,ordinary1 RatioCube.gap7,ordinary1 RatioCube.gap8⟩⟩
  · exact ⟨⟨ordinary1 RatioCube.gap9,ordinary1 RatioCube.gap10,special RatioCube.gap11⟩,
      ⟨ordinary1 RatioCube.gap12,ordinary1 RatioCube.gap13,ordinary1 RatioCube.gap14⟩,
      ⟨ordinary1 RatioCube.gap15,ordinary1 RatioCube.gap16,ordinary1 RatioCube.gap17⟩⟩
  · exact ⟨⟨ordinary1 RatioCube.gap18,ordinary1 RatioCube.gap19,special RatioCube.gap20⟩,
      ⟨ordinary1 RatioCube.gap21,ordinary1 RatioCube.gap22,ordinary1 RatioCube.gap23⟩,
      ⟨ordinary1 RatioCube.gap24,ordinary1 RatioCube.gap25,ordinary1 RatioCube.gap26⟩⟩
  · exact ⟨⟨ordinary1 RatioCube.gap27,ordinary1 RatioCube.gap28,special RatioCube.gap29⟩,
      ⟨ordinary1 RatioCube.gap30,ordinary1 RatioCube.gap31,ordinary1 RatioCube.gap32⟩,
      ⟨ordinary1 RatioCube.gap33,ordinary1 RatioCube.gap34,ordinary1 RatioCube.gap35⟩⟩
  · exact ⟨⟨ordinary1 RatioCube.gap36,ordinary1 RatioCube.gap37,special RatioCube.gap38⟩,
      ⟨ordinary1 RatioCube.gap39,ordinary1 RatioCube.gap40,ordinary1 RatioCube.gap41⟩,
      ⟨ordinary1 RatioCube.gap42,ordinary1 RatioCube.gap43,ordinary1 RatioCube.gap44⟩⟩
  · exact ⟨⟨ordinary1 RatioCube.gap45,ordinary1 RatioCube.gap46,special RatioCube.gap47⟩,
      ⟨ordinary1 RatioCube.gap48,ordinary1 RatioCube.gap49,ordinary1 RatioCube.gap50⟩,
      ⟨ordinary1 RatioCube.gap51,ordinary1 RatioCube.gap52,ordinary1 RatioCube.gap53⟩⟩
  · exact ⟨⟨ordinary1 RatioCube.gap54,ordinary1 RatioCube.gap55,special RatioCube.gap56⟩,
      ⟨ordinary1 RatioCube.gap57,ordinary1 RatioCube.gap58,ordinary1 RatioCube.gap59⟩,
      ⟨ordinary1 RatioCube.gap60,ordinary1 RatioCube.gap61,ordinary1 RatioCube.gap62⟩⟩
  · exact ⟨⟨ordinary1 RatioCube.gap63,ordinary1 RatioCube.gap64,special RatioCube.gap65⟩,
      ⟨ordinary1 RatioCube.gap66,ordinary1 RatioCube.gap67,ordinary1 RatioCube.gap68⟩,
      ⟨ordinary1 RatioCube.gap69,ordinary1 RatioCube.gap70,ordinary1 RatioCube.gap71⟩⟩
  · exact ⟨⟨ordinary1 RatioCube.gap72,ordinary1 RatioCube.gap73,special RatioCube.gap74⟩,
      ⟨ordinary1 RatioCube.gap75,ordinary1 RatioCube.gap76,ordinary1 RatioCube.gap77⟩,
      ⟨ordinary1 RatioCube.gap78,ordinary1 RatioCube.gap79,ordinary1 RatioCube.gap80⟩⟩
  · exact ⟨⟨ordinary1 RatioCube.gap81,ordinary1 RatioCube.gap82,special RatioCube.gap83⟩,
      ⟨ordinary1 RatioCube.gap84,ordinary1 RatioCube.gap85,ordinary1 RatioCube.gap86⟩,
      ⟨ordinary1 RatioCube.gap87,ordinary1 RatioCube.gap88,ordinary1 RatioCube.gap89⟩⟩
  · exact ⟨⟨ordinary1 RatioCube.gap90,ordinary1 RatioCube.gap91,special RatioCube.gap92⟩,
      ⟨ordinary1 RatioCube.gap93,ordinary1 RatioCube.gap94,ordinary1 RatioCube.gap95⟩,
      ⟨ordinary1 RatioCube.gap96,ordinary1 RatioCube.gap97,ordinary1 RatioCube.gap98⟩⟩
  · exact ⟨⟨ordinary1 RatioCube.gap99,ordinary1 RatioCube.gap100,special RatioCube.gap101⟩,
      ⟨ordinary1 RatioCube.gap102,ordinary1 RatioCube.gap103,ordinary1 RatioCube.gap104⟩,
      ⟨ordinary1 RatioCube.gap105,ordinary1 RatioCube.gap106,ordinary1 RatioCube.gap107⟩⟩
  · exact ⟨⟨ordinary1 RatioCube.gap108,ordinary1 RatioCube.gap109,special RatioCube.gap110⟩,
      ⟨ordinary1 RatioCube.gap111,ordinary1 RatioCube.gap112,ordinary1 RatioCube.gap113⟩,
      ⟨ordinary1 RatioCube.gap114,ordinary1 RatioCube.gap115,ordinary1 RatioCube.gap116⟩⟩
  · exact ⟨⟨ordinary1 RatioCube.gap117,ordinary1 RatioCube.gap118,special RatioCube.gap119⟩,
      ⟨ordinary1 RatioCube.gap120,ordinary1 RatioCube.gap121,ordinary1 RatioCube.gap122⟩,
      ⟨ordinary1 RatioCube.gap123,ordinary1 RatioCube.gap124,ordinary1 RatioCube.gap125⟩⟩
  · exact ⟨⟨ordinary1 RatioCube.gap126,ordinary1 RatioCube.gap127,special RatioCube.gap128⟩,
      ⟨ordinary1 RatioCube.gap129,ordinary1 RatioCube.gap130,ordinary1 RatioCube.gap131⟩,
      ⟨ordinary1 RatioCube.gap132,ordinary1 RatioCube.gap133,ordinary1 RatioCube.gap134⟩⟩
  · exact ⟨⟨ordinary1 RatioCube.gap135,ordinary1 RatioCube.gap136,special RatioCube.gap137⟩,
      ⟨ordinary1 RatioCube.gap138,ordinary1 RatioCube.gap139,ordinary1 RatioCube.gap140⟩,
      ⟨ordinary1 RatioCube.gap141,ordinary1 RatioCube.gap142,ordinary1 RatioCube.gap143⟩⟩

set_option maxHeartbeats 5500000 in
theorem box11 (hl : l ∈ ({0,1} : Set ℝ)) (hd : d ∈ ({0,1} : Set ℝ))
    (hi : i ∈ ({0,1} : Set ℝ)) (hn : n ∈ ({0,1} : Set ℝ)) :
    ∀ᶠ p in 𝓝 sample, box p 1 l d i n 1 := by
  simp only [box,corners,Filter.eventually_and]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hl hd hi hn
  rcases hl with rfl|rfl <;> rcases hd with rfl|rfl <;>
    rcases hi with rfl|rfl <;> rcases hn with rfl|rfl
  · exact ⟨⟨ordinary1 RatioCube.gap144,ordinary1 RatioCube.gap145,special RatioCube.gap146⟩,
      ⟨ordinary1 RatioCube.gap147,ordinary1 RatioCube.gap148,ordinary1 RatioCube.gap149⟩,
      ⟨ordinary1 RatioCube.gap150,ordinary1 RatioCube.gap151,ordinary1 RatioCube.gap152⟩⟩
  · exact ⟨⟨ordinary1 RatioCube.gap153,ordinary1 RatioCube.gap154,special RatioCube.gap155⟩,
      ⟨ordinary1 RatioCube.gap156,ordinary1 RatioCube.gap157,ordinary1 RatioCube.gap158⟩,
      ⟨ordinary1 RatioCube.gap159,ordinary1 RatioCube.gap160,ordinary1 RatioCube.gap161⟩⟩
  · exact ⟨⟨ordinary1 RatioCube.gap162,ordinary1 RatioCube.gap163,special RatioCube.gap164⟩,
      ⟨ordinary1 RatioCube.gap165,ordinary1 RatioCube.gap166,ordinary1 RatioCube.gap167⟩,
      ⟨ordinary1 RatioCube.gap168,ordinary1 RatioCube.gap169,ordinary1 RatioCube.gap170⟩⟩
  · exact ⟨⟨ordinary1 RatioCube.gap171,ordinary1 RatioCube.gap172,special RatioCube.gap173⟩,
      ⟨ordinary1 RatioCube.gap174,ordinary1 RatioCube.gap175,ordinary1 RatioCube.gap176⟩,
      ⟨ordinary1 RatioCube.gap177,ordinary1 RatioCube.gap178,ordinary1 RatioCube.gap179⟩⟩
  · exact ⟨⟨ordinary1 RatioCube.gap180,ordinary1 RatioCube.gap181,special RatioCube.gap182⟩,
      ⟨ordinary1 RatioCube.gap183,ordinary1 RatioCube.gap184,ordinary1 RatioCube.gap185⟩,
      ⟨ordinary1 RatioCube.gap186,ordinary1 RatioCube.gap187,ordinary1 RatioCube.gap188⟩⟩
  · exact ⟨⟨ordinary1 RatioCube.gap189,ordinary1 RatioCube.gap190,special RatioCube.gap191⟩,
      ⟨ordinary1 RatioCube.gap192,ordinary1 RatioCube.gap193,ordinary1 RatioCube.gap194⟩,
      ⟨ordinary1 RatioCube.gap195,ordinary1 RatioCube.gap196,ordinary1 RatioCube.gap197⟩⟩
  · exact ⟨⟨ordinary1 RatioCube.gap198,ordinary1 RatioCube.gap199,special RatioCube.gap200⟩,
      ⟨ordinary1 RatioCube.gap201,ordinary1 RatioCube.gap202,ordinary1 RatioCube.gap203⟩,
      ⟨ordinary1 RatioCube.gap204,ordinary1 RatioCube.gap205,ordinary1 RatioCube.gap206⟩⟩
  · exact ⟨⟨ordinary1 RatioCube.gap207,ordinary1 RatioCube.gap208,special RatioCube.gap209⟩,
      ⟨ordinary1 RatioCube.gap210,ordinary1 RatioCube.gap211,ordinary1 RatioCube.gap212⟩,
      ⟨ordinary1 RatioCube.gap213,ordinary1 RatioCube.gap214,ordinary1 RatioCube.gap215⟩⟩
  · exact ⟨⟨ordinary1 RatioCube.gap216,ordinary1 RatioCube.gap217,special RatioCube.gap218⟩,
      ⟨ordinary1 RatioCube.gap219,ordinary1 RatioCube.gap220,ordinary1 RatioCube.gap221⟩,
      ⟨ordinary1 RatioCube.gap222,ordinary1 RatioCube.gap223,ordinary1 RatioCube.gap224⟩⟩
  · exact ⟨⟨ordinary1 RatioCube.gap225,ordinary1 RatioCube.gap226,special RatioCube.gap227⟩,
      ⟨ordinary1 RatioCube.gap228,ordinary1 RatioCube.gap229,ordinary1 RatioCube.gap230⟩,
      ⟨ordinary1 RatioCube.gap231,ordinary1 RatioCube.gap232,ordinary1 RatioCube.gap233⟩⟩
  · exact ⟨⟨ordinary1 RatioCube.gap234,ordinary1 RatioCube.gap235,special RatioCube.gap236⟩,
      ⟨ordinary1 RatioCube.gap237,ordinary1 RatioCube.gap238,ordinary1 RatioCube.gap239⟩,
      ⟨ordinary1 RatioCube.gap240,ordinary1 RatioCube.gap241,ordinary1 RatioCube.gap242⟩⟩
  · exact ⟨⟨ordinary1 RatioCube.gap243,ordinary1 RatioCube.gap244,special RatioCube.gap245⟩,
      ⟨ordinary1 RatioCube.gap246,ordinary1 RatioCube.gap247,ordinary1 RatioCube.gap248⟩,
      ⟨ordinary1 RatioCube.gap249,ordinary1 RatioCube.gap250,ordinary1 RatioCube.gap251⟩⟩
  · exact ⟨⟨ordinary1 RatioCube.gap252,ordinary1 RatioCube.gap253,special RatioCube.gap254⟩,
      ⟨ordinary1 RatioCube.gap255,ordinary1 RatioCube.gap256,ordinary1 RatioCube.gap257⟩,
      ⟨ordinary1 RatioCube.gap258,ordinary1 RatioCube.gap259,ordinary1 RatioCube.gap260⟩⟩
  · exact ⟨⟨ordinary1 RatioCube.gap261,ordinary1 RatioCube.gap262,special RatioCube.gap263⟩,
      ⟨ordinary1 RatioCube.gap264,ordinary1 RatioCube.gap265,ordinary1 RatioCube.gap266⟩,
      ⟨ordinary1 RatioCube.gap267,ordinary1 RatioCube.gap268,ordinary1 RatioCube.gap269⟩⟩
  · exact ⟨⟨ordinary1 RatioCube.gap270,ordinary1 RatioCube.gap271,special RatioCube.gap272⟩,
      ⟨ordinary1 RatioCube.gap273,ordinary1 RatioCube.gap274,ordinary1 RatioCube.gap275⟩,
      ⟨ordinary1 RatioCube.gap276,ordinary1 RatioCube.gap277,ordinary1 RatioCube.gap278⟩⟩
  · exact ⟨⟨ordinary1 RatioCube.gap279,ordinary1 RatioCube.gap280,special RatioCube.gap281⟩,
      ⟨ordinary1 RatioCube.gap282,ordinary1 RatioCube.gap283,ordinary1 RatioCube.gap284⟩,
      ⟨ordinary1 RatioCube.gap285,ordinary1 RatioCube.gap286,ordinary1 RatioCube.gap287⟩⟩

def boxes (p : Species) :=
  ∀ t ∈ ({0,1} : Set ℝ), ∀ l ∈ ({0,1} : Set ℝ), ∀ d ∈ ({0,1} : Set ℝ),
  ∀ i ∈ ({0,1} : Set ℝ), ∀ n ∈ ({0,1} : Set ℝ), box p t l d i n 0 ∧ box p t l d i n 1

theorem around : ∀ᶠ p in 𝓝 sample, boxes p := by
  unfold boxes
  apply (eventually_all_finite (by simp)).mpr
  intro t ht
  apply (eventually_all_finite (by simp)).mpr
  intro l hl
  apply (eventually_all_finite (by simp)).mpr
  intro d hd
  apply (eventually_all_finite (by simp)).mpr
  intro i hi
  apply (eventually_all_finite (by simp)).mpr
  intro n hn
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
  rcases ht with rfl|rfl
  · exact (box00 hl hd hi hn).and (box01 hl hd hi hn)
  exact (box10 hl hd hi hn).and (box11 hl hd hi hn)

#print axioms around
end Partition
end
end GlobalEnvZ.Crossing.Net
