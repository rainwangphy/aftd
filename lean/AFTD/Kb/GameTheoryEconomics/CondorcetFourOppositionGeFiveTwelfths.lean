import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankFiniteFamily
import AFTD.Kb.GameTheoryEconomics.CondorcetOppositionOfJointScores
import AFTD.Kb.GameTheoryEconomics.CondorcetFourRankSchedule
import AFTD.Kb.GameTheoryEconomics.CondorcetRankUnionByLocalExposure

/-!
# condorcet_four_opposition_ge_five_twelfths

Topic: social_choice   Node: c983daae13e7

Provenance: helper lemma. A step toward OP-4157; the transfer in hexagon:2611.00898v1 gives about 0.4119 for four seats

There is an election with at least one voter in which, for every set S of at most four candidates, some candidate outside S is ranked above every member of S by at least 5/12 of the voters.
-/

open Finset
set_option maxHeartbeats 3000000

theorem condorcet_four_opposition_ge_five_twelfths :
    ∃ (n m : ℕ) (P : Fin n → Equiv.Perm (Fin m)), 0 < n ∧
      ∀ S : Finset (Fin m), S.card ≤ 4 → ∃ a, a ∉ S ∧
        5 * n ≤ 12 * (Finset.univ.filter fun v => ∀ b ∈ S, P v a < P v b).card := by
  classical
  obtain ⟨c,hc,family⟩ := condorcet_rank_finite_family 1000000000000 14 460
    (by decide) (by decide)
  obtain ⟨B,Y,zero,area,mono,lip,conv,base,large,step,tail⟩ :=
    condorcet_four_rank_schedule (10000*c)
  have size : 100000000 * (10000*c) = 1000000000000*c := by ring
  rw [size] at area
  simp only [size] at base large step
  obtain ⟨m,hm,s,H,nest,gate,attack⟩ := family 10000 (by decide) B zero mono lip conv
  have step' (j : ℕ) (hj : j < 460) (t : ℕ) (ht : t < 14) :
      1000000000000*c ≤ Y (j+1) (t+1) ∨
        10000 * Y (j+1) t + B (Y j 4) + 10000 * (14*c) ≤
        10000 * Y (j+1) (t+1) + B (Y j 4 + Y (j+1) t - Y j (t+4)) := by
    specialize step j hj t ht
    omega
  have all := condorcet_rank_union_by_local_exposure (Q:=10000) (by decide)
    B mono lip conv Y base large step' H nest gate
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  letI : Nonempty (Fin (1000000000000*c)) := ⟨⟨0,by omega⟩⟩
  apply condorcet_opposition_of_joint_scores s
  intro T hT ht
  let t (i : Fin 4) := T.toList.getD i.val hT.choose
  have cover (y) (hy : y ∈ T) : ∃ i, t i = y := by
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hy)
    have hi' : i < 4 := by rw [length_toList] at hi; omega
    exact ⟨⟨i,hi'⟩,(List.getD_eq_getElem _ _ hi).trans he⟩
  obtain ⟨x,A,pay,win⟩ := attack t
  let W := univ.image t
  let bad := W.biUnion (H 460)
  have low : bad.card ≤ 75940*(10000*c) := by
    rw [← tail]
    exact all 460 le_rfl _ W (card_image_le.trans (by simp))
  refine ⟨x,?_⟩
  have enough : 5 * Fintype.card (Fin (1000000000000*c)) ≤ 12*(A \ bad).card := by
    rw [Fintype.card_fin]
    have eq := card_sdiff_add_card_inter A bad
    have sub : (A ∩ bad).card ≤ bad.card := card_le_card inter_subset_right
    omega
  refine enough.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro v hv
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hv
  have avoid : ∀ i, v ∉ H 460 (t i) :=
    fun i hi => hb (mem_biUnion.mpr ⟨_,mem_image_of_mem _ (mem_univ i),hi⟩)
  apply (@mem_filter _ (fun u => ∀ y ∈ T, s y u < s x u) (fun _ => Finset.decidableDforallFinset) univ v).mpr
  refine ⟨mem_univ _,?_⟩
  intro y hy
  obtain ⟨i,rfl⟩ := cover _ hy
  exact win v ha avoid i
