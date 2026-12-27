import AFTD.Prelude

/-!
# condorcet_oblivious_tags

Topic: social_choice   Node: c98a5985c189

Provenance: helper lemma. OP-4157, IN-2930. Step for the one-voter sampling question in state/campaigns/condorcet_oblivious_sampling_ceiling.md. Used for condorcet_oblivious_three_shared.

For a prime p ≥ 5 there is a function on finite subsets of five-dimensional vectors over Z/p returning a vector. On each nonempty set with at most four members it is outside the set, agrees with every member in some coordinate, and commutes with every translation of the input set.
-/

open Finset
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem condorcet_oblivious_tags (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ h : Finset (Fin 5 → ZMod p) → (Fin 5 → ZMod p),
      ∀ S : Finset (Fin 5 → ZMod p), 1 ≤ S.card → S.card ≤ 4 →
        h S ∉ S ∧ (∀ x ∈ S, ∃ j : Fin 5, h S j = x j) ∧
        (∀ z : Fin 5 → ZMod p, h (S.image (fun x => x + z)) = h S + z) := by
  classical
  -- Give each member its own coordinate, leaving the last coordinate free.
  have pick (S : Finset (Fin 5 → ZMod p)) :
      ∃ a : Fin 5 → ZMod p, S.card ≤ 4 →
        a ∉ S ∧ ∀ x ∈ S, ∃ j : Fin 5, a j = x j := by
    by_cases hs : S.card ≤ 4
    · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
        (α := ↥S) (β := Fin 4) (by simpa using hs)
      let j : ↥S → Fin 5 := fun x => (f x).castSucc
      have hj : Function.Injective j :=
        (Fin.castSucc_injective 4).comp f.injective
      let V := S.image (fun x => x (Fin.last 4))
      have hv : V.card < (univ : Finset (ZMod p)).card := by
        rw [card_univ, ZMod.card]
        exact lt_of_le_of_lt card_image_le (by omega : S.card < p)
      obtain ⟨b, _, hb⟩ := exists_mem_notMem_of_card_lt_card hv
      let a := Function.extend j (fun x => x.val (j x)) (fun _ => b)
      have last : a (Fin.last 4) = b := by
        apply Function.extend_apply'
        rintro ⟨x, hx⟩
        exact Fin.castSucc_ne_last (f x) hx
      refine ⟨a, fun _ => ⟨?_, ?_⟩⟩
      · intro ha
        exact hb (mem_image.mpr ⟨a, ha, last⟩)
      · intro x hx
        exact ⟨j ⟨x, hx⟩, hj.extend_apply (fun y => y.val (j y)) (fun _ => b) ⟨x, hx⟩⟩
    · exact ⟨0, fun h => (hs h).elim⟩
  choose a ha using pick
  -- Select on the centered set, which is unchanged by a common translation.
  let c (S : Finset (Fin 5 → ZMod p)) (i : Fin 5) :=
    (∑ x ∈ S, x i) / (S.card : ZMod p)
  let N (S : Finset (Fin 5 → ZMod p)) := S.image (fun x => x - c S)
  refine ⟨fun S => a (N S) + c S, ?_⟩
  intro S hpos hsmall
  obtain ⟨hout, hcopy⟩ := ha (N S) (le_trans card_image_le hsmall)
  have mem (x) (hx : x ∈ S) : x - c S ∈ N S := mem_image_of_mem _ hx
  refine ⟨?_, ?_, ?_⟩
  · intro hx
    exact hout (by simpa only [add_sub_cancel_right] using mem _ hx)
  · intro x hx
    obtain ⟨i, hi⟩ := hcopy _ (mem x hx)
    exact ⟨i, by change a (N S) i + c S i = x i; rw [hi, Pi.sub_apply, sub_add_cancel]⟩
  · intro z
    have hinj : Function.Injective (fun x : Fin 5 → ZMod p => x + z) :=
      fun _ _ h => add_right_cancel h
    have hn : (S.card : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hpos (by omega)
    have hc : c (S.image (fun x => x + z)) = c S + z := by
      funext i
      dsimp only [c, Pi.add_apply]
      rw [sum_image hinj.injOn, card_image_of_injective S hinj]
      simp only [Pi.add_apply, sum_add_distrib, sum_const, nsmul_eq_mul,
        add_div, mul_div_cancel_left₀ _ hn]
    have he : N (S.image (fun x => x + z)) = N S := by
      unfold N
      rw [hc, image_image]
      apply image_congr
      intro x _
      simp only [Function.comp_apply, add_sub_add_right_eq_sub]
    dsimp only
    rw [he, hc, add_assoc]
