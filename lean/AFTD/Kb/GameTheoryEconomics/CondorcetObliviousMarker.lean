import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousTags

/-!
# condorcet_oblivious_marker

Topic: social_choice   Node: f7150074c50d

Provenance: helper lemma. OP-4157, IN-2930. Step for the one-voter sampling question in state/campaigns/condorcet_oblivious_sampling_ceiling.md. Used for condorcet_oblivious_three_shared.

For a prime p ≥ 5 put T=(Z/p)^5 and K={0,1,2}. There are functions h,b from finite subsets of T to T. For every set S of one to four tags h(S) lies outside S. Given four uniform tags y, set S=image(y) and V={h(S)} ∪ image(y on K). Both h(S) and h(V) have the uniform law, tested against every real function on T. For every y, b(V) belongs to V. If all four tags are pairwise distinct in each coordinate, b(S) is outside S and b(V)=h(S).
-/

open Finset
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem condorcet_oblivious_marker (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    let T := Fin 5 → ZMod p
    let K : Finset (Fin 4) := univ.erase 3
    ∃ h b : Finset T → T,
      (∀ S : Finset T, 1 ≤ #S → #S ≤ 4 → h S ∉ S) ∧
      (∀ f : T → ℝ, (𝔼 y : Fin 4 → T, f (h (univ.image y))) = 𝔼 a, f a) ∧
      (∀ f : T → ℝ, (𝔼 y : Fin 4 → T, f (h (insert (h (univ.image y)) (K.image y)))) =
          𝔼 a, f a) ∧
      (∀ y : Fin 4 → T,
        let S := univ.image y
        let V := insert (h S) (K.image y)
        b V ∈ V ∧ ((∀ i j : Fin 4, i ≠ j → ∀ k : Fin 5, y i k ≠ y j k) →
          b S ∉ S ∧ b V = h S)) := by
  classical
  intro T K
  obtain ⟨h,hh⟩ := condorcet_oblivious_tags p hp
  let ctr (S : Finset T) (a : T) := a ∈ S ∧ ∀ x ∈ S, ∃ k, a k = x k
  let b (S : Finset T) := if e : ∃ a, ctr S a then e.choose else h S
  have hb {S : Finset T} (e : ∃ a, ctr S a) : ctr S (b S) := by
    rw [show b S = e.choose by simp only [b, dif_pos e]]
    exact e.choose_spec
  let X (y : Fin 4 → T) := univ.image y
  let W (y : Fin 4 → T) := insert (h (X y)) (K.image y)
  have HX (y : Fin 4 → T) : 1 ≤ #(X y) ∧ #(X y) ≤ 4 := by
    exact ⟨card_pos.mpr ⟨y 0, mem_image_of_mem _ (mem_univ _)⟩,
      card_image_le.trans (by simp)⟩
  have HW (y : Fin 4 → T) : 1 ≤ #(W y) ∧ #(W y) ≤ 4 := by
    refine ⟨card_pos.mpr ⟨_,mem_insert_self _ _⟩, ?_⟩
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      (card_image_le.trans (show #K ≤ 3 by decide)) 1)
  have Tuni (F : (Fin 4 → T) → T) (he : ∀ y z, F (y + fun _ => z) = F y + z)
      (f : T → ℝ) : (𝔼 y, f (F y)) = 𝔼 a, f a := by
    calc
      _ = 𝔼 z : T, 𝔼 y, f (F y + z) := by
        rw [← Fintype.expect_const (ι := T) (𝔼 y, f (F y))]
        refine expect_congr rfl fun z _ => ?_
        symm
        exact Fintype.expect_equiv (Equiv.addRight (fun _ : Fin 4 => z)) _ _
          (fun y => congrArg f (he y z).symm)
      _ = _ := by
        rw [expect_comm]
        have e (y : Fin 4 → T) : (𝔼 z, f (F y + z)) = 𝔼 a, f a :=
          Fintype.expect_equiv (Equiv.addLeft (F y)) _ _ fun _ => rfl
        simp_rw [e]
        exact Fintype.expect_const _
  have transX (y : Fin 4 → T) (z : T) : h (X (y + fun _ => z)) = h (X y) + z := by
    rw [← (hh _ (HX y).1 (HX y).2).2.2 z]
    unfold X
    rw [image_image]
    rfl
  have transW (y : Fin 4 → T) (z : T) : h (W (y + fun _ => z)) = h (W y) + z := by
    rw [← (hh _ (HW y).1 (HW y).2).2.2 z]
    unfold W
    rw [transX, image_insert, image_image]
    rfl
  refine ⟨h,b,fun S h1 h2 => (hh S h1 h2).1, Tuni _ transX, Tuni _ transW, ?_⟩
  intro y
  have center : ctr (W y) (h (X y)) := by
    refine ⟨mem_insert_self _ _, ?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨0,rfl⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (hh _ (HX y).1 (HX y).2).2.1 _ (mem_image_of_mem _ (mem_univ _))
  have hw := hb (S := W y) ⟨_,center⟩
  refine ⟨hw.1, fun good => ?_⟩
  have sep (i : Fin 4) : ∃ j ∈ K, i ≠ j := by
    by_cases h : i = 0
    · exact ⟨1, by decide, by simp [h]⟩
    · exact ⟨0, by decide, h⟩
  have no : ¬∃ a, ctr (X y) a := by
    rintro ⟨a,ha,ha'⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,hij⟩ := sep i
    obtain ⟨k,hk⟩ := ha' _ (mem_image_of_mem y (mem_univ j))
    exact good i j hij k hk
  change b (X y) ∉ X y ∧ b (W y) = h (X y)
  constructor
  · simp only [b,dif_neg no]
    exact (hh _ (HX y).1 (HX y).2).1
  · rcases mem_insert.mp hw.1 with he | hi
    · exact he
    obtain ⟨i,_,hi⟩ := mem_image.mp hi
    obtain ⟨j,hj,hij⟩ := sep i
    obtain ⟨k,hk⟩ := hw.2 _ (mem_insert_of_mem (mem_image_of_mem y hj))
    rw [← hi] at hk
    exact (good i j hij k hk).elim
