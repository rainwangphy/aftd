import AFTD.Prelude

/-!
# f3_escape_comp

Topic: combinatorics   Node: 7e59f80b22d5

Provenance: helper lemma. Counting step for OP-4857, arXiv:2612.49715, Conjecture 1.1.

For an injective map f and any map g on the ternary vector space, the number of points in S sent out by g after f is at most the sum of the numbers sent out by each map separately.
-/

theorem f3_escape_comp {n : ℕ} (S : Finset (Fin n → ZMod 3))
    (f g : (Fin n → ZMod 3) → (Fin n → ZMod 3)) (hf : Function.Injective f) :
    (S.filter (fun x => g (f x) ∉ S)).card ≤
      (S.filter (fun x => f x ∉ S)).card + (S.filter (fun x => g x ∉ S)).card := by
  let T := S.filter (fun x => g (f x) ∉ S)
  rw [← Finset.card_filter_add_card_filter_not (s := T) (fun x => f x ∈ S), add_comm]
  apply Nat.add_le_add
  · apply Finset.card_le_card
    intro x hx
    obtain ⟨ht,hout⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,hout⟩
  · refine Finset.card_le_card_of_injOn f ?_ hf.injOn
    intro x hx
    obtain ⟨ht,hin⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hin,(Finset.mem_filter.mp ht).2⟩
