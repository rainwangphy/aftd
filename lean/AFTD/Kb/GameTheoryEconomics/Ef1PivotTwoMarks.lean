import AFTD.Prelude

/-!
# ef1_pivot_two_marks

Topic: fair_division   Node: 4d10d1959f3d

Provenance: helper lemma. Helper for OP-4560. Analyze the assumptions on bundles of size at most two in Table 2 of https://hexagonmath.org/2612.03439v2.

For 4 ≤ n ≤ 7 let q be one of n+2 items, and suppose each of n agents requests an item r(i) other than q. There exist two distinct items a and b different from q and an agent c such that among agents other than c, any two requesting the same item outside {a,b} are equal.
-/

open Finset

theorem ef1_pivot_two_marks {n : ℕ} (hn : 4 ≤ n) (hu : n ≤ 7)
    (q : Fin (n + 2)) (r : Fin n → Fin (n + 2)) (hr : ∀ i, r i ≠ q) :
    ∃ a b : Fin (n + 2), ∃ c : Fin n, a ≠ q ∧ b ≠ q ∧ a ≠ b ∧
      ∀ i j, i ≠ c → j ≠ c → r i ≠ a → r i ≠ b → r i = r j → i = j := by
  let T := (univ : Finset (Fin (n + 2))).erase q
  let F := fun x : Fin (n + 2) => (univ : Finset (Fin n)).filter (fun i => r i = x)
  let D := T.filter (fun x => 2 ≤ (F x).card)
  have hDT : D ⊆ T := filter_subset _ _
  have hdup (i j : Fin n) (hne : i ≠ j) (he : r i = r j) : r i ∈ D := by
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨hr i, mem_univ _⟩, ?_⟩
    exact one_lt_card.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩,
      j, mem_filter.mpr ⟨mem_univ _, he.symm⟩, hne⟩
  have hsize (k : ℕ) (hk : ∀ x ∈ D, k ≤ (F x).card) : D.card * k ≤ n := by
    calc
      D.card * k = ∑ _x ∈ D, k := by simp
      _ ≤ ∑ x ∈ D, (F x).card := Finset.sum_le_sum hk
      _ = (univ.filter (fun i : Fin n => r i ∈ D)).card :=
        sum_card_fiberwise_eq_card_filter univ D r
      _ ≤ (univ : Finset (Fin n)).card := card_le_card (filter_subset _ _)
      _ = n := by simp
  have hcover : ∃ E : Finset (Fin (n + 2)), ∃ c : Fin n, E ⊆ T ∧ E.card ≤ 2 ∧
      ∀ i j, i ≠ c → j ≠ c → i ≠ j → r i = r j → r i ∈ E := by
    by_cases hsmall : D.card ≤ 2
    · exact ⟨D, ⟨0, by omega⟩, hDT, hsmall, fun i j _ _ => hdup i j⟩
    have htwo : ∀ x ∈ D, 2 ≤ (F x).card := fun _ h => (mem_filter.mp h).2
    have hmax := hsize 2 htwo
    have ex : ∃ x ∈ D, (F x).card = 2 := by
      by_contra! h
      have hthree : ∀ x ∈ D, 3 ≤ (F x).card := by
        intro x hx
        have := htwo x hx
        have := h x hx
        omega
      have := hsize 3 hthree
      omega
    obtain ⟨x,hx,hcard⟩ := ex
    obtain ⟨c,d,_,hcd⟩ := card_eq_two.mp hcard
    refine ⟨D.erase x, c, (erase_subset _ _).trans hDT, ?_, ?_⟩
    · rw [card_erase_of_mem hx]
      omega
    intro i j hi hj hij he
    refine mem_erase.mpr ⟨?_, hdup i j hij he⟩
    intro hix
    have him : i ∈ F x := mem_filter.mpr ⟨mem_univ _, hix⟩
    have hjm : j ∈ F x := mem_filter.mpr ⟨mem_univ _, he.symm.trans hix⟩
    rw [hcd, mem_insert, mem_singleton] at him hjm
    exact hij ((him.resolve_left hi).trans (hjm.resolve_left hj).symm)
  obtain ⟨E,c,hET,hEc,hEcovers⟩ := hcover
  have hT : 2 ≤ T.card := by
    unfold T
    rw [card_erase_of_mem (mem_univ q), card_univ, Fintype.card_fin]
    omega
  obtain ⟨W,hEW,hWT,hW⟩ := exists_subsuperset_card_eq hET hEc hT
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hW
  have ha : a ∈ T := hWT (by simp)
  have hb : b ∈ T := hWT (by simp)
  refine ⟨a,b,c,(mem_erase.mp ha).1,(mem_erase.mp hb).1,hab,?_⟩
  intro i j hi hj hia hib he
  by_contra hij
  have hm := hEW (hEcovers i j hi hj hij he)
  rw [mem_insert, mem_singleton] at hm
  exact hm.elim hia hib
