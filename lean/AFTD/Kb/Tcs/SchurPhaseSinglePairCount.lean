import AFTD.Prelude

/-!
# schur_phase_single_pair_count

Topic: quantum   Node: 76452790bd82

Provenance: helper lemma. Helper for OP-4043 on unique finite phase decompositions under tensor powers. Compare arXiv:2003.14405, Section 5.

A binary control together with a singleton or unordered pair of distinct slots in a set of size m has (m+1)m possibilities.
-/

open Finset

theorem schur_phase_single_pair_count (m : ℕ) :
    Fintype.card (Bool × {s : Finset (Fin m) // s.card = 1 ∨ s.card = 2}) = (m+1)*m := by
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_subtype]
  have eq : univ.filter (fun s : Finset (Fin m) => s.card = 1 ∨ s.card = 2) =
      powersetCard 1 univ ∪ powersetCard 2 univ := by ext s; simp
  have dis : Disjoint (powersetCard 1 (univ : Finset (Fin m))) (powersetCard 2 univ) := by
    rw [disjoint_left]
    intro s h k
    have a := (mem_powersetCard.mp h).2
    have b := (mem_powersetCard.mp k).2
    omega
  rw [eq,card_union_of_disjoint dis,card_powersetCard,card_powersetCard,
    card_univ,Fintype.card_fin,← Nat.choose_succ_succ, mul_comm,← Nat.add_one_mul_choose_eq,
    Nat.choose_one_right]
