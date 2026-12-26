import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsSplit
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsPerm
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsMono
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# mms_eight_stock_sort

Topic: fair_division   Node: 057bc21fa6c3

Provenance: helper lemma. OP-4106, IN-2838, session 1 of subadditive_half_mms_five. Related results in arXiv:2502.05141 and arXiv:2612.31277 §4. For the application of mms_five_or_eight in state/campaigns/subadditive_half_mms_five/lifetimes.md.

For any packing of eight pairwise disjoint wins drawn from five rows, there is a permutation e of the five rows admitting a packing with one of the following multiplicity profiles in the order e(0),...,e(4), padding by trailing zeroes. The profiles are 6, 53, 44, 421, 331, 322, 4111, 2211, and 11111.
-/

namespace MmsEightSort
open Finset

theorem total (L : List (Fin 5)) : (∑ i : Fin 5, L.count i) = L.length := by
  induction L with
  | nil => simp
  | cons x L ih => simp [List.count_cons, beq_iff_eq, sum_add_distrib, ih]

theorem extractStock {m : ℕ} {W : Fin 5 → Finset (Fin m) → Prop}
    {L : List (Fin 5)} (p : mms_pack_slots W ∅ univ (L.map fun i => (i,false)))
    (e : Equiv.Perm (Fin 5)) (q : List (Fin 5))
    (h0 : q.count 0 ≤ L.count (e 0)) (h1 : q.count 1 ≤ L.count (e 1))
    (h2 : q.count 2 ≤ L.count (e 2)) (h3 : q.count 3 ≤ L.count (e 3))
    (h4 : q.count 4 ≤ L.count (e 4)) :
    mms_pack_slots W ∅ univ (q.map fun i => (e i,false)) := by
  have cnt (x : Fin 5) : (q.map e).count x ≤ L.count x := by
    obtain ⟨i,rfl⟩ := e.surjective x
    rw [List.count_map_of_injective q e e.injective]
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  have pe := List.subperm_append_diff_self_of_count_le (l₁ := q.map e) (l₂ := L)
    (fun x _ => cnt x)
  have hp := pe.symm.map (fun i => (i,false))
  rw [List.map_append, List.map_map] at hp
  obtain ⟨X,_,sx,_,_,hx,_,_,_⟩ := mms_pack_slots_split (mms_pack_slots_perm hp p)
  exact mms_pack_slots_mono hx sx (Subset.refl _)

theorem stocks {a b c d u : ℕ} (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c)
    (du : u ≤ d) (sum8 : a + (b + (c + (d + u))) = 8) :
    6 ≤ a ∨ (5 ≤ a ∧ 3 ≤ b) ∨ (4 ≤ a ∧ 4 ≤ b) ∨
    (4 ≤ a ∧ 2 ≤ b ∧ 1 ≤ c) ∨ (3 ≤ a ∧ 3 ≤ b ∧ 1 ≤ c) ∨
    (3 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c) ∨ (4 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d) ∨
    (2 ≤ a ∧ 2 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d) ∨
    (1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d ∧ 1 ≤ u) := by
  by_cases hu : 1 ≤ u
  · right; right; right; right; right; right; right; right; omega
  by_cases hd : 1 ≤ d
  · right; right; right; right; right; right
    by_cases hb : 2 ≤ b
    · right; left; omega
    · left; omega
  by_cases hc : 1 ≤ c
  · by_cases ha : 4 ≤ a
    · by_cases hb : 2 ≤ b
      · right; right; right; left; omega
      · left; omega
    · right; right; right; right; left; omega
  by_cases ha : 6 ≤ a
  · left; exact ha
  by_cases ha' : 5 ≤ a
  · right; left; omega
  right; right; left; omega

end MmsEightSort

open Finset
set_option maxHeartbeats 800000

theorem mms_eight_stock_sort {m : ℕ} {W : Fin 5 → Finset (Fin m) → Prop}
    {T : Fin 8 → Fin 5}
    (p : mms_pack_slots W ∅ univ (List.ofFn fun i => (T i,false))) :
    ∃ e : Equiv.Perm (Fin 5),
      mms_pack_slots W ∅ univ [(e 0,false),(e 0,false),(e 0,false),(e 0,false),(e 0,false),(e 0,false)] ∨
      mms_pack_slots W ∅ univ [(e 0,false),(e 0,false),(e 0,false),(e 0,false),(e 0,false),(e 1,false),(e 1,false),(e 1,false)] ∨
      mms_pack_slots W ∅ univ [(e 0,false),(e 0,false),(e 0,false),(e 0,false),(e 1,false),(e 1,false),(e 1,false),(e 1,false)] ∨
      mms_pack_slots W ∅ univ [(e 0,false),(e 0,false),(e 0,false),(e 0,false),(e 1,false),(e 1,false),(e 2,false)] ∨
      mms_pack_slots W ∅ univ [(e 0,false),(e 0,false),(e 0,false),(e 1,false),(e 1,false),(e 1,false),(e 2,false)] ∨
      mms_pack_slots W ∅ univ [(e 0,false),(e 0,false),(e 0,false),(e 1,false),(e 1,false),(e 2,false),(e 2,false)] ∨
      mms_pack_slots W ∅ univ [(e 0,false),(e 0,false),(e 0,false),(e 0,false),(e 1,false),(e 2,false),(e 3,false)] ∨
      mms_pack_slots W ∅ univ [(e 0,false),(e 0,false),(e 1,false),(e 1,false),(e 2,false),(e 3,false)] ∨
      mms_pack_slots W ∅ univ [(e 0,false),(e 1,false),(e 2,false),(e 3,false),(e 4,false)] := by
  let L := List.ofFn T
  let f : Fin 5 → OrderDual ℕ := fun i => OrderDual.toDual (L.count i)
  let e := Tuple.sort f
  let n := fun i => L.count (e i)
  have desc : Antitone n := by
    intro i j ij
    exact Tuple.monotone_sort f ij
  have sum8 : n 0 + (n 1 + (n 2 + (n 3 + n 4))) = 8 := by
    have h : (∑ i : Fin 5, n i) = 8 := by
      change (∑ i : Fin 5, L.count (e i)) = 8
      rw [Equiv.sum_comp e (fun i => L.count i), MmsEightSort.total]
      simp [L]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
    exact h
  have hp : mms_pack_slots W ∅ univ (L.map fun i => (i,false)) := by
    rw [List.ofFn_comp' T (fun i => (i,false))] at p
    exact p
  have pick := MmsEightSort.extractStock hp e
  refine ⟨e,?_⟩
  rcases MmsEightSort.stocks (desc (show (0 : Fin 5) ≤ 1 by decide))
      (desc (show (1 : Fin 5) ≤ 2 by decide)) (desc (show (2 : Fin 5) ≤ 3 by decide))
      (desc (show (3 : Fin 5) ≤ 4 by decide)) sum8 with
      h | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ |
      ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d,u⟩
  · left
    exact pick [0,0,0,0,0,0] h (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  · right; left
    exact pick [0,0,0,0,0,1,1,1] a b (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  · right; right; left
    exact pick [0,0,0,0,1,1,1,1] a b (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  · right; right; right; left
    exact pick [0,0,0,0,1,1,2] a b c (Nat.zero_le _) (Nat.zero_le _)
  · right; right; right; right; left
    exact pick [0,0,0,1,1,1,2] a b c (Nat.zero_le _) (Nat.zero_le _)
  · right; right; right; right; right; left
    exact pick [0,0,0,1,1,2,2] a b c (Nat.zero_le _) (Nat.zero_le _)
  · right; right; right; right; right; right; left
    exact pick [0,0,0,0,1,2,3] a b c d (Nat.zero_le _)
  · right; right; right; right; right; right; right; left
    exact pick [0,0,1,1,2,3] a b c d (Nat.zero_le _)
  · right; right; right; right; right; right; right; right
    exact pick [0,1,2,3,4] a b c d u
