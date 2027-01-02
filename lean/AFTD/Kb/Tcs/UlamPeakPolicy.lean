import AFTD.Prelude
import AFTD.Kb.Tcs.UlamGapMarkSum
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_peak_policy

Topic: combinatorics   Node: 27f5faa452e6

Provenance: helper lemma. OP-4544, IN-4040. arXiv:2403.02276 Conjecture 1 at common length three, arXiv:2612.40620 Section 6. Rank sums in ulam_three_anticode. Extend the insertion-branch and paired-level arguments of ulam_cross_extension_deficit using the level slack of OP-2807. See state/campaigns/ulam_three_anticode/rank-game.md.

On n labels consider the largest over gaps of the sum over a family of one plus the number of nonanchors in that gap. This score vanishes on the empty family, is the family size for the full anchor set, and admits the one-bonus recursion. At each proper anchor set one can choose a fresh label so that for every family the score is bounded by the sum over its insertion ranks of the child scores plus one of those child scores again.
-/

open Finset UBound
set_option maxHeartbeats 1000000
namespace UGapMark
variable {n : ℕ}

noncomputable def mass (F : Fam n) (S : Pool n) (i : ℕ) :=
  ∑ f ∈ F, wt S i f

noncomputable def peak (F : Fam n) (S : Pool n) :=
  (range (S.card+1)).sup (mass F S)

lemma witness (F : Fam n) (S : Pool n) : ∃ i ≤ S.card, peak F S = mass F S i := by
  obtain ⟨i,hi,e⟩ := exists_mem_eq_sup (s:=range (S.card+1))
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩ (mass F S)
  exact ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),e⟩

lemma le_peak (F : Fam n) (S : Pool n) {i : ℕ} (hi : i ≤ S.card) :
    mass F S i ≤ peak F S :=
  Finset.le_sup (f:=mass F S) (mem_range.mpr (Nat.lt_succ_of_le hi))

lemma nil_peak (S : Pool n) : peak (∅ : Fam n) S = 0 := by
  obtain ⟨i,_,h⟩ := witness (∅ : Fam n) S
  rw [h]
  exact sum_empty

lemma terminal (F : Fam n) : peak F univ = F.card := by
  obtain ⟨i,_,h⟩ := witness F univ
  rw [h]
  simp [mass,wt]

noncomputable def slice (F : Fam n) (S : Pool n) (x : Fin n) (i : ℕ) : Fam n :=
  F.filter fun a => rk a S x = i

lemma fixed {F : Fam n} {S : Pool n} {x : Fin n} {i : ℕ} {a f u : Word n}
    (af : ∀ z ∈ F, Same z a S) (hf : f ∈ slice F S x i) (hu : u ∈ slice F S x i) :
    Same u f (insert x S) := by
  obtain ⟨hm,e⟩ := mem_filter.mp hf
  obtain ⟨hn,h⟩ := mem_filter.mp hu
  have same := (af u hn).trans (af f hm).symm
  refine fillRank u f (insert x S) {x} (same.mono ?_) ?_
  · intro z hz
    obtain ⟨i',j⟩ := mem_sdiff.mp hz
    exact (mem_insert.mp i').resolve_left fun e' => j (mem_singleton.mpr e')
  intro z hz
  have zx := mem_singleton.mp (mem_inter.mp hz).2
  subst z
  simpa [rk,filter_insert] using h.trans e.symm

noncomputable def branches (V : Fam n → Pool n → ℕ) (F : Fam n) (S : Pool n) (x : Fin n) (u : ℕ) :=
  V (slice F S x u) (insert x S)

def Policy (p : ℕ) (V : Fam n → Pool n → ℕ) : Prop :=
  (∀ F, V F univ ≤ F.card) ∧ (∀ S, V ∅ S = 0) ∧
  (∀ S : Pool n, S.card < n → ∃ x ∉ S, ∀ F : Fam n, ∃ i < S.card+1,
    V F S ≤ (∑ u ∈ range (S.card+1), branches V F S x u) + p * branches V F S x i)

lemma next {S : Pool n} (small : S.card < n) : ∃ x : Fin n, x ∉ S := by
  by_contra! h
  have := card_le_card (show (univ : Pool n) ⊆ S from fun z _ => h z)
  rw [card_univ,Fintype.card_fin] at this
  omega

lemma layer_split (F : Fam n) (S : Pool n) {x : Fin n} (hx : x ∉ S)
    {i : ℕ} (hi : i ≤ S.card) :
    mass F S i ≤ (∑ u ∈ range (S.card+1), branches peak F S x u) + branches peak F S x i := by
  let T := insert x S
  have ts : T.card = S.card + 1 := card_insert_of_notMem hx
  have step (u : ℕ) :
      mass (slice F S x u) S i ≤ branches peak F S x u + if u = i then branches peak F S x u else 0 := by
    let H := slice F S x u
    have e (w : Word n) (hw : w ∈ H) : rk w S x = u := (mem_filter.mp hw).2
    by_cases eq : u = i
    · subst u
      rw [if_pos rfl]
      have z : mass H S i = mass H T i + mass H T (i+1) := by
        unfold mass
        rw [← sum_add_distrib]
        exact sum_congr rfl fun w hw => by rw [UGapMark.split S w hx i, if_pos (e w hw)]
      rw [z]
      exact Nat.add_le_add (le_peak H T (by omega)) (le_peak H T (by omega))
    rw [if_neg eq,add_zero]
    let j := if u < i then i+1 else i
    have z : mass H S i = mass H T j := by
      exact sum_congr rfl fun w hw => by rw [UGapMark.split S w hx i, e w hw, if_neg eq]
    rw [z]
    exact le_peak H T (by dsimp [j]; split <;> omega)
  have p : mass F S i = ∑ u ∈ range (S.card+1), mass (slice F S x u) S i := by
    unfold mass slice
    symm
    exact sum_fiberwise_of_maps_to (fun f _ => mem_range.mpr (Nat.lt_succ_of_le
      (show rk f S x ≤ S.card from card_le_card (filter_subset _ _)))) _
  rw [p]
  apply le_trans (sum_le_sum fun u _ => step u)
  rw [sum_add_distrib]
  simp [hi]

end UGapMark
open UGapMark

theorem ulam_peak_policy (n : ℕ) : UGapMark.Policy 1 (UGapMark.peak (n:=n)) := by
  refine ⟨fun F => (terminal F).le,nil_peak,?_⟩
  intro S small
  obtain ⟨x,hx⟩ := UGapMark.next small
  refine ⟨x,hx,?_⟩
  intro F
  obtain ⟨i,hi,e⟩ := witness F S
  refine ⟨i,Nat.lt_succ_of_le hi,?_⟩
  rw [one_mul]
  exact e.le.trans (layer_split F S hx hi)
