import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RankPairProtectedSurplus
import AFTD.Kb.GameTheoryEconomics.RankPairSubsetTransfer

/-!
# rank_pair_single_anchor

Topic: social_choice   Node: 691ecdca1d17

Provenance: original. Related work: OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2, https://arxiv.org/pdf/2612.15764#page=17. One point toward a row containing rank zero. The other extreme is unrestricted.

If A and B are permutations of zero through n−1 and A(y) is zero, then for any x one may decrease the sum at x by one and increase the sum at y by one, still obtaining a sum of two permutations. Only one endpoint needs a prescribed rank.
-/

open Finset

theorem rank_pair_single_anchor (n : ℕ) (A B : Equiv.Perm (Fin n)) (x y : Fin n)
    (lo : (A y).val = 0) :
    ∃ C D : Equiv.Perm (Fin n), ∀ i,
      (C i).val + (D i).val + (if i = x then 1 else 0) =
      (A i).val + (B i).val + (if i = y then 1 else 0) := by
  by_cases e : x = y
  · exact ⟨A,B,by simp [e]⟩
  let T (i) := (A i).val + (B i).val - if i = x then 1 else 0
  have ax := A.injective.ne e
  have old (i) : (A i).val + (B i).val = T i + if i = x then 1 else 0 := by
    unfold T
    split
    · subst i; omega
    omega
  have tag : ∀ i ∈ ({y} : Finset _), i ≠ x → (A i).val = 0 ∨ (B i).val = 0 := by
    simp [lo]
  obtain ⟨C,D,z,hit,guard,tot⟩ := rank_pair_protected_surplus n T {y} (fun _ => 0)
    ⟨A,B,x,tag,old⟩
  by_cases yz : y = z
  · subst z
    exact ⟨C,D,fun i => by have := tot i; have := old i; omega⟩
  have hz : (C z).val = 0 := hit.resolve_left (by simpa using Ne.symm yz)
  have hd : (D y).val = 0 := (guard y (mem_singleton_self _) yz).resolve_left
    (by have := C.injective.ne yz; omega)
  obtain ⟨E,F,q⟩ := rank_pair_subset_transfer n D C {C z}
  refine ⟨E,F,fun i => ?_⟩
  have a : C i ∈ ({C z} : Finset _) ↔ i = z := by simp [C.injective.eq_iff]
  have b : D i ∈ ({C z} : Finset _) ↔ i = y := by
    rw [show C z = D y from Fin.ext (hz.trans hd.symm),mem_singleton,D.injective.eq_iff]
  have p := q i
  simp only [a,b] at p
  have := old i
  have := tot i
  omega
