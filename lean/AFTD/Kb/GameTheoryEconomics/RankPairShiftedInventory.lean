import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.UnitRankColorPairs

/-!
# rank_pair_shifted_inventory

Topic: social_choice   Node: 461d12dbfd19

Provenance: helper lemma. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2, https://arxiv.org/pdf/2612.15764#page=17. Two rank inventories shifted by one.

Suppose n pairs of natural numbers use the labels zero through n−1 once each and one through n once each, tested against every integer-valued function. Subtract one from every pair sum. The resulting list is the coordinatewise sum of two permutations of the zero-based ranks on n elements.
-/

open Finset

theorem rank_pair_shifted_inventory (n : ℕ) (T : Fin n → Fin 2 → ℕ)
    (h : ∀ f : ℕ → ℤ, (∑ i, ∑ v, f (T i v)) =
      (∑ r : Fin n, f r.val) + ∑ r : Fin n, f (r.val+1)) :
    ∃ C D : Equiv.Perm (Fin n), ∀ i,
      (C i).val + (D i).val + 1 = T i 0 + T i 1 := by
  let W : Fin (n+1) → Fin 2 → ℕ := Fin.cons ![0,n] T
  have reg (f : ℕ → ℤ) : (∑ j, ∑ v, f (W j v)) = 2 * ∑ j : Fin (n+1), f j.val := by
    have a : (∑ j : Fin (n+1), f j.val) = f 0 + ∑ j : Fin n, f (j.val+1) := by
      rw [Fin.sum_univ_succ]
      rfl
    have b : (∑ j : Fin (n+1), f j.val) = (∑ j : Fin n, f j.val) + f n := by
      rw [Fin.sum_univ_castSucc]
      rfl
    rw [Fin.sum_univ_succ]
    simp only [W,Fin.cons_zero,Fin.cons_succ,h]
    rw [Fin.sum_univ_two]
    change f 0 + f n + _ = _
    omega
  obtain ⟨C,P,dec⟩ := unit_rank_color_pairs (n+1) W reg
  let J (v : Fin 2) := (C 0).symm v
  have dep (v : Fin 2) : (P (J v) 0).val = (![0,n] : Fin 2 → ℕ) v := by
    rw [← dec]
    simp [J,W]
  have t (i : Fin n) : (P (J 1) (Fin.succ i)).val < n := by
    have z : (P (J 1) 0).val = n := dep 1
    have e := (P (J 1)).injective.ne (Fin.succ_ne_zero i)
    omega
  have u (i : Fin n) : 0 < (P (J 0) (Fin.succ i)).val := by
    have z : (P (J 0) 0).val = 0 := dep 0
    have e := (P (J 0)).injective.ne (Fin.succ_ne_zero i)
    omega
  let X (i : Fin n) : Fin n := ⟨(P (J 1) i.succ).val,t i⟩
  let Y (i : Fin n) : Fin n := ⟨(P (J 0) i.succ).val-1,by have := u i; have := (P (J 0) i.succ).isLt; omega⟩
  have ix : Function.Injective X := by
    intro i j e
    exact Fin.succ_injective _ ((P (J 1)).injective (Fin.ext (congrArg (@Fin.val n) e)))
  have iy : Function.Injective Y := by
    intro i j e
    apply Fin.succ_injective n
    apply (P (J 0)).injective
    have := u i
    have := u j
    have v : (P (J 0) i.succ).val-1 = (P (J 0) j.succ).val-1 := congrArg (@Fin.val n) e
    omega
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp ix),
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp iy),fun i => ?_⟩
  have s : (∑ v, (P (J v) i.succ).val) = ∑ v, T i v := by
    change (∑ v, (P ((C 0).symm v) i.succ).val) = _
    rw [Equiv.sum_comp (C 0).symm (fun v => (P v i.succ).val)]
    simp only [← dec]
    rw [Equiv.sum_comp (C i.succ) (W i.succ)]
    simp only [W,Fin.cons_succ]
  rw [Fin.sum_univ_two,Fin.sum_univ_two] at s
  change (P (J 1) i.succ).val + ((P (J 0) i.succ).val-1) + 1 = _
  have := u i
  omega
