import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.BonsaiForestRow
import AFTD.Kb.Tcs.BonsaiHookRowCongruence
import AFTD.Kb.Tcs.BonsaiHookRow
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.G

/-!
# bonsai_leaf_prefix_recovery

Topic: combinatorics   Node: 1de857955b56

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 in the formulation of Corollary 7.7. IN-2257. Experiment 67051. Compare bonsai_local_hook_recovery.

Two inclusive ancestor orders on n vertices have at most L leaves each and every proper subtree has fewer than n−k vertices. Let M be positive and divisible by each positive integer through L, and suppose M times 2^(4L+1) is below n−k. If all hooks at orders n−i for i≤k agree, then the unweighted forest rows on the whole vertex sets agree at every one of those orders.
-/

namespace BonsaiLeaf
open Finset Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
variable {n L M : ℕ} {A B : Fin n → Fin n → Prop} {U V : Finset (Fin n)}

lemma liftRow {k : ℕ} (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (p : {x | x ∈ U ∧ ∀ y ∈ U, A x y → x=y}.ncard ≤ L)
    (q : {x | x ∈ V ∧ ∀ y ∈ V, B x y → x=y}.ncard ≤ L)
    (size : U.card=V.card) (hk : k ≤ U.card)
    (hm : 0 < M) (hl : ∀ i : ℕ, 0 < i → i ≤ L → i ∣ M)
    (hb : M*2^(4*L+1) < n-k)
    (he : bonsai_hook_moment A (n-k) = bonsai_hook_moment B (n-k))
    (h : ∀ i, U.card-k < i → i ≤ U.card → bonsai_forest_row A U i = bonsai_forest_row B V i)
    (ed : bonsai_hook_row A (n-k) - bonsai_hook_row B (n-k) =
      bonsai_forest_row A U (U.card-k) - bonsai_forest_row B V (U.card-k)) :
    bonsai_forest_row A U (U.card-k) = bonsai_forest_row B V (U.card-k) := by
  have diff (j : ℕ) : (bonsai_hook_row A (n-k)).coeff j - (bonsai_hook_row B (n-k)).coeff j =
      (bonsai_forest_row A U (U.card-k)).coeff j - (bonsai_forest_row B V (U.card-k)).coeff j := by
    rw [← coeff_sub,ed,coeff_sub]
  apply Polynomial.ext
  intro j
  induction j using Nat.strong_induction_on with
  | h j ind =>
    by_contra ne
    have b := bonsai_first_row_leaf_bound hA hB size p q (Nat.sub_le _ k) h j
    obtain ⟨u,t⟩ := b.2 (sub_ne_zero.mpr ne)
    have dv := bonsai_hook_row_congruence (m:=n-k) (j:=j) (L:=M) hA hB
      (by omega) (by omega) (by omega) (fun i hi hi' => hl i hi (by omega))
      he (fun i hi => sub_eq_zero.mp (by rw [diff,ind i hi,sub_self]))
    rw [diff] at dv
    have z := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (Int.natCast_ne_zero.mpr hm.ne')
      (sub_ne_zero.mpr ne))) ((dvd_abs _ _).mpr dv)
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg M)] at z
    have w := z.trans (mul_le_mul_of_nonneg_left b.1 (Int.natCast_nonneg M))
    have g : n-j ≤ M*2^(4*L+1) := by exact_mod_cast w
    omega

lemma oneRow {m : ℕ} (ha : is_bonsai_ancestor_order A)
    (s : ∀ x, ¬ (∀ y, A x y) → {y | A x y}.ncard < m) :
    bonsai_hook_row A m = bonsai_forest_row A univ m := by
  obtain ⟨r,hr⟩ := ha.2.2.2.1
  rw [bonsai_hook_row,bonsai_forest_row]
  refine sum_congr rfl fun T ht => ?_
  have e : (univ.filter fun x => ∀ y ∈ T, A x y) = {r} := by
    ext x
    rw [mem_filter,mem_singleton]
    refine ⟨fun b => ?_,by rintro rfl; exact ⟨mem_univ _,fun _ _ => hr _⟩⟩
    have t : ∀ y, A x y := by
      by_contra no
      have d : (↑T : Set (Fin n)) ⊆ {y | A x y} := fun y hy => b.2 y hy
      have f := (Set.ncard_le_ncard d).trans_lt (s x no)
      rw [Set.ncard_coe_finset,(mem_powersetCard.mp ht).2] at f
      exact (lt_irrefl _ f)
    exact ha.2.1 _ _ (t r) (hr x)
  have w : C (((univ.filter fun x => ∀ y ∈ T, A x y).card):ℤ) *
      (X:Polynomial ℤ)^(univ.filter (fun x => ∀ y ∈ T, ¬ A x y)).card =
        X^(univ.filter (fun x => ∀ y ∈ T, ¬ A x y)).card := by
    rw [e,card_singleton,Nat.cast_one,map_one,one_mul]
  convert w using 1 <;> congr 7
end
end BonsaiLeaf

theorem bonsai_leaf_prefix_recovery {n L M k : ℕ} {A B : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (p : {x | ∀ y, A x y → x=y}.ncard ≤ L)
    (q : {x | ∀ y, B x y → x=y}.ncard ≤ L)
    (s : ∀ x, ¬ (∀ y, A x y) → {y | A x y}.ncard < n-k)
    (t : ∀ x, ¬ (∀ y, B x y) → {y | B x y}.ncard < n-k)
    (hm : 0 < M) (hl : ∀ i : ℕ, 0 < i → i ≤ L → i ∣ M)
    (hb : M*2^(4*L+1) < n-k)
    (he : ∀ i ≤ k, bonsai_hook_moment A (n-i) = bonsai_hook_moment B (n-i)) :
    ∀ i ≤ k, bonsai_forest_row A Finset.univ (n-i) = bonsai_forest_row B Finset.univ (n-i) := by
  classical
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have e : (Finset.univ : Finset (Fin n)).card=n := by simp
    have a := BonsaiLeaf.oneRow (m:=n-i) hA (fun x h => (s x h).trans_le (by omega))
    have b := BonsaiLeaf.oneRow (m:=n-i) hB (fun x h => (t x h).trans_le (by omega))
    have z := BonsaiLeaf.liftRow (U:=Finset.univ) (V:=Finset.univ) (k:=i) (L:=L) hA hB
      (by simpa using p)
      (by simpa using q) rfl (by omega) hm hl (by omega) (he i hi)
      (fun j hj lj => by
        have u := ih (n-j) (by omega) (by omega)
        rwa [Nat.sub_sub_self (show j ≤ n by omega)] at u)
      (by rw [e,a,b])
    rwa [e] at z
