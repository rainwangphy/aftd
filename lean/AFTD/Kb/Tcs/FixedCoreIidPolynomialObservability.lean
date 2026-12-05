import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWordPrefixOrder
import AFTD.Kb.Tcs.FixedCoreHullRecordCoupling
import AFTD.Kb.Tcs.FixedCoreRecordCount
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull

/-!
# fixed_core_iid_polynomial_observability

Topic: graphs   Node: 1057f3674baa

Provenance: helper lemma. Finite extraction of the terminal mass flags in arXiv:2612.02091v1, Corollary 4.6.

For two placements on the same finite tree with identical complete leaf-permutation laws, all polynomial statistics of independently sampled attachment words agree at every length r. A vertex word has unnormalized weight equal to the product of its sites’ attachment multiplicities, and every natural test of the entire prefix-hull cardinality sequence may be used.
-/

open Finset SimpleGraph
theorem finite_word_prefix_map {m r : ℕ} {V : Type*} [DecidableEq V]
    (f : Fin m → V) (w : Fin r → Fin m) (j : ℕ) :
    coreDrawPrefix (fun i => f (w i)) j = (coreDrawPrefix w j).image f := by
  classical
  ext x
  simp only [coreDrawPrefix_mem,mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨w i,⟨i,hi,rfl⟩,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨i,hi,rfl⟩ := hv
    exact ⟨_,hi,rfl⟩
open Finset SimpleGraph

noncomputable def iidCoreSignature {v r : ℕ} (G : SimpleGraph (Fin v)) (g : Fin r → Fin v) :
    Fin (r+1) → ℕ := fun k => (coreDrawHull G g k.val).card

theorem fixed_core_iid_hull_test_sum {v m r : ℕ} (G : SimpleGraph (Fin v)) (ht : G.IsTree)
    (a b : Fin m → Fin v) (hlaw : ∀ w, fixed_core_record_count G a w = fixed_core_record_count G b w)
    (T : (Fin (r+1) → ℕ) → ℕ) :
    (∑ x : Fin r → Fin m, T (iidCoreSignature G (fun i => a (x i)))) =
      ∑ x : Fin r → Fin m, T (iidCoreSignature G (fun i => b (x i))) := by
  classical
  obtain ⟨E,hE⟩ := fixed_core_hull_record_coupling G ht a b hlaw
  let F (c : Fin m → Fin v) (x : Fin r → Fin m) := T (iidCoreSignature G (fun i => c (x i)))
  have single (x : Fin r → Fin m) :
      (∑ p : Equiv.Perm (Fin m), F a (fun i => p (x i))) =
        ∑ p : Equiv.Perm (Fin m), F b (fun i => p (x i)) := by
    obtain ⟨e,N,hN,hx⟩ := finite_word_prefix_order x
    let L (c : Fin m → Fin v) (p : Equiv.Perm (Fin m)) :=
      T (fun k : Fin (r+1) => (coreDrawHull G (fun i => c (p i)) (N k.val)).card)
    let rot : Equiv.Perm (Equiv.Perm (Fin m)) :=
      {toFun := fun p => e.trans p
       invFun := fun p => e.symm.trans p
       left_inv := fun p => by ext; simp
       right_inv := fun p => by ext; simp}
    have H (c : Fin m → Fin v) (p : Equiv.Perm (Fin m)) :
        F c (fun i => p (x i)) = L c (rot p) := by
      unfold F L
      apply congrArg T
      funext k
      change (tree_metric_hull G (coreDrawPrefix (fun i => c (p (x i))) k.val)).card =
        (tree_metric_hull G (coreDrawPrefix (fun i => c (p (e i))) (N k.val))).card
      rw [finite_word_prefix_map (fun i => c (p i)) x,finite_word_prefix_map (fun i => c (p i)) e,
        hx k.val (by have := k.isLt; omega)]
    have Q (p : Equiv.Perm (Fin m)) : L b (E p) = L a p := by
      apply congrArg T
      funext k
      exact hE p _ (hN _)
    calc _ = ∑ p, L a (rot p) := sum_congr rfl fun p _ => H a p
         _ = ∑ p, L a p := Equiv.sum_comp rot (L a)
         _ = ∑ p, L b (E p) := sum_congr rfl fun p _ => (Q p).symm
         _ = ∑ p, L b p := Equiv.sum_comp E (L b)
         _ = ∑ p, L b (rot p) := (Equiv.sum_comp rot (L b)).symm
         _ = _ := sum_congr rfl fun p _ => (H b p).symm
  have aggregate (c : Fin m → Fin v) :
      (∑ x : Fin r → Fin m, ∑ p : Equiv.Perm (Fin m), F c (fun i => p (x i))) =
        Fintype.card (Equiv.Perm (Fin m)) * ∑ x, F c x := by
    rw [sum_comm]
    have H (p : Equiv.Perm (Fin m)) : (∑ x : Fin r → Fin m, F c (fun i => p (x i))) = ∑ x, F c x :=
      Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin r)) p) (F c)
    simp_rw [H]
    simp
  have H := (aggregate a).symm.trans ((sum_congr rfl (fun x _ => single x)).trans (aggregate b))
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos H

noncomputable def coreLocationWeight {V : Type*} [DecidableEq V] {m : ℕ} (a : Fin m → V) (x : V) : ℕ :=
  (univ.filter fun i => a i=x).card

theorem finite_word_weight_pushforward {L V I : Type*} [Fintype L] [Fintype V] [Fintype I] [DecidableEq I]
    [DecidableEq V] (a : L → V) (F : (I → V) → ℕ) :
    (∑ g : I → V, F g * ∏ i, (univ.filter (fun l => a l=g i)).card) =
      ∑ x : I → L, F (fun i => a (x i)) := by
  classical
  have box (g : I → V) : ∏ i, (univ.filter (fun l => a l=g i)).card =
        ∑ x : I → L, if (fun i => a (x i))=g then 1 else 0 := by
    simp_rw [Finset.card_filter, Fintype.prod_sum]
    apply sum_congr rfl
    intro x _
    by_cases h : (fun i => a (x i))=g
    · simp [h,fun i => congrFun h i]
    · have hn : ∃ i, a (x i)≠g i := by simpa [funext_iff] using h
      obtain ⟨i,hi⟩ := hn
      rw [if_neg h]
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  simp_rw [box,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp [mul_ite,eq_comm]

open Finset SimpleGraph in
theorem fixed_core_iid_polynomial_observability {v m r : ℕ} (G : SimpleGraph (Fin v)) (ht : G.IsTree)
    (a b : Fin m → Fin v) (hlaw : ∀ w, fixed_core_record_count G a w = fixed_core_record_count G b w)
    (T : (Fin (r+1) → ℕ) → ℕ) :
    (∑ g : Fin r → Fin v, T (iidCoreSignature G g) * ∏ i, coreLocationWeight a (g i)) =
      ∑ g : Fin r → Fin v, T (iidCoreSignature G g) * ∏ i, coreLocationWeight b (g i) := by
  unfold coreLocationWeight
  rw [finite_word_weight_pushforward a (fun g => T (iidCoreSignature G g)),
      finite_word_weight_pushforward b (fun g => T (iidCoreSignature G g))]
  exact fixed_core_iid_hull_test_sum G ht a b hlaw T
