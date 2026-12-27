import AFTD.Prelude

/-!
# balanced_chain_vc_fiber

Topic: combinatorics   Node: b1cdc23ffdd6

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, on the size question in Section 7 of arXiv:2612.39219.

Let G be a family of subsets of an alphabet crossed with t indices. If N length-k words have a common member of G containing more than t/h partners per letter, and L length-k words of pairs lie in some common member, then N t^k is at most h^k L. A heavy letter means t is strictly less than h times the partner count.
-/

open Finset in
theorem balanced_chain_vc_fiber {α : Type} [Fintype α] [DecidableEq α]
    (t h k : ℕ) (G : Finset (Finset (α × Fin t))) :
    (univ.filter (fun x : Fin k → α => ∃ A ∈ G,
      ∀ i, t < h * (univ.filter (fun j => (x i,j) ∈ A)).card)).card * t^k ≤
      h^k * (univ.filter (fun y : Fin k → α × Fin t => ∃ A ∈ G, ∀ i, y i ∈ A)).card := by
  classical
  let Y := univ.filter (fun y : Fin k → α × Fin t => ∃ A ∈ G, ∀ i, y i ∈ A)
  let X := univ.filter (fun x : Fin k → α => ∃ A ∈ G,
    ∀ i, t < h * (univ.filter (fun j => (x i,j) ∈ A)).card)
  let f := fun (y : Fin k → α × Fin t) (i : Fin k) => (y i).1
  have mass (x : Fin k → α) (hx : x ∈ X) :
      t^k ≤ h^k * (Y.filter (fun y => f y = x)).card := by
    obtain ⟨A,ha,heavy⟩ := (mem_filter.mp hx).2
    let V := fun i => univ.filter (fun j : Fin t => (x i,j) ∈ A)
    have sub : (Fintype.piFinset V).card ≤ (Y.filter (fun y => f y = x)).card := by
      apply card_le_card_of_injOn (fun z i => (x i,z i))
      · intro z hz
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,A,ha,
          fun i => (mem_filter.mp (Fintype.mem_piFinset.mp hz i)).2⟩,rfl⟩
      · intro z _ w _ hw
        exact funext fun i => (Prod.mk.inj (congrFun hw i)).2
    apply le_trans _ (Nat.mul_le_mul_left _ sub)
    rw [Fintype.card_piFinset]
    calc
      t^k = ∏ _i : Fin k, t := by simp
      _ ≤ ∏ i, h * (V i).card := prod_le_prod' fun i _ => (heavy i).le
      _ = h^k * ∏ i, (V i).card := by rw [prod_mul_distrib]; simp
  calc
    X.card * t^k = ∑ _x ∈ X, t^k := by simp
    _ ≤ ∑ x ∈ X, h^k * (Y.filter (fun y => f y = x)).card := sum_le_sum mass
    _ ≤ h^k * Y.card := by
      rw [← mul_sum,sum_card_fiberwise_eq_card_filter]
      exact Nat.mul_le_mul_left _ (card_filter_le _ _)
