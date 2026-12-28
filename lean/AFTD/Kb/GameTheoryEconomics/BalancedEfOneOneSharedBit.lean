import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BundleOfPermuteAgents
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneBinary
import AFTD.Kb.GameTheoryEconomics.BalancedBitTwoChoices

/-!
# balanced_ef_one_one_shared_bit

Topic: fair_division   Node: cb53c5c98f1b

Provenance: original. Related work: OP-3985, IN-3145. Balanced Fair Division, arXiv:2612.29275, Theorems 2–3 and §7. Toward balanced_ef_one_one_arbitrary_valuations_exists. The paper covers identical preferences and prime-power populations. A one-reservation argument with two unrestricted observers via paths of exchanges and one shared predicate.

For any natural numbers n and m, two distinct agents a and b among n agents, real valuations on subsets of the m items for each agent, and a predicate p on such subsets, suppose that for every agent i other than a and b, any two sets with the same truth value under p have equal value to i. There is a complete allocation in which bundle sizes differ by at most one. For every ordered pair i,j one can delete at most one item from each of their bundles so that i values the remainder of its own bundle at least as highly as the remainder of j’s. The two deletions may be used simultaneously and may depend on the pair.
-/

open Finset BDel

theorem balanced_ef_one_one_shared_bit (n m : ℕ) (a b : Fin n) (hab : a ≠ b)
    (v : Fin n → Finset (Fin m) → ℝ) (p : Finset (Fin m) → Prop)
    (shared : ∀ i, i ≠ a → i ≠ b → ∀ X Y, (p X ↔ p Y) → v i X = v i Y) :
    ∃ σ : Fin m → Fin n,
      (∀ i j : Fin n, (bundle_of σ i).card ≤ (bundle_of σ j).card + 1) ∧
      ∀ i j : Fin n, ∃ X ⊆ bundle_of σ i, ∃ Y ⊆ bundle_of σ j,
        X.card ≤ 1 ∧ Y.card ≤ 1 ∧
        v i (bundle_of σ j \ Y) ≤ v i (bundle_of σ i \ X) := by
  classical
  have hn : 2 ≤ n := by
    have h : a.val ≠ b.val := fun e => hab (Fin.ext e)
    omega
  obtain ⟨σ,bal,⟨c,hc⟩,x,y,xy,hx,hy⟩ := balanced_bit_two_choices hn p (v a)
  choose C hC hbit using hc
  obtain ⟨f,_,best⟩ := exists_max_image univ (fun i => v b (C i)) ⟨b,mem_univ _⟩
  obtain ⟨u,uf,hu⟩ : ∃ u : Fin n, u ≠ f ∧ ∀ j, ∃ X Y,
      near (bundle_of σ u) X ∧ near (bundle_of σ j) Y ∧ v a Y ≤ v a X := by
    by_cases h : x = f
    · exact ⟨y, fun e => xy (h.trans e.symm), hy⟩
    exact ⟨x,h,hx⟩
  let r : Equiv.Perm (Fin n) := Equiv.swap a u
  have ra : r a = u := Equiv.swap_apply_left _ _
  let e : Equiv.Perm (Fin n) := r.trans (Equiv.swap (r b) f)
  have ea : e a = u := by
    change Equiv.swap (r b) f (r a) = u
    have h₁ : r a ≠ r b := fun h => hab (r.injective h)
    have h₂ : r a ≠ f := fun h => uf (ra.symm.trans h)
    exact (Equiv.swap_apply_of_ne_of_ne h₁ h₂).trans ra
  have eb : e b = f := Equiv.swap_apply_left _ _
  have fair (i j : Fin n) : ∃ X Y, near (bundle_of σ (e i)) X ∧
      near (bundle_of σ (e j)) Y ∧ v i Y ≤ v i X := by
    by_cases ia : i = a
    · subst i
      rw [ea]
      exact hu (e j)
    by_cases ib : i = b
    · subst i
      rw [eb]
      exact ⟨_,_,hC f,hC (e j),best (e j) (mem_univ _)⟩
    exact ⟨_,_,hC (e i),hC (e j),
      (shared i ia ib _ _ ((hbit (e j)).trans (hbit (e i)).symm)).le⟩
  let τ (g : Fin m) := e.symm (σ g)
  have eq (i : Fin n) : bundle_of τ i = bundle_of σ (e i) :=
    bundle_of_permute_agents σ e i
  refine ⟨τ,?_,?_⟩
  · intro i j
    rw [eq i,eq j]
    exact bal _ _
  intro i j
  rw [eq i,eq j]
  obtain ⟨X,Y,own,other,le⟩ := fair i j
  refine ⟨bundle_of σ (e i) \ X,sdiff_subset,bundle_of σ (e j) \ Y,sdiff_subset,
    own.2,other.2,?_⟩
  rw [Finset.sdiff_sdiff_eq_self other.1,Finset.sdiff_sdiff_eq_self own.1]
  exact le
