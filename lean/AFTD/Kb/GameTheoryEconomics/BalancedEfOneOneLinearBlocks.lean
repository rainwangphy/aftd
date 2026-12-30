import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedTripleLinearRamsey
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneOfSingleBadCore
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# balanced_ef_one_one_linear_blocks

Topic: fair_division   Node: 2a709b1507a4

Provenance: helper lemma. IN-3445, OP-3985, Balanced Fair Division, arXiv:2612.29275 §7. Towards balanced_triple_disjoint_rank_single_bad for four items per owner. Allocation corollary of the exact linear block matching threshold. It does not impose a matching bound on the high triples.

For n positive, take 4n items, arbitrary observer valuations and thresholds. Assume blocks of size at most 2n+1 intersect pairwise in at most one point, and each quartet whose four triples all exceed the threshold of some one observer lies in a block. Suppose a forbidden family L has matching number less than n and every matching of n triples avoiding L and lying in no block can be assigned injectively to owners who meet their thresholds on their assigned triples. Then a complete EF[1,1] allocation with four items each exists.
-/

theorem balanced_ef_one_one_linear_blocks (n : ℕ) (hn : 0 < n)
    (v : Fin n → Finset (Fin (4*n)) → ℝ) (t : Fin n → ℝ)
    (B : Finset (Finset (Fin (4*n)))) (L : Finset (Fin (4*n)) → Prop)
    (linear : ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → (X ∩ Y).card ≤ 1)
    (cap : ∀ X ∈ B, X.card ≤ 2*n+1)
    (attack : ∀ i, ∀ Q : Finset (Fin (4*n)), Q.card = 4 →
      (∀ e ⊆ Q, e.card = 3 → t i < v i e) → ∃ X ∈ B, Q ⊆ X)
    (rank : ∀ M : Finset (Finset (Fin (4*n))),
      (∀ e ∈ M, e.card = 3 ∧ L e) →
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) → M.card < n)
    (owners : ∀ M : Finset (Finset (Fin (4*n))), M.card = n →
      (∀ e ∈ M, e.card = 3 ∧ ¬ L e ∧ ∀ X ∈ B, ¬ e ⊆ X) →
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) →
      ∃ g : ↥M → Fin n, Function.Injective g ∧ ∀ e : ↥M, t (g e) ≤ v (g e) e.val) :
    ∃ σ : Fin (4*n) → Fin n,
      (∀ i, (bundle_of σ i).card = 4) ∧
      ∀ i j : Fin n, ∃ X ⊆ bundle_of σ i, ∃ Y ⊆ bundle_of σ j,
        X.card ≤ 1 ∧ Y.card ≤ 1 ∧
        v i (bundle_of σ j \ Y) ≤ v i (bundle_of σ i \ X) := by
  classical
  have cap' : ∀ X ∈ B, (Finset.univ ∩ X).card ≤ 2*n+1 := by
    simpa using cap
  obtain ⟨M,cm,row,dis,col⟩ := (balanced_triple_linear_ramsey n Finset.univ
    (by simp) B linear).mp cap' L
  have ok : ∀ e ∈ M, ¬ L e := by
    rcases col with h | h
    · have bad := rank M (fun e he => ⟨(row e he).2.1,h e he⟩) dis
      omega
    exact h
  obtain ⟨g,inj,meets⟩ := owners M cm (fun e he =>
    ⟨(row e he).2.1,ok e he,(row e he).2.2⟩) dis
  let a : ↥M ≃ Fin n := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,by simp [cm]⟩)
  let C := fun i => (a.symm i).val
  have mc (i) : C i ∈ M := (a.symm i).property
  have good (i) : t i ≤ v i (C i) := by
    have h : t (a (a.symm i)) ≤ v (a (a.symm i)) (C i) := meets (a.symm i)
    rwa [a.apply_symm_apply] at h
  have cards (i) : (C i).card = 3 := (row _ (mc i)).2.1
  have safe (j d) (hd : ∀ i, d ∉ C i) (i) :
      ∃ Y ⊆ insert d (C j), Y.card = 3 ∧ v i Y ≤ v i (C i) := by
    by_contra! bad
    obtain ⟨X,hX,sub⟩ := attack i (insert d (C j))
      (by rw [Finset.card_insert_of_notMem (hd j), cards])
      (fun e he ce => (good i).trans_lt (bad e he ce))
    exact (row _ (mc j)).2.2 X hX ((Finset.subset_insert d (C j)).trans sub)
  refine balanced_ef_one_one_of_single_bad_core n 3 hn v C cards ?_
    ⟨⟨0,hn⟩,safe _⟩ ?_
  · intro i j ne
    exact dis _ (mc i) _ (mc j) (fun eq => ne (a.symm.injective (Subtype.ext eq)))
  intro j d e hd _ h _
  obtain ⟨i,bad⟩ := h
  obtain ⟨Y,sub,c,le⟩ := safe j d hd i
  exact False.elim ((bad Y sub c).not_ge le)
