import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsPairOrientationNecessary
import AFTD.Kb.GameTheoryEconomics.MmsClassWinnerExists
import AFTD.Kb.GameTheoryEconomics.MmsPartitionOrZero
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MmsPairOrientation
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# subadditive_half_mms_pair_orientation

Topic: fair_division   Node: 6f9b259eaa5a

Provenance: original. Related work: Necessary condition for a counterexample to OP-4106, arXiv:2612.31277 §4. The disjointness graph of the partial allocations has an orientation with no transitive triangle, a graph condition discussed at https://math.stackexchange.com/questions/4557313.

For n at least three, m goods and normalized monotone subadditive real valuations, suppose there is no allocation giving all agents half their n-way maximin shares. Omit any two distinct agents. Form the family of pools P on which the other agents can be served, meaning there exists an allocation whose bundles restricted to P all meet their thresholds for these agents. This family satisfies mms_pair_orientation.
-/

theorem subadditive_half_mms_pair_orientation (n m : ℕ) (hn : 3 ≤ n)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (a b : Fin n) (_hab : a ≠ b)
    (no : ¬ ∃ σ : Fin m → Fin n, ∀ i,
      (1/2 : ℝ) * maximin_share (v i) n ≤ v i (bundle_of σ i)) :
    mms_pair_orientation (fun P : Finset (Fin m) =>
      ∃ ρ : Fin m → Fin n, ∀ i, i ≠ a → i ≠ b →
        (1/2 : ℝ) * maximin_share (v i) n ≤ v i (P ∩ bundle_of ρ i)) := by
  classical
  have hpos : 0 < n := by omega
  have he : ∃ P : Fin m → Fin n, ∀ j, (bundle_of P j).Nonempty := by
    by_contra hf
    apply no
    refine ⟨fun _ => a,fun i => ?_⟩
    have hi := (mms_partition_or_zero hpos (hv i).1 (hv i).2.1).2 hf
    apply le_trans _ ((hv i).2.1.2 ∅ _ (Finset.empty_subset _))
    rw [(hv i).1]
    linarith
  choose C hc using fun i => (mms_partition_or_zero hpos (hv i).1 (hv i).2.1).1 he
  let f := Fin.castLE hn
  let D := fun (i : Fin n) (j : Fin 3) => bundle_of (C i) (f j)
  have hd (i) : Pairwise (fun j k => Disjoint (D i j) (D i k)) := by
    intro j k hjk
    exact Finset.disjoint_left.mpr fun _ hx hy => hjk (Fin.ext (congrArg (@Fin.val n)
      ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)))
  have heach : ∀ i j, ∃ W, mms_self_dual (D i j) W ∧
      ∀ S, W S → (1 / 2 : ℝ) * v i (D i j) ≤ v i S :=
    fun i j => mms_class_winner_exists (hv i).2.1 (hv i).2.2 (hc i (f j)).1
  choose W hw hval using heach
  apply mms_pair_orientation_necessary (hd a) (hd b) (hw a) (hw b)
  rintro P ⟨ρ,hρ⟩ j k X Y px py xy wx wy
  let σ := fun z => if z ∈ X then a else if z ∈ Y then b else ρ z
  apply no
  refine ⟨σ,fun i => ?_⟩
  by_cases ea : i = a
  · subst i
    have hs : X ⊆ bundle_of σ a := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [σ,hx]⟩
    exact (mul_le_mul_of_nonneg_left (hc a (f j)).2 (by norm_num : (0 : ℝ) ≤ 1/2)).trans
      ((hval a j X wx).trans ((hv a).2.1.2 _ _ hs))
  by_cases eb : i = b
  · subst i
    have hs : Y ⊆ bundle_of σ b := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        simp [σ,hx,Finset.disjoint_left.mp xy.symm hx]⟩
    exact (mul_le_mul_of_nonneg_left (hc b (f k)).2 (by norm_num : (0 : ℝ) ≤ 1/2)).trans
      ((hval b k Y wy).trans ((hv b).2.1.2 _ _ hs))
  apply (hρ i ea eb).trans
  apply (hv i).2.1.2
  intro x hx
  obtain ⟨hp,hi⟩ := Finset.mem_inter.mp hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    simp only [σ,if_neg (Finset.disjoint_left.mp px hp),if_neg (Finset.disjoint_left.mp py hp)]
    exact (Finset.mem_filter.mp hi).2⟩
