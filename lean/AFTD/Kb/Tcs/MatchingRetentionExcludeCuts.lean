import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionOneMixed
import AFTD.Kb.Tcs.MatchingRetentionLabelCount

/-!
# matching_retention_exclude_cuts

Topic: combinatorics   Node: 210f6648a4d2

Provenance: helper lemma. IN-3305, OP-4566. Rank-two reduction for arXiv:1801.05471 Conjecture 3. Experiment 89985. A further use of matching_retention_label_count.

Let H be a finite hypergraph with nonempty edges and W a finite vertex set containing no three disjoint edges of H. Let I be a family of subsets Y of W such that Y and its complement within W each contain an edge. For any two members of I assume at least one of their two set differences contains no edge. Then three times the number of subsets of W containing two disjoint edges, plus the size of I, is at most 2^|W|.
-/

open Finset Retain in
theorem matching_retention_exclude_cuts {V : Type} [DecidableEq V]
    (H : Finset (Finset V)) (W : Finset V)
    (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W 3)
    (I : Finset (Finset V)) (hi : I ⊆ W.powerset)
    (hm : ∀ Y ∈ I, Pack H Y 1 ∧ Pack H (W \ Y) 1)
    (hind : ∀ Y ∈ I, ∀ Z ∈ I, Pack H (Y \ Z) 1 → ¬ Pack H (Z \ Y) 1) :
    3 * total H W 2 + I.card ≤ 2^W.card := by
  classical
  let F := W.powerset.filter fun X => Pack H X 2
  let mark := fun i : ℕ => fun Y : Finset V =>
    i ≤ 2 ∧ Pack H Y i ∧ Pack H (W \ Y) (2-i)
  have cap {Y : Finset V} {i j : ℕ} (y : Y ⊆ W)
      (l : Pack H Y i) (r : Pack H (W \ Y) j) : i+j ≤ 2 := by
    have k := grow (join_pack hne l r disjoint_sdiff_self_right) (union_subset y sdiff_subset)
    by_contra! h
    exact hp (le_trans h k)
  have uniq : ∀ Y ∈ W.powerset \ I, ∀ i j, mark i Y → mark j Y → i = j := by
    intro Y h i j a b
    have y := mem_powerset.mp (mem_sdiff.mp h).1
    have u := cap y a.2.1 b.2.2
    have v := cap y b.2.1 a.2.2
    omega
  have face : ∀ X ∈ F, ∀ i ∈ range 3, ∃ A ⊆ X,
      ∀ Y ⊆ W, Y ∩ X = A → Y ∈ W.powerset \ I ∧ mark i Y := by
    intro X h i t
    obtain ⟨s,p⟩ := mem_filter.mp h
    have x := mem_powerset.mp s
    have u := mem_range.mp t
    have useSplit (A : Finset V) (a : A ⊆ X) (l : Pack H A i) (r : Pack H (X \ A) (2-i))
        (avoid : i = 1 → ∀ Y ∈ I, Y ∩ X ≠ A) :
        ∃ B ⊆ X, ∀ Y ⊆ W, Y ∩ X = B → Y ∈ W.powerset \ I ∧ mark i Y := by
      refine ⟨A,a,?_⟩
      intro Y y eq
      have left := grow l (show A ⊆ Y from eq ▸ inter_subset_left)
      have right := grow r (show X \ A ⊆ W \ Y by
        intro v hv
        obtain ⟨vx,va⟩ := mem_sdiff.mp hv
        exact mem_sdiff.mpr ⟨x vx,fun vy => va (eq ▸ mem_inter.mpr ⟨vy,vx⟩)⟩)
      refine ⟨mem_sdiff.mpr ⟨mem_powerset.mpr y,?_⟩,by omega,left,right⟩
      intro yi
      have z := cap y left (hm Y yi).2
      have w := cap y (hm Y yi).1 right
      exact avoid (by omega) Y yi eq
    interval_cases i
    · exact useSplit ∅ (empty_subset _) pack_zero (by simpa using p) (by intro h; omega)
    · obtain ⟨e,he,ex,r⟩ := pick p
      have l : Pack H e 1 := extend he (hne e he) (Subset.refl _) pack_zero
      by_cases miss : ∀ Y ∈ I, Y ∩ X ≠ e
      · exact useSplit e ex l r (fun _ => miss)
      push Not at miss
      obtain ⟨Y,yi,eq⟩ := miss
      apply useSplit (X \ e) sdiff_subset r
      · exact grow l (by rw [Finset.sdiff_sdiff_eq_self ex])
      intro _ Z zi eq'
      apply hind Y yi Z zi
      · apply grow l
        intro v ve
        refine mem_sdiff.mpr ⟨(mem_inter.mp (eq.symm ▸ ve : v ∈ Y ∩ X)).1,?_⟩
        intro vz
        have h' : v ∈ X \ e := eq' ▸ mem_inter.mpr ⟨vz,ex ve⟩
        exact (mem_sdiff.mp h').2 ve
      · apply grow r
        intro v hv
        refine mem_sdiff.mpr ⟨(mem_inter.mp (eq'.symm ▸ hv : v ∈ Z ∩ X)).1,?_⟩
        intro vy
        exact (mem_sdiff.mp hv).2 (eq ▸ mem_inter.mpr ⟨vy,(mem_sdiff.mp hv).1⟩)
    · exact useSplit X (Subset.refl _) p pack_zero (by intro h; omega)
  have z := matching_retention_label_count W F (W.powerset \ I) (fun _ => range 3)
    mark (filter_subset _ _) uniq face
  rw [sum_const,card_range,smul_eq_mul,mul_comm] at z
  rw [← card_powerset,← card_sdiff_add_card_eq_card hi]
  exact Nat.add_le_add_right z _
