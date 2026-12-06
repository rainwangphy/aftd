import AFTD.Prelude
import AFTD.Kb.Tcs.TransversalLinearHallLeafPromotion
import AFTD.Kb.Tcs.TransversalCorePairSeparator
import AFTD.Kb.Tcs.TransversalHeavyLeafCountBound
import AFTD.Kb.Tcs.TransversalLightLeafErrorBound
import AFTD.Kb.Tcs.DisjointLeavesPoissonCoreLowerBound
import AFTD.Kb.Tcs.PoissonLeafCoreObjective
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight

/-!
# uniform_transversal_bounded_poisson_core_reduction

Topic: combinatorics   Node: 8591e06d7f57

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

For every family of uniform positive-size rows of deficit at most k and every positive cutoff eta, a core with at most 4k+2k/eta rows has a pairwise-disjoint complement. The transversal number splits exactly as complement size plus the transversal number of the unexposed rows. The expected weight after independent Poisson marking of the complement, minus k times eta, lower-bounds the original weight.
-/

open Finset in
open scoped Classical in
theorem uniform_transversal_bounded_poisson_core_reduction {V : Type*} [Fintype V] [DecidableEq V] (A : Finset (Finset V)) (s k : ℕ) (η : ℝ) (hs : 0<s) (hη : 0<η)
    (hu : ∀ E∈A,E.card=s) (hk : A.card-finset_transversal_number A ≤ k) :
    ∃ F ⊆ A, let L := A \ F
             (L : Set (Finset V)).PairwiseDisjoint id ∧
             (F.card : ℝ) ≤ 4*(k:ℝ) + 2*(k:ℝ)/η ∧
             finset_transversal_number A = L.card +
               finset_transversal_number (F.filter (fun E => ∀ B ∈ L, Disjoint E B)) ∧
             poisson_leaf_core_objective s F (L.biUnion id) - (k:ℝ)*η ≤ uniform_minimal_transversal_weight s A := by
  classical
  have ne : ∀ E∈A,E.Nonempty := fun E h => card_pos.mp (by rw [hu E h]; exact hs)
  obtain ⟨C,ca,cc,dis⟩ := transversal_core_pair_separator A ne
  let D := A \ C
  let H := D.filter (fun B => η ≤ (((B ∩ C.biUnion id).card:ℝ)/s))
  let Q := D \ H
  have hd : H ⊆ D := filter_subset .. 
  have qd : Q ⊆ D := sdiff_subset
  have da : D ⊆ A := sdiff_subset
  have cz : (C.card:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast (cc.trans (Nat.mul_le_mul_left 2 hk))
  have heavy := transversal_heavy_leaf_count_bound s η C C D hs hη
    (fun E h => (hu E (ca h)).le) dis inter_subset_right
  have hcost : (H.card:ℝ) ≤ (C.card:ℝ)/η := (le_div_iff₀ hη).mpr heavy
  have qdis : (Q : Set (Finset V)).PairwiseDisjoint id :=
    fun _ hi _ hj hne => dis (qd hi) (qd hj) hne
  have hcros : ∀ E∈H,∀ B∈Q,Disjoint E B := by
    intro E e B b
    apply dis (hd e) (qd b)
    rintro rfl
    exact (mem_sdiff.mp b).2 e
  obtain ⟨P,pq,pc,exactτ⟩ := transversal_linear_hall_leaf_promotion C H Q (fun E h => ne E (ca h))
    (fun E h => ne E (da (hd h))) (fun E h => ne E (da (qd h))) qdis hcros
  let F := C ∪ H ∪ P
  let L := Q \ P
  have fa : F ⊆ A := union_subset (union_subset ca (hd.trans da)) (pq.trans (qd.trans da))
  have ltq : L ⊆ Q := sdiff_subset
  have dL : (L : Set (Finset V)).PairwiseDisjoint id :=
    fun _ hi _ hj hne => qdis (ltq hi) (ltq hj) hne
  have aeq : C ∪ H ∪ Q=A := by
    ext E; simp only [Q,D,mem_sdiff,mem_union]; constructor
    · rintro ((e|e)|e)
      · exact ca e
      · exact da (hd e)
      · exact e.1.1
    · intro e; by_cases c : E∈C <;> by_cases h : E∈H <;> tauto
  have leq : A \ F = L := by
    ext E; simp only [F,L,Q,D,mem_sdiff,mem_union]; tauto
  have feq : F ∪ L = A := by rw [←leq, union_sdiff_of_subset fa]
  refine ⟨F,fa,?_⟩
  dsimp only
  rw [leq]
  refine ⟨dL,?_,by simpa only [aeq] using exactτ,?_⟩
  · have fc : F.card ≤ C.card + H.card + P.card :=
      (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
    have nc : (F.card:ℝ) ≤ (C.card:ℝ) + H.card + P.card := by exact_mod_cast fc
    have pp : (P.card:ℝ) ≤ C.card := by exact_mod_cast pc
    have dp := div_le_div_of_nonneg_right cz hη.le
    linarith
  · have unmeet : ∀ B∈L, ∀ E∈H ∪ P, Disjoint B E := by
      intro B b E e
      rcases mem_union.mp e with e|e
      · exact (hcros E e B (ltq b)).symm
      · apply qdis (ltq b) (pq e)
        rintro rfl; exact (mem_sdiff.mp b).2 e
    have vis (B) (b : B∈L) : B ∩ F.biUnion id ⊆ C.biUnion id := by
      intro x h
      obtain ⟨hx,hy⟩ := mem_inter.mp h
      obtain ⟨E,e,xe⟩ := mem_biUnion.mp hy
      rcases mem_union.mp e with ch|p
      · rcases mem_union.mp ch with c|h
        · exact mem_biUnion.mpr ⟨E,c,xe⟩
        · exact ((disjoint_left.mp (unmeet B b E (mem_union_left _ h))) hx xe).elim
      · exact ((disjoint_left.mp (unmeet B b E (mem_union_right _ p))) hx xe).elim
    have light (B) (b : B∈L) : (((B ∩ F.biUnion id).card:ℝ)/s) ≤ η := by
      have v : B ∩ F.biUnion id ⊆ B ∩ C.biUnion id := subset_inter inter_subset_left (vis B b)
      have hsmall := (mem_sdiff.mp (ltq b)).2
      have lt : (((B ∩ C.biUnion id).card:ℝ)/s) < η := by
        by_contra! bad
        exact hsmall (mem_filter.mpr ⟨qd (ltq b),bad⟩)
      exact (div_le_div_of_nonneg_right (by exact_mod_cast card_le_card v) (Nat.cast_nonneg _)).trans lt.le
    have incl : (L.biUnion id) ∩ (F.biUnion id) ⊆ C.biUnion id := by
      intro x h
      obtain ⟨hx,hy⟩ := mem_inter.mp h
      obtain ⟨B,b,xb⟩ := mem_biUnion.mp hx
      exact vis B b (mem_inter.mpr ⟨xb,hy⟩)
    have err := transversal_light_leaf_error_bound s η F C L hs hη.le (fun E h => (hu E (ca h)).le) dL incl light
    have approx := disjoint_leaves_poisson_core_lower_bound s hs F L (fun E h => (hu E (fa h)).le)
      (fun E h => hu E (da (qd (ltq h)))) dL
    rw [feq] at approx
    unfold poisson_leaf_core_objective
    have t := mul_le_mul_of_nonneg_right cz hη.le
    linarith
