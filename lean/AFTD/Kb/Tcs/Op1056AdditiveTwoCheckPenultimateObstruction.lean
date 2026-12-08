import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056PenultimateSystematicSquareObstruction
import AFTD.Kb.Tcs.Op1056TightPenultimateSquareCriterion
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.C

/-!
# op1056_additive_two_check_penultimate_obstruction

Topic: combinatorics   Node: 9ed53e96746a

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. Sum the two coordinate labels. A one-coordinate change affects both checks, and a two-coordinate change cannot leave both checks unchanged.

Two finite abelian groups supply a distance-three obstruction to square well-coveredness when their orders fit the two final alphabets, the first of these alphabets is no larger than the total information deficit, and injective coordinate labels in the groups have pairwise disjoint ordered nonzero difference signatures.
-/

namespace WCPAdditiveChecks

private theorem reduction {n : ℕ} {b : Fin n → ℕ} (x y : (i : Fin n) → Fin (b i)) {A : Type*} [AddCommGroup A] (v : (i : Fin n) → Fin (b i) ↪ A) :
    (∑ i∈Finset.univ.filter (fun i => x i ≠ y i),(v i (x i)-v i (y i)))=(∑ i,v i (x i))-(∑ i,v i (y i)) := by
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ outside
  have eq : x i=y i := by simpa using outside
  rw [eq,sub_self]

theorem separate {n : ℕ} {b : Fin n → ℕ} {P Q : Type*}
    [AddCommGroup P] [AddCommGroup Q] [DecidableEq P] [DecidableEq Q]
    (p : (i : Fin n) → Fin (b i) ↪ P) (q : (i : Fin n) → Fin (b i) ↪ Q)
    (diff : ∀ i j : Fin n,i ≠ j → ∀ x y : Fin (b i),x ≠ y → ∀ z t : Fin (b j),z ≠ t →
      p i x-p i y ≠ p j z-p j t ∨ q i x-q i y ≠ q j z-q j t)
    (x y : (i : Fin n) → Fin (b i)) (ne : x ≠ y) :
    2  <  hammingDist x y+(if (∑ i,p i (x i))=(∑ i,p i (y i)) then 0 else 1)+
      (if (∑ i,q i (x i))=(∑ i,q i (y i)) then 0 else 1) := by
  classical
  let D := Finset.univ.filter (fun i => x i ≠ y i)
  have h₁ := reduction x y p
  have h₂ := reduction x y q
  change (∑ i∈D,(p i (x i)-p i (y i)))=_ at h₁
  change (∑ i∈D,(q i (x i)-q i (y i)))=_ at h₂
  have d : hammingDist x y=D.card := rfl
  have pos := hammingDist_pos.mpr ne
  by_cases large : 2  <  D.card
  · omega
  by_cases one : D.card=1
  · obtain ⟨i,e⟩ := Finset.card_eq_one.mp one
    have neq : x i ≠ y i := (Finset.mem_filter.mp (show i∈D by rw [e]; simp)).2
    rw [e,Finset.sum_singleton] at h₁ h₂
    have a : (∑ k,p k (x k)) ≠ (∑ k,p k (y k)) := by
      apply sub_ne_zero.mp; rw [←h₁]; exact sub_ne_zero.mpr ((p i).injective.ne neq)
    have c : (∑ k,q k (x k)) ≠ (∑ k,q k (y k)) := by
      apply sub_ne_zero.mp; rw [←h₂]; exact sub_ne_zero.mpr ((q i).injective.ne neq)
    rw [if_neg a,if_neg c]; omega
  · have size : D.card=2 := by omega
    obtain ⟨i,j,ij,e⟩ := Finset.card_eq_two.mp size
    have ni : x i ≠ y i := (Finset.mem_filter.mp (show i∈D by rw [e]; simp)).2
    have nj : y j ≠ x j := Ne.symm (Finset.mem_filter.mp (show j∈D by rw [e]; simp)).2
    rw [e,Finset.sum_pair ij] at h₁ h₂
    split_ifs with a c
    · rw [a,sub_self] at h₁
      rw [c,sub_self] at h₂
      have p₁ : p i (x i)-p i (y i)=p j (y j)-p j (x j) := by simpa only [neg_sub] using (eq_neg_iff_add_eq_zero.mpr h₁)
      have p₂ : q i (x i)-q i (y i)=q j (y j)-q j (x j) := by simpa only [neg_sub] using (eq_neg_iff_add_eq_zero.mpr h₂)
      exact ((diff i j ij _ _ ni _ _ nj).elim (fun h => h p₁) (fun h => h p₂)).elim
    all_goals omega

end WCPAdditiveChecks

open WCPSquare

theorem op1056_additive_two_check_penultimate_obstruction (n : ℕ) (a : Fin (n+2) → ℕ)
    (lo : ∀ i,2  ≤  info a i) (fail : check₁ a  ≤  ∑ i,(info a i-1)) (last : check₁ a  ≤  check₂ a)
    (P Q : Type*) [AddCommGroup P] [AddCommGroup Q] [Fintype P] [Fintype Q]
    (fit₁ : Fintype.card P  ≤  check₁ a) (fit₂ : Fintype.card Q  ≤  check₂ a)
    (p : (i : Fin n) → Fin (info a i) ↪ P) (q : (i : Fin n) → Fin (info a i) ↪ Q)
    (diff : ∀ i j : Fin n,i ≠ j → ∀ x y : Fin (info a i),x ≠ y → ∀ z t : Fin (info a j),z ≠ t →
      p i x-p i y ≠ p j z-p j t ∨ q i x-q i y ≠ q j z-q j t) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) 2) := by
  classical
  let E₁ := (Fintype.equivFin P).toEmbedding.trans (Fin.castLEEmb fit₁)
  let E₂ := (Fintype.equivFin Q).toEmbedding.trans (Fin.castLEEmb fit₂)
  let F (x : Word (info a)) := join a x (E₁ (∑ i,p i (x i))) (E₂ (∑ i,q i (x i)))
  apply op1056_penultimate_systematic_square_obstruction n a lo fail last F (fun x => pre_join ..)
  intro x y xy
  change 2  <  hammingDist (join a _ _ _) (join a _ _ _)
  rw [dist_join]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  exact WCPAdditiveChecks.separate p q diff x y xy
