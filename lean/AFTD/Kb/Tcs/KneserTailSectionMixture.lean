import AFTD.Prelude
import AFTD.Kb.Tcs.KneserTailCrossLoss
import AFTD.Kb.Tcs.KneserTailGridSum
import AFTD.Kb.Tcs.KneserTailCutLoss
import AFTD.Kb.Tcs.KneserTailStarSize
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# kneser_tail_section_mixture

Topic: combinatorics   Node: 298f0f55ceee

Provenance: original. Related work: OP-4583, arXiv:2612.42004 Conjecture 4. The related arXiv:2612.43430 Lemma 2.4 normalizes complementary sections at slack one. Here ranks and incidence constraints are arbitrary and the whole size vector is preserved on average.

Fix any index type, any relation E on it, any natural ranks r(i), and a point p of Fin m. For each index i let F(i) be a family of r(i)-subsets of Fin m. Assume that whenever E(i,j), every set of F(i) meets every set of F(j). Then there exist a positive natural M and families G(t,i) indexed by natural t and the same indices i. For every t less than M each section G(t,i) is empty, the entire family of r(i)-sets containing p, or all r(i)-sets. The same intersection requirements hold for each such t. For every i the sum of |G(t,i)| over t less than M is M times |F(i)|.
-/

open Finset in
theorem kneser_tail_section_mixture {ι : Type*} {m : ℕ} (p : Fin m) (E : ι → ι → Prop)
    (r : ι → ℕ) (F : ι → Finset (Finset (Fin m)))
    (hf : ∀ i, (F i : Set (Finset (Fin m))).Sized (r i))
    (hc : ∀ i j, E i j → ∀ X ∈ F i, ∀ Y ∈ F j, ¬Disjoint X Y) :
    ∃ (M : ℕ) (G : ℕ → ι → Finset (Finset (Fin m))), 0 < M ∧
      (∀ t < M, ∀ i, G t i = ∅ ∨
        G t i = (powersetCard (r i) univ).filter (fun X => p ∈ X) ∨
        G t i = powersetCard (r i) univ) ∧
      (∀ t < M, ∀ i j, E i j → ∀ X ∈ G t i, ∀ Y ∈ G t j, ¬Disjoint X Y) ∧
      ∀ i, ∑ t ∈ range M, (G t i).card = M * (F i).card := by
  let M := (2^m : ℕ).factorial
  let U (i : ι) := powersetCard (r i) (univ : Finset (Fin m))
  let S (i : ι) := (U i).filter (fun X => p ∈ X)
  let x (i : ι) := (F i).card
  let e (i : ι) := (m-1).choose (r i)
  let s (i : ι) := m.choose (r i) - e i
  have hu (i : ι) : (U i).card = m.choose (r i) := by
    unfold U; rw [card_powersetCard,card_univ,Fintype.card_fin]
  have hs (i : ι) : (S i).card = s i := by
    have h : (S i).card + e i = m.choose (r i) := kneser_tail_star_size p (r i)
    unfold s
    omega
  have total (i : ι) : s i + e i = m.choose (r i) := by
    rw [← hs]; exact kneser_tail_star_size p (r i)
  have hx (i : ι) : x i ≤ s i + e i := by
    rw [total, ← hu]
    exact card_le_card (show F i ⊆ U i from fun X h => mem_powersetCard.mpr ⟨subset_univ _,hf i h⟩)
  let big (t : ℕ) (i : ι) := s i < x i ∧ (t+1)*e i ≤ M*(x i - s i)
  let small (t : ℕ) (i : ι) := (t+1)*s i ≤ M*(s i - x i)
  classical
  let G (t : ℕ) (i : ι) := if big t i then U i else if small t i then ∅ else S i
  have ban (t : ℕ) (i j : ι) (hij : r i + r j ≤ m)
      (hedge : ∀ X ∈ F i, ∀ Y ∈ F j, ¬Disjoint X Y)
      (hi : big t i) : G t j = ∅ := by
    obtain ⟨h₁,h₂⟩ := kneser_tail_cross_loss hij (F i) (F j) (hf i) (hf j) hedge hi.1
    change x j ≤ s j at h₁
    change x j * e i ≤ (m.choose (r i) - x i) * s j at h₂
    rw [← total] at h₂
    have hn : ¬ big t j := fun h => h.1.not_ge h₁
    have hh : small t j := kneser_tail_cut_loss hi.1 (hx i) hi.2 h₂ h₁
    simp only [G,if_neg hn,if_pos hh]
  have sub (t : ℕ) (i : ι) : G t i ⊆ U i := by
    unfold G
    split
    · exact Subset.rfl
    split
    · exact empty_subset _
    exact filter_subset _ _
  refine ⟨M,G,Nat.factorial_pos _,?_,?_,?_⟩
  · intro t _ i
    change G t i = ∅ ∨ G t i = S i ∨ G t i = U i
    unfold G
    split_ifs <;> simp
  · intro t _ i j h X hX Y hY hd
    have hij : r i + r j ≤ m := by
      have z := card_le_univ (X ∪ Y)
      rwa [card_union_of_disjoint hd,(mem_powersetCard.mp (sub t i hX)).2,
        (mem_powersetCard.mp (sub t j hY)).2,Fintype.card_fin] at z
    have mid (a b : ι) (hab : r a + r b ≤ m)
        (edge : ∀ X ∈ F a, ∀ Y ∈ F b, ¬Disjoint X Y)
        (Z W : Finset (Fin m)) (hz : Z ∈ G t a) (hw : W ∈ G t b) : p ∈ Z := by
      have hn : ¬big t a := fun ha => notMem_empty W ((ban t a b hab edge ha) ▸ hw)
      unfold G at hz; rw [if_neg hn] at hz
      split at hz
      · simp at hz
      exact (mem_filter.mp hz).2
    exact disjoint_left.mp hd (mid i j hij (hc i j h) X Y hX hY)
      (mid j i (by omega) (fun _ hy _ hx' d => hc i j h _ hx' _ hy d.symm) Y X hY hX)
  · intro i
    have ht := total i
    have hpow := Nat.choose_le_two_pow m (r i)
    have h1 := hx i
    have he := kneser_tail_grid_sum (M := M) (a := x i - s i) (b := e i)
      (by omega) (fun b => Nat.dvd_factorial b (by omega))
    have h2 := kneser_tail_grid_sum (M := M) (a := s i - x i) (b := s i)
      (by omega) (fun b => Nat.dvd_factorial b (by omega))
    have ident (t : ℕ) :
        (G t i).card + (if (t+1)*s i ≤ M*(s i - x i) then s i else 0) =
        s i + (if (t+1)*e i ≤ M*(x i - s i) then e i else 0) := by
      have hb : (t+1)*e i ≤ M*(x i-s i) → x i ≤ s i → e i = 0 := by
        intro h l
        rw [Nat.sub_eq_zero_of_le l, mul_zero] at h
        nlinarith
      have hl : (t+1)*s i ≤ M*(s i-x i) → s i < x i → s i = 0 := by
        intro h l
        rw [Nat.sub_eq_zero_of_le l.le,mul_zero] at h
        nlinarith
      simp only [G,big,small]
      split_ifs <;> simp only [hu,hs,card_empty] <;> grind
    have hsum := sum_congr (s₁ := range M) rfl (fun t _ => ident t)
    rw [sum_add_distrib,sum_add_distrib,he,h2,sum_const,card_range,smul_eq_mul] at hsum
    change _ = M*x i
    have h3 : x i + (s i - x i) = s i + (x i - s i) := by omega
    have h4 := congrArg (M * ·) h3
    simp only [mul_add] at h4
    omega
