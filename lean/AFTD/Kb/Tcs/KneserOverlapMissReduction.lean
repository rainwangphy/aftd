import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapThresholdReduction
import AFTD.Kb.Tcs.KneserTailStarSize

/-!
# kneser_overlap_miss_reduction

Topic: combinatorics   Node: 3a0a12732cd3

Provenance: original. Related work: OP-4583, arXiv:2612.42004 Conjecture 4. The section normalization in arXiv:2612.43430 Lemma 2.4 uses slack one. This is the two-block reduction for general systems satisfying the indicated rank constraints.

Fix finite indices i with traces Z(i) on an l-point set. On blocks of positive sizes p,q let F(i),G(i) be families at ranks r(i),t(i) respectively. On each side any two sections must be cross-intersecting when their two ranks plus the size of the intersection of their traces total at most that block size. For block size m let D(m,u,Z,c) be binomial(m,u) if u<c(Z), zero otherwise if u+c(Z complement)>m, and binomial(m−1,u) in the remaining case. There exist natural functions a,b on all traces, for m=p,q respectively, each satisfying c(T)+c(T complement) ≤ m+1 and c(T) ≤ c(U)+|U minus T| for every T,U. The sum over i of D(p,r(i),Z(i),a) times D(q,t(i),Z(i),b) is at most the sum over i of (binomial(p,r(i)) minus |F(i)|) times (binomial(q,t(i)) minus |G(i)|).
-/

open Finset in
theorem kneser_overlap_miss_reduction {ι : Type*} [Fintype ι] {p q l : ℕ}
    (x : Fin p) (y : Fin q) (Z : ι → Finset (Fin l)) (r t : ι → ℕ)
    (F : ι → Finset (Finset (Fin p))) (G : ι → Finset (Finset (Fin q)))
    (hf : ∀ i, (F i : Set (Finset (Fin p))).Sized (r i))
    (hg : ∀ i, (G i : Set (Finset (Fin q))).Sized (t i))
    (hc : ∀ i j, r i + r j + (Z i ∩ Z j).card ≤ p →
      ∀ X ∈ F i, ∀ Y ∈ F j, ¬Disjoint X Y)
    (hd : ∀ i j, t i + t j + (Z i ∩ Z j).card ≤ q →
      ∀ X ∈ G i, ∀ Y ∈ G j, ¬Disjoint X Y) :
    ∃ a b : Finset (Fin l) → ℕ,
      (∀ T, a T + a Tᶜ ≤ p+1 ∧ b T + b Tᶜ ≤ q+1) ∧
      (∀ T U, a T ≤ a U + (U \ T).card ∧ b T ≤ b U + (U \ T).card) ∧
      (∑ i, (if r i < a (Z i) then p.choose (r i) else
        if p < r i + a (Z i)ᶜ then 0 else (p-1).choose (r i)) *
        (if t i < b (Z i) then q.choose (t i) else
        if q < t i + b (Z i)ᶜ then 0 else (q-1).choose (t i))) ≤
      ∑ i, (p.choose (r i) - (F i).card) * (q.choose (t i) - (G i).card) := by
  have side {m : ℕ} (z : Fin m) (u w : ι → ℕ) (H : ι → Finset (Finset (Fin m)))
      (hs : ∀ i, (H i : Set (Finset (Fin m))).Sized (u i))
      (hx : ∀ i j, u i + u j + (Z i ∩ Z j).card ≤ m →
        ∀ X ∈ H i, ∀ Y ∈ H j, ¬Disjoint X Y) :
      ∃ a : Finset (Fin l) → ℕ, (∀ T, a T + a Tᶜ ≤ m+1) ∧
        (∀ T U, a T ≤ a U + (U \ T).card) ∧
        (∑ i, w i * (if u i < a (Z i) then m.choose (u i) else
          if m < u i + a (Z i)ᶜ then 0 else (m-1).choose (u i))) ≤
        ∑ i, w i * (m.choose (u i) - (H i).card) := by
    obtain ⟨a,ha,la,h⟩ := kneser_overlap_threshold_reduction z Z u w H hs hx
    refine ⟨a,ha,la,?_⟩
    let count (i : ι) := ((powersetCard (u i) univ).filter (fun X =>
      a (Z i) ≤ u i ∧ (z ∈ X ∨ m < u i + a (Z i)ᶜ))).card
    change _ ≤ ∑ i, w i * count i at h
    have eq (i : ι) :
        (if u i < a (Z i) then m.choose (u i) else
          if m < u i + a (Z i)ᶜ then 0 else (m-1).choose (u i)) + count i = m.choose (u i) := by
      by_cases lt : u i < a (Z i)
      · simp [count,lt,lt.not_ge]
      by_cases h' : m < u i + a (Z i)ᶜ
      · simp [count,h',lt,le_of_not_gt lt,card_powersetCard]
      · simpa [count,h',lt,le_of_not_gt lt,add_comm] using kneser_tail_star_size z (u i)
    have le (i : ι) : (H i).card ≤ m.choose (u i) := by
      have he : H i ⊆ powersetCard (u i) univ :=
        fun X hX => mem_powersetCard.mpr ⟨subset_univ _,hs i hX⟩
      simpa [card_powersetCard] using card_le_card he
    refine le_of_add_le_add_right ((add_le_add le_rfl h).trans ?_)
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_le_sum (fun i _ => by
      rw [← mul_add,eq,← mul_add,Nat.sub_add_cancel (le i)])
  obtain ⟨a,ha,la,h1⟩ := side x r (fun i => q.choose (t i) - (G i).card) F hf hc
  obtain ⟨b,hb,lb,h2⟩ := side y t (fun i => if r i < a (Z i) then p.choose (r i) else
    if p < r i + a (Z i)ᶜ then 0 else (p-1).choose (r i)) G hg hd
  refine ⟨a,b,fun T => ⟨ha T,hb T⟩,fun T U => ⟨la T U,lb T U⟩,h2.trans ?_⟩
  simpa only [mul_comm] using h1
