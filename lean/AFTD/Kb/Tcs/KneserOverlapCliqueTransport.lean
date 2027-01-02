import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapCliqueExact

/-!
# kneser_overlap_clique_transport

Topic: combinatorics   Node: e41bd19221b8

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

For k-sets of 2k+s points take four uniform lists P,Q,A,B with the same multiplicity m. Where P has positive height somewhere, require P+Q≤0 at every prefix and use a common upper path W. Otherwise W only needs to dominate Q. Where A goes below −s, require A+B≥−2s and use a common lower path V. Otherwise V only needs to lie below B. If W≤V pointwise except on at most m times b entries, then the prefix energy of every intersecting family is at most b.
-/

open Finset in
theorem kneser_overlap_clique_transport {k s b : ℕ} :
    let K := (range (2*k+s)).powersetCard k
    let L (A B : Finset ℕ) := ∀ j ≤ 2*k+s, (A ∩ range j).card ≤ (B ∩ range j).card
    let pos (A : Finset ℕ) := ∃ j ≤ 2*k+s, j < 2*(A ∩ range j).card
    let neg (A : Finset ℕ) := ∃ j ≤ 2*k+s, 2*(A ∩ range j).card+s < j
    ∀ (m : ℕ) (_ : 0 < m) (I : Finset ℕ),
    let uniform (P : ℕ → Finset ℕ) := (∀ i ∈ I, P i ∈ K) ∧
      ∀ f : Finset ℕ → ℕ, (∑ i ∈ I, f (P i)) = m * ∑ A ∈ K, f A
    ∀ P Q A B W V : ℕ → Finset ℕ,
    uniform P → uniform Q → uniform A → uniform B →
    (∀ i ∈ I, W i ∈ K ∧ V i ∈ K ∧ L (Q i) (W i) ∧ L (V i) (B i)) →
    (∀ i ∈ I, pos (P i) → L (P i) (W i) ∧
      ∀ j ≤ 2*k+s, (P i ∩ range j).card + (Q i ∩ range j).card ≤ j) →
    (∀ i ∈ I, neg (A i) → L (V i) (A i) ∧
      ∀ j ≤ 2*k+s, j ≤ (A i ∩ range j).card + (B i ∩ range j).card + s) →
    (∃ E ⊆ I, E.card ≤ m*b ∧ ∀ i ∈ I, i ∉ E → L (W i) (V i)) →
    ∀ H X : Finset (Finset ℕ), H ⊆ K → X ⊆ K →
      (∀ A ∈ H, ∀ B ∈ H, ¬Disjoint A B) → Disjoint H X →
      H.card + X.card ≤ ((K \ H).filter fun A => ∃ B ∈ X, Disjoint B A).card + b := by
  classical
  intro K L pos neg m hm I uniform P Q A B W V p q a b' mem red cross exc
  obtain ⟨E,sub,size,good⟩ := exc
  apply (kneser_overlap_clique_exact (k := k) (s := s) (b := b)).mpr
  intro f g cap _ order join _ split
  obtain ⟨x,z,part,zero,_,meet⟩ := split
  have step (i) (hi : i ∈ I) :
      (f (P i) + f (Q i)) + (x (A i) + z (B i)) ≤ 1 + (if i ∈ E then 1 else 0) := by
    obtain ⟨w,v,qw,vb⟩ := mem i hi
    have left : f (P i) + f (Q i) ≤ f (W i) := by
      by_cases h : pos (P i)
      · obtain ⟨pw,u⟩ := red i hi h
        exact join _ (p.1 i hi) _ (q.1 i hi) u _ w pw qw
      have low : ∀ j ≤ 2*k+s, (P i ∩ range j).card + (P i ∩ range j).card ≤ j := by
        intro j hj
        have l : 2*(P i ∩ range j).card ≤ j := Nat.le_of_not_gt (fun e => h ⟨j,hj,e⟩)
        omega
      have refl : L (P i) (P i) := fun _ _ => le_rfl
      have u := join _ (p.1 i hi) _ (p.1 i hi) low _ (p.1 i hi) refl refl
      have t := (order _ (q.1 i hi) _ w qw).1
      omega
    have right : x (A i) + z (B i) + f (V i) ≤ 1 := by
      by_cases h : neg (A i)
      · obtain ⟨va,u⟩ := cross i hi h
        exact meet _ (a.1 i hi) _ (b'.1 i hi) u _ v va vb
      have u := zero _ (a.1 i hi) (fun j hj => Nat.le_of_not_gt (fun e => h ⟨j,hj,e⟩))
      have l := (part _ (b'.1 i hi)).2.2
      have t := (order _ v _ (b'.1 i hi) vb).1
      omega
    split_ifs with h
    · have := cap _ w
      omega
    · have := (order _ w _ v (good i hi h)).1
      omega
  have total := sum_le_sum (s := I) step
  have count : (∑ i ∈ I, if i ∈ E then 1 else 0) = E.card := by
    have e : I.filter (fun i => i ∈ E) = E := by
      ext i
      rw [mem_filter]
      exact ⟨And.right, fun h => ⟨sub h,h⟩⟩
    rw [← sum_filter,e,sum_const,smul_eq_mul,mul_one]
  simp only [sum_add_distrib,p.2 f,q.2 f,a.2 x,b'.2 z,count] at total
  have card := p.2 (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at card total
  have fg : (∑ C ∈ K, g C) = (∑ C ∈ K, x C) + ∑ C ∈ K, z C := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun C c => (part C c).1)
  change (∑ A ∈ K, (2*f A + g A)) ≤ K.card + b
  apply Nat.le_of_mul_le_mul_left _ hm
  rw [sum_add_distrib,← mul_sum,fg,two_mul]
  simp only [Nat.mul_add]
  omega
