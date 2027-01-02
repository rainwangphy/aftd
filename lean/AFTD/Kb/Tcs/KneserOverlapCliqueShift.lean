import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapCliqueRight
import AFTD.Kb.Tcs.KneserOverlapShiftHit
import AFTD.Kb.Tcs.KneserShiftPrefixLeft
import AFTD.Kb.Tcs.KneserShiftPrefixRight
import AFTD.Kb.Tcs.KneserOverlapCutCompress
import AFTD.Kb.Tcs.KneserShiftDisjoint
import AFTD.Kb.Tcs.KneserShiftIntersecting
import AFTD.Kb.Tcs.KneserShiftPotential
import AFTD.Kb.Tcs.KneserShiftUniform

/-!
# kneser_overlap_clique_shift

Topic: combinatorics   Node: 5dd547321950

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

Shift an intersecting red family and two cross-intersecting partners disjoint from it in opposite directions, keeping the three sizes. The resulting families have the prefix order and the two opposite strict prefix inequalities for red pairs and cross pairs.
-/

open Finset in
theorem kneser_overlap_clique_shift {k s : ℕ}
    (H X Z : Finset (Finset ℕ))
    (uh : H ⊆ (range (2*k+s)).powersetCard k)
    (ux : X ⊆ (range (2*k+s)).powersetCard k)
    (uz : Z ⊆ (range (2*k+s)).powersetCard k)
    (hx : Disjoint H X) (hz : Disjoint H Z)
    (int : ∀ A ∈ H, ∀ B ∈ H, ¬Disjoint A B)
    (cross : ∀ A ∈ X, ∀ B ∈ Z, ¬Disjoint A B) :
    let K := (range (2*k+s)).powersetCard k
    let L (A B : Finset ℕ) := ∀ j ≤ 2*k+s, (A ∩ range j).card ≤ (B ∩ range j).card
    ∃ R P Q : Finset (Finset ℕ),
      R ⊆ K ∧ P ⊆ K ∧ Q ⊆ K ∧ R.card = H.card ∧ P.card = X.card ∧ Q.card = Z.card ∧
      Disjoint R P ∧ Disjoint R Q ∧
      (∀ A ∈ R, ∀ B ∈ R, ¬Disjoint A B) ∧ (∀ A ∈ P, ∀ B ∈ Q, ¬Disjoint A B) ∧
      (∀ A ∈ K, ∀ B ∈ K, L A B → (A ∈ R → B ∈ R) ∧ (B ∈ P → A ∈ P) ∧ (B ∈ Q → A ∈ Q)) ∧
      (∀ A ∈ R, ∀ B ∈ R, ∃ j ≤ 2*k+s, j < (A ∩ range j).card + (B ∩ range j).card) ∧
      (∀ A ∈ P, ∀ B ∈ Q, ∃ j ≤ 2*k+s, (A ∩ range j).card + (B ∩ range j).card + s < j) := by
  classical
  intro K L
  let N := 2*k+s
  let ok (R P Q : Finset (Finset ℕ)) : Prop :=
    R ⊆ K ∧ P ⊆ K ∧ Q ⊆ K ∧ R.card = H.card ∧ P.card = X.card ∧ Q.card = Z.card ∧
    Disjoint R P ∧ Disjoint R Q ∧
    Set.Intersecting (↑R : Set (Finset ℕ)) ∧ (∀ A ∈ P, ∀ B ∈ Q, ¬Disjoint A B)
  let wt (R P Q : Finset (Finset ℕ)) :=
    (∑ A ∈ R, ∑ i ∈ A, i) + (∑ A ∈ P, ∑ i ∈ A, (N-i)) + (∑ A ∈ Q, ∑ i ∈ A, (N-i))
  have ex : ∃ d, ∃ R P Q, ok R P Q ∧ wt R P Q = d :=
    ⟨_, H, X, Z, ⟨uh,ux,uz,rfl,rfl,rfl,hx,hz,fun {_} a {_} b => int _ a _ b,cross⟩,rfl⟩
  obtain ⟨R,P,Q,⟨r,p,q,cr,cp,cq,dp,dq,ir,pq⟩,hm⟩ := Nat.find_spec ex
  have stab (i j : ℕ) (hij : i < j) (hj : j < N) :
      UV.compression {i} {j} R = R ∧ UV.compression {j} {i} P = P ∧
      UV.compression {j} {i} Q = Q := by
    have su {A : Finset (Finset ℕ)} (ha : A ⊆ K) {a b : ℕ} (al : a < N) :
        UV.compression {a} {b} A ⊆ K := fun _ h => mem_powersetCard.mpr
      (kneser_shift_uniform al (fun _ g => mem_powersetCard.mp (ha g)) _ h)
    have good : ok (UV.compression {i} {j} R) (UV.compression {j} {i} P)
        (UV.compression {j} {i} Q) :=
      ⟨su r (hij.trans hj),su p hj,su q hj,(UV.card_compression _ _ _).trans cr,
        (UV.card_compression _ _ _).trans cp,(UV.card_compression _ _ _).trans cq,
        kneser_shift_disjoint dp,kneser_shift_disjoint dq,kneser_shift_intersecting ir,
        kneser_overlap_cut_compress P Q pq⟩
    have le : wt R P Q ≤ wt (UV.compression {i} {j} R) (UV.compression {j} {i} P)
        (UV.compression {j} {i} Q) := by
      rw [hm]
      exact Nat.find_min' ex ⟨_,_,_,good,rfl⟩
    obtain ⟨ra,rb⟩ := kneser_shift_potential (i := i) (j := j) R (fun t => t) hij
    obtain ⟨pa,pb⟩ := kneser_shift_potential (i := j) (j := i) P (fun t => N-t) (by omega)
    obtain ⟨qa,qb⟩ := kneser_shift_potential (i := j) (j := i) Q (fun t => N-t) (by omega)
    dsimp only [wt] at le
    exact ⟨rb (by omega),pb (by omega),qb (by omega)⟩
  have left := kneser_shift_prefix_left (N := N) R
    (fun _ h => (mem_powersetCard.mp (r h)).1) (by
      intro i j ij jn A a
      rw [← (stab i j ij jn).1]
      exact UV.compress_mem_compression a)
  have right := kneser_shift_prefix_right (N := N) P
    (fun _ h => (mem_powersetCard.mp (p h)).1) (by
      intro i j ij jn A a
      rw [← (stab i j ij jn).2.1]
      exact UV.compress_mem_compression a)
  have last := kneser_shift_prefix_right (N := N) Q
    (fun _ h => (mem_powersetCard.mp (q h)).1) (by
      intro i j ij jn A a
      rw [← (stab i j ij jn).2.2]
      exact UV.compress_mem_compression a)
  refine ⟨R,P,Q,r,p,q,cr,cp,cq,dp,dq,(fun _ a _ b => ir a b),pq,?_,?_,
    kneser_overlap_clique_right P Q p q pq right⟩
  · intro A a B b ab
    obtain ⟨aa,ca⟩ := mem_powersetCard.mp a
    obtain ⟨bb,cb⟩ := mem_powersetCard.mp b
    exact ⟨fun h => left A h B bb (cb.trans ca.symm) ab,
      fun h => right B h A aa (ca.trans cb.symm) ab,
      fun h => last B h A aa (ca.trans cb.symm) ab⟩
  · exact kneser_overlap_shift_hit R (fun _ h => (mem_powersetCard.mp (r h)).1)
      (fun _ a _ b => ir a b) left
