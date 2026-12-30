import AFTD.Prelude
import AFTD.Kb.Tcs.KneserTailCrossLoss

/-!
# kneser_overlap_intersecting_neighbors

Topic: combinatorics   Node: bd370f2a2ae8

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. The first critical layer of the marked-shadow argument, m=2b+s.

For natural p,j,d with j,d positive, 2j≤p and j+d≤p, let X be an intersecting family of j-subsets of Fin p. Let N consist of all d-subsets disjoint from at least one member of X. Then binomial(p−1,d) times |X| is at most binomial(p−1,j−1) times |N|.
-/

open Finset in
theorem kneser_overlap_intersecting_neighbors {p j d : ℕ} (hj : 0 < j) (_hd : 0 < d)
    (lim : 2*j ≤ p) (room : j+d ≤ p)
    (X : Finset (Finset (Fin p))) (sz : (X : Set (Finset (Fin p))).Sized j)
    (inter : ∀ A ∈ X, ∀ B ∈ X, ¬Disjoint A B) :
    let N := ((univ : Finset (Fin p)).powersetCard d).filter fun T => ∃ A ∈ X, Disjoint A T
    (p-1).choose d * X.card ≤ (p-1).choose (j-1) * N.card := by
  classical
  intro N
  let K := (univ : Finset (Fin p)).powersetCard d
  let F := K \ N
  have sub : N ⊆ K := filter_subset _ _
  have card : F.card = p.choose d - N.card := by
    unfold F
    rw [card_sdiff_of_subset sub]
    simp [K]
  have small : X.card ≤ p.choose j - (p-1).choose j := by
    by_contra! h
    have := (kneser_tail_cross_loss (show j+j ≤ p by omega) X X sz sz inter h).1
    omega
  have ident : p.choose j - (p-1).choose j = (p-1).choose (j-1) := by
    have up : 1 ≤ p := by omega
    have e := Nat.choose_succ_succ' (p-1) (j-1)
    rw [Nat.sub_add_cancel up,Nat.sub_add_cancel hj] at e
    omega
  rw [ident] at small
  have bound : (p-1).choose d ≤ p.choose d := Nat.choose_le_choose _ (by omega)
  by_cases big : p.choose d - (p-1).choose d < F.card
  · have f : (F : Set (Finset (Fin p))).Sized d :=
      fun _ h => (mem_powersetCard.mp (mem_sdiff.mp h).1).2
    have cross : ∀ T ∈ F, ∀ A ∈ X, ¬Disjoint T A := by
      intro T t A a q
      obtain ⟨v,n⟩ := mem_sdiff.mp t
      exact n (mem_filter.mpr ⟨v,A,a,q.symm⟩)
    have g := (kneser_tail_cross_loss (show d+j ≤ p by omega) F X f sz cross big).2
    rw [ident,show p.choose d-F.card=N.card by omega,mul_comm,mul_comm N.card] at g
    exact g
  exact Nat.mul_le_mul (by omega : (p-1).choose d ≤ N.card) small |>.trans_eq (mul_comm _ _)
