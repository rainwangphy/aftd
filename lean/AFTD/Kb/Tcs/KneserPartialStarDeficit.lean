import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapCriticalInterpolation
import AFTD.Kb.Tcs.KneserOverlapIntersectingNeighbors

/-!
# kneser_partial_star_deficit

Topic: combinatorics   Node: 03ff012c1cd7

Provenance: original. Related work: OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. The first critical layer of the marked-shadow argument, m=2b+s.

Let b,p be natural numbers with 2≤b and 2b≤p. On Fin p let X be an intersecting family of b-sets and let Z be an intersecting subfamily of a family Q of (b−1)-sets. Let Y be all b-sets disjoint from some member of X or Z, and W all members of Q disjoint from some member of X. Put l=binomial(p−1,b−2), u=binomial(p−1,b−1), h=binomial(p−1,b), and δ=max(0,|X|+|Z|−|Y|−|W|). Then lδ≤max(0,l+u−h)|Q| and uδ≤max(0,l+u−h)(l+u−|Q|).
-/

open Finset in
theorem kneser_partial_star_deficit {p b : ℕ} (hb : 2 ≤ b) (hp : 2*b ≤ p)
    (X Z Q : Finset (Finset (Fin p)))
    (x : (X : Set (Finset (Fin p))).Sized b)
    (q : (Q : Set (Finset (Fin p))).Sized (b-1))
    (zq : Z ⊆ Q)
    (ix : ∀ A ∈ X, ∀ B ∈ X, ¬Disjoint A B)
    (iz : ∀ A ∈ Z, ∀ B ∈ Z, ¬Disjoint A B) :
    let Y := ((univ : Finset (Fin p)).powersetCard b).filter fun T =>
      ∃ A ∈ X ∪ Z, Disjoint A T
    let W := Q.filter fun T => ∃ A ∈ X, Disjoint A T
    let l := (p-1).choose (b-2)
    let u := (p-1).choose (b-1)
    let h := (p-1).choose b
    let δ := (X.card+Z.card)-(Y.card+W.card)
    l*δ ≤ (l+u-h)*Q.card ∧ u*δ ≤ (l+u-h)*(l+u-Q.card) := by
  intro Y W l u h δ
  let K := (univ : Finset (Fin p)).powersetCard (b-1)
  let V := K.filter fun T => ∃ A ∈ X, Disjoint A T
  have z : (Z : Set (Finset (Fin p))).Sized (b-1) := fun _ a => q (zq a)
  have inc : Q ⊆ K := fun _ a => mem_powersetCard.mpr ⟨subset_univ _,q a⟩
  have card : K.card = l+u := by
    unfold K l u
    rw [card_powersetCard,card_univ,Fintype.card_fin]
    have e := Nat.choose_succ_succ' (p-1) (b-2)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p),show b-2+1=b-1 by omega] at e
    exact e
  have ord : l ≤ u := by
    unfold l u
    have le := Nat.choose_le_succ_of_lt_half_left (n := p-1) (r := b-2) (by omega)
    rwa [show b-2+1=b-1 by omega] at le
  have ord' : u ≤ h := by
    unfold u h
    by_cases eq : p = 2*b
    · rw [Nat.choose_symm_of_eq_add (show p-1=b-1+b by omega)]
    have le := Nat.choose_le_succ_of_lt_half_left (n := p-1) (r := b-1) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ b)] at le
  have pos : 0 < l := Nat.choose_pos (by omega)
  have one : h*X.card ≤ u*Y.card := by
    have g := kneser_overlap_intersecting_neighbors (d := b) (by omega : 0 < b)
      (by omega) hp (by omega) X x ix
    apply g.trans
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro T t
    obtain ⟨i,A,a,v⟩ := mem_filter.mp t
    exact mem_filter.mpr ⟨i,A,mem_union_left _ a,v⟩
  have two : h*Z.card ≤ l*Y.card := by
    have g := kneser_overlap_intersecting_neighbors (d := b) (by omega : 0 < b-1)
      (by omega) (by omega) (by omega) Z z iz
    apply g.trans
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro T t
    obtain ⟨i,A,a,v⟩ := mem_filter.mp t
    exact mem_filter.mpr ⟨i,A,mem_union_right _ a,v⟩
  have three : X.card + Q.card ≤ W.card + (l+u) := by
    have g := kneser_overlap_intersecting_neighbors (d := b-1) (by omega : 0 < b)
      (by omega) hp (by omega) X x ix
    have vv : X.card ≤ V.card := Nat.le_of_mul_le_mul_left g (show 0 < u by omega)
    have cap := card_le_card (union_subset (show V ⊆ K from filter_subset _ _) inc)
    have eq : V ∩ Q = W := by
      ext T
      simp only [V,W,mem_inter,mem_filter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨inc h.1,h.2⟩,h.1⟩⟩
    have e := card_union_add_card_inter V Q
    rw [eq] at e
    omega
  exact kneser_overlap_critical_interpolation pos ord ord' (card_le_card zq)
    ((card_le_card inc).trans_eq card) one two three
