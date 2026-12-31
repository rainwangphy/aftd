import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrCampClock

/-!
# ejr_camp_mixed

Topic: social_choice   Node: 7d8983264490

Provenance: helper lemma. IN-3637. OP-22, arXiv:2007.01795 §7.1 Question 2. All-prefix approval rankings by recursive voter partitions. The two adjacent sizes of arXiv:2302.01989 Proposition 8 and the single-size Droop-EJR+ guarantee in arXiv:2508.00811 Theorem 1 do not require one ranking at every size. The general question remains open in arXiv:2612.35194 pp. 2 and 19.

Suppose three groups cover the nonempty electorate and every candidate shared between groups is unanimous on each group it touches. If the common ballots have the stated representation for each pair and the triple, any strict claim not contained in a single group has a witness.
-/

namespace EJRCamp
open Finset
variable {n m : ℕ} {S X Y Z G : Finset (Fin n)} {A : Fin n → Finset (Fin m)}
  {P : Finset (Fin m)} {k l : ℕ}

def cross (A : Fin n → Finset (Fin m)) (X Y : Finset (Fin n)) :=
  ∀ i ∈ X, ∀ j ∈ Y, A i ∩ A j ⊆ common A X ∩ common A Y
lemma witness (x : ¬Disjoint G X) (many : l ≤ (common A X ∩ P).card) :
    ∃ i ∈ G, l ≤ (A i ∩ P).card := by
  obtain ⟨i,ig,ix⟩ := not_disjoint_iff.mp x
  exact ⟨i,ig,many.trans (card_le_card (inter_subset_inter
    (fun _ hc => (mem_filter.mp hc).2 i ix) Subset.rfl))⟩

lemma pair (c : cross A X Y) (x : ¬Disjoint G X) (y : ¬Disjoint G Y) :
    common A G ⊆ common A X ∩ common A Y := by
  obtain ⟨i,ig,ix⟩ := not_disjoint_iff.mp x
  obtain ⟨j,jg,jy⟩ := not_disjoint_iff.mp y
  intro z h
  exact c i ix j jy (mem_inter.mpr ⟨(mem_filter.mp h).2 i ig,(mem_filter.mp h).2 j jg⟩)

lemma two {N : ℕ} (hn : 0 < N) (c : cross A X Y) (sub : G ⊆ X ∪ Y)
    (nx : ¬G ⊆ X) (ny : ¬G ⊆ Y)
    (a : l*N < (k+1)*G.card) (d : l ≤ (common A G).card)
    (pay : min (quota N (X.card+Y.card) k) (common A X ∩ common A Y).card ≤
      max (common A X ∩ P).card (common A Y ∩ P).card) :
    ∃ i ∈ G, l ≤ (A i ∩ P).card := by
  have x : ¬ Disjoint G X := by
    obtain ⟨i,h,b⟩ := not_subset.mp ny
    exact not_disjoint_iff.mpr ⟨i,h,(mem_union.mp (sub h)).resolve_right b⟩
  have y : ¬ Disjoint G Y := by
    obtain ⟨i,h,b⟩ := not_subset.mp nx
    exact not_disjoint_iff.mpr ⟨i,h,(mem_union.mp (sub h)).resolve_left b⟩
  have size := (card_le_card sub).trans (card_union_le _ _)
  have cl := below hn (a.trans_le (Nat.mul_le_mul_left _ size))
  have req := d.trans (card_le_card (pair c x y))
  exact (le_max_iff.mp ((le_min cl req).trans pay)).elim (witness x) (witness y)
end EJRCamp

open Finset EJRCamp
set_option maxHeartbeats 1200000

theorem ejr_camp_mixed {n m : ℕ} {A : Fin n → Finset (Fin m)}
    {S X Y Z : Finset (Fin n)} {k : ℕ}
    (pos : 0 < S.card) (part : S = X ∪ Y ∪ Z)
    (xy : cross A X Y) (xz : cross A X Z) (yz : cross A Y Z)
    (P : Finset (Fin m))
    (all3 : min k (common A X ∩ common A Y ∩ common A Z).card ≤ (common A X ∩ P).card)
    (both : min (quota S.card (X.card+Y.card) k) (common A X ∩ common A Y).card ≤
      (common A X ∩ P).card)
    (next : min (quota S.card (X.card+Z.card) k) (common A X ∩ common A Z).card ≤
      (common A X ∩ P).card)
    (last : min (quota S.card (Y.card+Z.card) k) (common A Y ∩ common A Z).card ≤
      max (common A Y ∩ P).card (common A Z ∩ P).card)
    (l : ℕ) (G : Finset (Fin n)) (sub : G ⊆ S)
    (nx : ¬G ⊆ X) (ny : ¬G ⊆ Y) (nz : ¬G ⊆ Z)
    (a : l*S.card < (k+1)*G.card) (d : l ≤ (common A G).card) :
    ∃ i ∈ G, l ≤ (A i ∩ P).card := by
  have su : G ⊆ X ∪ Y ∪ Z := sub.trans part.le
  by_cases x : Disjoint G X
  · rw [disjoint_left] at x
    exact two pos yz (by intro i h; have e := su h; simp only [mem_union] at e ⊢; grind) ny nz a d last
  by_cases y : Disjoint G Y
  · rw [disjoint_left] at y
    exact two pos xz (by intro i h; have e := su h; simp only [mem_union] at e ⊢; grind) nx nz a d (next.trans (le_max_left _ _))
  by_cases z : Disjoint G Z
  · rw [disjoint_left] at z
    exact two pos xy (by intro i h; have e := su h; simp only [mem_union] at e ⊢; grind) nx ny a d (both.trans (le_max_left _ _))
  have ss := subset_inter (pair xy x y) ((pair xz x z).trans inter_subset_right)
  have lk := (below pos a).trans (room pos (card_le_card sub))
  exact witness x ((le_min lk (d.trans (card_le_card ss))).trans all3)
