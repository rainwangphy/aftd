import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.G

/-!
# two_weakly_compatible_three_free_labels_unique

Topic: combinatorics   Node: fe059738aa43

Provenance: original. Related work: OP-3554, a follow-up to the quadratic bound on the problem of arXiv:2612.01710 §6. The forbidden pattern and empty-split convention are those of arXiv:2608.23275 §2. The construction specializes AFTD experiment 60280 to two labels in its short run. Experiments 67448–67450 motivated the six-label description and the lift tests.

Let n ≥ 8 and let S be a 2-weakly compatible family of subsets of Fin n. If X has three labels and A and B are both disjoint from X, and for each subset C of X both A ∪ C and B ∪ C belong to S, then either A=B or, for every label k outside X, membership in A is equivalent to nonmembership in B.
-/

namespace SplitPuncture
open Finset
variable {n : ℕ} {S : Finset (Finset (Fin n))} {X A B : Finset (Fin n)}

lemma transfer (hs : split_sides_two_weakly_compatible S) (hx : X.card = 3)
    (ha : Disjoint X A) (hb : Disjoint X B)
    (ca : ∀ C ⊆ X, A ∪ C ∈ S) (cb : ∀ C ⊆ X, B ∪ C ∈ S)
    {p q : Fin n} (hp : p ∉ X) (hq : q ∉ X) (hpq : p ≠ q)
    (epa : p ∈ A ↔ q ∈ A) (epb : p ∈ B ↔ q ∈ B)
    {k : Fin n} (hk : k ∉ X) (ek : k ∈ A ↔ p ∈ A) : k ∈ B ↔ p ∈ B := by
  by_contra en
  have kp : p ≠ k := by rintro rfl; simp at en
  have kq : q ≠ k := by rintro rfl; exact en epb.symm
  apply hs
  refine ⟨p,q,insert k X,hpq,by simp [kp,hp],by simp [kq,hq],by simp [hk,hx],?_⟩
  intro u hu
  rcases mem_insert.mp hu with rfl | hu
  · let R := if p ∈ A then ∅ else X
    have sr : R ⊆ X := by unfold R; split <;> simp
    refine ⟨A ∪ R,ca R sr,?_,?_⟩
    · simpa [mem_union,show p ∉ R from fun h => hp (sr h),show q ∉ R from fun h => hq (sr h)]
    · intro b h
      simp only [mem_union,show p ∉ R from fun h => hp (sr h),or_false]
      rcases mem_insert.mp h with rfl | h
      · have hu' : b ∉ R := fun e => hk (sr e)
        simpa [hu']
      · have h' := disjoint_left.mp ha h
        have nu : b ≠ u := by rintro rfl; contradiction
        by_cases g : p ∈ A <;> simp [R,g,h',h,nu]
  · let R := if p ∈ B then {u} else X.erase u
    have sr : R ⊆ X := by unfold R; split <;> simp [hu,erase_subset]
    refine ⟨B ∪ R,cb R sr,?_,?_⟩
    · simpa [mem_union,show p ∉ R from fun h => hp (sr h),show q ∉ R from fun h => hq (sr h)]
    · intro b h
      simp only [mem_union,show p ∉ R from fun h => hp (sr h),or_false]
      rcases mem_insert.mp h with rfl | h
      · have hbr : b ∉ R := fun e => hk (sr e)
        have nu : b ≠ u := by rintro rfl; contradiction
        simp [hbr,nu,en]
      · have h' := disjoint_left.mp hb h
        by_cases g : p ∈ B <;> simp [R,g,h',h]

end SplitPuncture

theorem two_weakly_compatible_three_free_labels_unique {n : ℕ} (hn : 8 ≤ n)
    {S : Finset (Finset (Fin n))} (hs : split_sides_two_weakly_compatible S)
    (X A B : Finset (Fin n)) (hx : X.card = 3) (ha : Disjoint X A) (hb : Disjoint X B)
    (ca : ∀ C ⊆ X, A ∪ C ∈ S) (cb : ∀ C ⊆ X, B ∪ C ∈ S) :
    A = B ∨ ∀ k ∉ X, (k ∈ A ↔ k ∉ B) := by
  let f := fun i : Fin n => (decide (i ∈ A),decide (i ∈ B))
  have hsize : (Finset.univ : Finset (Bool × Bool)).card <
      ((Finset.univ : Finset (Fin n)) \ X).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ X)]
    simp [hx]; omega
  obtain ⟨p,hp,q,hq,hpq,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hsize
    (f := f) (fun _ _ => Finset.mem_univ _)
  have hp' := (Finset.mem_sdiff.mp hp).2
  have hq' := (Finset.mem_sdiff.mp hq).2
  simp [f] at he
  have equiv (k : Fin n) (hk : k ∉ X) : (k ∈ A ↔ p ∈ A) ↔ (k ∈ B ↔ p ∈ B) :=
    ⟨SplitPuncture.transfer hs hx ha hb ca cb hp' hq' hpq he.1 he.2 hk,
     SplitPuncture.transfer hs hx hb ha cb ca hp' hq' hpq he.2 he.1 hk⟩
  by_cases h : p ∈ A ↔ p ∈ B
  · left
    ext k
    by_cases hk : k ∈ X
    · simp [Finset.disjoint_left.mp ha hk,Finset.disjoint_left.mp hb hk]
    · have := equiv k hk
      tauto
  · right
    intro k hk
    have := equiv k hk
    tauto
