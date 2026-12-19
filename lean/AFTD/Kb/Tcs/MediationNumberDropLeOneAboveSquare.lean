import AFTD.Prelude
import AFTD.Kb.Tcs.MediationNumberIffClosedCover
import AFTD.Kb.Tcs.MediationClosedCoverExpansion
import AFTD.Kb.Tcs.MediationNumber
import AFTD.Kb.Tcs.G

/-!
# mediation_number_drop_le_one_above_square

Topic: combinatorics   Node: 3909ef333026

Provenance: original. Related work: OP-4050, proposed here in connection with arXiv:2612.28217, Section 4 and Corollary 5.2. The argument replaces projective-plane uniqueness by an incidence expansion estimate.

For all natural n,k with k² < n, if the mediation number of n+1 is at most k then the mediation number of n is at most k+1. Thus any drop by at least two requires n ≤ μ(n+1)².
-/

namespace MedCover
open Finset
variable {α : Type} [Fintype α] [DecidableEq α] {n k : ℕ}

abbrev Pair (S : Finset α) := ↥(S.powersetCard 2)

def choices (B : α → Finset α) (p : α) (P : Finset α) :=
  P.biUnion (fun x => (occ B x).erase p)

theorem assign (B : α → Finset α) (hn : Fintype.card α = n+1)
    (hb : ∀ w, (B w).card ≤ k+1) (hc : ∀ x y, ∃ w, x ∈ B w ∧ y ∈ B w)
    (h : k*k < n) (p : α) (hp : p ∈ B p) :
    ∃ f : Pair ((B p).erase p) → α, Function.Injective f ∧
      ∀ P, f P ∈ choices B p P.val := by
  let S := (B p).erase p
  let t := fun P : Pair S => choices B p P.val
  apply (all_card_le_biUnion_card_iff_existsInjective' t).mp
  intro R
  let U := R.biUnion (fun P => P.val)
  have sub : U ⊆ S := by
    intro x hx
    obtain ⟨P,_,hx⟩ := mem_biUnion.mp hx
    exact (mem_powersetCard.mp P.property).1 hx
  have size : U.card ≤ k := by
    have b := card_le_card sub
    unfold S at b
    rw [card_erase_of_mem hp] at b
    have := hb p
    omega
  have bound : R.card ≤ U.card.choose 2 := by
    rw [← card_powersetCard]
    apply card_le_card_of_injOn (fun P => P.val)
    · intro P hP
      exact mem_powersetCard.mpr ⟨fun x hx => mem_biUnion.mpr ⟨P,hP,hx⟩,
        (mem_powersetCard.mp P.property).2⟩
    · exact fun _ _ _ _ eq => Subtype.ext eq
  have ex := mediation_closed_cover_expansion B hn hb hc h p U (sub.trans (erase_subset _ _))
  have eq : U.biUnion (fun x => (occ B x).erase p) = R.biUnion t := by
    simp only [U,t,choices,biUnion_biUnion]
  change U.card * k ≤ 2 * (U.biUnion (fun x => (occ B x).erase p)).card at ex
  rw [eq] at ex
  rw [Nat.choose_two_right] at bound
  have low := Nat.mul_le_mul_left U.card (show U.card-1 ≤ k by omega)
  omega

theorem recover (B : α → Finset α) (hn : Fintype.card α = n+1)
    (hb : ∀ w, (B w).card ≤ k+1) (hc : ∀ x y, ∃ w, x ∈ B w ∧ y ∈ B w)
    (h : k*k < n) (p : α) (center : ∀ w, w ∈ B w) :
    ∃ C : α → Finset α, (∀ w, B w ⊆ C w) ∧
      (∀ w, (C w).card ≤ k+2) ∧
      ∀ x y, x ≠ p → y ≠ p → ∃ w, w ≠ p ∧ x ∈ C w ∧ y ∈ C w := by
  classical
  let S := (B p).erase p
  obtain ⟨f,inj,good⟩ := assign B hn hb hc h p (center p)
  have aux (P : Pair S) : ∃ z, f P ≠ p ∧ P.val ⊆ insert z (B (f P)) := by
    obtain ⟨x,hx,hw⟩ := mem_biUnion.mp (good P)
    obtain ⟨ne,hh⟩ := mem_erase.mp hw
    have hx' := (mem_filter.mp hh).2
    obtain ⟨a,b,_,he⟩ := card_eq_two.mp (mem_powersetCard.mp P.property).2
    rw [he] at hx ⊢
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact ⟨b,ne,by simp [insert_subset_iff,singleton_subset_iff,hx']⟩
    · exact ⟨a,ne,by simp [insert_subset_iff,singleton_subset_iff,hx']⟩
  choose z hz using aux
  let g : α → α := Function.extend f z id
  let C := fun w => insert (g w) (B w)
  have sub (w) : B w ⊆ C w := subset_insert _ _
  refine ⟨C,sub,fun w => (card_insert_le _ _).trans (Nat.add_le_add_right (hb w) 1),?_⟩
  intro x y hx hy
  obtain ⟨w,hw,hw'⟩ := hc x y
  by_cases ne : w ≠ p
  · exact ⟨w,ne,sub w hw,sub w hw'⟩
  have eq : w = p := by tauto
  subst w
  by_cases eq : x = y
  · subst y
    exact ⟨x,hx,sub x (center x),sub x (center x)⟩
  let P : Pair S := ⟨{x,y},mem_powersetCard.mpr ⟨by simp [insert_subset_iff,singleton_subset_iff,S,hx,hy,hw,hw'],by simp [eq]⟩⟩
  have inc : P.val ⊆ C (f P) := by
    unfold C g
    rw [inj.extend_apply]
    exact (hz P).2
  exact ⟨f P,(hz P).1,inc (by simp [P]),inc (by simp [P])⟩
end MedCover

open Finset in
theorem mediation_number_drop_le_one_above_square {n k : ℕ}
    (h : k^2 < n) (hk : mediation_number (n+1) ≤ k) :
    mediation_number n ≤ k+1 := by
  obtain ⟨B,center,hb,hc⟩ := (mediation_number_iff_closed_cover (n+1) k).mp hk
  rw [sq] at h
  obtain ⟨C,sub,size,cov⟩ := MedCover.recover B (Fintype.card_fin _) hb hc h (Fin.last n) center
  let D := fun w : Fin n => univ.filter (fun x : Fin n => x.castSucc ∈ C w.castSucc)
  apply (mediation_number_iff_closed_cover n (k+1)).mpr
  refine ⟨D,?_,?_,?_⟩
  · intro w
    exact mem_filter.mpr ⟨mem_univ _,sub _ (center _)⟩
  · intro w
    apply le_trans _ (size w.castSucc)
    exact card_le_card_of_injOn Fin.castSucc (fun x hx => (mem_filter.mp hx).2)
      (Fin.castSucc_injective n).injOn
  · intro x y
    obtain ⟨w,hw,hx,hy⟩ := cov x.castSucc y.castSucc (Fin.castSucc_ne_last x) (Fin.castSucc_ne_last y)
    obtain ⟨i,rfl⟩ := Fin.eq_castSucc_of_ne_last hw
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
