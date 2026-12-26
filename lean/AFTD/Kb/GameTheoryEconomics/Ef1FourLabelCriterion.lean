import AFTD.Prelude

/-!
# ef1_four_label_criterion

Topic: fair_division   Node: 61a8ea1f19f8

Provenance: helper lemma. Step toward ef1_arbitrary_valuations_four_agents (OP-4560), extending the local argument of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf, §4 to four agents.

Suppose a rule on four votes for four slots always selects a slot with at least two votes when the votes are not all different. For any four bundles and arbitrary valuations, let each voter choose a favorite slot after removing each possible single item from all bundles. Whenever the labels of these profiles cover all slots, there is a bijection assigning agents to slots with EF1 against every slot. This property holds if and only if for each pair of voters fixed at s, some t different from s makes the rule choose s when the remaining pair votes for t.
-/

namespace FourVotes
open Finset
abbrev Vote := Fin 4 → Fin 4
abbrev Rule := Vote → Fin 4

def voters (w : Vote) (p : Fin 4) := univ.filter fun i => w i = p
def Popular (w : Vote) (p : Fin 4) := 2 ≤ (voters w p).card
def Selects (L : Rule) := ∀ w, ¬ Function.Injective w → Popular w (L w)
def split (S : Finset (Fin 4)) (s t : Fin 4) : Vote := fun i => if i ∈ S then s else t
def Star (L : Rule) := ∀ S : Finset (Fin 4), S.card = 2 → ∀ s,
  ∃ t, t ≠ s ∧ L (split S s t) = s

def Local (L : Rule) : Prop :=
  ∀ (m : ℕ) (v : Fin 4 → Finset (Fin m) → ℝ) (A : Fin 4 → Finset (Fin m))
    (w : Fin m → Vote), (∀ g i p, v i ((A p).erase g) ≤ v i ((A (w g i)).erase g)) →
    (∀ p, ∃ g, L (w g) = p) →
    ∃ σ : Equiv.Perm (Fin 4), ∀ i p, v i (A p) ≤ v i (A (σ i)) ∨
      ∃ g ∈ A (σ i) ∪ A p, v i ((A p).erase g) ≤ v i ((A (σ i)).erase g)

@[simp] lemma mem_voters {w : Vote} {p i : Fin 4} : i ∈ voters w p ↔ w i = p := by
  simp [voters]

lemma pop_iff {w : Vote} {p : Fin 4} :
    Popular w p ↔ ∃ i j, i ≠ j ∧ w i = p ∧ w j = p := by
  unfold Popular
  simpa [Nat.succ_le_iff,and_assoc,and_left_comm,and_comm] using
    (Finset.one_lt_card (s := voters w p))

lemma no_inj {w : Vote} {p : Fin 4} (h : Popular w p) : ¬ Function.Injective w := by
  obtain ⟨i,j,hij,hi,hj⟩ := pop_iff.mp h
  exact fun hinj => hij (hinj (hi.trans hj.symm))

lemma match_votes {L : Rule} (hL : Selects L) (hstar : Star L)
    {m : ℕ} (w : Fin m → Vote) (hfull : ∀ p, ∃ g, L (w g) = p) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i, ∃ g, w g i = σ i := by
  classical
  by_cases hi : ∃ g, Function.Injective (w g)
  · obtain ⟨g,hg⟩ := hi
    exact ⟨Equiv.ofBijective (w g) (Finite.injective_iff_bijective.mp hg),fun i => ⟨g,rfl⟩⟩
  push Not at hi
  let N := fun p : Fin 4 => univ.filter fun i : Fin 4 => ∃ g, w g i = p
  have mem (p i) : i ∈ N p ↔ ∃ g, w g i = p := by simp [N]
  have hhall : ∀ U : Finset (Fin 4), U.card ≤ (U.biUnion N).card := by
    intro U
    by_contra! hbad
    let B := U.biUnion N
    have hB (p : Fin 4) (hp : p ∈ U) (g : Fin m) : voters (w g) p ⊆ B :=
      fun i hi => mem_biUnion.mpr ⟨p,hp,(mem p i).mpr ⟨g,mem_voters.mp hi⟩⟩
    have h2 : 2 ≤ B.card := by
      have hu : 0 < U.card := lt_of_le_of_lt (Nat.zero_le _) hbad
      obtain ⟨p,hp⟩ := card_pos.mp hu
      obtain ⟨g,rfl⟩ := hfull p
      exact le_trans (hL (w g) (hi g)) (card_le_card (hB _ hp g))
    have hn : U ≠ univ := by
      intro he
      have hu : univ ⊆ B := by
        intro i _
        obtain ⟨g,_⟩ := hfull 0
        exact hB (w g i) (he.symm ▸ mem_univ _) g (mem_voters.mpr rfl)
      exact hbad.not_ge (card_le_card ((subset_univ _).trans hu))
    have hu : U.card < 4 := by
      simpa using card_lt_card (ssubset_univ_iff.mpr hn)
    change B.card < U.card at hbad
    have hbc : B.card = 2 := by omega
    have huc : U.card = 3 := by omega
    have hc : (Uᶜ : Finset (Fin 4)).card = 1 := by simp [card_compl,huc]
    obtain ⟨s,hs⟩ := card_eq_one.mp hc
    have hsc : (Bᶜ : Finset (Fin 4)).card = 2 := by simp [card_compl,hbc]
    obtain ⟨t,ht,he⟩ := hstar Bᶜ hsc s
    have htU : t ∈ U := by
      by_contra h
      exact ht (mem_singleton.mp (hs ▸ (mem_compl.mpr h) : t ∈ ({s} : Finset _)))
    obtain ⟨g,hg⟩ := hfull t
    have hpt : Popular (w g) t := hg ▸ hL _ (hi g)
    have hv : voters (w g) t = B :=
      Finset.eq_of_subset_of_card_le (hB t htU g) (hbc ▸ hpt)
    have hw : w g = split Bᶜ s t := by
      funext i
      unfold split
      split
      next hin =>
        have h : w g i ∉ U := fun hm => mem_compl.mp hin (hB _ hm g (mem_voters.mpr rfl))
        exact mem_singleton.mp (hs ▸ (mem_compl.mpr h) : w g i ∈ ({s} : Finset _))
      next hin =>
        have h : i ∈ B := by simpa using hin
        exact mem_voters.mp (hv.symm ▸ h : i ∈ voters (w g) t)
    rw [hw,he] at hg
    exact ht hg.symm
  obtain ⟨f,hf,hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hhall
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  refine ⟨e.symm,fun i => ?_⟩
  have h : e (e.symm i) ∈ N (e.symm i) := hm _
  rw [e.apply_symm_apply] at h
  exact (mem _ _).mp h

lemma suff {L : Rule} (hL : Selects L) (hstar : Star L) : Local L := by
  intro m v A w hv hfull
  obtain ⟨e,he⟩ := match_votes hL hstar w hfull
  refine ⟨e,?_⟩
  intro i p
  obtain ⟨g,hg⟩ := he i
  have h := hv g i p
  rw [hg] at h
  by_cases hm : g ∈ A (e i) ∪ A p
  · exact Or.inr ⟨g,hm,h⟩
  rw [mem_union,not_or] at hm
  exact Or.inl (by simpa [erase_eq_of_notMem hm.1,erase_eq_of_notMem hm.2] using h)
end FourVotes

namespace FourVotes
open Finset
lemma split_pop {S : Finset (Fin 4)} (hS : S.card = 2) (s t : Fin 4) :
    Popular (split S s t) s := by
  have he : S ⊆ voters (split S s t) s := fun i hi => mem_voters.mpr (if_pos hi)
  exact le_trans hS.ge (card_le_card he)

lemma two_options {S : Finset (Fin 4)} (hS : S.card = 2) {L : Rule} (hL : Selects L)
    (s t : Fin 4) : L (split S s t) = s ∨ L (split S s t) = t := by
  have h := hL _ (no_inj (split_pop hS s t))
  obtain ⟨i,_,_,hi,_⟩ := pop_iff.mp h
  rw [← hi]
  unfold split
  split <;> simp

lemma necessary {L : Rule} (hL : Selects L) (hc : Local L) : Star L := by
  intro S hS s
  by_contra! he
  let v (i : Fin 4) (T : Finset (Fin 4)) : ℝ :=
    if T = ∅ then 1 else if i ∈ S ∧ T = {s} then 2 else 0
  let A (p : Fin 4) : Finset (Fin 4) := {p}
  have hf (g i p) : v i ((A p).erase g) ≤ v i ((A (split S s g i)).erase g) := by
    by_cases h : i ∈ S
    · by_cases he : g = s
      · subst g
        by_cases hp : s = p
        · subst p; simp [split,h]
        · simp [split,A,v,h,hp,Ne.symm hp]
      · by_cases hp : g = p
        · subst p; simp [split,A,v,h,he,Ne.symm he]
        · by_cases hs : p = s <;> simp [split,A,v,h,he,Ne.symm he,hp,Ne.symm hp,hs] <;> norm_num
    · by_cases hp : g = p
      · subst p; simp [split,h]
      · simp [split,A,v,h,hp,Ne.symm hp]
  have hfull (p) : ∃ g, L (split S s g) = p := by
    refine ⟨p,?_⟩
    exact (two_options hS hL s p).elim (fun h => by
      by_contra hh
      exact he p (by rintro rfl; contradiction) h) id
  obtain ⟨e,hen⟩ := hc 4 v A (split S s) hf hfull
  have onlyS (i) (hi : i ∈ S) : e i = s := by
    by_contra h
    have hm := hen i s
    rcases hm with hm|⟨g,hg,hm⟩
    · norm_num [v,A,hi,h] at hm
    · simp only [A,mem_union,mem_singleton] at hg
      rcases hg with rfl|rfl <;> norm_num [v,A,hi,h,Ne.symm h] at hm
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  exact hij (e.injective ((onlyS i hi).trans (onlyS j hj).symm))

end FourVotes

open FourVotes in
theorem ef1_four_label_criterion (L : Rule) (hp : Selects L) :
    Local L ↔ Star L := ⟨necessary hp,suff hp⟩
