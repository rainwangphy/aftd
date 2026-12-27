import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourLayerCriterion

/-!
# ef1_four_two_sides_obstruction

Topic: fair_division   Node: dbe193b3d159

Provenance: helper lemma. Test of the pairing argument in ef1_common_cut_secretive for the unrestricted OP-4560.

There are three known observers with real valuations of two items for whom no partition into four slots and grouping of the slots into two pairs has both properties. Each observer accepts every slot in at least one of the pairs, and each pair is accepted in full by at least two observers. Acceptance requires EF1 with one deletion total against every slot.
-/

namespace EfCopies
open EfBalanced

def pairScore (i : Fin 3) (A : Finset (Fin 2)) : ℕ :=
  if 0 ∈ A then
    if 1 ∈ A then 3 else if i = 0 then 1 else 2
  else if 1 ∈ A then
    if i = 0 then 2 else 0
  else if i = 0 then 0 else 1

noncomputable def pairValue : Values 2 := fun i A => pairScore i A

lemma pairReject (i : Fin 3) (A D : Finset (Fin 2))
    (hA : 0 ∉ A) (hD : 0 ∈ D)
    (h : (i = 0 ∧ 1 ∉ A ∧ 1 ∈ D) ∨ (i ≠ 0 ∧ 1 ∈ A ∧ 1 ∉ D)) :
    ¬ Accept (pairValue i) A D := by
  have test : ∀ (i : Fin 3) (A D : Finset (Fin 2)), 0 ∉ A → 0 ∈ D →
      ((i = 0 ∧ 1 ∉ A ∧ 1 ∈ D) ∨ (i ≠ 0 ∧ 1 ∈ A ∧ 1 ∉ D)) →
      pairScore i A < pairScore i D ∧
      ∀ g : Fin 2, pairScore i (A.erase g) < pairScore i (D.erase g) := by
    decide +kernel
  obtain ⟨hd,he⟩ := test i A D hA hD h
  rintro (hle | ⟨g,_,hle⟩)
  · exact hd.not_ge (by unfold pairValue at hle; exact_mod_cast hle)
  exact (he g).not_ge (by unfold pairValue at hle; exact_mod_cast hle)

end EfCopies

open EfBalanced EfCopies in
theorem ef1_four_two_sides_obstruction :
    ∃ v : Values 2, ∀ B : Slots 2, Split B →
      ¬ ∃ e : (Bool × Fin 2) ≃ Fin 4,
        (∀ i, ∃ b, ∀ j p, Accept (v i) (B (e (b,j))) (B p)) ∧
        (∀ b, ∃ i l, i ≠ l ∧ ∀ j p, Accept (v i) (B (e (b,j))) (B p) ∧
            Accept (v l) (B (e (b,j))) (B p)) := by
  refine ⟨pairValue, ?_⟩
  rintro B hs ⟨e,hrow,hside⟩
  obtain ⟨p,hp,up⟩ := hs 0
  obtain ⟨q,hq,uq⟩ := hs 1
  by_cases h : p = q
  · subst q
    obtain ⟨b,hb⟩ := hrow 0
    have force (j : Fin 2) : e (b,j) = p := by
      by_contra hn
      exact pairReject 0 (B (e (b,j))) (B p) (fun hx => hn (up _ hx)) hp
        (Or.inl ⟨rfl,fun hx => hn (uq _ hx),hq⟩) (hb j p)
    have he := e.injective ((force 0).trans (force 1).symm)
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd he)
  obtain ⟨⟨b,j⟩,hb⟩ := e.surjective q
  obtain ⟨i,l,hil,ha⟩ := hside b
  have both := ha j p
  rw [hb] at both
  have onlyZero (k : Fin 3) (hk : Accept (pairValue k) (B q) (B p)) : k = 0 := by
    by_contra hn
    exact pairReject k (B q) (B p) (fun hx => h (up _ hx).symm) hp
      (Or.inr ⟨hn,hq,fun hx => h (uq _ hx)⟩) hk
  exact hil ((onlyZero i both.1).trans (onlyZero l both.2).symm)
