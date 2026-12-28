import AFTD.Prelude
import AFTD.Kb.Tcs.AntiRamseyPartitionBipartitionColorEq
import AFTD.Kb.Tcs.IsRainbowPartitionFree

/-!
# anti_ramsey_partition_rank_data

Topic: combinatorics   Node: 10a4f8299246

Provenance: helper lemma. AFTD OP-4114, arXiv:2612.30376 Question 6.1 and Sections 4–5. Large-order route from Sections 2–3 of https://sarveshkapre.com/papers/rainbow-partitions/rainbow-partitions.pdf (26 December 2026), with discrete shadow and layer estimates.

A surjective rainbow-partition-free colouring on r points, r at least five, extends to a function on all sets, constant on complementary pairs. Choose a minimum-size representative per colour. All have size at most half. The two parts of every proper binary split have the same colour or one part has the colour of their union.
-/

namespace ARRep

open Finset

variable {r c : ℕ}

lemma good_compl (S : Finset (Fin r)) (h : S.Nonempty ∧ S ≠ univ) :
    Sᶜ.Nonempty ∧ Sᶜ ≠ univ := by
  refine ⟨(compl_ne_univ_iff_nonempty Sᶜ).mp ?_, (compl_ne_univ_iff_nonempty S).mpr h.1⟩
  rw [compl_compl]
  exact h.2

lemma total (hr : 5 ≤ r)
    (g : {S : Finset (Fin r) // S.Nonempty ∧ S ≠ univ} → Fin c)
    (hf : is_rainbow_partition_free (α := Fin r) g) :
    ∃ f : Finset (Fin r) → Fin c,
      (∀ (S : Finset (Fin r)) (h : S.Nonempty ∧ S ≠ univ), f S = g ⟨S, h⟩) ∧
      (∀ S, f Sᶜ = f S) := by
  classical
  let z : Fin r := ⟨0, by omega⟩
  have hz : ({z} : Finset (Fin r)) ≠ univ := by
    intro eq
    have h := congrArg Finset.card eq
    rw [card_singleton, card_univ, Fintype.card_fin] at h
    omega
  let d := g ⟨{z}, singleton_nonempty z, hz⟩
  let f : Finset (Fin r) → Fin c := fun S =>
    if h : S.Nonempty ∧ S ≠ univ then g ⟨S, h⟩ else d
  have he : ∀ (S : Finset (Fin r)) (h : S.Nonempty ∧ S ≠ univ), f S = g ⟨S, h⟩ :=
    fun S h => dif_pos h
  refine ⟨f, he, ?_⟩
  intro S
  by_cases h : S.Nonempty ∧ S ≠ univ
  · have hc := good_compl S h
    rw [he Sᶜ hc, he S h]
    symm
    refine anti_ramsey_partition_bipartition_color_eq r (by omega) g ?_ S h.1 h.2 hc.1 hc.2
    rintro ⟨P, hP, hi⟩
    exact hf P hP.ge hi
  · have hc : ¬ (Sᶜ.Nonempty ∧ Sᶜ ≠ univ) := by
      intro hs
      have hb := good_compl Sᶜ hs
      rw [compl_compl] at hb
      exact h hb
    unfold f
    rw [dif_neg hc, dif_neg h]

lemma triple
    (g : {S : Finset (Fin r) // S.Nonempty ∧ S ≠ univ} → Fin c)
    (hf : is_rainbow_partition_free (α := Fin r) g)
    (f : Finset (Fin r) → Fin c)
    (he : ∀ (S : Finset (Fin r)) (h : S.Nonempty ∧ S ≠ univ), f S = g ⟨S, h⟩)
    (hc : ∀ S, f Sᶜ = f S)
    (A B : Finset (Fin r)) (ha : A.Nonempty) (hb : B.Nonempty)
    (hd : Disjoint A B) (hu : A ∪ B ≠ univ) :
    f A = f B ∨ f (A ∪ B) = f A ∨ f (A ∪ B) = f B := by
  classical
  have hn := (good_compl (A ∪ B) ⟨ha.inl, hu⟩).1
  let P₁ := Finpartition.indiscrete (show A ≠ ⊥ from ha.ne_empty)
  let P₂ : Finpartition (A ∪ B) :=
    P₁.extend (show B ≠ ⊥ from hb.ne_empty) hd rfl
  let P : Finpartition (⊤ : Finset (Fin r)) :=
    P₂.extend (show (A ∪ B)ᶜ ≠ ⊥ from hn.ne_empty) disjoint_compl_right sup_compl_eq_top
  have hP : 2 ≤ P.parts.card := by
    unfold P P₂
    rw [Finpartition.card_extend, Finpartition.card_extend]
    omega
  have hp : P.parts = {(A ∪ B)ᶜ, B, A} := rfl
  by_contra h
  apply hf P hP
  intro X hx Y hy hX hY hxy
  have eq := (he X hX).trans (hxy.trans (he Y hY).symm)
  rw [hp] at hx hy
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> subst X <;> subst Y <;>
    first
    | rfl
    | exact (h (Or.inl eq)).elim
    | exact (h (Or.inl eq.symm)).elim
    | exact (h (Or.inr (Or.inl ((hc _).symm.trans eq)))).elim
    | exact (h (Or.inr (Or.inl ((hc _).symm.trans eq.symm)))).elim
    | exact (h (Or.inr (Or.inr ((hc _).symm.trans eq)))).elim
    | exact (h (Or.inr (Or.inr ((hc _).symm.trans eq.symm)))).elim

lemma least_rep
    (g : {S : Finset (Fin r) // S.Nonempty ∧ S ≠ univ} → Fin c)
    (sur : Function.Surjective g) (f : Finset (Fin r) → Fin c)
    (he : ∀ (S : Finset (Fin r)) (h : S.Nonempty ∧ S ≠ univ), f S = g ⟨S, h⟩)
    (i : Fin c) :
    ∃ T : Finset (Fin r), (T.Nonempty ∧ T ≠ univ) ∧ f T = i ∧
      ∀ S : Finset (Fin r), (S.Nonempty ∧ S ≠ univ) → f S = i → T.card ≤ S.card := by
  classical
  let F := univ.filter (fun S : Finset (Fin r) => (S.Nonempty ∧ S ≠ univ) ∧ f S = i)
  have hn : F.Nonempty := by
    obtain ⟨S, hS⟩ := sur i
    exact ⟨S.val, mem_filter.mpr ⟨mem_univ _, S.property, (he _ S.property).trans hS⟩⟩
  obtain ⟨T, hT, hmin⟩ := F.exists_min_image Finset.card hn
  obtain ⟨ht, hi⟩ := (mem_filter.mp hT).2
  exact ⟨T, ht, hi, fun S hs hsi => hmin S (mem_filter.mpr ⟨mem_univ _, hs, hsi⟩)⟩

end ARRep

theorem anti_ramsey_partition_rank_data {r c : ℕ} (hr : 5 ≤ r)
    (g : {S : Finset (Fin r) // S.Nonempty ∧ S ≠ Finset.univ} → Fin c)
    (sur : Function.Surjective g) (hf : is_rainbow_partition_free (α := Fin r) g) :
    ∃ (f : Finset (Fin r) → Fin c) (R : Fin c → Finset (Fin r)),
      (∀ i, (R i).Nonempty ∧ (R i).card ≤ r / 2 ∧ f (R i) = i) ∧
      (∀ S : Finset (Fin r), S.Nonempty → S ≠ Finset.univ → (R (f S)).card ≤ S.card) ∧
      (∀ S, f Sᶜ = f S) ∧
      (∀ A B : Finset (Fin r), A.Nonempty → B.Nonempty → Disjoint A B →
        A ∪ B ≠ Finset.univ → f A = f B ∨ f (A ∪ B) = f A ∨ f (A ∪ B) = f B) := by
  classical
  obtain ⟨f, he, hc⟩ := ARRep.total hr g hf
  choose R hR using ARRep.least_rep g sur f he
  refine ⟨f, R, ?_, ?_, hc, ARRep.triple g hf f he hc⟩
  · intro i
    obtain ⟨hv, hi, hm⟩ := hR i
    refine ⟨hv.1, ?_, hi⟩
    have bound := hm (R i)ᶜ (ARRep.good_compl _ hv) ((hc _).trans hi)
    have total := Finset.card_add_card_compl (R i)
    rw [Fintype.card_fin] at total
    omega
  · intro S hs hn
    exact (hR (f S)).2.2 S ⟨hs, hn⟩ rfl
