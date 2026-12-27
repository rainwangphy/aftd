import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourLayerCriterion

/-!
# ef1_four_secretive_separation

Topic: fair_division   Node: b255e8622a08

Provenance: helper lemma. For OP-4560 and the label route to ef1_arbitrary_valuations_four_agents. Compare the predecessor labels in Lemmas 2–5 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf and the secretive setting in https://cdn.aaai.org/ojs/3995/3995-13-7054-1-10-20190704.pdf.

For three known observers and four indexed slots, some reservation prevents an injective assignment of acceptable slots if and only if the following two conditions hold for one fixed nonempty set T of at most three slots. Every profile choosing any acceptable slot for each observer, allowing repetitions, gives T at least as many votes as its size. Every probability mixture over the items, with each observer voting for a favorite slot after the chosen item is deleted wherever present, also gives T at least its size in expected votes. Acceptability requires EF1 against every slot using at most one deletion total per comparison. No partition hypothesis is needed.
-/

namespace EfReserve
open EfBalanced Finset

def Fits {m : ℕ} (v : Values m) (B : Slots m) (w : Fin 3 → Fin 4) :=
  ∀ i p, Accept (v i) (B (w i)) (B p)

def count (w : Fin 3 → Fin 4) (T : Finset (Fin 4)) :=
  (univ.filter (fun i => w i ∈ T)).card

def Locked {m : ℕ} (v : Values m) (B : Slots m) (T : Finset (Fin 4)) :=
  ∀ w, Fits v B w → T.card ≤ count w T

lemma obstruction {m : ℕ} (v : Values m) (B : Slots m) :
    ¬ Ready v B ↔ ∃ T : Finset (Fin 4), T.Nonempty ∧ T.card ≤ 3 ∧ Locked v B T := by
  classical
  constructor
  · intro hn
    unfold Ready at hn
    obtain ⟨s,hs⟩ := not_forall.mp hn
    let N (i : Fin 3) := univ.filter fun p => p ≠ s ∧ ∀ q, Accept (v i) (B p) (B q)
    have bad : ¬ ∀ A : Finset (Fin 3), A.card ≤ (A.biUnion N).card := by
      intro hall
      obtain ⟨a,hi,h⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
      exact hs ⟨a,hi,fun i => (mem_filter.mp (h i)).2.1,fun i => (mem_filter.mp (h i)).2.2⟩
    push Not at bad
    obtain ⟨A,hA⟩ := bad
    let T := insert s (A.biUnion N)
    have ht : T.card ≤ A.card := (card_insert_le _ _).trans hA
    refine ⟨T,⟨s,mem_insert_self _ _⟩,ht.trans (by simpa using card_le_univ A),?_⟩
    intro w hw
    apply ht.trans
    apply card_le_card
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_cases e : w i = s
    · exact mem_insert.mpr (Or.inl e)
    exact mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,e,hw i⟩⟩))
  rintro ⟨T,⟨s,hs⟩,_,hT⟩ hr
  obtain ⟨a,ha,hne,h⟩ := hr s
  let A := univ.filter fun i => a i ∈ T
  have hsub : A.image a ⊆ T.erase s := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_erase.mpr ⟨hne i,(mem_filter.mp hi).2⟩
  have ht := card_le_card hsub
  rw [card_image_of_injective _ ha] at ht
  exact (card_erase_lt_of_mem hs).not_ge ((hT a h).trans ht)

def Favorite {m : ℕ} (v : Values m) (B : Slots m) (g : Fin m) (w : Fin 3 → Fin 4) :=
  ∀ i p, v i ((B p).erase g) ≤ v i ((B (w i)).erase g)

lemma from_vote {m : ℕ} {v : Values m} {B : Slots m} {g : Fin m} {w : Fin 3 → Fin 4}
    (hv : Favorite v B g w) : Fits v B w := by
  intro i p
  by_cases e : g ∈ B (w i) ∪ B p
  · exact Or.inr ⟨g,e,hv i p⟩
  rw [mem_union,not_or] at e
  exact Or.inl (by simpa only [erase_eq_of_notMem e.1,erase_eq_of_notMem e.2] using hv i p)

lemma mix {m : ℕ} {v : Values m} {B : Slots m} {T : Finset (Fin 4)} (ht : Locked v B T)
    (w : Fin m → Fin 3 → Fin 4) (hw : ∀ g, Favorite v B g (w g))
    (r : Fin m → ℝ) (hr : ∀ g, 0 ≤ r g) (h : ∑ g, r g = 1) :
    (T.card : ℝ) ≤ ∑ g, r g * (count (w g) T : ℝ) := by
  calc
    (T.card : ℝ) = (∑ g, r g) * T.card := by rw [h,one_mul]
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (hr g)
      exact_mod_cast ht _ (from_vote (hw g))

end EfReserve

open EfReserve EfBalanced in
theorem ef1_four_secretive_separation {m : ℕ} (v : Values m) (B : Slots m) :
    ¬ Ready v B ↔ ∃ T : Finset (Fin 4), T.Nonempty ∧ T.card ≤ 3 ∧
      (∀ w, Fits v B w → T.card ≤ count w T) ∧
      ∀ (w : Fin m → Fin 3 → Fin 4), (∀ g, Favorite v B g (w g)) →
        ∀ r : Fin m → ℝ, (∀ g, 0 ≤ r g) → (∑ g, r g) = 1 →
          (T.card : ℝ) ≤ ∑ g, r g * (count (w g) T : ℝ) := by
  rw [obstruction]
  constructor
  · rintro ⟨T,hne,hle,h⟩
    exact ⟨T,hne,hle,h,mix h⟩
  rintro ⟨T,hne,hle,h,_⟩
  exact ⟨T,hne,hle,h⟩
