import AFTD.Prelude

/-!
# three_component_path_middle_mass_recovery

Topic: graphs   Node: 1743786ee0b3

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4. Auxiliary statement for the nearest-layer rank approach.

In a labelled family of three-piece edge cuts with zero total weight, observing the mass in piece j whenever another piece i is an end determines its mass separately for each possible middle piece. Equal piece sizes are allowed after labelling.
-/

open Finset in
theorem three_component_path_middle_mass_recovery
    {D : Type*} (pieces : Finset D) (middle : D → Fin 3) (mass : D → Fin 3 → ℚ)
    (total : ∀ t∈pieces,∑ j,mass t j=0)
    (nested : ∀ i j : Fin 3,i≠j → ∑ t∈pieces,(if middle t ≠ i then mass t j else 0)=0) :
    ∀ i j : Fin 3,∑ t∈pieces,(if middle t = i then mass t j else 0)=0 := by
  classical
  let M (i j : Fin 3) := ∑ t∈pieces,if middle t=i then mass t j else 0
  let E (i j : Fin 3) := ∑ t∈pieces,if middle t≠i then mass t j else 0
  have off (i j : Fin 3) (h:i≠j) : E i j=0 := nested i j h
  have sumrow (i : Fin 3) : ∑ j,E i j=0 := by
    unfold E
    rw [sum_comm]; apply sum_eq_zero; intro t ht
    by_cases h:middle t=i
    · simp [h]
    · simpa [h] using total t ht
  have diag (i : Fin 3) : E i i=0 := by
    have row:=sumrow i
    rw [sum_eq_single i (fun j _ ne => off i j ne.symm) (by simp)] at row
    exact row
  have zero_ (i j : Fin 3) : E i j=0 := by
    by_cases eq:i=j
    · subst j; exact diag i
    · exact off i j eq
  have complementary (a b c j : Fin 3) (p : ∀ k : Fin 3,k≠a ↔ k=b ∨ k=c) (bc:b≠c) :
      E a j=M b j+M c j := by
    unfold E M; rw [←sum_add_distrib]; apply sum_congr rfl; intro t _
    by_cases hb:middle t=b
    · have hc:middle t≠c:=fun h => bc (hb.symm.trans h)
      rw [if_pos ((p _).mpr (.inl hb)),if_pos hb,if_neg hc,add_zero]
    · by_cases hc:middle t=c
      · rw [if_pos ((p _).mpr (.inr hc)),if_neg hb,if_pos hc,zero_add]
      · have ha:middle t=a:=by by_contra ne; exact ((p _).mp ne).elim hb hc
        rw [if_neg (not_not.mpr ha),if_neg hb,if_neg hc,add_zero]
  intro i j
  have a:=complementary 0 1 2 j (by decide) (by decide)
  have b:=complementary 1 2 0 j (by decide) (by decide)
  have c:=complementary 2 0 1 j (by decide) (by decide)
  rw [zero_] at a b c
  change M i j=0
  fin_cases i
  · change M 0 j=0; linarith only [a,b,c]
  · change M 1 j=0; linarith only [a,b,c]
  · change M 2 j=0; linarith only [a,b,c]
