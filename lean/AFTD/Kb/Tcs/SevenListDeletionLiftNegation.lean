import AFTD.Prelude
import AFTD.Kb.Tcs.UniformTransversalTwoListDeletionCounterexample
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.V

/-!
# seven_list_deletion_lift_negation

Topic: combinatorics   Node: 7aa3b17f706c

Provenance: helper lemma. The two-list deletion induction toward arXiv:2612.00371, Conjecture 8.2.

At each universe level, it is false that every nonempty positive uniform family on a finite ground set admits a nonempty deletion of at most two lists preserving the deficit-scaled weight comparison.
-/

namespace TransversalRelabel
open Finset
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def covers (F : Finset (Finset α)) (T : Finset α) := ∀ E ∈ F, (T ∩ E).Nonempty

theorem covers_equiv (e : α ≃ β) (F : Finset (Finset α)) (T : Finset α) :
    covers (F.image (Finset.map e.toEmbedding)) (T.map e.toEmbedding) ↔ covers F T := by
  simp only [covers,forall_mem_image,←map_inter,map_nonempty]

theorem minimal_equiv (e : α ≃ β) (F : Finset (Finset α)) (T : Finset α) :
    (covers (F.image (Finset.map e.toEmbedding)) (T.map e.toEmbedding) ∧
      ∀ U ⊂ T.map e.toEmbedding, ¬covers (F.image (Finset.map e.toEmbedding)) U) ↔
      (covers F T ∧ ∀ U ⊂ T, ¬covers F U) := by
  rw [covers_equiv]
  apply and_congr_right
  intro _
  constructor
  · intro h U hU hu
    exact h _ (map_ssubset_map.mpr hU) ((covers_equiv _ _ _).mpr hu)
  · intro h V hV hv
    obtain ⟨U,rfl⟩ := e.finsetCongr.surjective V
    exact h U (map_ssubset_map.mp hV) ((covers_equiv _ _ _).mp hv)

theorem map_weight (e : α ≃ β) (s : ℕ) (F : Finset (Finset α)) :
    uniform_minimal_transversal_weight s (F.image (Finset.map e.toEmbedding)) =
    uniform_minimal_transversal_weight s F := by
  classical
  unfold uniform_minimal_transversal_weight
  dsimp only
  rw [sum_filter,sum_filter]
  rw [← e.finsetCongr.sum_comp]
  apply sum_congr rfl
  intro T _
  simp only [Equiv.finsetCongr_apply,card_map]
  exact if_congr (minimal_equiv e F T) rfl rfl

theorem map_number (e : α ≃ β) (F : Finset (Finset α)) :
    finset_transversal_number (F.image (Finset.map e.toEmbedding)) = finset_transversal_number F := by
  unfold finset_transversal_number
  congr 1
  ext n
  constructor
  · rintro ⟨V,hV,hcard⟩
    obtain ⟨U,rfl⟩ := e.finsetCongr.surjective V
    exact ⟨U,(covers_equiv _ _ _).mp hV, by simpa using hcard⟩
  · rintro ⟨U,hU,hcard⟩
    exact ⟨U.map e.toEmbedding,(covers_equiv _ _ _).mpr hU, by simpa using hcard⟩

end TransversalRelabel


universe u
open TransversalRelabel

theorem seven_list_deletion_lift_negation :
    ¬ (∀ {V : Type u} [Fintype V] [DecidableEq V] (s : ℕ), 0<s →
    ∀ F : Finset (Finset V), F.Nonempty → (∀ E∈F, E.card=s) →
    ∃ B : Finset (Finset V), B⊆F ∧ B.Nonempty ∧ B.card≤2 ∧
      ((F\B).card-finset_transversal_number (F\B)) ≤ (F.card-finset_transversal_number F) ∧
      (1-Real.exp (-1)) ^ ((F.card-finset_transversal_number F)-
        ((F\B).card-finset_transversal_number (F\B))) *
        uniform_minimal_transversal_weight s (F\B) ≤ uniform_minimal_transversal_weight s F) := by
  intro h
  obtain ⟨F,hF,hu,hfail⟩ := uniform_transversal_two_list_deletion_counterexample
  let e : (Fin 10 × Fin 6) ≃ ULift.{u} (Fin 10 × Fin 6) := Equiv.ulift.symm
  let f := (Finset.mapEmbedding e.toEmbedding).toEmbedding
  have fw (S : Finset (Finset (Fin 10 × Fin 6))) :
      uniform_minimal_transversal_weight 18 (S.map f) = uniform_minimal_transversal_weight 18 S := by
    rw [Finset.map_eq_image]
    exact map_weight e 18 S
  have fn (S : Finset (Finset (Fin 10 × Fin 6))) :
      finset_transversal_number (S.map f) = finset_transversal_number S := by
    rw [Finset.map_eq_image]
    exact map_number e S
  have hun (U) (hU : U ∈ F.map f) : U.card = 18 := by
    obtain ⟨L,hL,rfl⟩ := Finset.mem_map.mp hU
    exact (Finset.card_map _).trans (hu _ hL)
  obtain ⟨B,hB,hn,hc,hd,hw⟩ := h 18 (by decide) (F.map f) (Finset.map_nonempty.mpr hF) hun
  obtain ⟨A,hA,rfl⟩ := Finset.subset_map_iff.mp hB
  apply hfail
  refine ⟨A,hA, Finset.map_nonempty.mp hn, by simpa using hc, ?_, ?_⟩
  · simpa only [← Finset.map_sdiff,fn,Finset.card_map] using hd
  · simpa only [← Finset.map_sdiff,fn,fw,Finset.card_map] using hw
