import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreArbitraryTerminalFlagTests
import AFTD.Kb.Tcs.TerminalOrderRealizesEveryNestedFlag
import AFTD.Kb.Tcs.FixedCoreRecognizedSeedExtensionLaw
import AFTD.Kb.Tcs.FixedCoreRecordCount

/-!
# fixed_core_all_finite_nested_terminal_tests

Topic: graphs   Node: 047e7cf10689

Provenance: helper lemma. arXiv:2612.02091v1, Conjecture 4.4, Corollary 4.6 and Appendix G. The known core has unit edges.

The full ordinary subtree law of a terminal-covering placement determines sums of every test of the ranks, hull sizes and masses on arbitrary finite families of mutually comparable nonempty terminal subsets. Repetitions and arbitrary orders of the boundaries are allowed.
-/

open Finset SimpleGraph RecognizedSeed TerminalFlagImage
namespace TerminalAllFlags
noncomputable def family (d q : ℕ) : Finset (Fin d → Finset (Fin q)) :=
  univ.filter (fun w => (∀ i,(w i).Nonempty) ∧ (∀ i j,w i⊆w j ∨ w j⊆w i))
def sizes {d q : ℕ} (w : Fin d → Finset (Fin q)) := fun i => (w i).card
private theorem regroup {q d : ℕ} {R : Type*} [AddCommMonoid R] (F : (Fin d → Finset (Fin q)) → R) :
    (∑ w∈family d q,F w) =
    ∑ r∈(family d q).image sizes,∑ w∈(family d q).filter (fun w => sizes w=r),F w :=
  (sum_fiberwise_of_maps_to (fun w hw => mem_image_of_mem sizes hw) F).symm
end TerminalAllFlags

open Finset SimpleGraph RecognizedSeed TerminalFlagImage TerminalAllFlags in
theorem fixed_core_all_finite_nested_terminal_tests {v m q d : ℕ} (hv : 2≤v)
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (a b : Fin m → Fin v) (ha : ∀ z,∃ i,a i=t z) (hb : ∀ z,∃ i,b i=t z)
    (law : ∀ w,fixed_core_record_count G a w=fixed_core_record_count G b w)
    {R : Type*} [AddCommMonoid R] (F : (Fin d → ℕ) → (Fin d → ℕ × ℕ) → R) :
    (∑ w∈family d q,F (sizes w) (fun i => obs G t a (w i))) =
     ∑ w∈family d q,F (sizes w) (fun i => obs G t b (w i)) := by
  classical
  rw [regroup,regroup (fun w => F (sizes w) (fun i => obs G t b (w i)))]
  apply sum_congr rfl
  intro r hr
  obtain ⟨u,hu,rfl⟩:=mem_image.mp hr
  have vld : ∀ i,1 ≤ sizes u i ∧ sizes u i≤q := by
    intro i
    exact ⟨((mem_filter.mp hu).2.1 i).card_pos,by simpa [sizes] using card_le_univ (u i)⟩
  have eq : (family d q).filter (fun w => sizes w = sizes u)=flags q (sizes u) := by
    ext w
    rw [terminal_order_realizes_every_nested_flag _ (fun i => (vld i).2)]
    simp only [mem_filter,family,mem_univ,true_and]
    constructor
    · rintro ⟨⟨_,nest⟩,s⟩; exact ⟨fun i => congrFun s i,nest⟩
    · rintro ⟨s,nest⟩; exact ⟨⟨fun i => card_pos.mp ((vld i).1.trans_eq (s i).symm),nest⟩,funext s⟩
  have cc (c : Fin m → Fin v) :
      (∑ w∈(family d q).filter (fun w => sizes w = sizes u),F (sizes w) (fun i => obs G t c (w i)))=
      ∑ w∈flags q (sizes u),F (sizes u) (fun i => obs G t c (w i)) := by
    rw [←eq]; apply sum_congr rfl
    intro w hw; rw [(mem_filter.mp hw).2]
  rw [cc,cc]
  exact fixed_core_arbitrary_terminal_flag_tests hv G ht t hd a b ha hb law _ vld (F (sizes u))
