import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCorePinnableTipOrbitNearestOneRank
import AFTD.Kb.Tcs.FixedCoreNearestOneTerminalIncidenceTests
import AFTD.Kb.Tcs.FixedCoreNearestSuffixCutKernel
import AFTD.Kb.Tcs.FixedCorePunctureOrbitNearestOneRank
import AFTD.Kb.Tcs.Wt

/-!
# fixed_core_one_punctured_class_nearest_one_rank

Topic: graphs   Node: 52f6b0e1a65e

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

A single nonempty punctured-terminal-hull size class contained in one automorphism orbit suffices for full distance-one rank. All other deletion classes can mix arbitrarily.
-/

open Finset SimpleGraph Polynomial SaturatedSide NearestOneWord
namespace TerminalSelector

theorem puncture {v q : ℕ} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (hq : 3≤q) (O : Finset (Fin q))
    (P : ℕ → Prop) [DecidablePred P] (tag : ∀ j,P (PuncturedTerminal.span G t (univ.erase j)) ↔ j∈O) :
    ∃ C,isSelector G t O C := by
  classical
  let coeff (z : Key) : ℚ:=(if z.2.1+1=q then (O.card : ℚ) else 0)-
    (if z.2.1+2=q ∧ P z.2.2.2 then 1 else 0)
  refine ⟨coeff,?_⟩
  intro S ne
  let L:=(univ : Finset (Fin q))
  have last (T : Finset (Fin q)) (contain : S⊆T) : T.card-1+1=q ↔ T=L := by
    have tp:=card_pos.mpr (ne.mono contain)
    rw [Nat.sub_add_cancel (by omega : 1≤T.card)]
    simpa [L] using (card_eq_iff_eq_univ (s:=T))
  have one (T : Finset (Fin q)) (contain : S⊆T) : (T.card-1+2=q ∧ P (observed G t T)) ↔ ∃ j∈O,T=L.erase j := by
    have tp:=card_pos.mpr (ne.mono contain)
    constructor
    · rintro ⟨co,mask⟩
      have cs : Tᶜ.card=1:=by rw [card_compl,Fintype.card_fin]; omega
      obtain ⟨j,hj⟩:=card_eq_one.mp cs
      have er : T=L.erase j := by
        ext x; rw [mem_erase]; have h:=Finset.ext_iff.mp hj x
        simp only [mem_compl,mem_singleton] at h
        simp [L]; tauto
      have obs : observed G t T=PuncturedTerminal.span G t T := by rw [observed,if_neg (by omega)]
      rw [obs,er] at mask
      exact ⟨j,(tag j).mp mask,er⟩
    · rintro ⟨j,hj,rfl⟩
      have e : (L.erase j).card=q-1:=by simp [L]
      have n1 : (L.erase j).card≠1:=by omega
      exact ⟨by omega,by rw [observed,if_neg n1]; exact (tag j).mpr hj⟩
  let missing:=O\S
  have inject : Function.Injective (fun j : Fin q => L.erase j) := by
    intro i j h; by_contra ne
    have mem : i∈L.erase j:=mem_erase.mpr ⟨ne,mem_univ _⟩
    change L.erase i=L.erase j at h
    rw [←h] at mem; exact notMem_erase i L mem
  have mark (T : Finset (Fin q)) : (S⊆T ∧ T.card-1+2=q ∧ P (observed G t T)) ↔ T∈missing.image (fun j => L.erase j) := by
    constructor
    · rintro ⟨sub,h⟩; obtain ⟨j,hj,rfl⟩:=(one T sub).mp h
      exact mem_image.mpr ⟨j,mem_sdiff.mpr ⟨hj,fun mem => notMem_erase j L (sub mem)⟩,rfl⟩
    · rintro h; obtain ⟨j,mj,rfl⟩:=mem_image.mp h
      have sub:S⊆L.erase j:=fun y hy => mem_erase.mpr ⟨fun eq => (mem_sdiff.mp mj).2 (eq ▸ hy),mem_univ _⟩
      exact ⟨sub,(one _ sub).mpr ⟨j,(mem_sdiff.mp mj).1,rfl⟩⟩
  have wt (T : Finset (Fin q)) : (if S⊆T then coeff (key G t T S) else 0)=
      (if T=L then (O.card : ℚ) else 0)-(if T∈missing.image (fun j => L.erase j) then 1 else 0) := by
    simp only [←mark]
    by_cases sub:S⊆T
    · simp only [coeff,key,if_pos sub,last T sub,sub,true_and,if_true]
    · have neq:T≠L:=fun eq => sub (eq ▸ subset_univ S)
      simp [sub,neq]
  rw [sum_congr rfl (fun T _ => wt T),sum_sub_distrib,sum_ite_eq',if_pos (mem_univ _)]
  have card : (∑ T : Finset (Fin q),if T∈missing.image (fun j => L.erase j) then (1 : ℚ) else 0)=missing.card := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one,card_image_of_injective _ inject]
  rw [card]
  have parts := card_sdiff_add_card_inter O S
  have cast : (missing.card : ℚ)+(O∩S).card=O.card := by exact_mod_cast parts
  linarith
end TerminalSelector

open Finset SimpleGraph PuncturedTerminal TerminalSelector in
theorem fixed_core_one_punctured_class_nearest_one_rank {v q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (hq : 3≤q) (r : Fin q)
    (P : ℕ → Prop) [DecidablePred P] (hit : P (PuncturedTerminal.span G t (univ.erase r)))
    (orbit : ∀ j,P (PuncturedTerminal.span G t (univ.erase j)) → ∃ e : G ≃g G,e (t r)=t j)
    (a : Fin v → ℚ) (inv : ∀ (e : G ≃g G) x,a (e x)=a x)
    (supp : ∀ x,a x≠0 → ∃ i,G.dist x (t i)=1)
    (zero_ : ∀ k l u w,∑ x,a x*(TerminalCutDeck.count G t x 1 k l u w : ℚ)=0) : ∀ x,a x=0 := by
  let O:=(univ : Finset (Fin q)).filter (fun j => P (PuncturedTerminal.span G t (univ.erase j)))
  have mem (j) : j∈O ↔ P (PuncturedTerminal.span G t (univ.erase j)) := by simp [O]
  obtain ⟨C,sel⟩:=puncture G t hq O P (fun j => (mem j).symm)
  exact fixed_core_pinnable_tip_orbit_nearest_one_rank G ht t hd O r ((mem r).mpr hit) (fun j hj => orbit j ((mem j).mp hj)) C sel a inv supp zero_
