import AFTD.Prelude
import AFTD.Kb.Tcs.LuCyclicPhaseSetup
import AFTD.Kb.Tcs.LuMonicHeadLabels
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuManyIrreducibles

/-!
# lu_trace_window_group

Topic: graphs   Node: 5892c6d436bd

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Fourier cancellation for the coefficients of the trace of a cyclic transfer. Experiment 65011.

Represent polynomials of constant term one modulo X^(r+1) by an additive group of size at most q^r, writing multiplication as addition. Use the additive version of the finite group LUHeads.labels F r, as at the end of lu_monic_head_labels. For a polynomial P with P(0)=1 take the label of P.reverse, monic with reverse P. Conversely every label is represented by a monic D, and D.reverse has constant coefficient 1. Compare values via AdjoinRoot.mk_eq_mk. For the cardinality use the surjection from mons F r used in lu_monic_head_labels.
-/

open Polynomial LUPhase in
theorem lu_trace_window_group (F : Type) [Field F] [Finite F] (r : ℕ) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G) (θ : F[X] → G),
      Nat.card G ≤ Nat.card F^r ∧
      (∀ g : G, ∃ P : F[X], unit P ∧ θ P=g) ∧
      (∀ P Q : F[X], unit P → unit Q → θ (P*Q)=θ P+θ Q) ∧
      ∀ P Q : F[X], unit P → unit Q → (θ P=θ Q ↔ X^(r+1) ∣ P-Q) := by
  classical
  let S := LUHeads.labels F r
  let θ := LUHeads.label (F:=F) r
  have onto : Function.Surjective (fun A : ↥(LUPoly.mons F r) => θ A) := by
    intro g
    obtain ⟨A,h,e⟩ := LUHeads.rep g
    exact ⟨⟨A,h⟩,e⟩
  let _ : Finite ↥S := Finite.of_surjective _ onto
  let _ : LeftCancelMonoid ↥S := { mul_left_cancel := fun a {b c} h => LUHeads.cancel a b c h }
  let _ : CommGroup ↥S := { LeftCancelMonoid.groupOfFinite (G:=↥S) with
    mul_comm := fun x y => Subtype.ext (mul_comm x.val y.val) }
  have card : Nat.card ↥S ≤ Nat.card F^r := by
    refine (Nat.card_le_card_of_surjective _ onto).trans ?_
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,LUPoly.mons_card]
  let L := fun P : F[X] => Additive.ofMul (θ P.reverse)
  have val (P : F[X]) (hp : unit P) :
      ((L P).toMul : ↥S).val=AdjoinRoot.mk (X^(r+1)) P := by
    have hc : P.coeff 0=1 := by rw [coeff_zero_eq_eval_zero];exact hp
    have td : P.natTrailingDegree=0 :=
      natTrailingDegree_eq_zero.mpr (.inr (by rw [hc]; exact one_ne_zero))
    have e : P.reverse.Monic := by
      rw [Monic,reverse_leadingCoeff,trailingCoeff,td,hc]
    change (LUHeads.label r P.reverse).val=_
    rw [LUHeads.val _ e,LUHeads.tag]
    have rr : P.reverse.reverse=P := by
      rw [reverse,reverse_natDegree,td,Nat.sub_zero,reverse,reflect_reflect]
    rw [rr]
  refine ⟨Additive ↥S,inferInstance,inferInstance,L,?_,?_,?_,?_⟩
  · exact card
  · intro g
    obtain ⟨D,hD,he⟩ := g.toMul.property
    have hp : unit D.reverse := by
      rw [unit,←coeff_zero_eq_eval_zero,coeff_zero_reverse,hD]
    refine ⟨D.reverse,hp,?_⟩
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [val _ hp]
    exact he
  · intro P Q hp hq
    have h : unit (P*Q) := by rw [unit,eval_mul,show eval 0 P=1 from hp,
      show eval 0 Q=1 from hq,one_mul]
    apply Additive.toMul.injective
    apply Subtype.ext
    change ((L (P*Q)).toMul).val = (L P).toMul.val*(L Q).toMul.val
    rw [val _ h,val _ hp,val _ hq,map_mul]
  · intro P Q hp hq
    rw [←Additive.toMul.injective.eq_iff,←Subtype.val_injective.eq_iff,
      val _ hp,val _ hq,←sub_eq_zero,←map_sub,AdjoinRoot.mk_eq_zero]
