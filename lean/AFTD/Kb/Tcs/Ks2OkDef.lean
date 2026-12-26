import AFTD.Prelude
import AFTD.Kb.Tcs.Ks2TableSatIff
import AFTD.Kb.Tcs.Ks2SourceCodeTm2
import AFTD.Kb.Tcs.BoundedWordNaturalCode
import AFTD.Kb.Tcs.BoundedWordExpressionPolytime
import AFTD.Kb.Tcs.Ks2LocalOfNp

/-!
# ks2_ok_def

Topic: np_completeness   Node: 90088b7f2a0b

Provenance: helper lemma. Helper for OP-2182, arXiv:2611.27740, Section 4. Direct finite tableau construction from the knowledge base definition of nondeterministic polynomial time.

For any fixed two tiles and direction, the compatibility test of the computation tableau is a bounded word predicate when input length, certificate bound, time bound and site index are definable in the same environment.
-/

theorem kpredConst {A : Type} (C : KWordCtx A) (p : Prop) : KPredDef C (fun _ => p) := by
  classical
  exact ⟨_,knatConst C (if p then 1 else 0),fun _ => by by_cases hp : p <;> simp [hp]⟩

theorem kpredImp {A : Type} {C : KWordCtx A} {p q : A → Prop} (P : KPredDef C p) (Q : KPredDef C q) :
    KPredDef C (fun a => p a → q a) := by
  classical
  simpa only [not_and,not_not] using kpredNot (kpredAnd P (kpredNot Q))

theorem kpredOr {A : Type} {C : KWordCtx A} {p q : A → Prop} (P : KPredDef C p) (Q : KPredDef C q) :
    KPredDef C (fun a => p a ∨ q a) := by
  classical
  simpa only [← not_or,not_not] using kpredNot (kpredAnd (kpredNot P) (kpredNot Q))

theorem kpredFiniteAll {A ι : Type} [Fintype ι] {C : KWordCtx A} {p : A → ι → Prop}
    (P : ∀ i, KPredDef C (fun a => p a i)) : KPredDef C (fun a => ∀ i, p a i) := by
  classical
  have aux (s : Finset ι) : KPredDef C (fun a => ∀ i ∈ s, p a i) := by
    induction s using Finset.induction_on with
    | empty => simpa using kpredConst C True
    | @insert i s hi ih => simpa only [Finset.forall_mem_insert] using kpredAnd (P i) ih
  simpa using aux Finset.univ

theorem kpredFiniteExists {A ι : Type} [Fintype ι] {C : KWordCtx A} {p : A → ι → Prop}
    (P : ∀ i, KPredDef C (fun a => p a i)) : KPredDef C (fun a => ∃ i, p a i) := by
  classical
  simpa only [not_forall,not_not] using
    kpredNot (kpredFiniteAll (p := fun a i => ¬p a i) (fun i => kpredNot (P i)))

theorem ks2_pow_def {A : Type} {C : KWordCtx A} {i : A → ℕ} (n : ℕ) (I : KNatDef C i) :
    KNatDef C (fun a => i a ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using knatConst C 1
  | succ n ih => simpa only [pow_succ] using knatTimes ih I

theorem ks2_poly_eval_def {A : Type} {C : KWordCtx A} {i : A → ℕ} (p : Polynomial ℕ)
    (I : KNatDef C i) : KNatDef C (fun a => p.eval (i a)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using knatPlus hp hq
  | monomial n c =>
    simpa only [Polynomial.eval_monomial] using knatTimes (knatConst C c) (ks2_pow_def n I)

theorem ks2_source_length_def {A Γ : Type} [Fintype Γ] {C : KWordCtx A} {x : A → List Γ}
    (X : KWordDef C (fun a => ks2_source_code (x a))) : KNatDef C (fun a => (x a).length) := by
  have H := knatDiv (kwordLengthDef X) (knatConst C (Fintype.card Γ + 1))
  simpa only [ks2_source_length,Nat.mul_div_cancel _ (Nat.succ_pos _)] using H

theorem ks2_source_read_def {A Γ : Type} [Fintype Γ] {C : KWordCtx A} {x : A → List Γ}
    (X : KWordDef C (fun a => ks2_source_code (x a))) {i : A → ℕ} (I : KNatDef C i) (z : Γ) :
    KPredDef C (fun a => (x a)[i a]? = some z) := by
  simpa only [ks2_source_read] using kwordBitAt X
    (knatPlus (knatTimes I (knatConst C (Fintype.card Γ + 1))) (knatConst C (Fintype.equivFin Γ z).val))

theorem ks2_table_width_def {A : Type} {C : KWordCtx A} {l p T : A → ℕ}
    (L : KNatDef C l) (P : KNatDef C p) (H : KNatDef C T) :
    KNatDef C (fun a => ks2_table_width (l a) (p a) (T a)) :=
  knatPlus (knatPlus (knatPlus (knatPlus L (knatConst C 1)) P) H) (knatConst C 2)

theorem ks2_allow_def {A Γ : Type} [Fintype Γ] {C : KWordCtx A} {x : A → List Γ}
    (X : KWordDef C (fun a => ks2_source_code (x a))) (m : KSLocal (Γ ⊕ Unit)) {p T i : A → ℕ}
    (P : KNatDef C p) (H : KNatDef C T) (I : KNatDef C i) (cell : KSCell m) :
    KPredDef C (fun a => ks2_table_allow m (x a) (p a) (T a) (i a) cell) := by
  have L := ks2_source_length_def X
  have W := ks2_table_width_def L P H
  have R := knatMod I W
  have Z := kpredFiniteAll (p := fun a z => (x a)[i a]? = some z → cell.here = m.symbol (.inl z))
    (fun z => kpredImp (ks2_source_read_def X I z) (kpredConst C (cell.here = m.symbol (.inl z))))
  have start := kpredAnd (kpredConst C (cell.state = m.start))
    (kpredAnd (kpredImp (kpredLt I L) Z)
      (kpredAnd (kpredImp (kpredEq I L) (kpredConst C (cell.here = m.symbol (.inr ()))))
        (kpredAnd (kpredImp (kpredLt L I) (kpredConst C
          (cell.here = cell.guess.elim m.blank (fun z => m.symbol (.inl z)))))
          (kpredImp (kpredLe (knatPlus (knatPlus L (knatConst C 1)) P) I)
            (kpredConst C (cell.guess = none))))))
  exact kpredAnd (kpredImp (kpredEq R (knatConst C 0)) (kpredConst C
      (cell.prev = none ∧ cell.top = cell.here)))
    (kpredAnd (kpredImp (kpredLe W (knatPlus R (knatConst C 1))) (kpredConst C (cell.next = m.blank)))
      (kpredAnd (kpredImp (kpredLt I W) start)
        (kpredImp (kpredLe (knatTimes H W) I) (kpredConst C (m.accept cell.state cell.top)))))

theorem ks2_ok_def {A Γ : Type} {C : KWordCtx A} {l : A → ℕ} (L : KNatDef C l)
    (m : KSLocal (Γ ⊕ Unit)) {p T i : A → ℕ} (P : KNatDef C p) (H : KNatDef C T)
    (I : KNatDef C i) (b : Bool) (cell d : KSCell m) :
    KPredDef C (fun a => ks2_table_ok m (l a) (p a) (T a) b (i a) cell d) := by
  cases b with
  | true => exact kpredConst C (d.state = m.next cell.state cell.top ∧
      d.here = m.write cell.state cell.prev cell.here cell.next)
  | false =>
    have W := ks2_table_width_def L P H
    have sep := kpredImp (kpredLt I W) (kpredImp (kpredLt L I)
      (kpredConst C (cell.guess = none → d.guess = none)))
    exact kpredImp (kpredLt (knatPlus (knatMod I W) (knatConst C 1)) W)
      (kpredAnd (kpredConst C (d.state = cell.state))
        (kpredAnd (kpredConst C (d.top = cell.top))
          (kpredAnd (kpredConst C (d.prev = some cell.here))
            (kpredAnd (kpredConst C (cell.next = d.here)) sep))))
