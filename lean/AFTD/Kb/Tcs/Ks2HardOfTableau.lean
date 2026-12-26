import AFTD.Prelude
import AFTD.Kb.Tcs.NPHard
import AFTD.Kb.Tcs.Ks2LocalOfNp
import AFTD.Kb.Tcs.Ks2SourceCodeTm2
import AFTD.Kb.Tcs.Ks2TableSatIff
import AFTD.Kb.Tcs.Ks2OkDef
import AFTD.Kb.Tcs.Op75Tm2BoolComp
import AFTD.Kb.Tcs.BoundedWordExpressionPolytime
import AFTD.Kb.Tcs.BoundedWordNaturalCode
import AFTD.Kb.Tcs.NondeterministicPolyTimeBounded
import AFTD.Kb.Tcs.KarpReducible
import AFTD.Kb.Tcs.Ks2TileColoring
import AFTD.Kb.Tcs.PairEncode

/-!
# ks2_hard_of_tableau

Topic: np_completeness   Node: 0e2a5fe0e91a

Provenance: helper lemma. Helper for OP-2182, arXiv:2611.27740, Section 4. Direct finite tableau construction from the knowledge base definition of nondeterministic polynomial time.

A Boolean language is NP-hard if every finite local verifier tableau with positive tile alphabet and bounded-word-definable certificate and time bounds admits a bounded word translation that preserves satisfiability as membership.
-/

theorem ks2_hard_of_tableau (L : Language Bool)
    (compile : ∀ (Γ : Type) [Fintype Γ] (m : KSLocal (Γ ⊕ Unit))
      (q : ℕ) (_ : 0 < q) (eq : Fin q ≃ KSCell m) (p T : List Γ → ℕ),
        KNatDef (fun (x : List Γ) (_ : ℕ) => ks2_source_code x) p →
        KNatDef (fun (x : List Γ) (_ : ℕ) => ks2_source_code x) T →
        ∃ f : List Γ → List Bool, KWordDef (fun (x : List Γ) (_ : ℕ) => ks2_source_code x) f ∧
          ∀ x, f x ∈ L ↔ ks2_tile_sat ((T x+1)*ks2_table_width x.length (p x) (T x))
            (ks2_table_width x.length (p x) (T x))
            (fun i a => ks2_table_allow m x (p x) (T x) i (eq a))
            (fun b i a d => ks2_table_ok m x.length (p x) (T x) b i (eq a) (eq d))) :
    NPHard L := by
  classical
  intro Γ K hK
  obtain ⟨hΓ,p,m,C,hM⟩ := ks2_local_of_np hK
  letI : Finite Γ := hΓ
  letI : Fintype Γ := Fintype.ofFinite Γ
  let q := Fintype.card (KSCell m)
  have hq : 0 < q := Fintype.card_pos_iff.mpr
    ⟨⟨m.start,m.blank,none,m.blank,m.blank,none⟩⟩
  let eq : Fin q ≃ KSCell m := (Fintype.equivFin (KSCell m)).symm
  let E : KWordCtx (List Γ) := fun x _ => ks2_source_code x
  have X : KWordDef E (fun x => ks2_source_code x) := kwordVarDef E 0
  have len := ks2_source_length_def X
  let cert := fun x : List Γ => p.eval x.length
  let time := fun x : List Γ => C * p.eval (x.length + 1 + cert x)
  have P : KNatDef E cert := ks2_poly_eval_def p len
  have H : KNatDef E time := knatTimes (knatConst E C)
    (ks2_poly_eval_def p (knatPlus (knatPlus len (knatConst E 1)) P))
  obtain ⟨f,⟨e,he⟩,hf⟩ := compile Γ m q hq eq cert time P H
  let g := fun w : List Bool => kwordEval (fun _ => w) e
  refine ⟨g ∘ ks2_source_code,op75_tm2_bool_comp (ks2_source_code_tm2 Γ)
    (bounded_word_expression_polytime e),?_⟩
  intro x
  have hw : (g ∘ ks2_source_code) x = f x := he x
  rw [hw,hf x]
  exact (hM x).trans (ks2_table_sat_iff m x (cert x) (time x) eq).symm
