import AFTD.Prelude
import AFTD.Kb.Tcs.Ks2AnchorCodeDef
import AFTD.Kb.Tcs.Ks2AnchorCodeEquivalence
import AFTD.Kb.Tcs.Ks2AnchorNaeIff
import AFTD.Kb.Tcs.Ks2TileIndexGraph
import AFTD.Kb.Tcs.Ks2TileIndexHitDef
import AFTD.Kb.Tcs.Ks2OkDef
import AFTD.Kb.Tcs.Ks2TableSatIff
import AFTD.Kb.Tcs.Ks2AnchorWire
import AFTD.Kb.Tcs.Ks2SourceCodeTm2
import AFTD.Kb.Tcs.Ks2DistinctLanguage
import AFTD.Kb.Tcs.Ks2DistinctOuterLanguage
import AFTD.Kb.Tcs.BoundedWordExpressionPolytime
import AFTD.Kb.Tcs.BoundedWordNaturalCode
import AFTD.Kb.Tcs.Ks2TileColoring
import AFTD.Kb.Tcs.Ks2RealRowReduction
import AFTD.Kb.Tcs.Ks2InstanceCode
import AFTD.Kb.Tcs.Ks2LocalOfNp

/-!
# ks2_sparse_tableau_compiler

Topic: np_completeness   Node: 328a1bd4d0ba

Provenance: helper lemma. Helper for OP-2182, arXiv:2611.27740, Problem 1.1 and Section 4. Direct two-sparse construction for the decision threshold with variable rational norm bound.

For every real c strictly between zero and one and each fixed finite local machine with its tile enumeration, a bounded word expression takes the encoded input to one binary word that belongs to either distinct frame language exactly when the associated computation tableau is satisfiable. The certificate and time budgets are assumed definable in the same input environment.
-/

open Finset

theorem ksaUnivar {A B : Type} {C : KWordCtx B} {x : A → List Bool} {n : A → ℕ}
    (N : KNatDef (fun a _ => x a) n) (π : B → A) (X : KWordDef C (fun b => x (π b))) :
    KNatDef C (fun b => n (π b)) := by
  obtain ⟨u,hu⟩ := X
  obtain ⟨v,hv⟩ := N
  refine ⟨KWord.bind u (kwordRename (fun _ => 0) v),fun b => ?_⟩
  rw [kwordEval,kwordRenameEval,hu]
  exact hv (π b)

theorem ksaTableau (Γ : Type) [Fintype Γ] (m : KSLocal (Γ ⊕ Unit))
    (q : ℕ) (hq : 0 < q) (eq : Fin q ≃ KSCell m) (p T : List Γ → ℕ)
    (P : KNatDef (fun (x : List Γ) (_ : ℕ) => ks2_source_code x) p)
    (H : KNatDef (fun (x : List Γ) (_ : ℕ) => ks2_source_code x) T) :
    let l := fun x : List Γ => ks2_table_width x.length (p x) (T x)
    let n := fun x => (T x+1)*l x
    let nv := fun x => n x*Fintype.card (ks2_tile_vertex q)
    let ne := fun x => n x*Fintype.card (ks2_tile_label q)
    let allow := fun x i a => ks2_table_allow m x (p x) (T x) i (eq a)
    let ok := fun (x : List Γ) b i a d => ks2_table_ok m x.length (p x) (T x) b i (eq a) (eq d)
    let R := fun x => ksaClip (nv x) (ne x) (ks2_tile_index_hit (n x) (l x) (allow x) (ok x))
    KsaDef (fun (x : List Γ) (_ : ℕ) => ks2_source_code x) nv ne R (ks2_tile_bound q) := by
  intro l n nv ne allow ok R
  let C : KWordCtx (List Γ) := fun x _ => ks2_source_code x
  have L : KNatDef C l := ks2_table_width_def (ks2_source_length_def (x := id) (kwordVarDef C 0)) P H
  have N : KNatDef C n := knatTimes (knatPlus H (knatConst C 1)) L
  refine ⟨knatTimes N (knatConst C _),knatTimes N (knatConst C _),?_,?_,?_⟩
  · intro x
    dsimp only [R]
    rw [ksaClipEq]
    exact (ks2_tile_index_graph (n x) (l x) hq (allow x) (ok x)).2.1
  · exact fun _ _ _ h => ⟨h.1,h.2.1⟩
  · intro B U π h i j I J
    have X : KWordDef U (fun b => ks2_source_code (π b)) := h 0
    have P' := ksaUnivar P π X
    have T' := ksaUnivar H π X
    have L' := ksaUnivar L π X
    have N' := ksaUnivar N π X
    have Len := ks2_source_length_def X
    have Index := knatDiv I (knatConst U (Fintype.card (ks2_tile_label q)))
    exact kpredAnd (kpredLt I (knatTimes N' (knatConst U (Fintype.card (ks2_tile_label q)))))
      (kpredAnd (kpredLt J (knatTimes N' (knatConst U (Fintype.card (ks2_tile_vertex q)))))
        (ks2_tile_index_hit_def (allow := fun b => allow (π b)) (ok := fun b => ok (π b)) N' L' I J
          (fun a => ks2_allow_def X m P' T' Index (eq a))
          (fun b a d => ks2_ok_def Len m P' T' Index b (eq a) (eq d))))

theorem ks2_sparse_tableau_compiler (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (Γ : Type) [Fintype Γ] (m : KSLocal (Γ ⊕ Unit)) (q : ℕ) (hq : 0 < q)
    (eq : Fin q ≃ KSCell m) (p T : List Γ → ℕ)
    (P : KNatDef (fun (x : List Γ) (_ : ℕ) => ks2_source_code x) p)
    (H : KNatDef (fun (x : List Γ) (_ : ℕ) => ks2_source_code x) T) :
    ∃ f : List Γ → List Bool, KWordDef (fun (x : List Γ) (_ : ℕ) => ks2_source_code x) f ∧
      ∀ x, let S := ks2_tile_sat ((T x+1)*ks2_table_width x.length (p x) (T x))
              (ks2_table_width x.length (p x) (T x))
              (fun i a => ks2_table_allow m x (p x) (T x) i (eq a))
              (fun b i a d => ks2_table_ok m x.length (p x) (T x) b i (eq a) (eq d))
           (f x ∈ ks2_distinct_language c ↔ S) ∧ (f x ∈ ks2_distinct_outer_language c ↔ S) := by
  let l := fun x : List Γ => ks2_table_width x.length (p x) (T x)
  let n := fun x => (T x+1)*l x
  let nv := fun x => n x*Fintype.card (ks2_tile_vertex q)
  let ne := fun x => n x*Fintype.card (ks2_tile_label q)
  let allow := fun x i a => ks2_table_allow m x (p x) (T x) i (eq a)
  let ok := fun (x : List Γ) b i a d => ks2_table_ok m x.length (p x) (T x) b i (eq a) (eq d)
  let R := fun x => ksaClip (nv x) (ne x) (ks2_tile_index_hit (n x) (l x) (allow x) (ok x))
  have GG := ksaTableau Γ m q hq eq p T P H
  have g := fun x => ks2_tile_index_graph (n x) (l x) hq (allow x) (ok x)
  obtain ⟨α,ρ,a,ha,B⟩ := ks2_anchor_parameters c hc hc1 (ks2_tile_bound q) (g []).1
  refine ⟨fun x => ksaCode (nv x) (ne x) (R x) α ρ a,ks2_anchor_code_def GG α ρ a,?_⟩
  intro x
  let F := ksaGraph (nv x) (ne x) (R x)
  have good : ksaGood F (ks2_tile_bound q) := GG.good x
  have E := ks2_anchor_code_equivalence hc ha B good finSumFinEquiv (ksaRows F) (ksaRowsNodup F) (ksaRowsMem F)
  have he : ksaColor F ↔ ks2_tile_sat (n x) (l x) (allow x) (ok x) := by
    unfold F R
    rw [ksaClipEq]
    exact (g x).2.2
  dsimp only
  rw [ks2_anchor_wire]
  exact ⟨E.1.trans he,E.2.trans he⟩
