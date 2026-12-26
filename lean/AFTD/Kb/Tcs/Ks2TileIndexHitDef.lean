import AFTD.Prelude
import AFTD.Kb.Tcs.Ks2TileColoring
import AFTD.Kb.Tcs.Ks2OkDef
import AFTD.Kb.Tcs.BoundedWordNaturalCode

/-!
# ks2_tile_index_hit_def

Topic: np_completeness   Node: 686553d2c3af

Provenance: helper lemma. Helper for OP-2182, arXiv:2611.27740, Section 4. Direct finite tableau construction from the knowledge base definition of nondeterministic polynomial time.

The reindexed Boolean incidence test of a tile family is a bounded word predicate given definable site count, width, indices, unary tests and binary compatibility tests at the source site.
-/

theorem ks2_tile_select {A : Type} {C : KWordCtx A} {p f g : A → Prop} [DecidablePred p]
    (P : KPredDef C p) (F : KPredDef C f) (G : KPredDef C g) :
    KPredDef C (fun x => if p x then f x else g x) := by
  have H := kpredOr (kpredAnd P F) (kpredAnd (kpredNot P) G)
  convert H using 1
  funext x
  by_cases h : p x <;> simp [h]

theorem ks2_tile_hit_def {q : ℕ} {A : Type} {C : KWordCtx A} {n w i j : A → ℕ}
    {allow : A → ℕ → Fin q → Prop} {ok : A → Bool → ℕ → Fin q → Fin q → Prop}
    (N : KNatDef C n) (W : KNatDef C w) (I : KNatDef C i) (J : KNatDef C j)
    (U : ∀ a, KPredDef C (fun x => allow x (i x) a))
    (O : ∀ b a d, KPredDef C (fun x => ok x b (i x) a d))
    (l : ks2_tile_label q) (v : ks2_tile_vertex q) :
    KPredDef C (fun x => ks2_tile_hit (n x) (w x) (allow x) (ok x) (i x) l (j x) v) := by
  classical
  have hd : KPredDef C (fun x => ks2_tile_dummy (i x) (j x) v) :=
    kpredAnd (kpredEq J I) (kpredConst C (v = none ∨ v = some none))
  have hop (b : Bool) : KNatDef C (fun x => i x + ks2_tile_step (w x) b) := by
    cases b
    · exact knatPlus I (knatConst C 1)
    · exact knatPlus I W
  rcases l with _ | (_ | (b | (a | ⟨b,a,d⟩)))
  · exact hd
  · exact kpredAnd (kpredEq J I) (kpredConst C (v ≠ none))
  · exact ks2_tile_select (kpredLt (hop b) N)
      (kpredOr (kpredAnd (kpredEq J I) (kpredConst C (v = some none)))
        (kpredAnd (kpredEq J (hop b)) (kpredConst C (v = none)))) hd
  · exact ks2_tile_select (U a) hd
      (kpredAnd (kpredEq J I) (kpredConst C (v = none ∨ v = some (some a))))
  · exact ks2_tile_select (kpredAnd (kpredLt (hop b) N) (kpredNot (O b a d)))
      (kpredOr (kpredAnd (kpredEq J I) (kpredConst C (v = none ∨ v = some (some a))))
        (kpredAnd (kpredEq J (hop b)) (kpredConst C (v = some (some d))))) hd

noncomputable def ks2_site_order (n : ℕ) (L : Type) [Fintype L] :
    Fin n × L ≃ Fin (n*Fintype.card L) :=
  (Equiv.prodCongr (Equiv.refl (Fin n)) (Fintype.equivFin L)).trans finProdFinEquiv

noncomputable def ks2_site_tag (L : Type) [Fintype L] [Nonempty L] (i : ℕ) : L :=
  (Fintype.equivFin L).symm ⟨i % Fintype.card L, Nat.mod_lt _ Fintype.card_pos⟩

theorem ks2_site_tag_def {A L : Type} [Fintype L] [Nonempty L] {C : KWordCtx A}
    {i : A → ℕ} {f : A → L → Prop} (I : KNatDef C i)
    (F : ∀ l, KPredDef C (fun x => f x l)) :
    KPredDef C (fun x => f x (ks2_site_tag L (i x))) := by
  have H := kpredFiniteAll (p := fun x l =>
      i x % Fintype.card L = (Fintype.equivFin L l).val → f x l)
    (fun l => kpredImp (kpredEq (knatMod I (knatConst C (Fintype.card L)))
      (knatConst C (Fintype.equivFin L l).val)) (F l))
  convert H using 1
  funext x
  apply propext
  constructor
  · intro h l hl
    have he : ks2_site_tag L (i x) = l := by
      apply (Fintype.equivFin L).injective
      rw [ks2_site_tag,Equiv.apply_symm_apply]
      exact Fin.ext hl
    exact he ▸ h
  · intro h
    apply h
    rw [ks2_site_tag,Equiv.apply_symm_apply]

def ks2_tile_index_hit {q : ℕ} (n w : ℕ) (allow : ℕ → Fin q → Prop)
    (ok : Bool → ℕ → Fin q → Fin q → Prop) (i j : ℕ) : Prop :=
  ks2_tile_hit n w allow ok
    (i / Fintype.card (ks2_tile_label q)) (ks2_site_tag (ks2_tile_label q) i)
    (j / Fintype.card (ks2_tile_vertex q)) (ks2_site_tag (ks2_tile_vertex q) j)

theorem ks2_tile_index_hit_iff {q : ℕ} (n w : ℕ) (allow : ℕ → Fin q → Prop)
    (ok : Bool → ℕ → Fin q → Fin q → Prop)
    (i : Fin (n * Fintype.card (ks2_tile_label q)))
    (j : Fin (n * Fintype.card (ks2_tile_vertex q))) :
    ks2_tile_index_hit n w allow ok i.val j.val ↔
      (ks2_site_order n (ks2_tile_vertex q)).symm j ∈
        ks2_tile_edge n w allow ok ((ks2_site_order n (ks2_tile_label q)).symm i) := by
  let a := (ks2_site_order n (ks2_tile_label q)).symm i
  let b := (ks2_site_order n (ks2_tile_vertex q)).symm j
  exact (ks2_tile_mem (n := n) (w := w) (allow := allow) (ok := ok)
    (i := a.1) (l := a.2) (j := b.1) (x := b.2)).symm

theorem ks2_tile_index_hit_def {q : ℕ} {A : Type} {C : KWordCtx A} {n w i j : A → ℕ}
    {allow : A → ℕ → Fin q → Prop} {ok : A → Bool → ℕ → Fin q → Fin q → Prop}
    (N : KNatDef C n) (W : KNatDef C w) (I : KNatDef C i) (J : KNatDef C j)
    (U : ∀ a, KPredDef C (fun x => allow x (i x / Fintype.card (ks2_tile_label q)) a))
    (O : ∀ b a d, KPredDef C (fun x => ok x b (i x / Fintype.card (ks2_tile_label q)) a d)) :
    KPredDef C (fun x => ks2_tile_index_hit (n x) (w x) (allow x) (ok x) (i x) (j x)) := by
  let row := fun x => i x / Fintype.card (ks2_tile_label q)
  let col := fun x => j x / Fintype.card (ks2_tile_vertex q)
  let hit := fun x l v => ks2_tile_hit (n x) (w x) (allow x) (ok x) (row x) l (col x) v
  exact ks2_site_tag_def (f := fun x l => hit x l (ks2_site_tag (ks2_tile_vertex q) (j x))) I
    (fun l => ks2_site_tag_def (f := fun x v => hit x l v) J
      (ks2_tile_hit_def (allow := allow) (ok := ok) N W
        (knatDiv I (knatConst C (Fintype.card (ks2_tile_label q))))
        (knatDiv J (knatConst C (Fintype.card (ks2_tile_vertex q)))) U O l))
