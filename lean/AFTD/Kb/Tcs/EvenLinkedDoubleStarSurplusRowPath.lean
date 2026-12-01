import AFTD.Prelude
import AFTD.Kb.Tcs.C

/-!
# even_linked_double_star_surplus_row_path

Topic: combinatorics   Node: c09baa90b2c0

Provenance: helper lemma. Structural reductions for OP-1853 from https://arxiv.org/abs/2611.19632, particularly its polarized pair and shorter-tree construction. The diagonal even-cycle input, where assumed, is the upper bound in https://doi.org/10.1016/0012-365X(74)90151-4.

For a finite bipartite incidence relation with strictly more rows than columns and at least k neighbors in each row, there is a simple alternating path using k columns and k+1 rows, beginning and ending on rows.
-/

open SimpleGraph Classical Fin.NatCast
open scoped BigOperators
private theorem ds1321_surplus_row_path_matched_path {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : α → β → Prop) [DecidableRel E] (k : ℕ) (R : Finset α) (C : Finset β)
    (u : α) (hu : u ∈ R) (g : ↥C ↪ α)
    (good : ∀ c : ↥C, g c ∈ R ∧ g c ≠ u ∧ E (g c) c)
    (deg : ∀ x ∈ R, k ≤ (C.filter (E x)).card) :
    ∃ X : Fin (k+1) ↪ α, ∃ Y : Fin k ↪ β, X 0 = u ∧
      (∀ i, X i ∈ R) ∧ (∀ i, Y i ∈ C) ∧
      ∀ i, E (X i.castSucc) (Y i) ∧ E (X i.succ) (Y i) := by
  classical
  induction k generalizing R C u with
  | zero =>
    exact ⟨⟨fun _ => u, fun i j _ => Fin.ext (by omega)⟩, Function.Embedding.ofIsEmpty,
      rfl, fun _ => hu, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨c,hc⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt (deg u hu))
    obtain ⟨hc,edge⟩ := Finset.mem_filter.mp hc
    let v := g ⟨c,hc⟩
    let C' := C.erase c
    let R' := R.erase u
    let embed : ↥C' ↪ ↥C := ⟨fun b => ⟨b.val,(Finset.mem_erase.mp b.property).2⟩,
      fun _ _ h => Subtype.ext (congrArg (fun z : ↥C => z.val) h)⟩
    have gv (b : ↥C') : g (embed b) ≠ v := by
      intro h
      exact (Finset.mem_erase.mp b.property).1 (congrArg Subtype.val (g.injective h))
    have gd (x) (hx : x∈R') : k ≤ (C'.filter (E x)).card := by
      have he : C'.filter (E x)=(C.filter (E x)).erase c := by ext y; simp [C',and_assoc]
      rw [he]
      have h := deg x (Finset.mem_erase.mp hx).2
      have h' := Finset.pred_card_le_card_erase (a:=c) (s:=C.filter (E x)); omega
    obtain ⟨X,Y,hX0,hX,hY,he⟩ := ih R' C' v
      (Finset.mem_erase.mpr ⟨(good _).2.1,(good _).1⟩) (embed.trans g)
      (fun b => ⟨Finset.mem_erase.mpr ⟨(good _).2.1,(good _).1⟩,gv b,(good _).2.2⟩) gd
    have freshX : u ∉ Set.range X := by rintro ⟨i,rfl⟩; exact (Finset.mem_erase.mp (hX i)).1 rfl
    have freshY : c ∉ Set.range Y := by rintro ⟨i,rfl⟩; exact (Finset.mem_erase.mp (hY i)).1 rfl
    refine ⟨Fin.Embedding.cons X freshX,Fin.Embedding.cons Y freshY,rfl,?_,?_,?_⟩
    · exact Fin.cases hu (fun i => (Finset.mem_erase.mp (hX i)).2)
    · exact Fin.cases hc (fun i => (Finset.mem_erase.mp (hY i)).2)
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨edge,show E (X 0) c by rw [hX0]; exact (good _).2.2⟩
      · exact he j

theorem even_linked_double_star_surplus_row_path {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : α → β → Prop) [DecidableRel E] (k : ℕ) (R : Finset α) (C : Finset β)
    (hs : C.card < R.card) (deg : ∀ x ∈ R, k ≤ (C.filter (E x)).card) :
    ∃ X : Fin (k+1) ↪ α, ∃ Y : Fin k ↪ β, (∀ i, X i ∈ R) ∧ (∀ i, Y i ∈ C) ∧
      ∀ i, E (X i.castSucc) (Y i) ∧ E (X i.succ) (Y i) := by
  classical
  let N (x : α) := C.filter (E x)
  let small := R.powerset.filter (fun S => (S.biUnion N).card < S.card)
  have subC (S : Finset α) : S.biUnion N ⊆ C := by
    intro y hy; obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hy; exact (Finset.mem_filter.mp hx).1
  have hr : R ∈ small := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),
    lt_of_le_of_lt (Finset.card_le_card (subC R)) hs⟩
  obtain ⟨S,hS,minS⟩ := Finset.exists_min_image small Finset.card ⟨R,hr⟩
  obtain ⟨hSr,deficient⟩ := Finset.mem_filter.mp hS
  have hSR := Finset.mem_powerset.mp hSr
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt deficient)
  let R' := S.erase u
  let C' := S.biUnion N
  have hsub : R' ⊆ S := Finset.erase_subset ..
  have hcard : R'.card = S.card-1 := Finset.card_erase_of_mem hu
  have hall (T : Finset ↥R') : T.card ≤ (T.biUnion (fun x => N x.val)).card := by
    let T' := T.map (Function.Embedding.subtype _)
    have hT : T' ⊆ R' := by intro x h; obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp h; exact a.property
    have he : T'.biUnion N=T.biUnion (fun x => N x.val) := by ext x; simp [T']
    have sz : T'.card=T.card := Finset.card_map ..
    by_contra! h
    have member : T' ∈ small := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((hT.trans hsub).trans hSR),by rw [he,sz]; exact h⟩
    have hmin := minS T' member
    have hj := Finset.card_le_card hT; omega
  obtain ⟨f,hfi,hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun x : ↥R' => N x.val)).mp hall
  let toCol : ↥R' ↪ ↥C' := ⟨fun x => ⟨f x,Finset.mem_biUnion.mpr ⟨x.val,hsub x.property,hf x⟩⟩,
    fun _ _ h => hfi (congrArg Subtype.val h)⟩
  have eqc : Fintype.card ↥R' = Fintype.card ↥C' := by
    have hle := Fintype.card_le_of_embedding toCol
    simp only [Fintype.card_coe] at hle ⊢; dsimp [C'] at *; omega
  let equiv := Equiv.ofBijective toCol ((Fintype.bijective_iff_injective_and_card toCol).mpr ⟨toCol.injective,eqc⟩)
  let g := equiv.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have good (y : ↥C') : g y ∈ S ∧ g y ≠ u ∧ E (g y) y := by
    let x := equiv.symm y
    have z := Finset.mem_erase.mp x.property
    have he : f x=y.val := congrArg Subtype.val (equiv.apply_symm_apply y)
    exact ⟨z.2,z.1,he ▸ (Finset.mem_filter.mp (hf x)).2⟩
  have de (x) (hx : x∈S) : k ≤ (C'.filter (E x)).card := by
    apply (deg x (hSR hx)).trans (Finset.card_le_card _)
    intro y hy; exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨x,hx,hy⟩,(Finset.mem_filter.mp hy).2⟩
  obtain ⟨X,Y,_,hX,hY,hE⟩ := ds1321_surplus_row_path_matched_path E k S C' u hu g good de
  exact ⟨X,Y,fun i => hSR (hX i),fun i => subC S (hY i),hE⟩
