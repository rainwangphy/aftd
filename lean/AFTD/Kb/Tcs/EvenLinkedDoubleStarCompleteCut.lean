import AFTD.Prelude
import AFTD.Kb.Tcs.EvenLinkedDoubleStar
import AFTD.Kb.Tcs.EvenLinkedDoubleStarLeavesOnSpine

/-!
# even_linked_double_star_complete_cut

Topic: combinatorics   Node: 2b1c3775b6e4

Provenance: helper lemma. https://arxiv.org/abs/2611.19632; structural lemma for OP-1853.

For p≥1 and n≥m≥1, take a finite host at least as large as the conjectured Ramsey order. Suppose its entire vertex set is partitioned into a side D of size at least p and its complement of size at least n+p, and every cross edge is red. Then one color contains the even-linked double star with arms n,m and path order 2p.
-/

open SimpleGraph Classical
open scoped BigOperators

private theorem ds1310_complete_cut_path_in {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (k : ℕ) (hc : C.Nonempty) (hd : ∀ v ∈ C, k ≤ (C.filter (G.Adj v)).card) :
    ∃ P : Fin k ↪ V, (∀ i, P i ∈ C) ∧ ∀ i j, i.val+1=j.val → G.Adj (P i) (P j) := by
  induction k with
  | zero => exact ⟨Function.Embedding.ofIsEmpty,fun i => i.elim0,fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨P,hP,hpath⟩ := ih (fun v h => (Nat.le_succ _).trans (hd v h))
    let S := Finset.univ.map P
    have hS : S.card=k := by simp [S]
    have hnew : ∃ v ∈ C, v ∉ S ∧ ∀ i : Fin k, i.val+1=k → G.Adj (P i) v := by
      by_cases hk : 0 < k
      · let last : Fin k := ⟨k-1,by omega⟩
        have hb := hd (P last) (hP last)
        obtain ⟨v,hv,hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card (show S.card < (C.filter (G.Adj (P last))).card by omega)
        refine ⟨v,(Finset.mem_filter.mp hv).1,hnot,?_⟩
        intro i hi; have he : i=last := Fin.ext (by dsimp [last]; omega)
        rw [he]; exact (Finset.mem_filter.mp hv).2
      · obtain ⟨v,hv⟩ := hc
        refine ⟨v,hv,?_,fun i => by omega⟩
        intro he; obtain ⟨i,_,_⟩ := Finset.mem_map.mp he; have := i.isLt; omega
    obtain ⟨v,hv,hnot,hadj⟩ := hnew
    have hnr : v ∉ Set.range P := by rintro ⟨j,rfl⟩; exact hnot (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    let f : Fin (k+1) ↪ V := ⟨Fin.snoc P v,Fin.snoc_injective_of_injective P.injective hnr⟩
    refine ⟨f,fun i => Fin.lastCases (by simpa [f] using hv) (fun j => by simpa [f] using hP j) i,?_⟩
    intro i j
    refine Fin.lastCases ?_ (fun a => ?_) i
    · simp only [Fin.val_last]; intro h; omega
    · refine Fin.lastCases ?_ (fun b => ?_) j
      · simpa [f] using hadj a
      · simpa [f] using hpath a b

private theorem ds1310_complete_cut_sparse_color {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (p n m d : ℕ) (hp : 0 < p) (hn : 1 ≤ n) (hm : 1 ≤ m) (C : Finset V)
    (hsize : 2*p+n+m+d-1 ≤ C.card) (hbad : ∀ x ∈ C, (C.filter (G.Adj x)).card < d) :
    (even_linked_double_star p n m).IsContained Gᶜ := by
  classical
  have hC : C.Nonempty := Finset.card_pos.mp (by omega)
  have hdeg (x : V) (hx : x ∈ C) : 2*p ≤ (C.filter (Gᶜ.Adj x)).card := by
    let U := (C.erase x) \ (C.filter (G.Adj x))
    have hsub : U ⊆ C.filter (Gᶜ.Adj x) := by
      intro u hu
      obtain ⟨hue, hn⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨hne,huc⟩ := Finset.mem_erase.mp hue
      exact Finset.mem_filter.mpr ⟨huc,hne.symm,fun ha => hn (Finset.mem_filter.mpr ⟨huc,ha⟩)⟩
    have h := Finset.card_le_card hsub
    have h' := Finset.le_card_sdiff (C.filter (G.Adj x)) (C.erase x)
    have hz := Finset.card_erase_add_one hx; have hb := hbad x hx
    change (C.erase x \ C.filter (G.Adj x)).card ≤ _ at h
    omega
  obtain ⟨P,hPC,hpath⟩ := ds1310_complete_cut_path_in Gᶜ C (2*p) hC hdeg
  let S := Finset.univ.map P
  let E := C \ S
  have hS : S ⊆ C := by intro v hv; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv; exact hPC i
  have hcE : E.card=C.card-2*p := by rw [Finset.card_sdiff_of_subset hS]; simp [S]
  let F (i : Fin (2*p)) := E \ C.filter (G.Adj (P i))
  have hF (i) : n+m ≤ (F i).card := by
    have hh := Finset.le_card_sdiff (C.filter (G.Adj (P i))) E
    have hb := hbad (P i) (hPC i); dsimp [F]; omega
  have hadj (i) (v) (hv : v ∈ F i) : v ∉ Set.range P ∧ Gᶜ.Adj (P i) v := by
    obtain ⟨hE,hn⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨hc,hs⟩ := Finset.mem_sdiff.mp hE
    have hnr : v ∉ Set.range P := by rintro ⟨j,rfl⟩; exact hs (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    exact ⟨hnr,fun h => hnr ⟨i,h⟩,fun h => hn (Finset.mem_filter.mpr ⟨hc,h⟩)⟩
  apply even_linked_double_star_leaves_on_spine _ _ _ _ hp P hpath (F ⟨0,by omega⟩) (F ⟨2*p-1,by omega⟩)
      (le_trans (by omega : n ≤ n+m) (hF _)) (le_trans (by omega : m ≤ n+m) (hF _))
      ((hF _).trans (Finset.card_le_card Finset.subset_union_left)) (hadj _) (hadj _)

private theorem ds1310_complete_cut_copy_of_arrays {V : Type*} {G : SimpleGraph V} {p n m : ℕ}
    (path : Fin (2*p) → V) (left : Fin n → V) (right : Fin m → V)
    (hinj : Function.Injective (Sum.elim path (Sum.elim left right)))
    (hp : ∀ i j : Fin (2*p), i.val+1=j.val → G.Adj (path i) (path j))
    (hl : ∀ i : Fin (2*p), i.val=0 → ∀ l, G.Adj (path i) (left l))
    (hr : ∀ i : Fin (2*p), i.val+1=2*p → ∀ l, G.Adj (path i) (right l)) :
    (even_linked_double_star p n m).IsContained G := by
  let f := Sum.elim path (Sum.elim left right)
  refine ⟨⟨⟨f,?_⟩,hinj⟩⟩
  intro x y h
  rcases h.2 with h | h <;>
    rcases h with ⟨i,j,rfl,rfl,h|h⟩ | ⟨i,j,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ | ⟨i,j,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  all_goals dsimp [f]
  all_goals first
    | exact hp _ _ (by assumption)
    | exact (hp _ _ (by assumption)).symm
    | exact hl _ (by assumption) _
    | exact (hl _ (by assumption) _).symm
    | exact hr _ (by assumption) _
    | exact (hr _ (by assumption) _).symm

private theorem ds1310_complete_cut_sum_inj {α β γ : Type*} {f : α → γ} {g : β → γ}
    (hf : Function.Injective f) (hg : Function.Injective g) (h : ∀ i j, f i ≠ g j) :
    Function.Injective (Sum.elim f g) := by
  rintro (x|x) (y|y) he
  · exact congrArg Sum.inl (hf he)
  · exact (h x y he).elim
  · exact (h y x he.symm).elim
  · exact congrArg Sum.inr (hg he)

private def ds1310_complete_cut_path_map {V : Type*} {p n m : ℕ} (X : Fin (n+p) → V) (Y : Fin (p+m) → V)
    (i : Fin (2*p)) : V :=
  if i.val % 2 = 0 then Y ⟨i.val/2,by omega⟩ else X ⟨n+i.val/2,by omega⟩

private theorem ds1310_complete_cut_cross_copy {V : Type*} {G : SimpleGraph V} {p n m : ℕ} (hp : 0 < p)
    (X : Fin (n+p) ↪ V) (Y : Fin (p+m) ↪ V) (hdis : ∀ i j, X i ≠ Y j)
    (hfirst : ∀ i : Fin (n+p), i.val ≤ n → G.Adj (Y ⟨0,by omega⟩) (X i))
    (hbridge : ∀ (j : Fin (p+m)) (i : Fin (n+p)),
      0 < j.val → j.val < p → (i.val = n+j.val-1 ∨ i.val = n+j.val) → G.Adj (Y j) (X i))
    (hlast : ∀ j : Fin (p+m), p ≤ j.val → G.Adj (X ⟨n+p-1,by omega⟩) (Y j)) :
    (even_linked_double_star p n m).IsContained G := by
  let L (i : Fin n) := X ⟨i.val,by omega⟩
  let R (j : Fin m) := Y ⟨p+j.val,by omega⟩
  apply ds1310_complete_cut_copy_of_arrays (ds1310_complete_cut_path_map X Y) L R
  · apply ds1310_complete_cut_sum_inj
    · intro i j he
      unfold ds1310_complete_cut_path_map at he
      split at he <;> split at he
      · have hh := congrArg Fin.val (Y.injective he); apply Fin.ext; dsimp at hh; omega
      · exact (hdis _ _ he.symm).elim
      · exact (hdis _ _ he).elim
      · have hh := congrArg Fin.val (X.injective he); apply Fin.ext; dsimp at hh; omega
    · apply ds1310_complete_cut_sum_inj (f := L) (g := R)
      · intro i j he; exact Fin.ext (congrArg (fun a : Fin (n+p) => a.val) (X.injective he))
      · intro i j he
        have hh := congrArg Fin.val (Y.injective he)
        apply Fin.ext; dsimp [R] at hh; omega
      · exact fun i j => hdis _ _
    · rintro i (j|j) he
      · change ds1310_complete_cut_path_map X Y i = X _ at he
        unfold ds1310_complete_cut_path_map at he
        split at he
        · exact hdis _ _ he.symm
        · have hh := congrArg Fin.val (X.injective he); dsimp [L] at hh; omega
      · change ds1310_complete_cut_path_map X Y i = Y _ at he
        unfold ds1310_complete_cut_path_map at he
        split at he
        · have hh := congrArg Fin.val (Y.injective he); dsimp [R] at hh; omega
        · exact hdis _ _ he
  · intro i j hij
    unfold ds1310_complete_cut_path_map
    split <;> split
    · omega
    · by_cases hzero : i.val/2=0
      · have hj : j.val/2=0 := by omega
        simpa [hzero,hj] using hfirst ⟨n,by omega⟩ (by simp)
      · apply hbridge <;> dsimp <;> omega
    · apply SimpleGraph.Adj.symm
      apply hbridge <;> dsimp <;> omega
    · omega
  · intro i hi l
    simpa [ds1310_complete_cut_path_map,hi,L] using hfirst ⟨l.val,by omega⟩ (by dsimp; omega)
  · intro i hi l
    have ho : i.val % 2 ≠ 0 := by omega
    have hj : n+i.val/2=n+p-1 := by omega
    simpa [ds1310_complete_cut_path_map,ho,hj,R] using hlast ⟨p+l.val,by omega⟩ (by dsimp; omega)

private theorem ds1310_complete_cut_embed_fin {V : Type*} (S : Finset V) (k : ℕ) (h : k ≤ S.card) :
    ∃ f : Fin k ↪ V, ∀ i, f i ∈ S := by
  classical
  have he : Nonempty (Fin k ↪ ↥S) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  obtain ⟨e⟩ := he
  exact ⟨e.trans (Function.Embedding.subtype _),fun i => (e i).property⟩

private theorem ds1310_complete_cut_embed_at {V : Type*} (S : Finset V) (k : ℕ) (h : k ≤ S.card)
    (i : Fin k) (x : V) (hx : x ∈ S) :
    ∃ f : Fin k ↪ V, (∀ j, f j ∈ S) ∧ f i=x := by
  classical
  have he : Nonempty (Fin k ↪ ↥S) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  obtain ⟨e⟩ := he
  let f := e.trans (Equiv.swap (e i) ⟨x,hx⟩).toEmbedding
  exact ⟨f.trans (Function.Embedding.subtype _),fun j => (f j).property,by simp [f]⟩

private theorem ds1310_complete_cut_cross_star {V : Type*} [DecidableEq V] (G : SimpleGraph V) (p n m : ℕ)
    (hp : 0 < p) (C D : Finset V) (hdis : Disjoint C D)
    (r : ℕ) (hr : p ≤ r) (hrb : r ≤ p+m) (hD : r ≤ D.card)
    (hC : n+p+(p+m-r) ≤ C.card)
    (hcut : ∀ x ∈ C, ∀ y ∈ D, G.Adj x y)
    (x : V) (hx : x ∈ C) (F : Finset V) (hF : F ⊆ C) (hcF : F.card=p+m-r)
    (hstar : ∀ v ∈ F, G.Adj x v) :
    (even_linked_double_star p n m).IsContained G := by
  have hnot : x ∉ F := fun h => (hstar x h).ne rfl
  obtain ⟨X,hX,hxi⟩ := ds1310_complete_cut_embed_at (C \ F) (n+p)
    (by rw [Finset.card_sdiff_of_subset hF,hcF]; omega) ⟨n+p-1,by omega⟩ x
    (Finset.mem_sdiff.mpr ⟨hx,hnot⟩)
  obtain ⟨u,hu⟩ := ds1310_complete_cut_embed_fin D r hD
  obtain ⟨v,hv⟩ := ds1310_complete_cut_embed_fin F (p+m-r) hcF.ge
  let f (j : Fin (p+m)) := if h : j.val < r then u ⟨j.val,h⟩ else v ⟨j.val-r,by omega⟩
  have huv (i) (j) : u i ≠ v j := fun he => Finset.disjoint_left.mp hdis (hF (hv j)) (he ▸ hu i)
  let Y : Fin (p+m) ↪ V := ⟨f,by
    intro i j h; dsimp [f] at h
    split at h <;> split at h
    · exact Fin.ext (congrArg (fun q : Fin r => q.val) (u.injective h))
    · exact (huv _ _ h).elim
    · exact (huv _ _ h.symm).elim
    · have hh := congrArg Fin.val (v.injective h); apply Fin.ext; dsimp at hh; omega⟩
  have hYC (j : Fin (p+m)) (hj : j.val < r) : Y j ∈ D := by change f j ∈ D; simpa only [f,dif_pos hj] using hu ⟨j.val,hj⟩
  have hYF (j : Fin (p+m)) (hj : ¬j.val < r) : Y j ∈ F := by change f j ∈ F; simpa only [f,dif_neg hj] using hv ⟨j.val-r,by omega⟩
  have hXC (i) := (Finset.mem_sdiff.mp (hX i)).1
  apply ds1310_complete_cut_cross_copy hp X Y
  · intro i j he; by_cases hj : j.val < r
    · exact Finset.disjoint_left.mp hdis (hXC i) (he ▸ hYC j hj)
    · exact (Finset.mem_sdiff.mp (hX i)).2 (he ▸ hYF j hj)
  · intro i _; exact (hcut _ (hXC _) _ (hYC _ (by dsimp; omega))).symm
  · intro j i hj hj' _; exact (hcut _ (hXC i) _ (hYC _ (by omega))).symm
  · intro j _; rw [hxi]; by_cases hj : j.val < r
    · exact hcut _ hx _ (hYC j hj)
    · exact hstar _ (hYF j hj)

theorem even_linked_double_star_complete_cut {V : Type*} [Fintype V] (G : SimpleGraph V)
    (p n m : ℕ) (hp : 1 ≤ p) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hN : max (2*n+2*p-1) (n+2*m+3*p-1) ≤ Fintype.card V)
    (D : Finset V) (hD : p ≤ D.card) (hC : n+p ≤ Fintype.card V - D.card)
    (hcut : ∀ x ∉ D, ∀ y ∈ D, G.Adj x y) :
    (even_linked_double_star p n m).IsContained G ∨
      (even_linked_double_star p n m).IsContained Gᶜ := by
  classical
  let C := Dᶜ
  let r := min D.card (p+m)
  let d := p+m-r
  have hsum : C.card+D.card=Fintype.card V := Finset.card_compl_add_card D
  have hsize : n+p+d ≤ C.card := by dsimp [r,d]; omega
  have hc : C.Nonempty := Finset.card_pos.mp (by omega)
  have hdis : Disjoint C D := Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_compl.mp hx) hy
  by_cases hstar : ∃ x ∈ C, d ≤ (C.filter (G.Adj x)).card
  · obtain ⟨x,hx,h⟩ := hstar
    obtain ⟨F,hF,hcF⟩ := Finset.exists_subset_card_eq h
    exact Or.inl (ds1310_complete_cut_cross_star G p n m (by omega) C D hdis r (by dsimp [r]; omega)
      (min_le_right _ _) (min_le_left _ _) hsize (fun x hx => hcut x (Finset.mem_compl.mp hx))
      x hx F (hF.trans (Finset.filter_subset _ _)) hcF (fun v hv => (Finset.mem_filter.mp (hF hv)).2))
  · push Not at hstar
    obtain ⟨x,hx⟩ := hc
    have := hstar x hx
    right
    apply ds1310_complete_cut_sparse_color G p n m d (by omega) (by omega) hm C _ hstar
    dsimp [d,r] at *; omega
