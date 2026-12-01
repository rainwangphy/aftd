import AFTD.Prelude
import AFTD.Kb.Tcs.EvenLinkedDoubleStar
import AFTD.Kb.Tcs.EvenLinkedDoubleStarSurplusCut

/-!
# even_linked_double_star_surplus_broom

Topic: combinatorics   Node: 842033742471

Provenance: helper lemma. Structural reductions for OP-1853 from https://arxiv.org/abs/2611.19632, particularly its polarized pair and shorter-tree construction. The diagonal even-cycle input, where assumed, is the upper bound in https://doi.org/10.1016/0012-365X(74)90151-4.

On n+2m+3p−1 vertices with n<p and p at least two, suppose a set of order 2p+m has an exterior vertex adjacent to all of it. In the other color every vertex of that set is the bare endpoint of a spanning broom with 2p path vertices and m leaves at the opposite end. Then one of the two colors contains the full linked double star.
-/

open SimpleGraph Classical Fin.NatCast
open scoped BigOperators
private theorem ds1321_surplus_broom_copy_of_arrays {V : Type*} {G : SimpleGraph V} {p n m : ℕ}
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

private theorem ds1321_surplus_broom_sum_inj {α β γ : Type*} {f : α → γ} {g : β → γ}
    (hf : Function.Injective f) (hg : Function.Injective g) (h : ∀ i j, f i ≠ g j) :
    Function.Injective (Sum.elim f g) := by
  rintro (x|x) (y|y) he
  · exact congrArg Sum.inl (hf he)
  · exact (h x y he).elim
  · exact (h y x he.symm).elim
  · exact congrArg Sum.inr (hg he)

private theorem ds1321_surplus_broom_grow {V : Type*} {G : SimpleGraph V} {p n m s : ℕ} (hp : 0 < p) (hs : s ≤ n)
    (C : Finset V) (f : (even_linked_double_star p (n-s) m).Copy G)
    (hf : ∀ v, f v ∈ C) (g : Fin s ↪ V) (hg : ∀ j, g j ∉ C)
    (hnew : ∀ j, G.Adj (f (.inl ⟨0,by omega⟩)) (g j)) :
    (even_linked_double_star p n m).IsContained G := by
  let P (i : Fin (2*p)) := f (.inl i)
  let L (i : Fin n) := if h : i.val < n-s then f (.inr (.inl ⟨i.val,h⟩))
                        else g ⟨i.val-(n-s),by omega⟩
  let R (i : Fin m) := f (.inr (.inr i))
  have hfg (v) (j) : f v ≠ g j := fun he => hg j (he ▸ hf v)
  apply ds1321_surplus_broom_copy_of_arrays P L R
  · apply ds1321_surplus_broom_sum_inj (f := P)
    · intro i j he; exact Sum.inl.inj (f.injective he)
    · apply ds1321_surplus_broom_sum_inj (f := L) (g := R)
      · intro i j he; dsimp [L] at he
        split at he <;> split at he
        · have hh := Sum.inl.inj (Sum.inr.inj (f.injective he))
          exact Fin.ext (congrArg (fun a : Fin (n-s) => a.val) hh)
        · exact (hfg _ _ he).elim
        · exact (hfg _ _ he.symm).elim
        · have hh := congrArg Fin.val (g.injective he)
          apply Fin.ext; dsimp at hh; omega
      · intro i j he; exact Sum.inr.inj (Sum.inr.inj (f.injective he))
      · intro i j he; dsimp [L,R] at he; split at he
        · cases (Sum.inr.inj (f.injective he))
        · exact hfg _ _ he.symm
    · rintro i (j|j) he
      · change P i = L j at he
        dsimp [L,P] at he; split at he
        · cases (f.injective he)
        · exact hfg _ _ he
      · cases (f.injective he)
  · intro i j hij
    apply f.toHom.map_rel'
    refine ⟨?_,Or.inl (Or.inl ⟨i,j,rfl,rfl,Or.inl hij⟩)⟩
    intro he; have hh := congrArg Fin.val (Sum.inl.inj he); omega
  · intro i hi l
    dsimp [L,P]; split
    · apply f.toHom.map_rel'
      exact ⟨by simp,Or.inl (Or.inr (.inl ⟨i,_,hi,.inl ⟨rfl,rfl⟩⟩))⟩
    · have hzero : i = ⟨0,by omega⟩ := Fin.ext hi
      rw [hzero]; exact hnew _
  · intro i hi l
    apply f.toHom.map_rel'
    exact ⟨by simp,Or.inl (Or.inr (.inr ⟨i,l,hi,.inl ⟨rfl,rfl⟩⟩))⟩

private theorem ds1321_surplus_broom_embed_fin {V : Type*} (S : Finset V) (k : ℕ) (h : k ≤ S.card) :
    ∃ f : Fin k ↪ V, ∀ i, f i ∈ S := by
  classical
  have he : Nonempty (Fin k ↪ ↥S) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  obtain ⟨e⟩ := he
  exact ⟨e.trans (Function.Embedding.subtype _),fun i => (e i).property⟩

theorem even_linked_double_star_surplus_broom {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p n m : ℕ) (hp : 2 ≤ p) (hn : n < p)
    (hsize : Fintype.card V=n+2*m+3*p-1) (C : Finset V) (hc : C.card=2*p+m)
    (y : V) (hy : y ∉ C) (hjoin : ∀ c ∈ C, G.Adj y c)
    (hroot : ∀ x ∈ C, ∃ f : (even_linked_double_star p 0 m).Copy Gᶜ,
      (∀ v, f v ∈ C) ∧ f (.inl ⟨0,by omega⟩)=x)
    :
    (even_linked_double_star p n m).IsContained G ∨ (even_linked_double_star p n m).IsContained Gᶜ := by
  classical
  let D := Cᶜ
  have hD : D.card=p+n+m-1 := by have h := Finset.card_compl_add_card C; dsimp [D]; omega
  have hyD : y ∈ D := Finset.mem_compl.mpr hy
  have hdis : Disjoint C D := Finset.disjoint_left.mpr (fun _ h h' => Finset.mem_compl.mp h' h)
  by_cases good : ∃ x ∈ C, n ≤ (D.filter (Gᶜ.Adj x)).card
  · right
    obtain ⟨x,hx,hd⟩ := good
    obtain ⟨f,hf,h0⟩ := hroot x hx
    obtain ⟨g,hg⟩ := ds1321_surplus_broom_embed_fin (D.filter (Gᶜ.Adj x)) n hd
    have grow {q : ℕ} (f : (even_linked_double_star p q m).Copy Gᶜ)
        (hf : ∀ v, f v∈C) (h0 : f (.inl ⟨0,by omega⟩)=x) (eq : q=n-n) :
        (even_linked_double_star p n m).IsContained Gᶜ := by
      subst eq
      apply ds1321_surplus_broom_grow (by omega : 0 < p) (le_refl n) C f hf g
      · intro i; exact Finset.mem_compl.mp (Finset.mem_filter.mp (hg i)).1
      · intro i; rw [h0]; exact (Finset.mem_filter.mp (hg i)).2
    exact grow f hf h0 (by omega)
  · left
    push Not at good
    have hdeg x (hx : x ∈ C) : p+m ≤ (D.filter (G.Adj x)).card := by
      have heq : D.filter (fun d => ¬G.Adj x d) = D.filter (Gᶜ.Adj x) := by
        ext d; by_cases hd : d∈D
        · have hne : x ≠ d := fun h => Finset.disjoint_left.mp hdis hx (h ▸ hd)
          simp [hd,SimpleGraph.compl_adj,hne]
        · simp [hd]
      have h := Finset.card_filter_add_card_filter_not (s:=D) (p:=G.Adj x)
      rw [heq] at h; have h' := good x hx; omega
    apply even_linked_double_star_surplus_cut G p n m hp C D hdis (by omega) y hyD _ hjoin hdeg
    rw [Finset.card_erase_of_mem hyD]; omega
