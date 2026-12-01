import AFTD.Prelude
import AFTD.Kb.Tcs.EvenLinkedDoubleStar
import AFTD.Kb.Tcs.EvenLinkedDoubleStarLeavesOnSpine
import AFTD.Kb.Tcs.EvenLinkedDoubleStarSurplusRowPath

/-!
# even_linked_double_star_surplus_cut

Topic: combinatorics   Node: 10ce18739476

Provenance: helper lemma. Structural reductions for OP-1853 from https://arxiv.org/abs/2611.19632, particularly its polarized pair and shorter-tree construction. The diagonal even-cycle input, where assumed, is the upper bound in https://doi.org/10.1016/0012-365X(74)90151-4.

In a graph let disjoint sets C and D contain, respectively, at least n+p vertices and a vertex y adjacent to all of C. If C has more vertices than D outside y and every vertex of C has at least p+m neighbors in D, there is a linked double star with path order 2p and n,m leaves.
-/

open SimpleGraph Classical Fin.NatCast
open scoped BigOperators
private def ds1321_surplus_cut_alt_map {V : Type*} {k : ℕ} (X Y : Fin k ↪ V) (i : Fin (2*k)) : V :=
  if i.val%2=0 then X ⟨i.val/2,by omega⟩ else Y ⟨i.val/2,by omega⟩

private theorem ds1321_surplus_cut_open_alternating {V : Type*} (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k)
    (X Y : Fin k ↪ V) (hxy : ∀ i j, Y i ≠ X j)
    (hsame : ∀ i, G.Adj (Y i) (X i))
    (hnext : ∀ i j : Fin k, i.val+1=j.val → G.Adj (X i) (Y j)) :
    ∃ P : Fin (2*k) ↪ V, (∀ i, (∃ j, P i=Y j) ∨ ∃ j, P i=X j) ∧
      (∀ i j : Fin (2*k), i.val+1=j.val → G.Adj (P i) (P j)) ∧
      P ⟨0,by omega⟩=Y ⟨0,by omega⟩ ∧ P ⟨2*k-1,by omega⟩=X ⟨k-1,by omega⟩ := by
  let P : Fin (2*k) ↪ V := ⟨ds1321_surplus_cut_alt_map Y X,by
    intro i j h; dsimp [ds1321_surplus_cut_alt_map] at h; split at h <;> split at h
    · have hh := congrArg Fin.val (Y.injective h); apply Fin.ext; dsimp at hh; omega
    · exact (hxy _ _ h).elim
    · exact (hxy _ _ h.symm).elim
    · have hh := congrArg Fin.val (X.injective h); apply Fin.ext; dsimp at hh; omega⟩
  refine ⟨P,?_,?_,?_,?_⟩
  · intro i; change (∃ j, ds1321_surplus_cut_alt_map Y X i=Y j) ∨ ∃ j, ds1321_surplus_cut_alt_map Y X i=X j
    unfold ds1321_surplus_cut_alt_map; split
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  · intro a b h
    change G.Adj (ds1321_surplus_cut_alt_map Y X a) (ds1321_surplus_cut_alt_map Y X b)
    unfold ds1321_surplus_cut_alt_map; split <;> split
    · omega
    · have he : (⟨b.val/2,by omega⟩ : Fin k)=⟨a.val/2,by omega⟩ := Fin.ext (by dsimp; omega)
      rw [he]; exact hsame _
    · apply hnext; dsimp; omega
    · omega
  · change ds1321_surplus_cut_alt_map Y X ⟨0,by omega⟩=Y ⟨0,by omega⟩; simp [ds1321_surplus_cut_alt_map]
  · change ds1321_surplus_cut_alt_map Y X ⟨2*k-1,by omega⟩=X ⟨k-1,by omega⟩
    unfold ds1321_surplus_cut_alt_map
    rw [if_neg (by dsimp; omega)]
    apply congrArg X; apply Fin.ext; dsimp; omega

theorem even_linked_double_star_surplus_cut {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p n m : ℕ) (hp : 2 ≤ p) (C D : Finset V)
    (hdis : Disjoint C D) (hCard : n+p ≤ C.card) (y : V) (hy : y ∈ D)
    (hsur : (D.erase y).card < C.card) (hjoin : ∀ c ∈ C, G.Adj y c)
    (hdeg : ∀ c ∈ C, p+m ≤ (D.filter (G.Adj c)).card) :
    (even_linked_double_star p n m).IsContained G := by
  classical
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  obtain ⟨X,Y,hX,hY,hXY⟩ := even_linked_double_star_surplus_row_path G.Adj k C (D.erase y) hsur (by
    intro x hx
    have he : (D.erase y).filter (G.Adj x) = (D.filter (G.Adj x)).erase y := by
      ext z; simp [and_assoc]
    have h := Finset.pred_card_le_card_erase (a:=y) (s:=D.filter (G.Adj x))
    have h' := hdeg x hx
    rw [he]; omega)
  have fresh : y ∉ Set.range Y := by rintro ⟨i,rfl⟩; exact (Finset.mem_erase.mp (hY i)).1 rfl
  let Z := Fin.Embedding.cons Y fresh
  have hZ (i) : Z i ∈ D := Fin.cases hy (fun j => (Finset.mem_erase.mp (hY j)).2) i
  obtain ⟨P,hP,hed,h0,h1⟩ := ds1321_surplus_cut_open_alternating G (k+1) hp X Z
    (fun i j he => Finset.disjoint_left.mp hdis (hX j) (he ▸ hZ i))
    (fun i => Fin.cases (hjoin _ (hX 0)) (fun j => (hXY j).2.symm) i) (by
      intro i j
      refine Fin.cases ?_ (fun b eq => ?_) j
      · intro eq; change i.val+1=0 at eq; omega
      · have e : i=b.castSucc := Fin.ext (by change i.val+1=b.val+1 at eq; simpa using eq)
        exact e ▸ (hXY b).1)
  let x := X ⟨k+1-1,by omega⟩
  let L := C \ Finset.univ.map X
  let R := (D.filter (G.Adj x)) \ Finset.univ.map Z
  have hl : n ≤ L.card := by
    have h := Finset.le_card_sdiff (Finset.univ.map X) C
    simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin] at h
    dsimp only [L]; omega
  have hr : m ≤ R.card := by
    have h := Finset.le_card_sdiff (Finset.univ.map Z) (D.filter (G.Adj x))
    simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin] at h
    have h' := hdeg x (hX _)
    dsimp only [R]; omega
  have hLC : L ⊆ C := Finset.sdiff_subset
  have hRD : R ⊆ D := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have hLR := hdis.mono hLC hRD
  apply even_linked_double_star_leaves_on_spine G (k+1) n m (by omega) P hed L R hl hr
      (by rw [Finset.card_union_of_disjoint hLR]; omega)
  · intro w hw
    refine ⟨?_,?_⟩
    · rintro ⟨i,rfl⟩
      rcases hP i with ⟨j,hj⟩|⟨j,hj⟩
      · exact Finset.disjoint_left.mp hdis (hLC hw) (hj ▸ hZ j)
      · exact (Finset.mem_sdiff.mp hw).2 (hj ▸ Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    · rw [h0]; exact hjoin w (hLC hw)
  · intro w hw
    refine ⟨?_,?_⟩
    · rintro ⟨i,rfl⟩
      rcases hP i with ⟨j,hj⟩|⟨j,hj⟩
      · exact (Finset.mem_sdiff.mp hw).2 (hj ▸ Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
      · exact Finset.disjoint_left.mp hdis (hj ▸ hX j) (hRD hw)
    · rw [h1]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
