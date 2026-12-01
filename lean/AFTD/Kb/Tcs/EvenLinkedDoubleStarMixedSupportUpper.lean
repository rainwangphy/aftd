import AFTD.Prelude
import AFTD.Kb.Tcs.EvenLinkedDoubleStar
import AFTD.Kb.Tcs.EvenLinkedDoubleStarDenseNeighborsPure
import AFTD.Kb.Tcs.EvenLinkedDoubleStarReservedCycleUpper
import AFTD.Kb.Tcs.M

/-!
# even_linked_double_star_mixed_support_upper

Topic: combinatorics   Node: a3c43af7278e

Provenance: original. Related work: Structural reductions for OP-1853 from https://arxiv.org/abs/2611.19632, particularly its polarized pair and shorter-tree construction. The diagonal even-cycle input, where assumed, is the upper bound in https://doi.org/10.1016/0012-365X(74)90151-4.

For k≥3 and 2≤m≤k, fix n+1 or more anchors adjacent to a red center and a blue center in their respective colors. Suppose the disjoint exterior contains at least 3k+2m−1 vertices and at least k exterior vertices have neighbors among the anchors in each color. If every exterior subset obtained by deleting at most 2m vertices contains a monochromatic cycle on 2k vertices, a monochromatic linked double star with path order 2k+2 and n,m leaves exists.
-/

open SimpleGraph Classical Fin.NatCast
open scoped BigOperators
private theorem ds1321_two_block_spine_copy_of_arrays {V : Type*} {G : SimpleGraph V} {p n m : ℕ}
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

private theorem ds1321_two_block_spine_embed_fin {V : Type*} (S : Finset V) (k : ℕ) (h : k ≤ S.card) :
    ∃ f : Fin k ↪ V, ∀ i, f i ∈ S := by
  classical
  have he : Nonempty (Fin k ↪ ↥S) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  obtain ⟨e⟩ := he
  exact ⟨e.trans (Function.Embedding.subtype _),fun i => (e i).property⟩

private theorem ds1321_two_block_spine_sum_inj {α β γ : Type*} {f : α → γ} {g : β → γ}
    (hf : Function.Injective f) (hg : Function.Injective g) (h : ∀ i j, f i ≠ g j) :
    Function.Injective (Sum.elim f g) := by
  rintro (x|x) (y|y) he
  · exact congrArg Sum.inl (hf he)
  · exact (h x y he).elim
  · exact (h y x he.symm).elim
  · exact congrArg Sum.inr (hg he)

private theorem ds1321_two_block_spine_attach {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k n m : ℕ) (hk : 2 ≤ k)
    (A W : Finset V) (r a : V) (hrA : r ∉ A) (hrW : r ∉ W) (ha : a ∈ A) (hAW : Disjoint A W)
    (hcard : n+1 ≤ A.card) (hr : ∀ z ∈ A, G.Adj r z)
    (P : Fin (2*k) ↪ V) (hP : ∀ i, P i ∈ W)
    (hpath : ∀ i j : Fin (2*k), i.val+1=j.val → G.Adj (P i) (P j))
    (haP : G.Adj a (P ⟨0,by omega⟩)) (D : Finset V) (hDW : D ⊆ W)
    (hD : ∀ i, P i ∉ D) (hd : m ≤ (D.filter (G.Adj (P ⟨2*k-1,by omega⟩))).card) :
    (even_linked_double_star (k+1) n m).IsContained G := by
  classical
  obtain ⟨L,hL⟩ := ds1321_two_block_spine_embed_fin (A.erase a) n (by rw [Finset.card_erase_of_mem ha]; omega)
  obtain ⟨R,hR⟩ := ds1321_two_block_spine_embed_fin (D.filter (G.Adj (P ⟨2*k-1,by omega⟩))) m hd
  let F (i : Fin (2*(k+1))) := if h : i.val < 2 then (if i.val=0 then r else a) else P ⟨i.val-2,by omega⟩
  have hAW' (x y) (hx : x ∈ A) (hy : y ∈ W) : x ≠ y := fun he => Finset.disjoint_left.mp hAW hx (he ▸ hy)
  have hR' (i) : R i ∈ D := (Finset.mem_filter.mp (hR i)).1
  have hL' (i) : L i ∈ A := (Finset.mem_erase.mp (hL i)).2
  have hrn (v) (h : v ∈ W) : r ≠ v := fun he => hrW (he ▸ h)
  have hra : r ≠ a := fun he => hrA (he ▸ ha)
  have hDis (i j) : P i ≠ R j := fun he => hD i (he ▸ hR' j)
  have hF0 (i : Fin (2*(k+1))) (h : i.val=0) : F i=r := by simp only [F,dif_pos (show i.val < 2 by omega),if_pos h]
  have hF1 (i : Fin (2*(k+1))) (h : i.val=1) : F i=a := by simp only [F,dif_pos (show i.val < 2 by omega),if_neg (show i.val ≠ 0 by omega)]
  have hF2 (i : Fin (2*(k+1))) (h : 2 ≤ i.val) : F i=P ⟨i.val-2,by omega⟩ := by
    simp only [F,dif_neg (show ¬i.val < 2 by omega)]
  apply ds1321_two_block_spine_copy_of_arrays F L R
  · apply ds1321_two_block_spine_sum_inj
    · intro i j he
      rcases (show i.val=0 ∨ i.val=1 ∨ 2 ≤ i.val by omega) with h|h|h <;>
        rcases (show j.val=0 ∨ j.val=1 ∨ 2 ≤ j.val by omega) with h'|h'|h'
      all_goals first | rw [hF0 i h] at he | rw [hF1 i h] at he | rw [hF2 i h] at he
      all_goals first | rw [hF0 j h'] at he | rw [hF1 j h'] at he | rw [hF2 j h'] at he
      all_goals first
        | exact (hra he).elim | exact (hra he.symm).elim
        | exact (hrn _ (hP _) he).elim | exact (hrn _ (hP _) he.symm).elim
        | exact (hAW' _ _ ha (hP _) he).elim | exact (hAW' _ _ ha (hP _) he.symm).elim
        | have hh := congrArg Fin.val (P.injective he); apply Fin.ext; dsimp at hh; omega
        | apply Fin.ext; omega
    · exact ds1321_two_block_spine_sum_inj L.injective R.injective (fun i j => hAW' _ _ (hL' i) (hDW (hR' j)))
    · rintro i (j|j) he
      · change F i=L j at he
        dsimp [F] at he; split at he
        · split at he
          · exact hrA (he ▸ hL' j)
          · exact (Finset.mem_erase.mp (hL j)).1 he.symm
        · exact hAW' _ _ (hL' j) (hP _) he.symm
      · change F i=R j at he
        dsimp [F] at he; split at he
        · split at he
          · exact hrn _ (hDW (hR' j)) he
          · exact hAW' _ _ ha (hDW (hR' j)) he
        · exact hDis _ _ he
  · intro i j hij
    rcases (show i.val=0 ∨ i.val=1 ∨ 2 ≤ i.val by omega) with h|h|h
    · rw [hF0 i h,hF1 j (by omega)]; exact hr _ ha
    · rw [hF1 i h,hF2 j (by omega)]
      have hj : j.val-2=0 := by omega
      simpa only [hj] using haP
    · rw [hF2 i h,hF2 j (by omega)]
      apply hpath; dsimp; omega
  · intro i hi j; rw [hF0 i hi]; exact hr _ (hL' j)
  · intro i hi j
    have hidx : i.val-2=2*k-1 := by omega
    rw [hF2 i (by omega)]; simpa only [hidx] using (Finset.mem_filter.mp (hR j)).2

private theorem ds1321_two_block_spine_greedy {V : Type*} [DecidableEq V] {k : ℕ}
    (pool : Fin k → Finset V) (h : ∀ i, i.val < (pool i).card) :
    ∃ f : Fin k ↪ V, ∀ i, f i ∈ pool i := by
  induction k with
  | zero => exact ⟨Function.Embedding.ofIsEmpty, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨f,hf⟩ := ih (fun i => pool i.castSucc) (fun i => h i.castSucc)
    have hcard : (Finset.univ.map f).card < (pool (Fin.last k)).card := by
      simpa using h (Fin.last k)
    obtain ⟨z,hz,hnew⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hnot : z ∉ Set.range f := by
      rintro ⟨i,rfl⟩; exact hnew (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    refine ⟨⟨Fin.snoc f z,Fin.snoc_injective_of_injective f.injective hnot⟩,?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hz
    · simpa using hf j

private theorem ds1321_two_block_spine_initial_order {V : Type*} [Fintype V] {N : ℕ} (hN : Fintype.card V=N)
    (a b : Fin N) (hab : a ≠ b) (x y : V) (hxy : x ≠ y) :
    ∃ P : Fin N ≃ V, P a=x ∧ P b=y := by
  classical
  let e := (Fintype.equivFinOfCardEq hN).symm
  let Q := e.trans (Equiv.swap (e a) x)
  have ha : Q a=x := by simp [Q]
  have hne : x ≠ Q b := fun h => hab (Q.injective (ha.trans h))
  refine ⟨Q.trans (Equiv.swap (Q b) y),?_,by simp⟩
  simpa only [Equiv.trans_apply,ha] using Equiv.swap_apply_of_ne_of_ne hne hxy

private def ds1321_two_block_spine_alt_map {V : Type*} {k : ℕ} (X Y : Fin k ↪ V) (i : Fin (2*k)) : V :=
  if i.val%2=0 then X ⟨i.val/2,by omega⟩ else Y ⟨i.val/2,by omega⟩

private theorem ds1321_two_block_spine_open_alternating {V : Type*} (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k)
    (X Y : Fin k ↪ V) (hxy : ∀ i j, Y i ≠ X j)
    (hsame : ∀ i, G.Adj (Y i) (X i))
    (hnext : ∀ i j : Fin k, i.val+1=j.val → G.Adj (X i) (Y j)) :
    ∃ P : Fin (2*k) ↪ V, (∀ i, (∃ j, P i=Y j) ∨ ∃ j, P i=X j) ∧
      (∀ i j : Fin (2*k), i.val+1=j.val → G.Adj (P i) (P j)) ∧
      P ⟨0,by omega⟩=Y ⟨0,by omega⟩ ∧ P ⟨2*k-1,by omega⟩=X ⟨k-1,by omega⟩ := by
  let P : Fin (2*k) ↪ V := ⟨ds1321_two_block_spine_alt_map Y X,by
    intro i j h; dsimp [ds1321_two_block_spine_alt_map] at h; split at h <;> split at h
    · have hh := congrArg Fin.val (Y.injective h); apply Fin.ext; dsimp at hh; omega
    · exact (hxy _ _ h).elim
    · exact (hxy _ _ h.symm).elim
    · have hh := congrArg Fin.val (X.injective h); apply Fin.ext; dsimp at hh; omega⟩
  refine ⟨P,?_,?_,?_,?_⟩
  · intro i; change (∃ j, ds1321_two_block_spine_alt_map Y X i=Y j) ∨ ∃ j, ds1321_two_block_spine_alt_map Y X i=X j
    unfold ds1321_two_block_spine_alt_map; split
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  · intro a b h
    change G.Adj (ds1321_two_block_spine_alt_map Y X a) (ds1321_two_block_spine_alt_map Y X b)
    unfold ds1321_two_block_spine_alt_map; split <;> split
    · omega
    · have he : (⟨b.val/2,by omega⟩ : Fin k)=⟨a.val/2,by omega⟩ := Fin.ext (by dsimp; omega)
      rw [he]; exact hsame _
    · apply hnext; dsimp; omega
    · omega
  · change ds1321_two_block_spine_alt_map Y X ⟨0,by omega⟩=Y ⟨0,by omega⟩; simp [ds1321_two_block_spine_alt_map]
  · change ds1321_two_block_spine_alt_map Y X ⟨2*k-1,by omega⟩=X ⟨k-1,by omega⟩
    unfold ds1321_two_block_spine_alt_map
    rw [if_neg (by dsimp; omega)]
    apply congrArg X; apply Fin.ext; dsimp; omega

private theorem ds1321_two_block_spine_three_order {V : Type*} (u : V) {l j : ℕ} (L : Fin l ↪ V) (E : Fin j ↪ V)
    (hL : ∀ i, u ≠ L i) (hE : ∀ i, u ≠ E i) (hdis : ∀ i z, L i ≠ E z) :
    ∃ X : Fin (1+l+j) ↪ V, X ⟨0,by omega⟩=u ∧
      (∀ i : Fin l, X ⟨i.val+1,by omega⟩=L i) ∧
      ∀ i : Fin j, X ⟨l+1+i.val,by omega⟩=E i := by
  let f (i : Fin (1+l+j)) := if h : i.val=0 then u else if h : i.val ≤ l then L ⟨i.val-1,by omega⟩ else E ⟨i.val-(l+1),by omega⟩
  have f0 (i : Fin (1+l+j)) (h : i.val=0) : f i=u := by simp only [f,dif_pos h]
  have fL (i : Fin (1+l+j)) (h : 0 < i.val) (h' : i.val ≤ l) : f i=L ⟨i.val-1,by omega⟩ := by
    simp only [f,dif_neg (show i.val≠0 by omega),dif_pos h']
  have fE (i : Fin (1+l+j)) (h : l < i.val) : f i=E ⟨i.val-(l+1),by omega⟩ := by
    simp only [f,dif_neg (show i.val≠0 by omega),dif_neg (show ¬i.val ≤ l by omega)]
  let X : Fin (1+l+j) ↪ V := ⟨f,by
    intro a b he
    rcases (show a.val=0 ∨ (0 < a.val ∧ a.val ≤ l) ∨ l < a.val by omega) with h|⟨h,g⟩|h <;>
      rcases (show b.val=0 ∨ (0 < b.val ∧ b.val ≤ l) ∨ l < b.val by omega) with h'|⟨h',g'⟩|h'
    all_goals first | rw [f0 a h] at he | rw [fL a h g] at he | rw [fE a h] at he
    all_goals first | rw [f0 b h'] at he | rw [fL b h' g'] at he | rw [fE b h'] at he
    all_goals first
      | have hh := congrArg Fin.val (L.injective he); apply Fin.ext; dsimp at hh; omega
      | have hh := congrArg Fin.val (E.injective he); apply Fin.ext; dsimp at hh; omega
      | exact (hL _ he).elim | exact (hL _ he.symm).elim
      | exact (hE _ he).elim | exact (hE _ he.symm).elim
      | exact (hdis _ _ he).elim | exact (hdis _ _ he.symm).elim
      | apply Fin.ext; omega⟩
  refine ⟨X,?_,?_,?_⟩
  · change f ⟨0,by omega⟩=u; simp only [f,dif_pos rfl]
  · intro i; change f ⟨i.val+1,by omega⟩=L i
    simp only [f,dif_neg (show ¬i.val+1=0 by omega),dif_pos (show i.val+1 ≤ l by omega)]
    apply congrArg L; apply Fin.ext <;> dsimp <;> omega
  · intro i; change f ⟨l+1+i.val,by omega⟩=E i
    simp only [f,dif_neg (show ¬l+1+i.val=0 by omega),dif_neg (show ¬l+1+i.val ≤ l by omega)]
    apply congrArg E; apply Fin.ext; dsimp; omega

private theorem ds1321_even_linked_double_star_mixed_support_upper_aux_two_block_spine {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (l j n m : ℕ) (hl : 1 ≤ l) (hj : 1 ≤ j) (hm : 1 ≤ m) (r : V) (A W D B F : Finset V)
    (hrA : r ∉ A) (hrW : r ∉ W) (hAW : Disjoint A W) (hA : n+1 ≤ A.card) (hr : ∀ a ∈ A, G.Adj r a)
    (hDW : D ⊆ W) (hDc : (1+l+j)+2*m-1 ≤ D.card) (hBD : B ⊆ D) (hBc : l+1 ≤ B.card)
    (hFD : F ⊆ D) (hFc : m ≤ F.card) (hFB : Disjoint F B) (hFa : ∀ v ∈ F, ∃ a ∈ A, G.Adj v a)
    (x : V) (L : Fin l ↪ V) (E : Fin j ↪ V) (hx : x ∈ W \ D)
    (hL : ∀ i, L i ∈ W \ D) (hE : ∀ i, E i ∈ W \ D)
    (hxL : ∀ i, x ≠ L i) (hxE : ∀ i, x ≠ E i) (hLE : ∀ i q, L i ≠ E q)
    (hLC : ∀ i, ∀ b ∈ B, G.Adj (L i) b)
    (hmx : (D.filter (fun v => ¬G.Adj x v)).card ≤ m-1)
    (hmE : ∀ i, (D.filter (fun v => ¬G.Adj (E i) v)).card ≤ m-1)
    (c d : V) (hcb : c ∈ B) (hdb : d ∈ B) (hcd : c ≠ d) (hxc : G.Adj x c) (hyd : G.Adj (E ⟨0,by omega⟩) d) :
    (even_linked_double_star ((1+l+j)+1) n m).IsContained G := by
  classical
  let k := 1+l+j
  obtain ⟨X,hX0,hXL,hXE⟩ := ds1321_two_block_spine_three_order x L E hxL hxE hLE
  have hXcases (i : Fin k) : X i=x ∨ (∃ a, X i=L a) ∨ ∃ a, X i=E a := by
    by_cases h : i.val=0
    · exact Or.inl ((congrArg X (Fin.ext h)).trans hX0)
    by_cases h' : i.val ≤ l
    · exact Or.inr (Or.inl ⟨⟨i.val-1,by omega⟩,(congrArg X (Fin.ext (by dsimp; omega))).trans (hXL _)⟩)
    · exact Or.inr (Or.inr ⟨⟨i.val-(l+1),by dsimp [k] at *; omega⟩,(congrArg X (Fin.ext (by dsimp; omega))).trans (hXE _)⟩)
  have hX (i) : X i ∈ W \ D := (hXcases i).elim (fun h => h ▸ hx)
    (fun h => h.elim (fun ⟨i,h⟩ => h ▸ hL i) (fun ⟨i,h⟩ => h ▸ hE i))
  have hf : ∃ f ∈ F, G.Adj x f := by
    by_contra! hh
    have h := Finset.card_le_card (show F ⊆ D.filter (fun v => ¬G.Adj x v) from
      fun v hv => Finset.mem_filter.mpr ⟨hFD hv,hh v hv⟩)
    omega
  obtain ⟨f,hf,hxf⟩ := hf
  obtain ⟨a,ha,hfa⟩ := hFa f hf
  have sub : ({c,d} : Finset V) ⊆ B := by intro v hv; simp only [Finset.mem_insert,Finset.mem_singleton] at hv; rcases hv with rfl|rfl <;> assumption
  obtain ⟨Q,hcdQ,hQB,hQc⟩ := Finset.exists_subsuperset_card_eq sub (le_trans Finset.card_le_two (by omega : 2 ≤ l+1)) hBc
  have hQQ : Fintype.card ↥Q=l+1 := by simpa using hQc
  obtain ⟨q,hq0,hql⟩ := ds1321_two_block_spine_initial_order hQQ (⟨0,by omega⟩ : Fin (l+1)) ⟨l,by omega⟩
    (fun h => by have hh := congrArg Fin.val h; dsimp at hh; omega)
    (⟨c,hcdQ (by simp)⟩ : ↥Q) ⟨d,hcdQ (by simp)⟩ (fun h => hcd (congrArg Subtype.val h))
  let T := q.toEmbedding.trans (Function.Embedding.subtype _)
  have hT (i) : T i ∈ Q := (q i).property
  have hT0 : T ⟨0,by omega⟩=c := congrArg Subtype.val hq0
  have hTl : T ⟨l,by omega⟩=d := congrArg Subtype.val hql
  let N (i : Fin j) := D.filter (G.Adj (E i))
  have hN (i) : D.card ≤ (N i).card+(m-1) := by
    have h1 := Finset.card_filter_add_card_filter_not (s := D) (p := G.Adj (E i)); have h2 := hmE i
    dsimp [N]; omega
  let K (i : Fin (j-1)) := (N ⟨i.val,by omega⟩ ∩ N ⟨i.val+1,by omega⟩) \ insert f Q
  obtain ⟨T',hT'⟩ := ds1321_two_block_spine_greedy K (by
    intro i
    let a : Fin j := ⟨i.val,by omega⟩
    let b : Fin j := ⟨i.val+1,by omega⟩
    have h1 := hN a; have h2 := hN b
    have h3 := Finset.card_inter_add_card_union (N a) (N b)
    have h4 := Finset.card_le_card (Finset.union_subset (Finset.filter_subset (G.Adj (E a)) D) (Finset.filter_subset (G.Adj (E b)) D))
    change (N a ∪ N b).card ≤ D.card at h4
    have h5 := Finset.le_card_sdiff (insert f Q) (N a ∩ N b)
    have h6 := Finset.card_insert_le f Q
    change i.val < ((N a ∩ N b) \ insert f Q).card
    omega)
  have htf (i) : f ≠ T i := fun h => Finset.disjoint_left.mp hFB hf (h ▸ hQB (hT i))
  have htf' (i) : f ≠ T' i := fun h => (Finset.mem_sdiff.mp (hT' i)).2 (Finset.mem_insert.mpr (Or.inl h.symm))
  have htt (i z) : T i ≠ T' z := fun h => (Finset.mem_sdiff.mp (hT' z)).2 (Finset.mem_insert_of_mem (h ▸ hT i))
  obtain ⟨Y0,hY00,hY0T,hY0T'⟩ := ds1321_two_block_spine_three_order f T T' htf htf' htt
  have heql : k=1+(l+1)+(j-1) := by dsimp [k]; omega
  let Y := (Fin.castOrderIso heql).toEquiv.toEmbedding.trans Y0
  have hYf : Y ⟨0,by dsimp [k]; omega⟩=f := hY00
  have hYT (i : Fin (l+1)) : Y ⟨i.val+1,by dsimp [k]; omega⟩=T i := hY0T i
  have hYT' (i : Fin (j-1)) : Y ⟨(l+1)+1+i.val,by dsimp [k]; omega⟩=T' i := hY0T' i
  have hYcase (i : Fin k) : Y i=f ∨ (∃ a, Y i=T a) ∨ ∃ a, Y i=T' a := by
    by_cases h : i.val=0
    · exact Or.inl ((congrArg Y (Fin.ext h)).trans hYf)
    by_cases h' : i.val ≤ l+1
    · exact Or.inr (Or.inl ⟨⟨i.val-1,by omega⟩,(congrArg Y (Fin.ext (by dsimp; omega))).trans (hYT _)⟩)
    · exact Or.inr (Or.inr ⟨⟨i.val-(l+2),by dsimp [k] at *; omega⟩,(congrArg Y (Fin.ext (by dsimp; omega))).trans (hYT' _)⟩)
  have hY (i) : Y i ∈ D := (hYcase i).elim (fun h => h ▸ hFD hf)
    (fun h => h.elim (fun ⟨i,h⟩ => h ▸ hBD (hQB (hT i)))
      (fun ⟨i,h⟩ => h ▸ (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hT' i)).1).1).1))
  have typesX (i : Fin k) (h : 1 ≤ i.val) (h' : i.val ≤ l) : X i=L ⟨i.val-1,by omega⟩ :=
    (congrArg X (Fin.ext (by dsimp; omega))).trans (hXL _)
  have endX (i : Fin k) (h : l < i.val) : X i=E ⟨i.val-(l+1),by dsimp [k] at *; omega⟩ :=
    (congrArg X (Fin.ext (by dsimp; omega))).trans (hXE _)
  have typesY (i : Fin k) (h : 1 ≤ i.val) (h' : i.val ≤ l+1) : Y i=T ⟨i.val-1,by omega⟩ :=
    (congrArg Y (Fin.ext (by dsimp; omega))).trans (hYT _)
  have endY (i : Fin k) (h : l+1 < i.val) : Y i=T' ⟨i.val-(l+2),by dsimp [k] at *; omega⟩ :=
    (congrArg Y (Fin.ext (by dsimp; omega))).trans (hYT' _)
  have same (i : Fin k) : G.Adj (Y i) (X i) := by
    rcases (show i.val=0 ∨ (1 ≤ i.val ∧ i.val ≤ l) ∨ i.val=l+1 ∨ l+1 < i.val by omega) with h|⟨h,g⟩|h|h
    · have eq : i=⟨0,by dsimp [k]; omega⟩ := Fin.ext h
      rw [eq,hX0,hYf]; exact hxf.symm
    · rw [typesX i h g,typesY i h (by omega)]; exact (hLC _ _ (hQB (hT _))).symm
    · rw [typesY i (by omega) (by omega),endX i (by omega)]
      have ht : i.val-1=l := by omega
      have he : i.val-(l+1)=0 := by omega
      simpa only [ht,he,hTl] using hyd.symm
    · rw [endY i h,endX i (by omega)]
      let q : Fin (j-1) := ⟨i.val-(l+2),by dsimp [k] at *; omega⟩
      have hh := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hT' q)).1).2).2
      have eq : (⟨i.val-(l+1),by dsimp [k] at *; omega⟩ : Fin j) = ⟨q.val+1,by omega⟩ := Fin.ext (by dsimp [q]; omega)
      rw [eq]; exact hh.symm
  have next (i z : Fin k) (hi : i.val+1=z.val) : G.Adj (X i) (Y z) := by
    by_cases h : i.val=0
    · have eq : i=⟨0,by dsimp [k]; omega⟩ := Fin.ext h
      have eq' : z=⟨(⟨0,by omega⟩ : Fin (l+1)).val+1,by dsimp [k]; omega⟩ := Fin.ext (by dsimp; omega)
      rw [eq,eq',hX0,hYT,hT0]; exact hxc
    by_cases h' : i.val ≤ l
    · rw [typesX i (by omega) h',typesY z (by omega) (by omega)]
      exact hLC _ _ (hQB (hT _))
    · rw [endX i (by omega),endY z (by omega)]
      let q : Fin (j-1) := ⟨z.val-(l+2),by dsimp [k] at *; omega⟩
      have hh := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hT' q)).1).1).2
      have eq : (⟨i.val-(l+1),by dsimp [k] at *; omega⟩ : Fin j) = ⟨q.val,by omega⟩ := Fin.ext (by dsimp [q]; omega)
      rw [eq]; exact hh
  obtain ⟨P,hP,hpath,h1,h2⟩ := ds1321_two_block_spine_open_alternating G k (by dsimp [k]; omega) X Y
    (fun i z h => (Finset.mem_sdiff.mp (hX z)).2 (h ▸ hY i)) same next
  have hPW (i) : P i ∈ W := (hP i).elim (fun ⟨i,h⟩ => h ▸ hDW (hY i)) (fun ⟨i,h⟩ => h ▸ (Finset.mem_sdiff.mp (hX i)).1)
  apply ds1321_two_block_spine_attach G k n m (by dsimp [k]; omega) A W r a hrA hrW ha hAW hA hr P hPW hpath
    (by rw [h1,hYf]; exact hfa.symm) (D \ Finset.univ.map Y) (Finset.sdiff_subset.trans hDW)
  · intro i hi
    rcases hP i with ⟨q,h⟩|⟨q,h⟩
    · exact (Finset.mem_sdiff.mp hi).2 (h ▸ Finset.mem_map.mpr ⟨q,Finset.mem_univ _,rfl⟩)
    · exact (Finset.mem_sdiff.mp (hX q)).2 (h ▸ (Finset.mem_sdiff.mp hi).1)
  · rw [h2,endX _ (by dsimp [k]; omega)]
    let z : Fin j := ⟨(k-1)-(l+1),by dsimp [k]; omega⟩
    have eq : (D \ Finset.univ.map Y).filter (G.Adj (E z)) = N z \ Finset.univ.map Y := by
      ext w; simp only [N,Finset.mem_filter,Finset.mem_sdiff]; tauto
    rw [eq]
    have h := Finset.le_card_sdiff (Finset.univ.map Y) (N z)
    simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin] at h
    have h' := hN z
    dsimp [k] at h; omega

open SimpleGraph Classical Fin.NatCast
open scoped BigOperators
private theorem ds1321_two_block_cycle_upper_copy_of_arrays {V : Type*} {G : SimpleGraph V} {p n m : ℕ}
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

private theorem ds1321_two_block_cycle_upper_embed_fin {V : Type*} (S : Finset V) (k : ℕ) (h : k ≤ S.card) :
    ∃ f : Fin k ↪ V, ∀ i, f i ∈ S := by
  classical
  have he : Nonempty (Fin k ↪ ↥S) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  obtain ⟨e⟩ := he
  exact ⟨e.trans (Function.Embedding.subtype _),fun i => (e i).property⟩

private theorem ds1321_two_block_cycle_upper_sum_inj {α β γ : Type*} {f : α → γ} {g : β → γ}
    (hf : Function.Injective f) (hg : Function.Injective g) (h : ∀ i j, f i ≠ g j) :
    Function.Injective (Sum.elim f g) := by
  rintro (x|x) (y|y) he
  · exact congrArg Sum.inl (hf he)
  · exact (h x y he).elim
  · exact (h y x he.symm).elim
  · exact congrArg Sum.inr (hg he)

private theorem ds1321_two_block_cycle_upper_attach {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k n m : ℕ) (hk : 2 ≤ k)
    (A W : Finset V) (r a : V) (hrA : r ∉ A) (hrW : r ∉ W) (ha : a ∈ A) (hAW : Disjoint A W)
    (hcard : n+1 ≤ A.card) (hr : ∀ z ∈ A, G.Adj r z)
    (P : Fin (2*k) ↪ V) (hP : ∀ i, P i ∈ W)
    (hpath : ∀ i j : Fin (2*k), i.val+1=j.val → G.Adj (P i) (P j))
    (haP : G.Adj a (P ⟨0,by omega⟩)) (D : Finset V) (hDW : D ⊆ W)
    (hD : ∀ i, P i ∉ D) (hd : m ≤ (D.filter (G.Adj (P ⟨2*k-1,by omega⟩))).card) :
    (even_linked_double_star (k+1) n m).IsContained G := by
  classical
  obtain ⟨L,hL⟩ := ds1321_two_block_cycle_upper_embed_fin (A.erase a) n (by rw [Finset.card_erase_of_mem ha]; omega)
  obtain ⟨R,hR⟩ := ds1321_two_block_cycle_upper_embed_fin (D.filter (G.Adj (P ⟨2*k-1,by omega⟩))) m hd
  let F (i : Fin (2*(k+1))) := if h : i.val < 2 then (if i.val=0 then r else a) else P ⟨i.val-2,by omega⟩
  have hAW' (x y) (hx : x ∈ A) (hy : y ∈ W) : x ≠ y := fun he => Finset.disjoint_left.mp hAW hx (he ▸ hy)
  have hR' (i) : R i ∈ D := (Finset.mem_filter.mp (hR i)).1
  have hL' (i) : L i ∈ A := (Finset.mem_erase.mp (hL i)).2
  have hrn (v) (h : v ∈ W) : r ≠ v := fun he => hrW (he ▸ h)
  have hra : r ≠ a := fun he => hrA (he ▸ ha)
  have hDis (i j) : P i ≠ R j := fun he => hD i (he ▸ hR' j)
  have hF0 (i : Fin (2*(k+1))) (h : i.val=0) : F i=r := by simp only [F,dif_pos (show i.val < 2 by omega),if_pos h]
  have hF1 (i : Fin (2*(k+1))) (h : i.val=1) : F i=a := by simp only [F,dif_pos (show i.val < 2 by omega),if_neg (show i.val ≠ 0 by omega)]
  have hF2 (i : Fin (2*(k+1))) (h : 2 ≤ i.val) : F i=P ⟨i.val-2,by omega⟩ := by
    simp only [F,dif_neg (show ¬i.val < 2 by omega)]
  apply ds1321_two_block_cycle_upper_copy_of_arrays F L R
  · apply ds1321_two_block_cycle_upper_sum_inj
    · intro i j he
      rcases (show i.val=0 ∨ i.val=1 ∨ 2 ≤ i.val by omega) with h|h|h <;>
        rcases (show j.val=0 ∨ j.val=1 ∨ 2 ≤ j.val by omega) with h'|h'|h'
      all_goals first | rw [hF0 i h] at he | rw [hF1 i h] at he | rw [hF2 i h] at he
      all_goals first | rw [hF0 j h'] at he | rw [hF1 j h'] at he | rw [hF2 j h'] at he
      all_goals first
        | exact (hra he).elim | exact (hra he.symm).elim
        | exact (hrn _ (hP _) he).elim | exact (hrn _ (hP _) he.symm).elim
        | exact (hAW' _ _ ha (hP _) he).elim | exact (hAW' _ _ ha (hP _) he.symm).elim
        | have hh := congrArg Fin.val (P.injective he); apply Fin.ext; dsimp at hh; omega
        | apply Fin.ext; omega
    · exact ds1321_two_block_cycle_upper_sum_inj L.injective R.injective (fun i j => hAW' _ _ (hL' i) (hDW (hR' j)))
    · rintro i (j|j) he
      · change F i=L j at he
        dsimp [F] at he; split at he
        · split at he
          · exact hrA (he ▸ hL' j)
          · exact (Finset.mem_erase.mp (hL j)).1 he.symm
        · exact hAW' _ _ (hL' j) (hP _) he.symm
      · change F i=R j at he
        dsimp [F] at he; split at he
        · split at he
          · exact hrn _ (hDW (hR' j)) he
          · exact hAW' _ _ ha (hDW (hR' j)) he
        · exact hDis _ _ he
  · intro i j hij
    rcases (show i.val=0 ∨ i.val=1 ∨ 2 ≤ i.val by omega) with h|h|h
    · rw [hF0 i h,hF1 j (by omega)]; exact hr _ ha
    · rw [hF1 i h,hF2 j (by omega)]
      have hj : j.val-2=0 := by omega
      simpa only [hj] using haP
    · rw [hF2 i h,hF2 j (by omega)]
      apply hpath; dsimp; omega
  · intro i hi j; rw [hF0 i hi]; exact hr _ (hL' j)
  · intro i hi j
    have hidx : i.val-2=2*k-1 := by omega
    rw [hF2 i (by omega)]; simpa only [hidx] using (Finset.mem_filter.mp (hR j)).2

private theorem ds1321_two_block_cycle_upper_twostep_large {k : ℕ} (hk : 0 < k) (S : Finset (Fin (2*k)))
    (hS : S.Nonempty) (hrot : ∀ i ∈ S, finRotate _ (finRotate _ i) ∈ S) : k ≤ S.card := by
  classical
  letI : NeZero (2*k) := ⟨by omega⟩
  obtain ⟨u,hu⟩ := hS
  have walk (t : ℕ) : u+((2*t : ℕ) : Fin (2*k)) ∈ S := by
    induction t with
    | zero => simpa using hu
    | succ t ih =>
      have hh := hrot _ ih
      rw [finRotate_apply,finRotate_apply] at hh
      rw [Nat.mul_succ, Nat.cast_add]
      simpa only [Nat.cast_ofNat, add_assoc, one_add_one_eq_two] using hh
  let e : Fin k ↪ Fin (2*k) := ⟨fun i => u+(⟨2*i.val,by omega⟩ : Fin (2*k)),by
    intro a b h
    change u+(⟨2*a.val,by omega⟩ : Fin (2*k))=u+⟨2*b.val,by omega⟩ at h
    have eq : (⟨2*a.val,by omega⟩ : Fin (2*k))=⟨2*b.val,by omega⟩ := add_left_cancel h
    have z := congrArg Fin.val eq; apply Fin.ext; change 2*a.val=2*b.val at z; omega⟩
  have sub : Finset.univ.map e ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    have he : ((2*i.val : ℕ) : Fin (2*k))=⟨2*i.val,by omega⟩ := by
      apply Fin.ext; rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
    change u+(⟨2*i.val,by omega⟩ : Fin (2*k)) ∈ S
    rw [← he]; exact walk i.val
  simpa using Finset.card_le_card sub

private theorem ds1321_two_block_cycle_upper_boundary_gain {k : ℕ} (hk : 0 < k) (I T : Finset (Fin (2*k))) (hI : I.Nonempty)
    (ht : T.card < k) (hp : ∀ i ∈ I, (finRotate _).symm i ∈ T) (hs : ∀ i ∈ I, finRotate _ i ∈ T) :
    I.card < T.card := by
  let R := finRotate (2*k)
  have h1 : I.map R.toEmbedding ⊆ T := by
    intro i hi; obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi; exact hs j hj
  have h2 : I.map R.symm.toEmbedding ⊆ T := by
    intro i hi; obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi; exact hp j hj
  by_contra! hc
  have he : T=I.map R.symm.toEmbedding := (Finset.eq_of_subset_of_card_le h2 (by simpa using hc)).symm
  have hi := ds1321_two_block_cycle_upper_twostep_large hk I hI (by
    intro i hi
    have hm := hs i hi
    rw [he] at hm
    obtain ⟨a,ha,h⟩ := Finset.mem_map.mp hm
    have heq : a=R (R i) := (R.apply_symm_apply a).symm.trans (congrArg R h)
    exact heq ▸ ha)
  have h := Finset.card_le_card h1; simp only [Finset.card_map] at h; omega

private theorem ds1321_two_block_cycle_upper_rot_val {N : ℕ} (hN : 1 < N) (i : Fin N) :
    (finRotate N i).val = if i.val+1 < N then i.val+1 else 0 := by
  cases N with
  | zero => exact i.elim0
  | succ q =>
    rw [coe_finRotate]; split <;> rename_i h
    · subst i; simp
    · have hi := Fin.val_lt_last h
      rw [if_pos (by omega)]

private theorem ds1321_two_block_cycle_upper_long_arc {V : Type*} (G : SimpleGraph V) (N : ℕ) (hN : 1 < N)
    (Z : Fin N ↪ V) (hZ : ∀ i, G.Adj (Z i) (Z (finRotate N i))) (q : Fin N) :
    ∃ P : Fin N ↪ V, (∀ i, ∃ j, P i=Z j) ∧ (∀ i j, i.val+1=j.val → G.Adj (P i) (P j)) ∧
      P ⟨0,by omega⟩ = Z (finRotate N q) ∧ P ⟨N-1,by omega⟩ = Z q := by
  letI : NeZero N := ⟨by omega⟩
  let u := finRotate N q
  let f : Fin N ↪ V := ⟨fun i => Z (u+i),fun _ _ he => add_left_cancel (Z.injective he)⟩
  have hv (i j : Fin N) (hij : i.val+1=j.val) : finRotate N (u+i)=u+j := by
    have he : i+1=j := Fin.ext (by rw [Fin.val_add_one_of_lt' (by omega)]; exact hij)
    rw [finRotate_apply,←he,add_assoc]
  refine ⟨f,fun i => ⟨_,rfl⟩,fun i j hij => ?_,?_,?_⟩
  · change G.Adj (Z (u+i)) (Z (u+j)); rw [←hv i j hij]; exact hZ _
  · change Z (u+0)=_; simp [u]
  · let l : Fin N := ⟨N-1,by omega⟩
    have hl : l+1=0 := by
      apply Fin.ext; rw [←finRotate_apply,ds1321_two_block_cycle_upper_rot_val hN]; dsimp [l]; split <;> omega
    change Z (u+l)=Z q
    congr 1
    calc
      u+l = q+(l+1) := by dsimp [u]; rw [finRotate_apply]; abel
      _ = q := by rw [hl,add_zero]

private theorem ds1321_two_block_cycle_upper_cycle_endpoint_caps {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k n m : ℕ) (hk : 2 ≤ k) (b : V) (A W : Finset V)
    (hbA : b ∉ A) (hbW : b ∉ W) (hAW : Disjoint A W) (hA : n+1 ≤ A.card) (hb : ∀ a ∈ A, G.Adj b a)
    (Z : Fin (2*k) ↪ V) (hZ : Finset.univ.map Z ⊆ W) (hc : ∀ i, G.Adj (Z i) (Z (finRotate _ i)))
    (hav : ¬(even_linked_double_star (k+1) n m).IsContained G) (i : Fin (2*k)) (hi : ∃ a ∈ A, G.Adj (Z i) a) :
    let D := W \ Finset.univ.map Z
    (D.filter (G.Adj (Z ((finRotate _).symm i)))).card < m ∧
      (D.filter (G.Adj (Z (finRotate _ i)))).card < m := by
  classical
  let C := Finset.univ.map Z
  let D := W \ C
  obtain ⟨a,ha,hia⟩ := hi
  have cap (P : Fin (2*k) ↪ V) (hp : ∀ z, ∃ j, P z=Z j)
      (hed : ∀ u v : Fin (2*k), u.val+1=v.val → G.Adj (P u) (P v)) (h0 : P ⟨0,by omega⟩=Z i) :
      (D.filter (G.Adj (P ⟨2*k-1,by omega⟩))).card < m := by
    have hPC z : P z ∈ C := by obtain ⟨j,hj⟩ := hp z; rw [hj]; exact Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩
    by_contra! hh
    exact hav (ds1321_two_block_cycle_upper_attach G k n m hk A W b a hbA hbW ha hAW hA hb P (fun z => hZ (hPC z)) hed
      (h0 ▸ hia.symm) D Finset.sdiff_subset (fun z h => (Finset.mem_sdiff.mp h).2 (hPC z)) hh)
  constructor
  · obtain ⟨P,hp,he,h0,h1⟩ := ds1321_two_block_cycle_upper_long_arc G (2*k) (by omega) Z hc ((finRotate _).symm i)
    have h := cap P hp he (by rw [h0,Equiv.apply_symm_apply])
    rwa [h1] at h
  · obtain ⟨P,hp,he,h0,h1⟩ := ds1321_two_block_cycle_upper_long_arc G (2*k) (by omega) Z hc i
    let Q : Fin (2*k) ↪ V := ⟨fun z => P z.rev,fun _ _ h => Fin.rev_injective (P.injective h)⟩
    have eq0 : (⟨0,by omega⟩ : Fin (2*k)).rev=⟨2*k-1,by omega⟩ := Fin.ext (by simp only [Fin.val_rev,Fin.val_mk] <;> omega)
    have eq1 : (⟨2*k-1,by omega⟩ : Fin (2*k)).rev=⟨0,by omega⟩ := Fin.ext (by simp only [Fin.val_rev,Fin.val_mk] <;> omega)
    have h := cap Q (fun z => hp z.rev) (fun u v heq => (he v.rev u.rev (by simp only [Fin.val_rev]; omega)).symm)
      (by change P _=Z i; rw [eq0,h1])
    change (D.filter (G.Adj (P _))).card < m at h
    rwa [eq1,h0] at h

private theorem ds1321_two_block_cycle_upper_distinct_bridges {I V : Type*} [DecidableEq I] [DecidableEq V]
    (S : Finset I) (B : Finset V) (hS : 1 < S.card) (hB : 1 < B.card) (red : I → V → Prop)
    (each : ∀ i ∈ S, ∃ w ∈ B, red i w) (avoid : ¬ ∃ w ∈ B, ∀ i ∈ S, ¬red i w) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∃ c ∈ B, ∃ d ∈ B, c ≠ d ∧ red x c ∧ red y d := by
  classical
  by_contra bad
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp hS
  obtain ⟨c,hc,huc⟩ := each u hu
  obtain ⟨d,hd,hvd⟩ := each v hv
  have unique (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hxy : x ≠ y) (a) (ha : a ∈ B) (b) (hb : b ∈ B)
      (hxa : red x a) (hyb : red y b) : a=b := by
    by_contra hh; exact bad ⟨x,hx,y,hy,hxy,a,ha,b,hb,hh,hxa,hyb⟩
  have hcd := unique u hu v hv huv c hc d hd huc hvd
  subst d
  obtain ⟨b,hb,hbc⟩ : ∃ b ∈ B, b ≠ c := by
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (B.erase c).card by rw [Finset.card_erase_of_mem hc]; omega)
    exact ⟨b,(Finset.mem_erase.mp hb).2,(Finset.mem_erase.mp hb).1⟩
  apply avoid
  refine ⟨b,hb,?_⟩
  intro x hx hxb
  by_cases he : x=u
  · subst x; exact hbc (unique u hu v hv huv b hb c hc hxb hvd)
  · exact hbc (unique x hx u hu he b hb c hc hxb huc)

private theorem ds1321_two_block_cycle_upper_initial_order {V : Type*} [Fintype V] {N : ℕ} (hN : Fintype.card V=N)
    (a b : Fin N) (hab : a ≠ b) (x y : V) (hxy : x ≠ y) :
    ∃ P : Fin N ≃ V, P a=x ∧ P b=y := by
  classical
  let e := (Fintype.equivFinOfCardEq hN).symm
  let Q := e.trans (Equiv.swap (e a) x)
  have ha : Q a=x := by simp [Q]
  have hne : x ≠ Q b := fun h => hab (Q.injective (ha.trans h))
  refine ⟨Q.trans (Equiv.swap (Q b) y),?_,by simp⟩
  simpa only [Equiv.trans_apply,ha] using Equiv.swap_apply_of_ne_of_ne hne hxy

private theorem ds1321_two_block_cycle_upper_pivot_cap {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k n m : ℕ) (hk : 2 ≤ k)
    (r : V) (A W : Finset V) (hrA : r ∉ A) (hrW : r ∉ W) (hAW : Disjoint A W)
    (hA : n+1 ≤ A.card) (hr : ∀ a ∈ A, G.Adj r a)
    (Z : Fin (2*k) ↪ V) (hZ : Finset.univ.map Z ⊆ W)
    (hcycle : ∀ i, G.Adj (Z i) (Z (finRotate _ i)))
    (t : Fin (2*k)) (w : V) (hw : w ∈ W) (hwZ : w ∉ Finset.univ.map Z)
    (ha : ∃ a ∈ A, G.Adj w a) (hwt : G.Adj w (Z t))
    (havoid : ¬(even_linked_double_star (k+1) n m).IsContained G) :
    ((W \ Finset.univ.map Z).filter (G.Adj (Z (finRotate _ (finRotate _ t))))).card < m := by
  classical
  letI : NeZero (2*k) := ⟨by omega⟩
  let o := finRotate (2*k) t
  let s := finRotate (2*k) o
  have hZm (i) : Z i ∈ Finset.univ.map Z := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hZn (i) : Z i ≠ w := fun he => hwZ (he ▸ hZm i)
  let F (i : Fin (2*k)) := if i=0 then w else Z (o-i)
  let P : Fin (2*k) ↪ V := ⟨F,by
    intro i j he
    by_cases hi : i=0 <;> by_cases hj : j=0
    · exact hi.trans hj.symm
    · exact (hZn _ (by simpa [F,hi,hj] using he.symm)).elim
    · exact (hZn _ (by simpa [F,hi,hj] using he)).elim
    · apply sub_right_inj.mp
      exact Z.injective (by simpa only [F,if_neg hi,if_neg hj] using he)⟩
  have hP (i) : P i ∈ W := by
    change F i ∈ W
    by_cases hi : i=0
    · simpa only [F,if_pos hi] using hw
    · simp only [F,if_neg hi]; exact hZ (hZm _)
  have hpath (i j : Fin (2*k)) (hij : i.val+1=j.val) : G.Adj (P i) (P j) := by
    have hj : j ≠ 0 := by intro h; subst j; simp at hij
    have he : i+1=j := Fin.ext (by rw [Fin.val_add_one_of_lt' (by omega)]; exact hij)
    change G.Adj (F i) (F j)
    by_cases hi : i=0
    · have hj1 : j=1 := by rw [←he,hi,zero_add]
      have ht : o-j=t := by rw [hj1]; dsimp [o]; rw [finRotate_apply,add_sub_cancel_right]
      simpa only [F,if_pos hi,if_neg hj,ht] using hwt
    · have ht : finRotate (2*k) (o-j)=o-i := by rw [finRotate_apply,←he]; abel
      simp only [F,if_neg hi,if_neg hj]; exact (ht ▸ hcycle (o-j)).symm
  let l : Fin (2*k) := ⟨2*k-1,by omega⟩
  have hl : l ≠ 0 := by intro he; have hh := congrArg Fin.val he; dsimp [l] at hh; omega
  have hl1 : l+1=0 := by
    apply Fin.ext; rw [←finRotate_apply,ds1321_two_block_cycle_upper_rot_val (by omega : 1 < 2*k)]; dsimp [l]; split <;> omega
  have hlast : P l=Z s := by
    change F l=Z s
    rw [show F l=Z (o-l) by simp only [F,if_neg hl]]
    congr 1; dsimp [s]; rw [finRotate_apply,sub_eq_iff_eq_add]
    calc
      o = o+(l+1) := by rw [hl1,add_zero]
      _ = o+1+l := by abel
  by_contra! hd
  obtain ⟨a,ha,hwa⟩ := ha
  let D := (W \ Finset.univ.map Z).filter (G.Adj (Z s))
  let E := D.erase w
  have hED : E ⊆ D := Finset.erase_subset _ _
  have hEC : ∀ v ∈ E, v ∉ Finset.univ.map Z := fun _ hv => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hED hv)).1).2
  have ho : Z o ∉ E := fun h => hEC _ h (hZm _)
  have hleaf (v) (hv : v ∈ insert (Z o) E) : G.Adj (Z s) v := by
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact (hcycle o).symm
    · exact (Finset.mem_filter.mp (hED hv)).2
  apply havoid
  apply ds1321_two_block_cycle_upper_attach G k n m hk A W r a hrA hrW ha hAW hA hr P hP hpath
    (by change G.Adj a (F 0); simpa [F] using hwa.symm) (insert (Z o) E)
  · intro v hv; rcases Finset.mem_insert.mp hv with rfl|hv
    · exact hZ (hZm _)
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hED hv)).1).1
  · intro i hi
    by_cases h : i=0
    · have hh : P i=w := by change F i=w; simp [F,h]
      rw [hh] at hi
      rcases Finset.mem_insert.mp hi with hh|hh
      · exact hZn _ hh.symm
      · exact (Finset.mem_erase.mp hh).1 rfl
    · have hh : P i=Z (o-i) := by change F i=_; simp [F,h]
      rw [hh] at hi
      rcases Finset.mem_insert.mp hi with hh|hh
      · have he := Z.injective hh
        have hi' : o-i=o-0 := by simpa using he
        exact h (sub_right_inj.mp hi')
      · exact hEC _ hh (hZm _)
  · change m ≤ ((insert (Z o) E).filter (G.Adj (P l))).card
    rw [hlast,Finset.filter_true_of_mem hleaf,Finset.card_insert_of_notMem ho]
    have hD : m ≤ D.card := hd
    by_cases hw' : w ∈ D
    · dsimp [E]; rw [Finset.card_erase_of_mem hw']; omega
    · simpa [E,Finset.erase_eq_of_notMem hw'] using (by omega : m ≤ D.card+1)

private theorem ds1321_two_block_cycle_upper_reserve_obstruction {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k n m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) (r : V) (A W E D F : Finset V)
    (hrA : r ∉ A) (hrW : r ∉ W) (hAW : Disjoint A W) (hA : n+1 ≤ A.card)
    (hr : ∀ a ∈ A, G.Adj r a) (hE : E ⊆ W) (hD : D ⊆ W) (hd : k+2*m-1 ≤ D.card)
    (hdis : Disjoint E D) (hF : F ⊆ D) (hFc : m ≤ F.card)
    (hFa : ∀ w ∈ F, ∃ a ∈ A, G.Adj w a)
    (hc : ∀ x ∈ E, (D.filter (fun v => ¬G.Adj x v)).card ≤ m-1)
    (hav : ¬(even_linked_double_star (k+1) n m).IsContained G) : E.card < k := by
  classical
  by_contra! hh
  obtain ⟨S,hSE,hSc⟩ := Finset.exists_subset_card_eq hh
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hv := even_linked_double_star_dense_neighbors_pure G k n m hk hm r A W S D hrA hrW hAW hA hr
    (hSE.trans hE) hD (hdis.mono_left hSE) hSc hd (fun y hy => hc y (hSE hy)) hav x hx
  have hsub : F ⊆ D.filter (fun v => ¬G.Adj x v) := by
    intro w hw
    obtain ⟨a,ha,hwa⟩ := hFa w hw
    exact Finset.mem_filter.mpr ⟨hF hw,fun h => hv w (hF hw) h a ha hwa⟩
  have h1 := Finset.card_le_card hsub
  have h2 := hc x (hSE hx)
  omega

private theorem ds1321_two_block_cycle_upper_sparse_flip {V : Type*} [DecidableEq V] (H J : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel J.Adj] (x : V)
    (D : Finset V) (hx : x ∉ D) (flip : ∀ z, x ≠ z → (¬J.Adj x z ↔ H.Adj x z)) (m : ℕ)
    (h : (D.filter (H.Adj x)).card < m) : (D.filter (fun v => ¬J.Adj x v)).card ≤ m-1 := by
  classical
  have he : D.filter (fun v => ¬J.Adj x v) = D.filter (H.Adj x) := by
    ext z
    by_cases hz : z ∈ D
    · have hn : x ≠ z := fun he => hx (he ▸ hz)
      simp [hz,flip z hn]
    · simp [hz]
  rw [he]; omega

private theorem ds1321_even_linked_double_star_mixed_support_upper_aux_two_block_cycle_upper {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k n m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (r b : V) (A W U B F : Finset V)
    (hrA : r ∉ A) (hrW : r ∉ W) (hbA : b ∉ A) (hbW : b ∉ W) (hAW : Disjoint A W)
    (hA : n+1 ≤ A.card) (hr : ∀ a ∈ A, G.Adj r a) (hb : ∀ a ∈ A, Gᶜ.Adj b a)
    (hW : 3*k+2*m-1 ≤ W.card) (hU : U ⊆ W) (hB : B=W \ U)
    (hUa : ∀ u ∈ U, ∀ a ∈ A, G.Adj u a) (hBa : ∀ v ∈ B, ∃ a ∈ A, Gᶜ.Adj v a)
    (hFW : F ⊆ W) (hFc : m ≤ F.card) (hFa : ∀ v ∈ F, ∃ a ∈ A, G.Adj v a)
    (hpriority : U ⊆ F ∨ F ⊆ U)
    (Z : Fin (2*k) ↪ V) (hZ : Finset.univ.map Z ⊆ W) (hzF : Disjoint (Finset.univ.map Z) F)
    (hsupply : k ≤ B.card) (hblueF : m ≤ (B \ Finset.univ.map Z).card)
    (hcyc : ∀ i, Gᶜ.Adj (Z i) (Z (finRotate _ i))) :
    (even_linked_double_star (k+1) n m).IsContained G ∨ (even_linked_double_star (k+1) n m).IsContained Gᶜ := by
  classical
  by_contra hab
  have hav := not_or.mp hab
  let C := Finset.univ.map Z
  change m ≤ (B \ C).card at hblueF
  let D := W \ C
  have hzm (i) : Z i ∈ C := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hCc : C.card=2*k := by simp [C]
  have hDc : k+2*m-1 ≤ D.card := by
    have he := Finset.le_card_sdiff C W
    dsimp only [D]; omega
  have hFD : F ⊆ D := fun _ h => Finset.mem_sdiff.mpr ⟨hFW h,fun hh => Finset.disjoint_left.mp hzF hh h⟩
  have hBd : B ⊆ W := hB ▸ Finset.sdiff_subset
  have hBU : Disjoint B U := by rw [hB]; exact Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2
  let T := Finset.univ.filter (fun i : Fin (2*k) => (D.filter (Gᶜ.Adj (Z i))).card < m)
  have hTc : T.card < k := by
    have hE : T.map Z ⊆ C := Finset.map_subset_map.mpr (Finset.subset_univ _)
    have he := ds1321_two_block_cycle_upper_reserve_obstruction G k n m hk (by omega) r A W (T.map Z) D F hrA hrW hAW hA hr
      (hE.trans hZ) Finset.sdiff_subset hDc (Finset.disjoint_sdiff.mono_left hE) hFD hFc hFa (by
        intro x hx
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
        exact ds1321_two_block_cycle_upper_sparse_flip Gᶜ G (Z i) D (fun h => (Finset.mem_sdiff.mp h).2 (hzm i))
          (fun z h => by simp [SimpleGraph.compl_adj,h]) m (Finset.mem_filter.mp hi).2) hav.1
    simpa using he
  let R := finRotate (2*k)
  have hBCc : (B∩C).card < k := by
    have sub : B∩C ⊆ T.map (R.toEmbedding.trans Z) := by
      intro w hw
      obtain ⟨hwB,hwC⟩ := Finset.mem_inter.mp hw
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hwC
      let j := R.symm i
      have hj : R j=i := R.apply_symm_apply i
      refine Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,show Z (R j)=Z i from congrArg Z hj⟩
      by_contra! hdeg
      obtain ⟨a,ha,hxa⟩ := hBa _ hwB
      obtain ⟨P,hP,hpath,hfirst,hlast⟩ := ds1321_two_block_cycle_upper_long_arc Gᶜ (2*k) (by omega) Z hcyc j
      have hPC (z) : P z ∈ C := by obtain ⟨i,hi⟩ := hP z; exact hi ▸ hzm i
      apply hav.2
      apply ds1321_two_block_cycle_upper_attach Gᶜ k n m hk A W b a hbA hbW ha hAW hA hb P (fun z => hZ (hPC z)) hpath
        (by rw [hfirst,show finRotate (2*k) j=i from hj]; exact hxa.symm) D Finset.sdiff_subset
        (fun z h => (Finset.mem_sdiff.mp h).2 (hPC z))
      rw [hlast]; exact hdeg
    have he := Finset.card_le_card sub
    simp only [Finset.card_map] at he
    omega
  let M := Finset.univ.filter (fun i : Fin (2*k) => ∃ w ∈ B \ C, Gᶜ.Adj w (Z i))
  have hshift : M.map (R.trans R).toEmbedding ⊆ T := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hq
    obtain ⟨w,hw,he⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨hwB,hwC⟩ := Finset.mem_sdiff.mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ds1321_two_block_cycle_upper_pivot_cap Gᶜ k n m hk b A W hbA hbW hAW hA hb
      Z hZ hcyc i w (hBd hwB) hwC (hBa w hwB) he hav.2⟩
  have hMc : M.card < k := by
    have he := Finset.card_le_card hshift
    simp only [Finset.card_map] at he
    omega
  let L := C \ M.map Z
  have hL : k+1 ≤ L.card := by
    have h := Finset.le_card_sdiff (M.map Z) C
    simp only [Finset.card_map] at h; dsimp only [L]; omega
  have hLC : L ⊆ C := Finset.sdiff_subset
  have hcut (x) (hx : x ∈ L) (w) (hw : w ∈ B \ C) : G.Adj w x := by
    obtain ⟨hxc,hxm⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hxc
    by_contra h
    exact hxm (Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,hw,
      fun he => (Finset.mem_sdiff.mp hw).2 (he ▸ hzm i),h⟩,rfl⟩)
  have hdiff : L \ U ⊆ B∩C := fun x hx => by
    obtain ⟨hxl,hxu⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_inter.mpr ⟨hB ▸ Finset.mem_sdiff.mpr ⟨hZ (hLC hxl),hxu⟩,hLC hxl⟩
  have htwo : 1 < (L∩U).card := by
    have h1 := Finset.card_le_card hdiff; have h2 := Finset.card_sdiff_add_card_inter L U
    omega
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp htwo
  obtain ⟨huL,huU⟩ := Finset.mem_inter.mp hu
  obtain ⟨hvL,hvU⟩ := Finset.mem_inter.mp hv
  have hUF : F ⊆ U := hpriority.elim (fun hh => False.elim (Finset.disjoint_left.mp hzF (hLC huL) (hh huU))) id
  by_cases hmany : k ≤ (B \ C).card
  · exact hab (even_linked_double_star_reserved_cycle_upper G k n m hk (by omega) r b A W U B F
      hrA hrW hbA hbW hAW hA hr hb hW hU hB hUa hBa hFW hFc hFa hpriority Z hZ hzF (Or.inr hmany) hcyc)
  let I := Finset.univ.filter (fun i => Z i ∈ B)
  have hiC : I.map Z=B∩C := by
    ext v; constructor
    · intro h; obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2,hzm i⟩
    · intro h; obtain ⟨hb,hc⟩ := Finset.mem_inter.mp h
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hc
      exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩,rfl⟩
  have hic : I.card=(B∩C).card := by rw [←hiC,Finset.card_map]
  have hsplus := Finset.card_sdiff_add_card_inter B C
  have hI : I.Nonempty := Finset.card_pos.mp (by omega)
  have hcaps (i) (hi : i ∈ I) := ds1321_two_block_cycle_upper_cycle_endpoint_caps Gᶜ k n m hk b A W hbA hbW hAW hA hb
    Z hZ hcyc hav.2 i (hBa _ (Finset.mem_filter.mp hi).2)
  have gain := ds1321_two_block_cycle_upper_boundary_gain (by omega : 0 < k) I T hI hTc
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hcaps i hi).1⟩)
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hcaps i hi).2⟩)
  have ht2 : 1 < T.card := by have hz := Finset.card_pos.mpr hI; omega
  have hBT : k+1 ≤ (B \ C).card+T.card := by omega
  have bad (i) (hi : i ∈ T) : (D.filter (fun v => ¬G.Adj (Z i) v)).card ≤ m-1 :=
    ds1321_two_block_cycle_upper_sparse_flip Gᶜ G (Z i) D (fun h => (Finset.mem_sdiff.mp h).2 (hzm i))
      (fun z h => by simp [SimpleGraph.compl_adj,h]) m (Finset.mem_filter.mp hi).2
  have hBD : B \ C ⊆ D := fun _ h => Finset.mem_sdiff.mpr ⟨hBd (Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2⟩
  have each (i) (hi : i ∈ T) : ∃ w ∈ B \ C, G.Adj (Z i) w := by
    by_contra! no
    have hh := Finset.card_le_card (show B \ C ⊆ D.filter (fun v => ¬G.Adj (Z i) v) from
      fun w hw => Finset.mem_filter.mpr ⟨hBD hw,no w hw⟩)
    have h' := bad i hi; omega
  have avoid : ¬ ∃ w ∈ B \ C, ∀ i ∈ T, ¬G.Adj (Z i) w := by
    rintro ⟨w,hw,hp⟩
    have hTM : T ⊆ M := by
      intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,hw,
        fun he => (Finset.mem_sdiff.mp hw).2 (he ▸ hzm i),fun he => hp i hi he.symm⟩
    have hit := ds1321_two_block_cycle_upper_twostep_large (by omega : 0 < k) T (Finset.card_pos.mp (by omega)) (by
      intro i hi
      exact hshift (Finset.mem_map.mpr ⟨i,hTM hi,rfl⟩))
    omega
  obtain ⟨x,hx,y,hy,hxy,c,hc,d,hd,hcd,hxc,hyd⟩ := ds1321_two_block_cycle_upper_distinct_bridges T (B \ C) ht2 (by omega)
    (fun i w => G.Adj (Z i) w) each avoid
  let l := k-T.card
  let j := T.card-1
  have hl : 1 ≤ l := by dsimp [l]; omega
  have hj : 1 ≤ j := by dsimp [j]; omega
  have hsum : 1+l+j=k := by dsimp [l,j]; omega
  have hs : l+1 ≤ (B \ C).card := by dsimp [l]; omega
  have hLo : l ≤ (L \ T.map Z).card := by
    have h := Finset.le_card_sdiff (T.map Z) L; simp only [Finset.card_map] at h; dsimp [l]; omega
  obtain ⟨IL,hIL⟩ := ds1321_two_block_cycle_upper_embed_fin (L \ T.map Z) l hLo
  have hcard : Fintype.card ↥T=T.card := Fintype.card_coe _
  obtain ⟨o,ho0,ho1⟩ := ds1321_two_block_cycle_upper_initial_order hcard (⟨0,by omega⟩ : Fin T.card) ⟨1,by omega⟩
    (by intro he; have h := congrArg Fin.val he; simp at h) (⟨x,hx⟩ : ↥T) ⟨y,hy⟩
    (fun h => hxy (congrArg Subtype.val h))
  let o' : Fin j ↪ Fin T.card := ⟨fun i => ⟨i.val+1,by dsimp [j] at *; omega⟩,by
    intro i j he; have h := congrArg Fin.val he; apply Fin.ext; dsimp at h; omega⟩
  let eo : Fin j ↪ Fin (2*k) := o'.trans (o.toEmbedding.trans (Function.Embedding.subtype _))
  let IE := eo.trans Z
  have heo (i) : eo i ∈ T := (o (o' i)).property
  have he0 : eo ⟨0,by omega⟩=y := congrArg Subtype.val ho1
  have hTL i (hi : i ∈ T) : Z i ∈ T.map Z := Finset.mem_map.mpr ⟨i,hi,rfl⟩
  have hCW : C ⊆ W \ D := fun v hv => Finset.mem_sdiff.mpr ⟨hZ hv,fun h => (Finset.mem_sdiff.mp h).2 hv⟩
  have hlL i := (Finset.mem_sdiff.mp (hIL i)).1
  have hlT i := (Finset.mem_sdiff.mp (hIL i)).2
  have hxe (i) : Z x ≠ IE i := by
    intro he
    have hval := Z.injective he
    have heq : o ⟨0,by omega⟩=o (o' i) := Subtype.ext ((congrArg Subtype.val ho0).trans hval)
    have h := congrArg Fin.val (o.injective heq)
    change 0=i.val+1 at h; omega
  apply hav.1
  change (even_linked_double_star (k+1) n m).IsContained G
  rw [←hsum]
  exact ds1321_even_linked_double_star_mixed_support_upper_aux_two_block_spine G l j n m hl hj (by omega) r A W D (B \ C) F
    hrA hrW hAW hA hr Finset.sdiff_subset (by simpa only [hsum] using hDc) hBD hs hFD hFc
    (Finset.disjoint_left.mpr fun w hf h => Finset.disjoint_left.mp hBU (Finset.mem_sdiff.mp h).1 (hUF hf))
    hFa (Z x) IL IE (hCW (hzm _)) (fun i => hCW (hLC (hlL i))) (fun i => hCW (hzm (eo i)))
    (fun i h => hlT i (h ▸ hTL x hx)) hxe (fun i z h => hlT i (h ▸ hTL _ (heo z)))
    (fun i w hw => (hcut _ (hlL i) w hw).symm) (bad x hx) (fun i => bad _ (heo i))
    c d hc hd hcd hxc (by change G.Adj (Z (eo _)) d; rw [he0]; exact hyd)

open SimpleGraph Classical Fin.NatCast
open scoped BigOperators
private theorem ds1321_mixed_support_upper_reserve {V : Type*} [DecidableEq V] (S U : Finset V) (m : ℕ)
    (hU : U ⊆ S) (hm : m ≤ S.card) :
    ∃ F : Finset V, F ⊆ S ∧ F.card=m ∧ (U ⊆ F ∨ F ⊆ U) := by
  by_cases h : m ≤ U.card
  · obtain ⟨F,hF,hc⟩ := Finset.exists_subset_card_eq h
    exact ⟨F,hF.trans hU,hc,Or.inr hF⟩
  · obtain ⟨F,hF,hFS,hc⟩ := Finset.exists_subsuperset_card_eq hU (by omega : U.card ≤ m) hm
    exact ⟨F,hFS,hc,Or.inl hF⟩

theorem even_linked_double_star_mixed_support_upper {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k n m : ℕ) (hk : 3 ≤ k) (hm : 2 ≤ m) (hmk : m ≤ k)
    (r b : V) (A W R B : Finset V) (hrA : r ∉ A) (hrW : r ∉ W) (hbA : b ∉ A) (hbW : b ∉ W)
    (hAW : Disjoint A W) (hA : n+1 ≤ A.card) (hr : ∀ a ∈ A, G.Adj r a) (hb : ∀ a ∈ A, Gᶜ.Adj b a)
    (hW : 3*k+2*m-1 ≤ W.card) (hR : R ⊆ W) (hB : B ⊆ W)
    (hrc : k ≤ R.card) (hbc : k ≤ B.card)
    (hRdef : ∀ w ∈ W, w ∈ R ↔ ∃ a ∈ A, G.Adj w a)
    (hBdef : ∀ w ∈ W, w ∈ B ↔ ∃ a ∈ A, Gᶜ.Adj w a)
    (hcycle : ∀ X : Finset V, X ⊆ W → W.card ≤ X.card+2*m → ∃ Z : Fin (2*k) ↪ V, Finset.univ.map Z ⊆ X ∧
      ((∀ i, G.Adj (Z i) (Z (finRotate _ i))) ∨ (∀ i, Gᶜ.Adj (Z i) (Z (finRotate _ i))))) :
    (even_linked_double_star (k+1) n m).IsContained G ∨ (even_linked_double_star (k+1) n m).IsContained Gᶜ := by
  classical
  let Ur := W \ B
  let Ub := W \ R
  have dis (w) (hw : w ∈ W) (a) (ha : a ∈ A) : w ≠ a := fun h => Finset.disjoint_left.mp hAW ha (h ▸ hw)
  have red (w) (hw : w ∈ Ur) (a) (ha : a ∈ A) : G.Adj w a := by
    obtain ⟨hwW,hwB⟩ := Finset.mem_sdiff.mp hw
    by_contra he
    exact hwB ((hBdef w hwW).mpr ⟨a,ha,dis w hwW a ha,he⟩)
  have blue (w) (hw : w ∈ Ub) (a) (ha : a ∈ A) : Gᶜ.Adj w a := by
    obtain ⟨hwW,hwR⟩ := Finset.mem_sdiff.mp hw
    exact ⟨dis w hwW a ha,fun h => hwR ((hRdef w hwW).mpr ⟨a,ha,h⟩)⟩
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have hur : Ur ⊆ R := fun w hw => (hRdef _ (Finset.mem_sdiff.mp hw).1).mpr ⟨a,ha,red w hw a ha⟩
  have hub : Ub ⊆ B := fun w hw => (hBdef _ (Finset.mem_sdiff.mp hw).1).mpr ⟨a,ha,blue w hw a ha⟩
  obtain ⟨F,hFR,hFc,hFp⟩ := ds1321_mixed_support_upper_reserve R Ur m hur (by omega)
  obtain ⟨H,hHB,hHc,hHp⟩ := ds1321_mixed_support_upper_reserve B Ub m hub (by omega)
  let X := W \ (F∪H)
  have hX : W.card ≤ X.card+2*m := by
    have h1 := Finset.le_card_sdiff (F∪H) W
    have h2 := Finset.card_union_le F H; dsimp only [X]; omega
  obtain ⟨Z,hZ,hc⟩ := hcycle X Finset.sdiff_subset hX
  have hzr : Disjoint (Finset.univ.map Z) F := Finset.disjoint_left.mpr fun _ h f => (Finset.mem_sdiff.mp (hZ h)).2 (Finset.mem_union_left _ f)
  have hzb : Disjoint (Finset.univ.map Z) H := Finset.disjoint_left.mpr fun _ h f => (Finset.mem_sdiff.mp (hZ h)).2 (Finset.mem_union_right _ f)
  have br : B=W \ Ur := by ext w; simp only [Ur,Finset.mem_sdiff]; exact ⟨fun h => ⟨hB h,fun z => z.2 h⟩,fun h => Classical.byContradiction fun z => h.2 ⟨h.1,z⟩⟩
  have rb : R=W \ Ub := by ext w; simp only [Ub,Finset.mem_sdiff]; exact ⟨fun h => ⟨hR h,fun z => z.2 h⟩,fun h => Classical.byContradiction fun z => h.2 ⟨h.1,z⟩⟩
  have redrest : m ≤ (R \ Finset.univ.map Z).card := calc
    m = F.card := hFc.symm
    _ ≤ _ := Finset.card_le_card (fun w hw => Finset.mem_sdiff.mpr ⟨hFR hw,fun h => Finset.disjoint_left.mp hzr h hw⟩)
  have bluerest : m ≤ (B \ Finset.univ.map Z).card := calc
    m = H.card := hHc.symm
    _ ≤ _ := Finset.card_le_card (fun w hw => Finset.mem_sdiff.mpr ⟨hHB hw,fun h => Finset.disjoint_left.mp hzb h hw⟩)
  rcases hc with hc|hc
  · have rev := ds1321_even_linked_double_star_mixed_support_upper_aux_two_block_cycle_upper Gᶜ k n m (by omega) hm b r A W Ub R H
      hbA hbW hrA hrW hAW hA hb (by simpa using hr) hW Finset.sdiff_subset rb blue
      (fun v hv => by simpa using (hRdef v (hR hv)).mp hv) (hHB.trans hB) hHc.ge
      (fun v hv => (hBdef v (hB (hHB hv))).mp (hHB hv)) hHp Z (hZ.trans Finset.sdiff_subset) hzb hrc redrest (by simpa using hc)
    simpa only [compl_compl] using rev.symm
  · exact ds1321_even_linked_double_star_mixed_support_upper_aux_two_block_cycle_upper G k n m (by omega) hm r b A W Ur B F
      hrA hrW hbA hbW hAW hA hr hb hW Finset.sdiff_subset br red
      (fun v hv => (hBdef v (hB hv)).mp hv) (hFR.trans hR) hFc.ge
      (fun v hv => (hRdef v (hR (hFR hv))).mp (hFR hv)) hFp Z (hZ.trans Finset.sdiff_subset) hzr hbc bluerest hc
