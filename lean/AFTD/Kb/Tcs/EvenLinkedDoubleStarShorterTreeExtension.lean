import AFTD.Prelude
import AFTD.Kb.Tcs.EvenLinkedDoubleStar
import AFTD.Kb.Tcs.EvenLinkedDoubleStarForestSeparateLeafCount
import AFTD.Kb.Tcs.EvenLinkedDoubleStarLeavesOnSpine
import AFTD.Kb.Tcs.EvenLinkedDoubleStarMixedSupportUpper
import AFTD.Kb.Tcs.EvenLinkedDoubleStarPairedPathForestAllShortArms
import AFTD.Kb.Tcs.EvenLinkedDoubleStarPurePathForestUpper
import AFTD.Kb.Tcs.EvenLinkedDoubleStarShorterLeafAnchors
import AFTD.Kb.Tcs.EvenLinkedDoubleStarSurplusCut
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.F

/-!
# even_linked_double_star_shorter_tree_extension

Topic: combinatorics   Node: 182595b2f2d4

Provenance: original. Related work: Structural reductions for OP-1853 from https://arxiv.org/abs/2611.19632, particularly its polarized pair and shorter-tree construction. The diagonal even-cycle input, where assumed, is the upper bound in https://doi.org/10.1016/0012-365X(74)90151-4.

For p≥4, 2≤m≤n, m<p and either m≥3 or n≥p−1, in a coloring on N≥n+2m+3p−1 vertices with either n<p or N≥2n+2p, containing a first-color linked double star on a spine of order 2p−2 with n+2 and m leaves, assume that every set of at least N−n−2m−3 vertices has a monochromatic cycle of length 2(p−1). Then a linked double star with spine order 2p and n,m leaves occurs in one color.
-/

open SimpleGraph Classical Fin.NatCast
open scoped BigOperators
private theorem ds1321_surplus_clique_copy_of_arrays {V : Type*} {G : SimpleGraph V} {p n m : ℕ}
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

private theorem ds1321_surplus_clique_sum_inj {α β γ : Type*} {f : α → γ} {g : β → γ}
    (hf : Function.Injective f) (hg : Function.Injective g) (h : ∀ i j, f i ≠ g j) :
    Function.Injective (Sum.elim f g) := by
  rintro (x|x) (y|y) he
  · exact congrArg Sum.inl (hf he)
  · exact (h x y he).elim
  · exact (h y x he.symm).elim
  · exact congrArg Sum.inr (hg he)

private theorem ds1321_surplus_clique_grow {V : Type*} {G : SimpleGraph V} {p n m s : ℕ} (hp : 0 < p) (hs : s ≤ n)
    (C : Finset V) (f : (even_linked_double_star p (n-s) m).Copy G)
    (hf : ∀ v, f v ∈ C) (g : Fin s ↪ V) (hg : ∀ j, g j ∉ C)
    (hnew : ∀ j, G.Adj (f (.inl ⟨0,by omega⟩)) (g j)) :
    (even_linked_double_star p n m).IsContained G := by
  let P (i : Fin (2*p)) := f (.inl i)
  let L (i : Fin n) := if h : i.val < n-s then f (.inr (.inl ⟨i.val,h⟩))
                        else g ⟨i.val-(n-s),by omega⟩
  let R (i : Fin m) := f (.inr (.inr i))
  have hfg (v) (j) : f v ≠ g j := fun he => hg j (he ▸ hf v)
  apply ds1321_surplus_clique_copy_of_arrays P L R
  · apply ds1321_surplus_clique_sum_inj (f := P)
    · intro i j he; exact Sum.inl.inj (f.injective he)
    · apply ds1321_surplus_clique_sum_inj (f := L) (g := R)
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

private theorem ds1321_surplus_clique_rooted_clique {V U : Type*} [Fintype U] {G : SimpleGraph V}
    (H : SimpleGraph U) (root : U) (C : Finset V) (x : V) (hx : x∈C)
    (hcl : G.IsClique (C : Set V)) (hsize : Fintype.card U ≤ C.card) :
    ∃ f : H.Copy G, (∀ v, f v ∈ C) ∧ f root = x := by
  classical
  have he : Nonempty (U ↪ ↥C) := Function.Embedding.nonempty_of_card_le (by simpa using hsize)
  obtain ⟨e⟩ := he
  let E := e.trans (Equiv.swap (e root) ⟨x,hx⟩).toEmbedding
  let f : U ↪ V := E.trans (Function.Embedding.subtype _)
  have hf (u : U) : f u ∈ C := (E u).property
  refine ⟨⟨⟨f,?_⟩,f.injective⟩,hf,?_⟩
  · intro a b hab
    exact hcl (hf a) (hf b) (fun he => hab.ne (f.injective he))
  · change ((Equiv.swap (e root) ⟨x,hx⟩) (e root)).val = x
    simp

private theorem ds1321_surplus_clique_embed_fin {V : Type*} (S : Finset V) (k : ℕ) (h : k ≤ S.card) :
    ∃ f : Fin k ↪ V, ∀ i, f i ∈ S := by
  classical
  have he : Nonempty (Fin k ↪ ↥S) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  obtain ⟨e⟩ := he
  exact ⟨e.trans (Function.Embedding.subtype _),fun i => (e i).property⟩

private theorem ds1321_even_linked_double_star_shorter_tree_extension_aux_surplus_clique {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p n m : ℕ) (hp : 2 ≤ p)
    (hN : n+2*m+3*p-1 ≤ Fintype.card V) (C : Finset V)
    (hc : 2*p+m ≤ C.card) (hbig : n+p ≤ C.card) (hhalf : Fintype.card V ≤ 2*C.card)
    (clique : Gᶜ.IsClique (C : Set V)) (y : V) (hy : y∉C) (join : ∀ x∈C, G.Adj y x) :
    (even_linked_double_star p n m).IsContained G ∨ (even_linked_double_star p n m).IsContained Gᶜ := by
  classical
  let s := n+m+2*p-C.card
  let D := Cᶜ
  have sub : s ≤ n := by dsimp [s]; omega
  have hs : n-s+m+2*p ≤ C.card := by dsimp [s]; omega
  have hD := Finset.card_compl_add_card C
  have hyD : y ∈ D := Finset.mem_compl.mpr hy
  have dis : Disjoint C D := disjoint_compl_right
  by_cases there : ∃ x ∈ C, s ≤ (D.filter (Gᶜ.Adj x)).card
  · right
    obtain ⟨x,hx,d⟩ := there
    obtain ⟨f,hf,h0⟩ := ds1321_surplus_clique_rooted_clique (G:=Gᶜ) (even_linked_double_star p (n-s) m)
      (Sum.inl ⟨0,by omega⟩) C x hx clique (by simp; omega)
    obtain ⟨g,hg⟩ := ds1321_surplus_clique_embed_fin (D.filter (Gᶜ.Adj x)) s d
    apply ds1321_surplus_clique_grow (by omega : 0 < p) sub C f hf g
    · intro i; exact Finset.mem_compl.mp (Finset.mem_filter.mp (hg i)).1
    · intro i; rw [h0]; exact (Finset.mem_filter.mp (hg i)).2
  · left
    push Not at there
    have Cpos := Finset.card_pos.mp (show 0 < C.card by omega)
    obtain ⟨w,hw⟩ := Cpos
    have spos : 0 < s := Nat.zero_lt_of_lt (there w hw)
    refine even_linked_double_star_surplus_cut G p n m hp C D dis hbig y hyD ?_ join ?_
    · rw [Finset.card_erase_of_mem hyD]
      change Cᶜ.card - 1 < C.card
      omega
    · intro x hx
      have eq : D.filter (fun z => ¬G.Adj x z)=D.filter (Gᶜ.Adj x) := by
        ext z; by_cases hz : z∈D
        · have ne : x≠z := fun e => Finset.disjoint_left.mp dis hx (e ▸ hz)
          simp [hz,SimpleGraph.compl_adj,ne]
        · simp [hz]
      have d := Finset.card_filter_add_card_filter_not (s:=D) (p:=G.Adj x)
      rw [eq] at d
      have dh := there x hx
      change D.card+C.card=Fintype.card V at hD
      dsimp only [s] at spos dh
      omega

open SimpleGraph Classical Fin.NatCast
open scoped BigOperators
private def ds1321_fixed_pure_upper_fixed_spine {V : Type*} (G : SimpleGraph V) {l : ℕ} (hl : 0 < l)
    (P : Fin l ↪ V) (A Y : Finset V) (x z : V) : Prop :=
  (∀ i j : Fin l, i.val+1=j.val → G.Adj (P i) (P j)) ∧ P ⟨0,hl⟩=x ∧ P ⟨l-1,by omega⟩=z ∧ ∀ i, P i∉A ∧ P i∉Y

private theorem ds1321_fixed_pure_upper_insert_vertex {V : Type*} (G : SimpleGraph V) (l : ℕ)
    (P : Fin l ↪ V) (path : ∀ i j : Fin l, i.val+1=j.val → G.Adj (P i) (P j))
    (s : ℕ) (hs : s+1 < l) (w : V) (hw : w∉Set.range P)
    (hsw : G.Adj (P ⟨s,by omega⟩) w) (hws : G.Adj w (P ⟨s+1,hs⟩)) :
    ∃ Q : Fin (l+1) ↪ V, (∀ i j : Fin (l+1), i.val+1=j.val → G.Adj (Q i) (Q j)) ∧
      Q ⟨0,by omega⟩=P ⟨0,by omega⟩ ∧ Q ⟨l,by omega⟩=P ⟨l-1,by omega⟩ ∧
      ∀ i, Q i∈Set.range P ∨ Q i=w := by
  let f (i : Fin (l+1)) := if h : i.val ≤ s then P ⟨i.val,by omega⟩ else if i.val=s+1 then w else P ⟨i.val-1,by omega⟩
  have left (i : Fin (l+1)) (h : i.val ≤ s) : f i=P ⟨i.val,by omega⟩ := by simp [f,h]
  have mid (i : Fin (l+1)) (h : i.val=s+1) : f i=w := by simp [f,show ¬i.val ≤ s by omega,h]
  have right (i : Fin (l+1)) (h : s+1 < i.val) : f i=P ⟨i.val-1,by omega⟩ := by simp [f,show ¬i.val ≤ s by omega,show i.val≠s+1 by omega]
  have off (i) : P i ≠ w := fun he => hw ⟨i,he⟩
  let Q : Fin (l+1) ↪ V := ⟨f,by
    intro i j he
    rcases (show i.val ≤ s ∨ i.val=s+1 ∨ s+1 < i.val by omega) with h|h|h <;>
      rcases (show j.val ≤ s ∨ j.val=s+1 ∨ s+1 < j.val by omega) with g|g|g
    all_goals first | rw [left i h] at he | rw [mid i h] at he | rw [right i h] at he
    all_goals first | rw [left j g] at he | rw [mid j g] at he | rw [right j g] at he
    all_goals first
      | have eq := congrArg Fin.val (P.injective he); apply Fin.ext; dsimp at eq; omega
      | exact (off _ he).elim | exact (off _ he.symm).elim
      | apply Fin.ext; omega⟩
  refine ⟨Q,?_,left ⟨0,by omega⟩ (Nat.zero_le _),right ⟨l,by omega⟩ (by change s+1 < l; omega),?_⟩
  · intro i j hi
    change G.Adj (f i) (f j)
    rcases (show j.val ≤ s ∨ j.val=s+1 ∨ i.val=s+1 ∨ s+1 < i.val by omega) with h|h|h|h
    · rw [left i (by omega),left j h]; exact path _ _ hi
    · rw [left i (by omega),mid j h]
      have eq : i.val=s := by omega
      simpa only [eq] using hsw
    · rw [mid i h,right j (by omega)]
      have eq : j.val-1=s+1 := by omega
      simpa only [eq] using hws
    · rw [right i h,right j (by omega)]; apply path; dsimp; omega
  · intro i; change f i∈Set.range P ∨ f i=w
    rcases (show i.val ≤ s ∨ i.val=s+1 ∨ s+1 < i.val by omega) with h|h|h
    · exact Or.inl ⟨_,(left i h).symm⟩
    · exact Or.inr (mid i h)
    · exact Or.inl ⟨_,(right i h).symm⟩

private def ds1321_fixed_pure_upper_pair_index {k l : ℕ} (h : 2*k ≤ l) : Fin k × Bool ↪ Fin l where
  toFun a := ⟨2*a.1.val+(if a.2 then 1 else 0),by split <;> omega⟩
  inj' := by
    rintro ⟨i,b⟩ ⟨j,c⟩ he
    have eq := congrArg Fin.val he
    change 2*i.val + (if b then 1 else 0) = 2*j.val + (if c then 1 else 0) at eq
    cases b <;> cases c <;> simp only [Bool.false_eq_true,if_false,if_true,Fin.val_mk,Nat.add_zero] at eq
    all_goals first | omega | exact Prod.ext (show i=j from Fin.ext (by change i.val=j.val; omega)) rfl

private theorem ds1321_fixed_pure_upper_pair_or_insert {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    {l k n m : ℕ} (hk : 1 ≤ k) (hl : 2*k ≤ l) (hl' : l ≤ 2*k+1)
    (N : ℕ) (hN : n+2*m+3*(k+1)-1 ≤ Fintype.card V) (hNl : N=k+m)
    (P : Fin l ↪ V) (A Y : Finset V) (x z : V) (hA : A.card=n+1) (hY : Y.card=m)
    (hp : ds1321_fixed_pure_upper_fixed_spine G (by omega : 0 < l) P A Y x z) :
    (∃ D : Finset V, D⊆Aᶜ ∧ N ≤ D.card ∧ ∃ Z : Fin k × Bool ↪ V,
      (∀ i, Z i∉A) ∧ (∀ i, Z i∉D) ∧ ∀ d∈D, ∀ i, ∃ b, Gᶜ.Adj d (Z (i,b))) ∨
      ∃ Q : Fin (l+1) ↪ V, ds1321_fixed_pure_upper_fixed_spine G (by omega : 0 < l+1) Q A Y x z := by
  classical
  let Z := (ds1321_fixed_pure_upper_pair_index hl).trans P
  let C := Finset.univ.map P
  let D := (A ∪ Y ∪ C)ᶜ
  have pm i : P i∈C := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hd d (hd : d∈D) : d∉A ∧ d∉Y ∧ d∉C := by
    have h := Finset.mem_compl.mp hd
    simp only [Finset.mem_union,not_or] at h; exact ⟨h.1.1,h.1.2,h.2⟩
  have hz i : Z i∉D := fun h => (hd _ h).2.2 (pm _)
  by_cases yes : ∀ d∈D, ∀ i, ∃ b, Gᶜ.Adj d (Z (i,b))
  · refine Or.inl ⟨D,fun d h => Finset.mem_compl.mpr (hd d h).1,?_,Z,fun i => (hp.2.2.2 _).1,hz,yes⟩
    have h := Finset.card_compl_add_card (A∪Y∪C)
    have h1 := Finset.card_union_le A Y; have h2 := Finset.card_union_le (A∪Y) C
    have h3 : C.card=l := by simp [C]
    change N ≤ (A∪Y∪C)ᶜ.card; omega
  · push Not at yes
    obtain ⟨d,hd',i,hnot⟩ := yes
    have ed (b) : G.Adj d (Z (i,b)) := by
      by_contra hh; exact hnot b ⟨fun e => hz _ (e ▸ hd'),hh⟩
    have off : d∉Set.range P := by rintro ⟨j,rfl⟩; exact (hd _ hd').2.2 (pm j)
    have e0 : Z (i,false)=P ⟨2*i.val,by omega⟩ := by change P _=P _; congr 1
    have e1 : Z (i,true)=P ⟨2*i.val+1,by omega⟩ := by change P _=P _; congr 1
    obtain ⟨Q,hQ,h0,h1,hmem⟩ := ds1321_fixed_pure_upper_insert_vertex G l P hp.1 (2*i.val) (by omega) d off
      (by rw [←e0]; exact (ed false).symm) (by rw [←e1]; exact ed true)
    refine Or.inr ⟨Q,hQ,h0.trans hp.2.1,?_,?_⟩
    · simpa using h1.trans hp.2.2.1
    · intro i; rcases hmem i with ⟨j,he⟩|he
      · rw [←he]; exact hp.2.2.2 j
      · rw [he]; exact ⟨(hd _ hd').1,(hd _ hd').2.1⟩

private theorem ds1321_fixed_pure_upper_fixed_anchor_pool {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) (p n m : ℕ) (hp : 2 ≤ p) (hN : n+2*m+3*p-1 ≤ Fintype.card V)
    (P : Fin (2*(p-1)) ↪ V) (A Y : Finset V) (x z : V) (ha : A.card=n+1) (hy : Y.card=m)
    (hdis : Disjoint A Y) (hAdj : ∀ a∈A, G.Adj x a) (zAdj : ∀ y∈Y, G.Adj z y)
    (hed : ∀ i j : Fin (2*(p-1)), i.val+1=j.val → G.Adj (P i) (P j))
    (h0 : P ⟨0,by omega⟩=x) (h1 : P ⟨2*(p-1)-1,by omega⟩=z) (hsep : ∀ i, P i∉A ∧ P i∉Y)
    (avoid : ¬(even_linked_double_star p n m).IsContained G) :
    ∃ D : Finset V, D⊆Aᶜ ∧ p+m-1 ≤ D.card ∧ ∃ Z : Fin (p-1) × Bool ↪ V,
      (∀ i, Z i∉A) ∧ (∀ i, Z i∉D) ∧ ∀ d∈D, ∀ i, ∃ b, Gᶜ.Adj d (Z (i,b)) := by
  classical
  let k := p-1
  have he : k+1=p := by dsimp [k]; omega
  have hn' : n+2*m+3*(k+1)-1 ≤ Fintype.card V := by rw [he]; exact hN
  have init : ds1321_fixed_pure_upper_fixed_spine G (by dsimp [k]; omega : 0 < 2*k) P A Y x z := ⟨hed,h0,h1,hsep⟩
  rcases ds1321_fixed_pure_upper_pair_or_insert G (by dsimp [k]; omega : 1 ≤ k) (le_refl _) (by omega) (p+m-1) hn' (by omega) P A Y x z ha hy init with h|⟨Q,hQ⟩
  · exact h
  rcases ds1321_fixed_pure_upper_pair_or_insert G (by dsimp [k]; omega : 1 ≤ k) (by omega : 2*k ≤ 2*k+1) (le_refl _) (p+m-1) hn' (by omega) Q A Y x z ha hy hQ with h|⟨T,hT⟩
  · exact h
  exfalso; apply avoid
  have eq : 2*p=(2*k+1)+1 := by omega
  let U := (Fin.castOrderIso eq).toEquiv.toEmbedding.trans T
  have path (i j : Fin (2*p)) (hij : i.val+1=j.val) : G.Adj (U i) (U j) := hT.1 _ _ hij
  have uf : U ⟨0,by omega⟩=x := hT.2.1
  have ul : U ⟨2*p-1,by omega⟩=z := by
    change T _=z
    have hidx : (Fin.castOrderIso eq ⟨2*p-1,by omega⟩) = (⟨(2*k+1+1)-1,by omega⟩ : Fin (2*k+1+1)) := Fin.ext (by change 2*p-1=(2*k+1+1)-1; omega)
    exact (congrArg T hidx).trans hT.2.2.1
  apply even_linked_double_star_leaves_on_spine G p n m (by omega) U path A Y (by omega) hy.ge
    (by rw [Finset.card_union_of_disjoint hdis]; omega)
  · intro a h; refine ⟨?_,uf ▸ hAdj a h⟩; rintro ⟨i,rfl⟩; exact (hT.2.2.2 _).1 h
  · intro y h; refine ⟨?_,ul ▸ zAdj y h⟩; rintro ⟨i,rfl⟩; exact (hT.2.2.2 _).2 h

private theorem ds1321_even_linked_double_star_shorter_tree_extension_aux_fixed_pure_upper {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p n m : ℕ) (hm : 3 ≤ m) (hmn : m ≤ n) (hn : n < p)
    (hN : n+2*m+3*p-1 ≤ Fintype.card V) (P : Fin (2*(p-1)) ↪ V) (A Y H : Finset V)
    (x z : V) (ha : A.card=n+1) (hy : Y.card=m) (hdis : Disjoint A Y)
    (hAdj : ∀ a∈A, G.Adj x a) (zAdj : ∀ y∈Y, G.Adj z y)
    (hed : ∀ i j : Fin (2*(p-1)), i.val+1=j.val → G.Adj (P i) (P j))
    (h0 : P ⟨0,by omega⟩=x) (h1 : P ⟨2*(p-1)-1,by omega⟩=z) (hsep : ∀ i, P i∉A ∧ P i∉Y)
    (hH : H ⊆ Aᶜ) (hbad : (Aᶜ \ H).card ≤ p-1)
    (join : ∀ a ∈ A, ∀ v ∈ H, Gᶜ.Adj a v) :
    (even_linked_double_star p n m).IsContained G ∨ (even_linked_double_star p n m).IsContained Gᶜ := by
  classical
  by_cases red : (even_linked_double_star p n m).IsContained G
  · exact Or.inl red
  have hW := Finset.card_compl_add_card A
  have hCard := Finset.card_sdiff_of_subset hH
  have hsize : 2*p+2*m-1 ≤ H.card := by omega
  by_cases hasEdge : ∃ a ∈ H, ∃ b ∈ H, Gᶜ.Adj a b
  · obtain ⟨D,hD,hd,Z,hZ,sep,hit⟩ := ds1321_fixed_pure_upper_fixed_anchor_pool G p n m (by omega) hN
      P A Y x z ha hy hdis hAdj zAdj hed h0 h1 hsep red
    obtain ⟨F,hF,nd,flen,ends,pool⟩ := even_linked_double_star_paired_path_forest_all_short_arms
      Gᶜ p n m hm hmn hn Aᶜ H D hH hD hbad hd Z (fun i => Finset.mem_compl.mpr (hZ i)) sep hit hasEdge
    exact Or.inr (even_linked_double_star_pure_path_forest_upper Gᶜ p n m hn A Aᶜ H ha.ge hH
      disjoint_compl_right (by omega) join F (by omega) nd flen pool ends)
  · have clique : G.IsClique (H : Set V) := by
      intro u hu v hv uv
      by_contra e
      exact hasEdge ⟨u,hu,v,hv,uv,e⟩
    obtain ⟨a,ha'⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    have haH : a ∉ H := fun e => Finset.mem_compl.mp (hH e) ha'
    have hc : Gᶜᶜ.IsClique (H : Set V) := by rw [compl_compl]; exact clique
    have rev := ds1321_even_linked_double_star_shorter_tree_extension_aux_surplus_clique Gᶜ p n m (by omega) hN H
      (by omega) (by omega) (by have hle := Finset.card_le_card hH; omega) hc a haH (join a ha')
    simpa using rev.symm

open SimpleGraph Classical Fin.NatCast
open scoped BigOperators
private theorem ds1321_large_pure_side_copy_of_arrays {V : Type*} {G : SimpleGraph V} {p n m : ℕ}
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

private def ds1321_large_pure_side_path_map {V : Type*} {p n m : ℕ} (X : Fin (n+p) → V) (Y : Fin (p+m) → V)
    (i : Fin (2*p)) : V :=
  if i.val % 2 = 0 then Y ⟨i.val/2,by omega⟩ else X ⟨n+i.val/2,by omega⟩

private theorem ds1321_large_pure_side_sum_inj {α β γ : Type*} {f : α → γ} {g : β → γ}
    (hf : Function.Injective f) (hg : Function.Injective g) (h : ∀ i j, f i ≠ g j) :
    Function.Injective (Sum.elim f g) := by
  rintro (x|x) (y|y) he
  · exact congrArg Sum.inl (hf he)
  · exact (h x y he).elim
  · exact (h y x he.symm).elim
  · exact congrArg Sum.inr (hg he)

private theorem ds1321_large_pure_side_cross_copy {V : Type*} {G : SimpleGraph V} {p n m : ℕ} (hp : 0 < p)
    (X : Fin (n+p) ↪ V) (Y : Fin (p+m) ↪ V) (hdis : ∀ i j, X i ≠ Y j)
    (hfirst : ∀ i : Fin (n+p), i.val ≤ n → G.Adj (Y ⟨0,by omega⟩) (X i))
    (hbridge : ∀ (j : Fin (p+m)) (i : Fin (n+p)),
      0 < j.val → j.val < p → (i.val = n+j.val-1 ∨ i.val = n+j.val) → G.Adj (Y j) (X i))
    (hlast : ∀ j : Fin (p+m), p ≤ j.val → G.Adj (X ⟨n+p-1,by omega⟩) (Y j)) :
    (even_linked_double_star p n m).IsContained G := by
  let L (i : Fin n) := X ⟨i.val,by omega⟩
  let R (j : Fin m) := Y ⟨p+j.val,by omega⟩
  apply ds1321_large_pure_side_copy_of_arrays (ds1321_large_pure_side_path_map X Y) L R
  · apply ds1321_large_pure_side_sum_inj
    · intro i j he
      unfold ds1321_large_pure_side_path_map at he
      split at he <;> split at he
      · have hh := congrArg Fin.val (Y.injective he); apply Fin.ext; dsimp at hh; omega
      · exact (hdis _ _ he.symm).elim
      · exact (hdis _ _ he).elim
      · have hh := congrArg Fin.val (X.injective he); apply Fin.ext; dsimp at hh; omega
    · apply ds1321_large_pure_side_sum_inj (f := L) (g := R)
      · intro i j he; exact Fin.ext (congrArg (fun a : Fin (n+p) => a.val) (X.injective he))
      · intro i j he
        have hh := congrArg Fin.val (Y.injective he)
        apply Fin.ext; dsimp [R] at hh; omega
      · exact fun i j => hdis _ _
    · rintro i (j|j) he
      · change ds1321_large_pure_side_path_map X Y i = X _ at he
        unfold ds1321_large_pure_side_path_map at he
        split at he
        · exact hdis _ _ he.symm
        · have hh := congrArg Fin.val (X.injective he); dsimp [L] at hh; omega
      · change ds1321_large_pure_side_path_map X Y i = Y _ at he
        unfold ds1321_large_pure_side_path_map at he
        split at he
        · have hh := congrArg Fin.val (Y.injective he); dsimp [R] at hh; omega
        · exact hdis _ _ he
  · intro i j hij
    unfold ds1321_large_pure_side_path_map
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
    simpa [ds1321_large_pure_side_path_map,hi,L] using hfirst ⟨l.val,by omega⟩ (by dsimp; omega)
  · intro i hi l
    have ho : i.val % 2 ≠ 0 := by omega
    have hj : n+i.val/2=n+p-1 := by omega
    simpa [ds1321_large_pure_side_path_map,ho,hj,R] using hlast ⟨p+l.val,by omega⟩ (by dsimp; omega)

private theorem ds1321_large_pure_side_embed_fin {V : Type*} (S : Finset V) (k : ℕ) (h : k ≤ S.card) :
    ∃ f : Fin k ↪ V, ∀ i, f i ∈ S := by
  classical
  have he : Nonempty (Fin k ↪ ↥S) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  obtain ⟨e⟩ := he
  exact ⟨e.trans (Function.Embedding.subtype _),fun i => (e i).property⟩

private theorem ds1321_even_linked_double_star_shorter_tree_extension_aux_large_pure_side {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p n m : ℕ) (hp : 2 ≤ p) (hn : p-1 ≤ n) (hm : 2 ≤ m)
    (hN : n+2*m+3*p-1 ≤ Fintype.card V) (A H : Finset V) (ha : A.card=n+1)
    (dis : Disjoint A H) (join : ∀ a∈A, ∀ x∈H, G.Adj a x)
    (hbig : n+p ≤ H.card) (hbound : 2*m+2*p-1 ≤ H.card) (hhalf : Fintype.card V ≤ 2*H.card) :
    (even_linked_double_star p n m).IsContained G ∨ (even_linked_double_star p n m).IsContained Gᶜ := by
  classical
  by_cases large : p+m ≤ A.card
  · left
    obtain ⟨X,hX⟩ := ds1321_large_pure_side_embed_fin H (n+p) hbig
    obtain ⟨Y,hY⟩ := ds1321_large_pure_side_embed_fin A (p+m) large
    apply ds1321_large_pure_side_cross_copy (by omega : 0 < p) X Y
      (fun i j he => Finset.disjoint_left.mp dis (hY j) (he ▸ hX i))
    · intro i _; exact join _ (hY _) _ (hX i)
    · intro j i _ _ _; exact join _ (hY j) _ (hX i)
    · intro j _; exact (join _ (hY _) _ (hX _)).symm
  by_cases e : ∃ x∈H, ∃ y∈H, G.Adj x y
  · left
    obtain ⟨x,hx,y,hy,xy⟩ := e
    apply even_linked_double_star_forest_separate_leaf_count G p n m (p-1) (by omega) A H H
      (by omega) (Finset.Subset.refl _) dis (by omega) join [[x,y]] (by simp; omega)
      (by simp [xy.ne]) (by simp; omega)
    · intro w h; simp at h; rcases h with rfl|rfl <;> assumption
    · intro P h; obtain rfl := List.mem_singleton.mp h
      exact ⟨by simpa using xy,x,hx,y,hy,rfl,rfl⟩
  · have clique : Gᶜ.IsClique (H : Set V) := by
      intro x hx y hy ne; exact ⟨ne,fun r => e ⟨x,hx,y,hy,r⟩⟩
    obtain ⟨a,mem⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    exact ds1321_even_linked_double_star_shorter_tree_extension_aux_surplus_clique G p n m hp hN H (by omega) hbig hhalf clique a
      (Finset.disjoint_left.mp dis mem) (join a mem)

open SimpleGraph Classical Fin.NatCast
open scoped BigOperators
private theorem ds1321_shorter_tree_extension_fixed_split {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p n m : ℕ) (hp : 4 ≤ p) (hm : 2 ≤ m) (hmn : m ≤ n) (hmp : m < p) (arms : 3 ≤ m ∨ p-1 ≤ n)
    (room : n < p ∨ 2*n+2*p ≤ Fintype.card V)
    (hN : n+2*m+3*p-1 ≤ Fintype.card V) (P : Fin (2*(p-1)) ↪ V) (A Y : Finset V)
    (u z b : V) (ha : A.card=n+1) (hy : Y.card=m) (hdis : Disjoint A Y)
    (hAdj : ∀ a∈A, G.Adj u a) (zAdj : ∀ y∈Y, G.Adj z y)
    (hed : ∀ i j : Fin (2*(p-1)), i.val+1=j.val → G.Adj (P i) (P j))
    (h0 : P ⟨0,by omega⟩=u) (h1 : P ⟨2*(p-1)-1,by omega⟩=z) (hsep : ∀ i, P i∉A ∧ P i∉Y)
    (hba : b ∉ A) (hbu : b ≠ u) (hb : ∀ a ∈ A, Gᶜ.Adj b a)
    (D : Finset V) (hd : p-1 ≤ D.card) (outside : ∀ d ∈ D, d ∉ A ∧ d ≠ u ∧ d ≠ b ∧ ∃ a∈A, Gᶜ.Adj d a)
    (cycle : ∀ S : Finset V, Fintype.card V ≤ S.card+2*m+n+3 → ∃ Z : Fin (2*(p-1)) ↪ V, Finset.univ.map Z ⊆ S ∧
      ((∀ i, G.Adj (Z i) (Z (finRotate _ i))) ∨ (∀ i, Gᶜ.Adj (Z i) (Z (finRotate _ i))))) :
    (even_linked_double_star p n m).IsContained G ∨ (even_linked_double_star p n m).IsContained Gᶜ := by
  classical
  let W := (Aᶜ.erase u).erase b
  let R := W.filter (fun w => ∃ a∈A, G.Adj w a)
  let B := W.filter (fun w => ∃ a∈A, Gᶜ.Adj w a)
  have hu : u ∉ A := h0 ▸ (hsep _).1
  have hw (w) : w ∈ W ↔ w ≠ b ∧ w ≠ u ∧ w ∉ A := by simp [W,and_assoc]
  have hwc : W.card+n+3 = Fintype.card V := by
    have c := Finset.card_compl_add_card A
    dsimp only [W]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbu,Finset.mem_compl.mpr hba⟩),
      Finset.card_erase_of_mem (Finset.mem_compl.mpr hu)]
    omega
  have sb : D ⊆ B := by
    intro d h
    obtain ⟨ha,hu,hb,e⟩ := outside d h
    exact Finset.mem_filter.mpr ⟨(hw d).mpr ⟨hb,hu,ha⟩,e⟩
  by_cases hR : p-1 ≤ R.card
  · have hup : (p-1)+1=p := by omega
    have both := even_linked_double_star_mixed_support_upper G (p-1) n m (by omega) (by omega) (by omega)
      u b A W R B hu (fun h => (hw u).mp h |>.2.1 rfl) hba (fun h => ((hw b).mp h).1 rfl)
      (Finset.disjoint_left.mpr fun a h h' => ((hw a).mp h').2.2 h) ha.ge hAdj hb (by omega)
      (Finset.filter_subset ..) (Finset.filter_subset ..) hR (hd.trans (Finset.card_le_card sb))
      (fun w h => by simp [R,h]) (fun w h => by simp [B,h]) (fun S _ h => cycle S (by omega))
    rwa [hup] at both
  · let H := Aᶜ \ insert u R
    have bad : Aᶜ \ H ⊆ insert u R := by
      intro w h
      obtain ⟨ha,hH⟩ := Finset.mem_sdiff.mp h
      by_contra hn
      exact hH (Finset.mem_sdiff.mpr ⟨ha,hn⟩)
    have bound := Finset.card_le_card bad
    have plus := Finset.card_insert_le u R
    have join (a) (ham : a∈A) (v) (hv : v∈H) : Gᶜ.Adj a v := by
      obtain ⟨hvA,notR⟩ := Finset.mem_sdiff.mp hv
      have off := Finset.mem_compl.mp hvA
      by_cases vb : v=b
      · subst v; exact (hb a ham).symm
      have vu : v≠u := fun e => notR (Finset.mem_insert.mpr (Or.inl e))
      refine ⟨fun e => off (e ▸ ham),fun e => ?_⟩
      exact notR (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(hw v).mpr ⟨vb,vu,off⟩,a,ham,e.symm⟩))
    by_cases small : 3 ≤ m ∧ n < p
    · exact ds1321_even_linked_double_star_shorter_tree_extension_aux_fixed_pure_upper G p n m small.1 hmn small.2 hN P A Y H u z ha hy hdis
        hAdj zAdj hed h0 h1 hsep Finset.sdiff_subset (by omega) join
    · have card : 2*n+2*p ≤ Fintype.card V := by omega
      have sh : H⊆Aᶜ := Finset.sdiff_subset
      have ch := Finset.card_compl_add_card A
      have dh := Finset.card_sdiff_of_subset sh
      have le := Finset.card_le_card sh
      have rev := ds1321_even_linked_double_star_shorter_tree_extension_aux_large_pure_side Gᶜ p n m (by omega) (by omega) (by omega)
        hN A H ha (disjoint_compl_right.mono_right sh) join (by omega) (by omega) (by omega)
      simpa using rev.symm

private theorem ds1321_shorter_tree_extension_src_left {p n m : ℕ} (i : Fin (2*p)) (l : Fin n) (hi : i.val=0) :
    (even_linked_double_star p n m).Adj (.inl i) (.inr (.inl l)) :=
  ⟨by simp,Or.inl (Or.inr (.inl ⟨i,l,hi,.inl ⟨rfl,rfl⟩⟩))⟩

private theorem ds1321_shorter_tree_extension_src_path {p n m : ℕ} (i j : Fin (2*p)) (hij : i.val+1=j.val) :
    (even_linked_double_star p n m).Adj (.inl i) (.inl j) := by
  refine ⟨?_,Or.inl (Or.inl ⟨i,j,rfl,rfl,Or.inl hij⟩)⟩
  intro h; have := congrArg Fin.val (Sum.inl.inj h); omega

private theorem ds1321_shorter_tree_extension_src_right {p n m : ℕ} (i : Fin (2*p)) (l : Fin m) (hi : i.val+1=2*p) :
    (even_linked_double_star p n m).Adj (.inl i) (.inr (.inr l)) :=
  ⟨by simp,Or.inl (Or.inr (.inr ⟨i,l,hi,.inl ⟨rfl,rfl⟩⟩))⟩

theorem even_linked_double_star_shorter_tree_extension {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p n m : ℕ) (hp : 4 ≤ p) (hm : 2 ≤ m) (hmn : m ≤ n) (hmp : m < p) (arms : 3 ≤ m ∨ p-1 ≤ n)
    (room : n < p ∨ 2*n+2*p ≤ Fintype.card V)
    (hN : n+2*m+3*p-1 ≤ Fintype.card V)
    (short : (even_linked_double_star (p-1) (n+2) m).IsContained G)
    (cycle : ∀ S : Finset V, Fintype.card V ≤ S.card+2*m+n+3 → ∃ Z : Fin (2*(p-1)) ↪ V, Finset.univ.map Z ⊆ S ∧
      ((∀ i, G.Adj (Z i) (Z (finRotate _ i))) ∨ (∀ i, Gᶜ.Adj (Z i) (Z (finRotate _ i))))) :
    (even_linked_double_star p n m).IsContained G ∨ (even_linked_double_star p n m).IsContained Gᶜ := by
  classical
  by_cases red : (even_linked_double_star p n m).IsContained G
  · exact Or.inl red
  obtain ⟨f⟩ := short
  let P : Fin (2*(p-1)) ↪ V := ⟨fun i => f (.inl i),fun _ _ e => Sum.inl.inj (f.injective e)⟩
  let L : Fin (n+2) ↪ V := ⟨fun i => f (.inr (.inl i)),fun _ _ e => Sum.inl.inj (Sum.inr.inj (f.injective e))⟩
  let M : Fin m ↪ V := ⟨fun i => f (.inr (.inr i)),fun _ _ e => Sum.inr.inj (Sum.inr.inj (f.injective e))⟩
  let X := Finset.univ.map L
  let Y := Finset.univ.map M
  have xCard : X.card=n+2 := by simp [X]
  have yCard : Y.card=m := by simp [Y]
  have hxy : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    rintro _ hx hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,_,h⟩ := Finset.mem_map.mp hy
    cases Sum.inr.inj (f.injective h)
  have sep i : P i ∉ X ∧ P i ∉ Y := by
    constructor <;> intro h <;> obtain ⟨j,_,e⟩ := Finset.mem_map.mp h <;> cases f.injective e
  have path (i j) (e : i.val+1=j.val) : G.Adj (P i) (P j) := f.toHom.map_rel' (ds1321_shorter_tree_extension_src_path i j e)
  let spine := List.ofFn P
  have len : spine.length=2*(p-1) := List.length_ofFn
  obtain ⟨u,v,T,seq⟩ : ∃ u v T, spine=u::v::T := by
    cases eq : spine with
    | nil => rw [eq] at len; simp at len; omega
    | cons u T =>
      cases T with
      | nil => rw [eq] at len; simp at len; omega
      | cons v T => exact ⟨_,_,_,rfl⟩
  have listLen : (u::v::T).length=2*(p-1) := seq ▸ len
  have listNo : (u::v::T).Nodup := seq ▸ List.nodup_ofFn_ofInjective P.injective
  have listPath : (u::v::T).IsChain G.Adj := seq ▸ List.isChain_ofFn.mpr (fun i hi => path _ _ rfl)
  have ne : List.ofFn P ≠ [] := by change spine ≠ []; rw [seq]; simp
  have h0 : P ⟨0,by omega⟩=u := by
    rw [← List.head_ofFn ne]
    change spine.head _=u; simp [seq]
  let z := P ⟨2*(p-1)-1,by omega⟩
  have hz : (v::T).getLast?=some z := by
    have h : (List.ofFn P).getLast? = some z := by
      rw [List.getLast?_eq_getLast_of_ne_nil ne,List.getLast_ofFn]
    change spine.getLast?=_ at h
    simpa only [seq,List.getLast?_cons_cons] using h
  have mem (w) : w ∈ u::v::T ↔ ∃ i, P i=w := by rw [←seq]; simp [spine,List.mem_ofFn,Set.mem_range]
  have leaf (x) (hx : x∈X) : x∉u::v::T ∧ G.Adj u x := by
    constructor
    · rintro h; obtain ⟨i,rfl⟩ := (mem _).mp h; exact (sep i).1 hx
    · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
      rw [←h0]; exact f.toHom.map_rel' (ds1321_shorter_tree_extension_src_left _ i rfl)
  have tip (y) (hy : y∈Y) : y∉u::v::T ∧ G.Adj z y := by
    constructor
    · rintro h; obtain ⟨i,rfl⟩ := (mem _).mp h; exact (sep i).2 hy
    · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
      exact f.toHom.map_rel' (ds1321_shorter_tree_extension_src_right ⟨2*(p-1)-1,by omega⟩ i (by dsimp; omega))
  obtain ⟨A,sub,size,b,hba,hbu,hloc,hb,out⟩ := even_linked_double_star_shorter_leaf_anchors
    G p n m (by omega) u v z T X Y listLen listNo listPath hz xCard yCard hxy leaf tip red
  let Q := Finset.univ.map P
  let D := (Q ∪ (X∪Y))ᶜ
  have qc : Q.card = 2*(p-1) := by simp [Q]
  have dc : p-1 ≤ D.card := by
    have h := Finset.card_compl_add_card (Q ∪ (X∪Y))
    have h1 := Finset.card_union_le Q (X∪Y)
    have h2 := Finset.card_union_le X Y; dsimp only [D]; omega
  apply ds1321_shorter_tree_extension_fixed_split G p n m hp hm hmn hmp arms room hN P A Y u z b size yCard (hxy.mono_left sub)
    (fun a h => (leaf a (sub h)).2) (fun y h => (tip y h).2) path h0 rfl
    (fun i => ⟨fun h => (sep i).1 (sub h),(sep i).2⟩) hba hbu hb D dc _ cycle
  intro d hd
  have off := Finset.mem_compl.mp hd
  have dx : d∉X := fun h => off (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have dy : d∉Y := fun h => off (Finset.mem_union_right _ (Finset.mem_union_right _ h))
  have dp : d∉u::v::T := by
    intro h; obtain ⟨i,rfl⟩ := (mem d).mp h
    exact off (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  refine ⟨fun h => dx (sub h),fun e => dp (e ▸ by simp),?_,out d dp dx dy⟩
  rintro rfl
  rcases hloc with rfl|h
  · exact dp (by simp)
  · exact dx h
