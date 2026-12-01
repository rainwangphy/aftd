import AFTD.Prelude
import AFTD.Kb.Tcs.EvenLinkedDoubleStar
import AFTD.Kb.Tcs.EvenLinkedDoubleStarDenseNeighborsPure
import AFTD.Kb.Tcs.EvenLinkedDoubleStarForestSeparateLeafCount
import AFTD.Kb.Tcs.EvenLinkedDoubleStarLeavesOnSpine
import AFTD.Kb.Tcs.EvenLinkedDoubleStarMixedSupportUpper
import AFTD.Kb.Tcs.EvenLinkedDoubleStarPairedPathForestAllShortArms
import AFTD.Kb.Tcs.EvenLinkedDoubleStarPurePathForestUpper
import AFTD.Kb.Tcs.EvenLinkedDoubleStarRamseyNumberGe
import AFTD.Kb.Tcs.EvenLinkedDoubleStarReservedCycleUpper
import AFTD.Kb.Tcs.EvenLinkedDoubleStarShorterLeafAnchors
import AFTD.Kb.Tcs.EvenLinkedDoubleStarSurplusCut
import AFTD.Kb.Tcs.EvenLinkedDoubleStarTwoPathForest
import AFTD.Kb.Tcs.SimpleGraphRamseyNumber
import AFTD.Kb.Tcs.SimpleGraphRamseyProperty
import AFTD.Kb.Tcs.SimpleGraphRamseyPropertyMono
import AFTD.Kb.Tcs.M

/-!
# even_linked_double_star_unrestricted_spine_recurrence

Topic: combinatorics   Node: fcb751fdf604

Provenance: original. Related work: Structural argument for OP-1853, https://arxiv.org/abs/2611.19632. The diagonal even-cycle upper bound, when assumed, is established in https://doi.org/10.1016/0012-365X(74)90151-4.

Let T(p,n,m) be the tree obtained by attaching n and m new leaves at opposite ends of a path on 2p vertices. Write R for the diagonal two-edge-color Ramsey number, and C_j for the cycle on j vertices. For all natural p≥4 and n≥m≥2, R(T(p,n,m))≤max(R(T(p−1,n+2,m)),n+2m+3+R(C_{2p−2})).
-/

open SimpleGraph Classical Fin.NatCast
open scoped BigOperators

private def ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_0_fixed_spine {V : Type*} (G : SimpleGraph V) {l : ℕ} (hl : 0 < l)
    (P : Fin l ↪ V) (A Y : Finset V) (x z : V) : Prop :=
  (∀ i j : Fin l, i.val+1=j.val → G.Adj (P i) (P j)) ∧ P ⟨0,hl⟩=x ∧ P ⟨l-1,by omega⟩=z ∧ ∀ i, P i∉A ∧ P i∉Y

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_1_insert_vertex {V : Type*} (G : SimpleGraph V) (l : ℕ)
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

private def ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_2_pair_index {k l : ℕ} (h : 2*k ≤ l) : Fin k × Bool ↪ Fin l where
  toFun a := ⟨2*a.1.val+(if a.2 then 1 else 0),by split <;> omega⟩
  inj' := by
    rintro ⟨i,b⟩ ⟨j,c⟩ he
    have eq := congrArg Fin.val he
    change 2*i.val + (if b then 1 else 0) = 2*j.val + (if c then 1 else 0) at eq
    cases b <;> cases c <;> simp only [Bool.false_eq_true,if_false,if_true,Fin.val_mk,Nat.add_zero] at eq
    all_goals first | omega | exact Prod.ext (show i=j from Fin.ext (by change i.val=j.val; omega)) rfl

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_3_pair_or_insert {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    {l k n m : ℕ} (hk : 1 ≤ k) (hl : 2*k ≤ l) (hl' : l ≤ 2*k+1)
    (N : ℕ) (hN : n+2*m+3*(k+1)-1 ≤ Fintype.card V) (hNl : N=k+m)
    (P : Fin l ↪ V) (A Y : Finset V) (x z : V) (hA : A.card=n+1) (hY : Y.card=m)
    (hp : ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_0_fixed_spine G (by omega : 0 < l) P A Y x z) :
    (∃ D : Finset V, D⊆Aᶜ ∧ N ≤ D.card ∧ ∃ Z : Fin k × Bool ↪ V,
      (∀ i, Z i∉A) ∧ (∀ i, Z i∉D) ∧ ∀ d∈D, ∀ i, ∃ b, Gᶜ.Adj d (Z (i,b))) ∨
      ∃ Q : Fin (l+1) ↪ V, ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_0_fixed_spine G (by omega : 0 < l+1) Q A Y x z := by
  classical
  let Z := (ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_2_pair_index hl).trans P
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
    obtain ⟨Q,hQ,h0,h1,hmem⟩ := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_1_insert_vertex G l P hp.1 (2*i.val) (by omega) d off
      (by rw [←e0]; exact (ed false).symm) (by rw [←e1]; exact ed true)
    refine Or.inr ⟨Q,hQ,h0.trans hp.2.1,?_,?_⟩
    · simpa using h1.trans hp.2.2.1
    · intro i; rcases hmem i with ⟨j,he⟩|he
      · rw [←he]; exact hp.2.2.2 j
      · rw [he]; exact ⟨(hd _ hd').1,(hd _ hd').2.1⟩

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_4_fixed_anchor_pool {V : Type*} [DecidableEq V] [Fintype V]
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
  have init : ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_0_fixed_spine G (by dsimp [k]; omega : 0 < 2*k) P A Y x z := ⟨hed,h0,h1,hsep⟩
  rcases ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_3_pair_or_insert G (by dsimp [k]; omega : 1 ≤ k) (le_refl _) (by omega) (p+m-1) hn' (by omega) P A Y x z ha hy init with h|⟨Q,hQ⟩
  · exact h
  rcases ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_3_pair_or_insert G (by dsimp [k]; omega : 1 ≤ k) (by omega : 2*k ≤ 2*k+1) (le_refl _) (p+m-1) hn' (by omega) Q A Y x z ha hy hQ with h|⟨T,hT⟩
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

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_5_copy_of_arrays {V : Type*} {G : SimpleGraph V} {p n m : ℕ}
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

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_6_sum_inj {α β γ : Type*} {f : α → γ} {g : β → γ}
    (hf : Function.Injective f) (hg : Function.Injective g) (h : ∀ i j, f i ≠ g j) :
    Function.Injective (Sum.elim f g) := by
  rintro (x|x) (y|y) he
  · exact congrArg Sum.inl (hf he)
  · exact (h x y he).elim
  · exact (h y x he.symm).elim
  · exact congrArg Sum.inr (hg he)

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_7_grow {V : Type*} {G : SimpleGraph V} {p n m s : ℕ} (hp : 0 < p) (hs : s ≤ n)
    (C : Finset V) (f : (even_linked_double_star p (n-s) m).Copy G)
    (hf : ∀ v, f v ∈ C) (g : Fin s ↪ V) (hg : ∀ j, g j ∉ C)
    (hnew : ∀ j, G.Adj (f (.inl ⟨0,by omega⟩)) (g j)) :
    (even_linked_double_star p n m).IsContained G := by
  let P (i : Fin (2*p)) := f (.inl i)
  let L (i : Fin n) := if h : i.val < n-s then f (.inr (.inl ⟨i.val,h⟩))
                        else g ⟨i.val-(n-s),by omega⟩
  let R (i : Fin m) := f (.inr (.inr i))
  have hfg (v) (j) : f v ≠ g j := fun he => hg j (he ▸ hf v)
  apply ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_5_copy_of_arrays P L R
  · apply ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_6_sum_inj (f := P)
    · intro i j he; exact Sum.inl.inj (f.injective he)
    · apply ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_6_sum_inj (f := L) (g := R)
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

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_8_rooted_clique {V U : Type*} [Fintype U] {G : SimpleGraph V}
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

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_9_embed_fin {V : Type*} (S : Finset V) (k : ℕ) (h : k ≤ S.card) :
    ∃ f : Fin k ↪ V, ∀ i, f i ∈ S := by
  classical
  have he : Nonempty (Fin k ↪ ↥S) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  obtain ⟨e⟩ := he
  exact ⟨e.trans (Function.Embedding.subtype _),fun i => (e i).property⟩

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_10_even_linked_double_star_surplus_clique {V : Type*} [DecidableEq V] [Fintype V]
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
    obtain ⟨f,hf,h0⟩ := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_8_rooted_clique (G:=Gᶜ) (even_linked_double_star p (n-s) m)
      (Sum.inl ⟨0,by omega⟩) C x hx clique (by simp; omega)
    obtain ⟨g,hg⟩ := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_9_embed_fin (D.filter (Gᶜ.Adj x)) s d
    apply ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_7_grow (by omega : 0 < p) sub C f hf g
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

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_11_all_fixed_pure {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p n m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) (hn : n < p)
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
  · obtain ⟨D,hD,hd,Z,hZ,sep,hit⟩ := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_4_fixed_anchor_pool G p n m (by omega) hN
      P A Y x z ha hy hdis hAdj zAdj hed h0 h1 hsep red
    obtain ⟨F,hF,nd,flen,ends,pool⟩ := even_linked_double_star_two_path_forest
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
    have rev := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_10_even_linked_double_star_surplus_clique Gᶜ p n m (by omega) hN H
      (by omega) (by omega) (by have hle := Finset.card_le_card hH; omega) hc a haH (join a ha')
    simpa using rev.symm

private def ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_12_path_map {V : Type*} {p n m : ℕ} (X : Fin (n+p) → V) (Y : Fin (p+m) → V)
    (i : Fin (2*p)) : V :=
  if i.val % 2 = 0 then Y ⟨i.val/2,by omega⟩ else X ⟨n+i.val/2,by omega⟩

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_13_cross_copy {V : Type*} {G : SimpleGraph V} {p n m : ℕ} (hp : 0 < p)
    (X : Fin (n+p) ↪ V) (Y : Fin (p+m) ↪ V) (hdis : ∀ i j, X i ≠ Y j)
    (hfirst : ∀ i : Fin (n+p), i.val ≤ n → G.Adj (Y ⟨0,by omega⟩) (X i))
    (hbridge : ∀ (j : Fin (p+m)) (i : Fin (n+p)),
      0 < j.val → j.val < p → (i.val = n+j.val-1 ∨ i.val = n+j.val) → G.Adj (Y j) (X i))
    (hlast : ∀ j : Fin (p+m), p ≤ j.val → G.Adj (X ⟨n+p-1,by omega⟩) (Y j)) :
    (even_linked_double_star p n m).IsContained G := by
  let L (i : Fin n) := X ⟨i.val,by omega⟩
  let R (j : Fin m) := Y ⟨p+j.val,by omega⟩
  apply ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_5_copy_of_arrays (ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_12_path_map X Y) L R
  · apply ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_6_sum_inj
    · intro i j he
      unfold ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_12_path_map at he
      split at he <;> split at he
      · have hh := congrArg Fin.val (Y.injective he); apply Fin.ext; dsimp at hh; omega
      · exact (hdis _ _ he.symm).elim
      · exact (hdis _ _ he).elim
      · have hh := congrArg Fin.val (X.injective he); apply Fin.ext; dsimp at hh; omega
    · apply ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_6_sum_inj (f := L) (g := R)
      · intro i j he; exact Fin.ext (congrArg (fun a : Fin (n+p) => a.val) (X.injective he))
      · intro i j he
        have hh := congrArg Fin.val (Y.injective he)
        apply Fin.ext; dsimp [R] at hh; omega
      · exact fun i j => hdis _ _
    · rintro i (j|j) he
      · change ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_12_path_map X Y i = X _ at he
        unfold ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_12_path_map at he
        split at he
        · exact hdis _ _ he.symm
        · have hh := congrArg Fin.val (X.injective he); dsimp [L] at hh; omega
      · change ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_12_path_map X Y i = Y _ at he
        unfold ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_12_path_map at he
        split at he
        · have hh := congrArg Fin.val (Y.injective he); dsimp [R] at hh; omega
        · exact hdis _ _ he
  · intro i j hij
    unfold ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_12_path_map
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
    simpa [ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_12_path_map,hi,L] using hfirst ⟨l.val,by omega⟩ (by dsimp; omega)
  · intro i hi l
    have ho : i.val % 2 ≠ 0 := by omega
    have hj : n+i.val/2=n+p-1 := by omega
    simpa [ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_12_path_map,ho,hj,R] using hlast ⟨p+l.val,by omega⟩ (by dsimp; omega)

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_14_even_linked_double_star_large_pure_side {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p n m : ℕ) (hp : 2 ≤ p) (hn : p-1 ≤ n) (hm : 2 ≤ m)
    (hN : n+2*m+3*p-1 ≤ Fintype.card V) (A H : Finset V) (ha : A.card=n+1)
    (dis : Disjoint A H) (join : ∀ a∈A, ∀ x∈H, G.Adj a x)
    (hbig : n+p ≤ H.card) (hbound : 2*m+2*p-1 ≤ H.card) (hhalf : Fintype.card V ≤ 2*H.card) :
    (even_linked_double_star p n m).IsContained G ∨ (even_linked_double_star p n m).IsContained Gᶜ := by
  classical
  by_cases large : p+m ≤ A.card
  · left
    obtain ⟨X,hX⟩ := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_9_embed_fin H (n+p) hbig
    obtain ⟨Y,hY⟩ := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_9_embed_fin A (p+m) large
    apply ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_13_cross_copy (by omega : 0 < p) X Y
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
    exact ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_10_even_linked_double_star_surplus_clique G p n m hp hN H (by omega) hbig hhalf clique a
      (Finset.disjoint_left.mp dis mem) (join a mem)

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_15_all_fixed_split {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p n m : ℕ) (hp : 4 ≤ p) (hm : 2 ≤ m) (hmn : m ≤ n) (hmp : m < p)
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
    by_cases small : n < p
    · exact ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_11_all_fixed_pure G p n m hm hmn small hN P A Y H u z ha hy hdis
        hAdj zAdj hed h0 h1 hsep Finset.sdiff_subset (by omega) join
    · have card : 2*n+2*p ≤ Fintype.card V := by omega
      have sh : H⊆Aᶜ := Finset.sdiff_subset
      have ch := Finset.card_compl_add_card A
      have dh := Finset.card_sdiff_of_subset sh
      have le := Finset.card_le_card sh
      have rev := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_14_even_linked_double_star_large_pure_side Gᶜ p n m (by omega) (by omega) (by omega)
        hN A H ha (disjoint_compl_right.mono_right sh) join (by omega) (by omega) (by omega)
      simpa using rev.symm

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_16_all_src_left {p n m : ℕ} (i : Fin (2*p)) (l : Fin n) (hi : i.val=0) :
    (even_linked_double_star p n m).Adj (.inl i) (.inr (.inl l)) :=
  ⟨by simp,Or.inl (Or.inr (.inl ⟨i,l,hi,.inl ⟨rfl,rfl⟩⟩))⟩

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_17_all_src_path {p n m : ℕ} (i j : Fin (2*p)) (hij : i.val+1=j.val) :
    (even_linked_double_star p n m).Adj (.inl i) (.inl j) := by
  refine ⟨?_,Or.inl (Or.inl ⟨i,j,rfl,rfl,Or.inl hij⟩)⟩
  intro h; have := congrArg Fin.val (Sum.inl.inj h); omega

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_18_all_src_right {p n m : ℕ} (i : Fin (2*p)) (l : Fin m) (hi : i.val+1=2*p) :
    (even_linked_double_star p n m).Adj (.inl i) (.inr (.inr l)) :=
  ⟨by simp,Or.inl (Or.inr (.inr ⟨i,l,hi,.inl ⟨rfl,rfl⟩⟩))⟩

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_19_all_shorter_extension {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p n m : ℕ) (hp : 4 ≤ p) (hm : 2 ≤ m) (hmn : m ≤ n) (hmp : m < p)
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
  have path (i j) (e : i.val+1=j.val) : G.Adj (P i) (P j) := f.toHom.map_rel' (ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_17_all_src_path i j e)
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
      rw [←h0]; exact f.toHom.map_rel' (ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_16_all_src_left _ i rfl)
  have tip (y) (hy : y∈Y) : y∉u::v::T ∧ G.Adj z y := by
    constructor
    · rintro h; obtain ⟨i,rfl⟩ := (mem _).mp h; exact (sep i).2 hy
    · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
      exact f.toHom.map_rel' (ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_18_all_src_right ⟨2*(p-1)-1,by omega⟩ i (by dsimp; omega))
  obtain ⟨A,sub,size,b,hba,hbu,hloc,hb,out⟩ := even_linked_double_star_shorter_leaf_anchors
    G p n m (by omega) u v z T X Y listLen listNo listPath hz xCard yCard hxy leaf tip red
  let Q := Finset.univ.map P
  let D := (Q ∪ (X∪Y))ᶜ
  have qc : Q.card = 2*(p-1) := by simp [Q]
  have dc : p-1 ≤ D.card := by
    have h := Finset.card_compl_add_card (Q ∪ (X∪Y))
    have h1 := Finset.card_union_le Q (X∪Y)
    have h2 := Finset.card_union_le X Y; dsimp only [D]; omega
  apply ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_15_all_fixed_split G p n m hp hm hmn hmp room hN P A Y u z b size yCard (hxy.mono_left sub)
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

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_20_clique_copy {V U : Type*} [Fintype U] (F : SimpleGraph U)
    (G : SimpleGraph V) (K : Finset V) (size : Fintype.card U ≤ K.card) (cl : G.IsClique (K : Set V)) :
    F.IsContained G := by
  classical
  obtain ⟨f⟩ : Nonempty (U ↪ ↥K) := Function.Embedding.nonempty_of_card_le (by simpa using size)
  let e := f.trans (Function.Embedding.subtype _)
  refine ⟨⟨⟨e,?_⟩,e.injective⟩⟩
  intro i j h; exact cl (f i).property (f j).property (fun he => h.ne (e.injective he))

private def ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_21_clique_in {V : Type*} (G : SimpleGraph V) (a : ℕ) (S : Finset V) : Prop :=
  ∃ K ⊆ S, a ≤ K.card ∧ G.IsClique (K : Set V)

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_22_clique_enlarge {V : Type*} [DecidableEq V] (G : SimpleGraph V) (a : ℕ)
    {R S : Finset V} (x : V) (xs : x∈S) (sub : R⊆S.erase x) (ed : ∀ v∈R, G.Adj x v) :
    ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_21_clique_in G a R → ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_21_clique_in G (a+1) S := by
  rintro ⟨K,hK,hc,cl⟩
  have xK : x∉K := fun h => (Finset.mem_erase.mp (sub (hK h))).1 rfl
  refine ⟨insert x K,Finset.insert_subset xs (hK.trans (sub.trans (Finset.erase_subset ..))),?_,?_⟩
  · rw [Finset.card_insert_of_notMem xK]; omega
  · rw [Finset.coe_insert]; exact cl.insert fun v hv _ => ed v (hK hv)

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_23_finite_ramsey {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (a b : ℕ) : ∀ S : Finset V, 2^(a+b) ≤ S.card →
    ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_21_clique_in G a S ∨ ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_21_clique_in Gᶜ b S := by
  classical
  have mono (K : SimpleGraph V) (j : ℕ) {R S : Finset V} (sub : R⊆S) :
      ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_21_clique_in K j R → ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_21_clique_in K j S := fun ⟨X,hX,sz,cl⟩ => ⟨X,hX.trans sub,sz,cl⟩
  induction a generalizing b with
  | zero => exact fun S _ => Or.inl ⟨∅,Finset.empty_subset _,by simp,by simp⟩
  | succ a ia =>
    induction b with
    | zero => exact fun S _ => Or.inr ⟨∅,Finset.empty_subset _,by simp,by simp⟩
    | succ b ib =>
      intro S hS
      let c := 2^(a+b+1)
      have size : 2*c ≤ S.card := by
        dsimp [c]; have eq : a+1+(b+1)=(a+b+1)+1 := by omega
        rw [eq,pow_succ,Nat.mul_comm] at hS; exact hS
      have pos : 0 < c := by dsimp [c]; positivity
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
      let D := S.erase x
      let R := D.filter (G.Adj x)
      let B := D.filter (fun v => ¬G.Adj x v)
      have parts : R.card+B.card=S.card-1 := by
        rw [show R.card+B.card=D.card from Finset.card_filter_add_card_filter_not (s:=D) (p:=G.Adj x),Finset.card_erase_of_mem hx]
      by_cases red : c ≤ R.card
      · rcases ia (b+1) R (by simpa [c,Nat.add_assoc] using red) with h|h
        · exact Or.inl (ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_22_clique_enlarge G a x hx (Finset.filter_subset ..)
            (fun _ hv => (Finset.mem_filter.mp hv).2) h)
        · exact Or.inr (mono _ _ ((Finset.filter_subset ..).trans (Finset.erase_subset ..)) h)
      · have blue : 2^(a+1+b) ≤ B.card := by
          rw [show a+1+b=a+b+1 by omega]; change c ≤ B.card; omega
        rcases ib B blue with h|h
        · exact Or.inl (mono _ _ ((Finset.filter_subset ..).trans (Finset.erase_subset ..)) h)
        · exact Or.inr (ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_22_clique_enlarge Gᶜ b x hx (Finset.filter_subset ..) (by
            intro v hv; obtain ⟨vd,neg⟩ := Finset.mem_filter.mp hv
            exact ⟨(Finset.mem_erase.mp vd).1.symm,neg⟩) h)

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_24_at_ramsey {U : Type*} [Fintype U] (F : SimpleGraph U) :
    simple_graph_ramsey_property F F (simple_graph_ramsey_number F F) := by
  let a := Fintype.card U
  let N := 2^(a+a)
  have existsN : {N : ℕ | 0 < N ∧ simple_graph_ramsey_property F F N}.Nonempty := by
    refine ⟨N,by dsimp [N]; positivity,?_⟩
    intro G
    rcases ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_23_finite_ramsey G a a Finset.univ (by simp [N]) with ⟨K,_,sz,cl⟩|⟨K,_,sz,cl⟩
    · exact Or.inl (ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_20_clique_copy F G K sz cl)
    · exact Or.inr (ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_20_clique_copy F Gᶜ K sz cl)
  exact (Nat.sInf_mem existsN).2

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_25_ramsey_subset {U V : Type*} [Fintype U] [DecidableEq V] (F : SimpleGraph U)
    (G : SimpleGraph V) (S : Finset V) (h : simple_graph_ramsey_number F F ≤ S.card) :
    (∃ f : F.Copy G, ∀ u, f u∈S) ∨ (∃ f : F.Copy Gᶜ, ∀ u, f u∈S) := by
  classical
  let e : Fin S.card ↪ V := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have mem (i) : e i ∈ S := Subtype.property _
  let H := G.comap e
  rcases simple_graph_ramsey_property_mono F F h (ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_24_at_ramsey F) H with ⟨⟨f⟩⟩|⟨⟨f⟩⟩
  · let g : H.Copy G := ⟨⟨e,fun h => h⟩,e.injective⟩
    exact Or.inl ⟨g.comp f,fun _ => mem _⟩
  · let g : Hᶜ.Copy Gᶜ := ⟨⟨e,fun h => ⟨fun eq => h.ne (e.injective eq),h.2⟩⟩,e.injective⟩
    exact Or.inr ⟨g.comp f,fun _ => mem _⟩

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_26_cycle_order {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k)
    (S : Finset V) (hs : simple_graph_ramsey_number (cycleGraph (2*k)) (cycleGraph (2*k)) ≤ S.card) :
    ∃ Z : Fin (2*k) ↪ V, Finset.univ.map Z ⊆ S ∧
      ((∀ i, G.Adj (Z i) (Z (finRotate _ i))) ∨ (∀ i, Gᶜ.Adj (Z i) (Z (finRotate _ i)))) := by
  have adj {j : ℕ} (hj : 2 ≤ j) (i : Fin j) : (cycleGraph j).Adj i (finRotate _ i) := by
    cases j with
    | zero => omega
    | succ j =>
      cases j with
      | zero => omega
      | succ n =>
        rw [cycleGraph_adj,finRotate_apply]
        exact Or.inr (by abel)
  have pack (K : SimpleGraph V) (f : (cycleGraph (2*k)).Copy K) (mem : ∀ u, f u∈S) :
      ∃ Z : Fin (2*k) ↪ V, Finset.univ.map Z ⊆ S ∧ ∀ i, K.Adj (Z i) (Z (finRotate _ i)) := by
    refine ⟨⟨f,f.injective⟩,?_,fun i => f.toHom.map_rel' (adj (by omega) i)⟩
    intro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx; exact mem i
  rcases ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_25_ramsey_subset (cycleGraph (2*k)) G S hs with ⟨f,hf⟩|⟨f,hf⟩
  · obtain ⟨Z,sub,ed⟩ := pack G f hf; exact ⟨Z,sub,Or.inl ed⟩
  · obtain ⟨Z,sub,ed⟩ := pack Gᶜ f hf; exact ⟨Z,sub,Or.inr ed⟩

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_27_even_cycle_lower (k : ℕ) (hk : 2 ≤ k) :
    3*k-1 ≤ simple_graph_ramsey_number (cycleGraph (2*k)) (cycleGraph (2*k)) := by
  classical
  let N := 3*k-2
  obtain ⟨B,_,bc⟩ := Finset.exists_subset_card_eq (s:=(Finset.univ : Finset (Fin N))) (n:=k-1)
    (by simp [N]; omega)
  let G : SimpleGraph (Fin N) := ⟨fun i j => i≠j ∧ (i∈B ↔ j∈B),
    ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩,⟨fun _ h => h.1 rfl⟩⟩
  let C := cycleGraph (2*k)
  by_contra! small
  have hm := simple_graph_ramsey_property_mono C C (show simple_graph_ramsey_number C C ≤ N by dsimp [N,C]; omega)
    (ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_24_at_ramsey C) G
  rcases hm with ⟨⟨f⟩⟩|⟨⟨f⟩⟩
  · have same (v w : Fin (2*k)) (P : C.Walk v w) : f v∈B ↔ f w∈B := by
      induction P with
      | nil => rfl
      | cons edge P ih => exact (f.toHom.map_rel' edge).2.trans ih
    let e : Fin (2*k) ↪ Fin N := ⟨f,f.injective⟩
    let u : Fin (2*k) := ⟨0,by omega⟩
    have hh (i : Fin (2*k)) : f i∈B ↔ f u∈B :=
      (cycleGraph_preconnected i u).elim (same i u)
    have hc := Finset.card_compl_add_card B
    simp only [Fintype.card_fin] at hc
    by_cases mem : f u∈B
    · have sub : Finset.univ.map e ⊆ B := by
        intro x h; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h; exact (hh i).mpr mem
      have h := Finset.card_le_card sub; simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin] at h; omega
    · have sub : Finset.univ.map e ⊆ Bᶜ := by
        intro x h; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
        exact Finset.mem_compl.mpr (fun h => mem ((hh i).mp h))
      have h := Finset.card_le_card sub; simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin] at h
      dsimp only [N] at hc; omega
  · let a (i : Fin k) : Fin (2*k) := ⟨2*i.val,by omega⟩
    let b (i : Fin k) : Fin (2*k) := ⟨2*i.val+1,by omega⟩
    have ed (i : Fin k) : C.Adj (a i) (b i) := pathGraph_le_cycleGraph (pathGraph_adj.mpr (Or.inl rfl))
    have hit (i : Fin k) : f (a i)∈B ∨ f (b i)∈B := by
      by_contra! neither
      have e := f.toHom.map_rel' (ed i)
      exact e.2 ⟨e.ne,iff_of_false neither.1 neither.2⟩
    let g (i : Fin k) := if f (a i)∈B then a i else b i
    have mem (i) : f (g i)∈B := by
      by_cases h : f (a i)∈B
      · simpa only [g,if_pos h] using h
      · simpa only [g,if_neg h] using (hit i).resolve_left h
    let e : Fin k ↪ ↥B := ⟨fun i => ⟨_,mem i⟩,by
      intro i j h; have eq := congrArg Fin.val (f.injective (congrArg Subtype.val h))
      change (g i).val=(g j).val at eq
      dsimp only [g] at eq; split at eq <;> split at eq <;> apply Fin.ext <;> dsimp [a,b] at eq <;> omega⟩
    have c := Fintype.card_le_of_embedding e
    simp only [Fintype.card_fin,Fintype.card_coe] at c; omega

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_28_even_linked_double_star_all_arm_ramsey_recurrence (p n m : ℕ) (hp : 4 ≤ p) (hm : 2 ≤ m) (hmn : m ≤ n) (hmp : m < p) :
    let T := even_linked_double_star p n m
    let U := even_linked_double_star (p-1) (n+2) m
    let C := cycleGraph (2*(p-1))
    simple_graph_ramsey_number T T ≤
      max (simple_graph_ramsey_number U U) (n+2*m+3+simple_graph_ramsey_number C C) := by
  classical
  let T := even_linked_double_star p n m
  let U := even_linked_double_star (p-1) (n+2) m
  let C := cycleGraph (2*(p-1))
  let b := simple_graph_ramsey_number C C
  let N := max (simple_graph_ramsey_number U U) (n+2*m+3+b)
  change simple_graph_ramsey_number T T ≤ N
  have low : 3*(p-1)-1 ≤ b := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_27_even_cycle_lower (p-1) (by omega)
  have cn : n+2*m+3+b ≤ N := le_max_right _ _
  have sn : simple_graph_ramsey_number U U ≤ N := le_max_left _ _
  apply Nat.sInf_le
  refine ⟨by omega,?_⟩
  intro G
  have ub : max (2*(n+2)+2*(p-1)-1) (n+2+2*m+3*(p-1)-1) ≤ simple_graph_ramsey_number U U :=
    even_linked_double_star_ramsey_number_ge (p-1) (n+2) m (by omega) (by omega)
  have step (K : SimpleGraph (Fin N)) (short : U.IsContained K) : T.IsContained K ∨ T.IsContained Kᶜ := by
    apply ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_19_all_shorter_extension K p n m hp hm hmn hmp
      (Or.inr (by rw [Fintype.card_fin]; omega))
      (by rw [Fintype.card_fin]; omega) short
    intro S hS
    apply ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_26_cycle_order K (p-1) (by omega) S
    rw [Fintype.card_fin] at hS
    change b ≤ S.card; omega
  rcases simple_graph_ramsey_property_mono U U sn (ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_24_at_ramsey U) G with h|h
  · exact step G h
  · simpa using (step Gᶜ h).symm

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_29_even_linked_double_star_fixed_pure_upper {V : Type*} [DecidableEq V] [Fintype V]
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
  · obtain ⟨D,hD,hd,Z,hZ,sep,hit⟩ := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_4_fixed_anchor_pool G p n m (by omega) hN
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
    have rev := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_10_even_linked_double_star_surplus_clique Gᶜ p n m (by omega) hN H
      (by omega) (by omega) (by have hle := Finset.card_le_card hH; omega) hc a haH (join a ha')
    simpa using rev.symm

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_30_reserve {V : Type*} [DecidableEq V] (S U : Finset V) (m : ℕ)
    (hU : U ⊆ S) (hm : m ≤ S.card) :
    ∃ F : Finset V, F ⊆ S ∧ F.card=m ∧ (U ⊆ F ∨ F ⊆ U) := by
  by_cases h : m ≤ U.card
  · obtain ⟨F,hF,hc⟩ := Finset.exists_subset_card_eq h
    exact ⟨F,hF.trans hU,hc,Or.inr hF⟩
  · obtain ⟨F,hF,hFS,hc⟩ := Finset.exists_subsuperset_card_eq hU (by omega : U.card ≤ m) hm
    exact ⟨F,hFS,hc,Or.inl hF⟩

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_31_attach {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k n m : ℕ) (hk : 2 ≤ k)
    (A W : Finset V) (r a : V) (hrA : r ∉ A) (hrW : r ∉ W) (ha : a ∈ A) (hAW : Disjoint A W)
    (hcard : n+1 ≤ A.card) (hr : ∀ z ∈ A, G.Adj r z)
    (P : Fin (2*k) ↪ V) (hP : ∀ i, P i ∈ W)
    (hpath : ∀ i j : Fin (2*k), i.val+1=j.val → G.Adj (P i) (P j))
    (haP : G.Adj a (P ⟨0,by omega⟩)) (D : Finset V) (hDW : D ⊆ W)
    (hD : ∀ i, P i ∉ D) (hd : m ≤ (D.filter (G.Adj (P ⟨2*k-1,by omega⟩))).card) :
    (even_linked_double_star (k+1) n m).IsContained G := by
  classical
  obtain ⟨L,hL⟩ := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_9_embed_fin (A.erase a) n (by rw [Finset.card_erase_of_mem ha]; omega)
  obtain ⟨R,hR⟩ := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_9_embed_fin (D.filter (G.Adj (P ⟨2*k-1,by omega⟩))) m hd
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
  apply ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_5_copy_of_arrays F L R
  · apply ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_6_sum_inj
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
    · exact ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_6_sum_inj L.injective R.injective (fun i j => hAW' _ _ (hL' i) (hDW (hR' j)))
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

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_32_twostep_large {k : ℕ} (hk : 0 < k) (S : Finset (Fin (2*k)))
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

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_33_boundary_gain {k : ℕ} (hk : 0 < k) (I T : Finset (Fin (2*k))) (hI : I.Nonempty)
    (ht : T.card < k) (hp : ∀ i ∈ I, (finRotate _).symm i ∈ T) (hs : ∀ i ∈ I, finRotate _ i ∈ T) :
    I.card < T.card := by
  let R := finRotate (2*k)
  have h1 : I.map R.toEmbedding ⊆ T := by
    intro i hi; obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi; exact hs j hj
  have h2 : I.map R.symm.toEmbedding ⊆ T := by
    intro i hi; obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi; exact hp j hj
  by_contra! hc
  have he : T=I.map R.symm.toEmbedding := (Finset.eq_of_subset_of_card_le h2 (by simpa using hc)).symm
  have hi := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_32_twostep_large hk I hI (by
    intro i hi
    have hm := hs i hi
    rw [he] at hm
    obtain ⟨a,ha,h⟩ := Finset.mem_map.mp hm
    have heq : a=R (R i) := (R.apply_symm_apply a).symm.trans (congrArg R h)
    exact heq ▸ ha)
  have h := Finset.card_le_card h1; simp only [Finset.card_map] at h; omega

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_34_rot_val {N : ℕ} (hN : 1 < N) (i : Fin N) :
    (finRotate N i).val = if i.val+1 < N then i.val+1 else 0 := by
  cases N with
  | zero => exact i.elim0
  | succ q =>
    rw [coe_finRotate]; split <;> rename_i h
    · subst i; simp
    · have hi := Fin.val_lt_last h
      rw [if_pos (by omega)]

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_35_long_arc {V : Type*} (G : SimpleGraph V) (N : ℕ) (hN : 1 < N)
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
      apply Fin.ext; rw [←finRotate_apply,ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_34_rot_val hN]; dsimp [l]; split <;> omega
    change Z (u+l)=Z q
    congr 1
    calc
      u+l = q+(l+1) := by dsimp [u]; rw [finRotate_apply]; abel
      _ = q := by rw [hl,add_zero]

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_36_cycle_endpoint_caps {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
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
    exact hav (ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_31_attach G k n m hk A W b a hbA hbW ha hAW hA hb P (fun z => hZ (hPC z)) hed
      (h0 ▸ hia.symm) D Finset.sdiff_subset (fun z h => (Finset.mem_sdiff.mp h).2 (hPC z)) hh)
  constructor
  · obtain ⟨P,hp,he,h0,h1⟩ := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_35_long_arc G (2*k) (by omega) Z hc ((finRotate _).symm i)
    have h := cap P hp he (by rw [h0,Equiv.apply_symm_apply])
    rwa [h1] at h
  · obtain ⟨P,hp,he,h0,h1⟩ := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_35_long_arc G (2*k) (by omega) Z hc i
    let Q : Fin (2*k) ↪ V := ⟨fun z => P z.rev,fun _ _ h => Fin.rev_injective (P.injective h)⟩
    have eq0 : (⟨0,by omega⟩ : Fin (2*k)).rev=⟨2*k-1,by omega⟩ := Fin.ext (by simp only [Fin.val_rev,Fin.val_mk] <;> omega)
    have eq1 : (⟨2*k-1,by omega⟩ : Fin (2*k)).rev=⟨0,by omega⟩ := Fin.ext (by simp only [Fin.val_rev,Fin.val_mk] <;> omega)
    have h := cap Q (fun z => hp z.rev) (fun u v heq => (he v.rev u.rev (by simp only [Fin.val_rev]; omega)).symm)
      (by change P _=Z i; rw [eq0,h1])
    change (D.filter (G.Adj (P _))).card < m at h
    rwa [eq1,h0] at h

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_37_distinct_bridges {I V : Type*} [DecidableEq I] [DecidableEq V]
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

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_38_initial_order {V : Type*} [Fintype V] {N : ℕ} (hN : Fintype.card V=N)
    (a b : Fin N) (hab : a ≠ b) (x y : V) (hxy : x ≠ y) :
    ∃ P : Fin N ≃ V, P a=x ∧ P b=y := by
  classical
  let e := (Fintype.equivFinOfCardEq hN).symm
  let Q := e.trans (Equiv.swap (e a) x)
  have ha : Q a=x := by simp [Q]
  have hne : x ≠ Q b := fun h => hab (Q.injective (ha.trans h))
  refine ⟨Q.trans (Equiv.swap (Q b) y),?_,by simp⟩
  simpa only [Equiv.trans_apply,ha] using Equiv.swap_apply_of_ne_of_ne hne hxy

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_39_pivot_cap {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k n m : ℕ) (hk : 2 ≤ k)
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
    apply Fin.ext; rw [←finRotate_apply,ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_34_rot_val (by omega : 1 < 2*k)]; dsimp [l]; split <;> omega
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
  apply ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_31_attach G k n m hk A W r a hrA hrW ha hAW hA hr P hP hpath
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

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_40_reserve_obstruction {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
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

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_41_sparse_flip {V : Type*} [DecidableEq V] (H J : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel J.Adj] (x : V)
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

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_42_greedy {V : Type*} [DecidableEq V] {k : ℕ}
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

private def ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_43_alt_map {V : Type*} {k : ℕ} (X Y : Fin k ↪ V) (i : Fin (2*k)) : V :=
  if i.val%2=0 then X ⟨i.val/2,by omega⟩ else Y ⟨i.val/2,by omega⟩

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_44_open_alternating {V : Type*} (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k)
    (X Y : Fin k ↪ V) (hxy : ∀ i j, Y i ≠ X j)
    (hsame : ∀ i, G.Adj (Y i) (X i))
    (hnext : ∀ i j : Fin k, i.val+1=j.val → G.Adj (X i) (Y j)) :
    ∃ P : Fin (2*k) ↪ V, (∀ i, (∃ j, P i=Y j) ∨ ∃ j, P i=X j) ∧
      (∀ i j : Fin (2*k), i.val+1=j.val → G.Adj (P i) (P j)) ∧
      P ⟨0,by omega⟩=Y ⟨0,by omega⟩ ∧ P ⟨2*k-1,by omega⟩=X ⟨k-1,by omega⟩ := by
  let P : Fin (2*k) ↪ V := ⟨ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_43_alt_map Y X,by
    intro i j h; dsimp [ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_43_alt_map] at h; split at h <;> split at h
    · have hh := congrArg Fin.val (Y.injective h); apply Fin.ext; dsimp at hh; omega
    · exact (hxy _ _ h).elim
    · exact (hxy _ _ h.symm).elim
    · have hh := congrArg Fin.val (X.injective h); apply Fin.ext; dsimp at hh; omega⟩
  refine ⟨P,?_,?_,?_,?_⟩
  · intro i; change (∃ j, ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_43_alt_map Y X i=Y j) ∨ ∃ j, ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_43_alt_map Y X i=X j
    unfold ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_43_alt_map; split
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  · intro a b h
    change G.Adj (ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_43_alt_map Y X a) (ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_43_alt_map Y X b)
    unfold ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_43_alt_map; split <;> split
    · omega
    · have he : (⟨b.val/2,by omega⟩ : Fin k)=⟨a.val/2,by omega⟩ := Fin.ext (by dsimp; omega)
      rw [he]; exact hsame _
    · apply hnext; dsimp; omega
    · omega
  · change ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_43_alt_map Y X ⟨0,by omega⟩=Y ⟨0,by omega⟩; simp [ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_43_alt_map]
  · change ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_43_alt_map Y X ⟨2*k-1,by omega⟩=X ⟨k-1,by omega⟩
    unfold ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_43_alt_map
    rw [if_neg (by dsimp; omega)]
    apply congrArg X; apply Fin.ext; dsimp; omega

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_45_three_order {V : Type*} (u : V) {l j : ℕ} (L : Fin l ↪ V) (E : Fin j ↪ V)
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

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_46_even_linked_double_star_two_block_spine {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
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
  obtain ⟨X,hX0,hXL,hXE⟩ := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_45_three_order x L E hxL hxE hLE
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
  obtain ⟨q,hq0,hql⟩ := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_38_initial_order hQQ (⟨0,by omega⟩ : Fin (l+1)) ⟨l,by omega⟩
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
  obtain ⟨T',hT'⟩ := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_42_greedy K (by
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
  obtain ⟨Y0,hY00,hY0T,hY0T'⟩ := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_45_three_order f T T' htf htf' htt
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
  obtain ⟨P,hP,hpath,h1,h2⟩ := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_44_open_alternating G k (by dsimp [k]; omega) X Y
    (fun i z h => (Finset.mem_sdiff.mp (hX z)).2 (h ▸ hY i)) same next
  have hPW (i) : P i ∈ W := (hP i).elim (fun ⟨i,h⟩ => h ▸ hDW (hY i)) (fun ⟨i,h⟩ => h ▸ (Finset.mem_sdiff.mp (hX i)).1)
  apply ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_31_attach G k n m (by dsimp [k]; omega) A W r a hrA hrW ha hAW hA hr P hPW hpath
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

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_47_even_linked_double_star_two_block_cycle_upper {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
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
    have he := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_40_reserve_obstruction G k n m hk (by omega) r A W (T.map Z) D F hrA hrW hAW hA hr
      (hE.trans hZ) Finset.sdiff_subset hDc (Finset.disjoint_sdiff.mono_left hE) hFD hFc hFa (by
        intro x hx
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
        exact ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_41_sparse_flip Gᶜ G (Z i) D (fun h => (Finset.mem_sdiff.mp h).2 (hzm i))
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
      obtain ⟨P,hP,hpath,hfirst,hlast⟩ := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_35_long_arc Gᶜ (2*k) (by omega) Z hcyc j
      have hPC (z) : P z ∈ C := by obtain ⟨i,hi⟩ := hP z; exact hi ▸ hzm i
      apply hav.2
      apply ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_31_attach Gᶜ k n m hk A W b a hbA hbW ha hAW hA hb P (fun z => hZ (hPC z)) hpath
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
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_39_pivot_cap Gᶜ k n m hk b A W hbA hbW hAW hA hb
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
  have hcaps (i) (hi : i ∈ I) := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_36_cycle_endpoint_caps Gᶜ k n m hk b A W hbA hbW hAW hA hb
    Z hZ hcyc hav.2 i (hBa _ (Finset.mem_filter.mp hi).2)
  have gain := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_33_boundary_gain (by omega : 0 < k) I T hI hTc
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hcaps i hi).1⟩)
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hcaps i hi).2⟩)
  have ht2 : 1 < T.card := by have hz := Finset.card_pos.mpr hI; omega
  have hBT : k+1 ≤ (B \ C).card+T.card := by omega
  have bad (i) (hi : i ∈ T) : (D.filter (fun v => ¬G.Adj (Z i) v)).card ≤ m-1 :=
    ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_41_sparse_flip Gᶜ G (Z i) D (fun h => (Finset.mem_sdiff.mp h).2 (hzm i))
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
    have hit := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_32_twostep_large (by omega : 0 < k) T (Finset.card_pos.mp (by omega)) (by
      intro i hi
      exact hshift (Finset.mem_map.mpr ⟨i,hTM hi,rfl⟩))
    omega
  obtain ⟨x,hx,y,hy,hxy,c,hc,d,hd,hcd,hxc,hyd⟩ := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_37_distinct_bridges T (B \ C) ht2 (by omega)
    (fun i w => G.Adj (Z i) w) each avoid
  let l := k-T.card
  let j := T.card-1
  have hl : 1 ≤ l := by dsimp [l]; omega
  have hj : 1 ≤ j := by dsimp [j]; omega
  have hsum : 1+l+j=k := by dsimp [l,j]; omega
  have hs : l+1 ≤ (B \ C).card := by dsimp [l]; omega
  have hLo : l ≤ (L \ T.map Z).card := by
    have h := Finset.le_card_sdiff (T.map Z) L; simp only [Finset.card_map] at h; dsimp [l]; omega
  obtain ⟨IL,hIL⟩ := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_9_embed_fin (L \ T.map Z) l hLo
  have hcard : Fintype.card ↥T=T.card := Fintype.card_coe _
  obtain ⟨o,ho0,ho1⟩ := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_38_initial_order hcard (⟨0,by omega⟩ : Fin T.card) ⟨1,by omega⟩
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
  exact ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_46_even_linked_double_star_two_block_spine G l j n m hl hj (by omega) r A W D (B \ C) F
    hrA hrW hAW hA hr Finset.sdiff_subset (by simpa only [hsum] using hDc) hBD hs hFD hFc
    (Finset.disjoint_left.mpr fun w hf h => Finset.disjoint_left.mp hBU (Finset.mem_sdiff.mp h).1 (hUF hf))
    hFa (Z x) IL IE (hCW (hzm _)) (fun i => hCW (hLC (hlL i))) (fun i => hCW (hzm (eo i)))
    (fun i h => hlT i (h ▸ hTL x hx)) hxe (fun i z h => hlT i (h ▸ hTL _ (heo z)))
    (fun i w hw => (hcut _ (hlL i) w hw).symm) (bad x hx) (fun i => bad _ (heo i))
    c d hc hd hcd hxc (by change G.Adj (Z (eo _)) d; rw [he0]; exact hyd)

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_48_both_reserves {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k n m : ℕ) (hk : 3 ≤ k) (hm : 2 ≤ m)
    (r b : V) (A W R B : Finset V) (hrA : r ∉ A) (hrW : r ∉ W) (hbA : b ∉ A) (hbW : b ∉ W)
    (hAW : Disjoint A W) (hA : n+1 ≤ A.card) (hr : ∀ a ∈ A, G.Adj r a) (hb : ∀ a ∈ A, Gᶜ.Adj b a)
    (hW : 3*k+2*m-1 ≤ W.card) (hR : R ⊆ W) (hB : B ⊆ W)
    (hrc : k ≤ R.card) (hbc : k ≤ B.card) (rm : m ≤ R.card) (bm : m ≤ B.card)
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
  obtain ⟨F,hFR,hFc,hFp⟩ := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_30_reserve R Ur m hur (by omega)
  obtain ⟨H,hHB,hHc,hHp⟩ := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_30_reserve B Ub m hub (by omega)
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
  · have rev := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_47_even_linked_double_star_two_block_cycle_upper Gᶜ k n m (by omega) hm b r A W Ub R H
      hbA hbW hrA hrW hAW hA hb (by simpa using hr) hW Finset.sdiff_subset rb blue
      (fun v hv => by simpa using (hRdef v (hR hv)).mp hv) (hHB.trans hB) hHc.ge
      (fun v hv => (hBdef v (hB (hHB hv))).mp (hHB hv)) hHp Z (hZ.trans Finset.sdiff_subset) hzb hrc redrest (by simpa using hc)
    simpa only [compl_compl] using rev.symm
  · exact ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_47_even_linked_double_star_two_block_cycle_upper G k n m (by omega) hm r b A W Ur B F
      hrA hrW hbA hbW hAW hA hr hb hW Finset.sdiff_subset br red
      (fun v hv => (hBdef v (hB hv)).mp hv) (hFR.trans hR) hFc.ge
      (fun v hv => (hRdef v (hR (hFR hv))).mp (hFR hv)) hFp Z (hZ.trans Finset.sdiff_subset) hzr hbc bluerest hc

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_49_select_three {V : Type*} [DecidableEq V] (k : ℕ) (hk : 3 ≤ k) (U : Finset V)
    (Z : Fin (2*k) ↪ V) (hexc : (Finset.univ.map Z \ U).card ≤ k-2) :
    ∃ T : Finset (Fin (2*k)), T.card=k ∧ (∀ i ∈ T, Z (finRotate _ i) ∈ U) ∧
      ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ finRotate _ i ∉ T ∧ finRotate _ j ∉ T := by
  classical
  let R := finRotate (2*k)
  let J := Finset.univ.filter (fun i : Fin (2*k) => Z (R i) ∈ U)
  let K := (Finset.univ : Finset (Fin (2*k))) \ J
  have hc : K.card ≤ k-2 := by
    let f := R.toEmbedding.trans Z
    have hsub : K.map f ⊆ (Finset.univ.map Z \ U) := by
      intro x hx; obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨R i,Finset.mem_univ _,rfl⟩,?_⟩
      exact fun hh => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    have hh := Finset.card_le_card hsub
    simp only [Finset.card_map] at hh; omega
  have hcJ : k+2 ≤ J.card := by
    have hh := Finset.le_card_sdiff J (Finset.univ : Finset (Fin (2*k)))
    simp only [Finset.card_univ,Fintype.card_fin] at hh; dsimp [K] at hc; omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
  let D := ({i,R i,R.symm i} : Finset _)
  have hD : D.card ≤ 3 := by
    have hh := Finset.card_insert_le i ({R i,R.symm i} : Finset _)
    have hp : ({R i,R.symm i} : Finset _).card ≤ 2 := Finset.card_le_two
    dsimp [D]; omega
  obtain ⟨j,hj,hjd⟩ := Finset.exists_mem_notMem_of_card_lt_card (show D.card < J.card by omega)
  have hij : i ≠ j := fun he => hjd (by simp [D,he])
  have hjr : j ≠ R i := fun he => hjd (by simp [D,he])
  have hir : i ≠ R j := by
    intro he; apply hjd
    have hh : j=R.symm i := R.eq_symm_apply.mpr he.symm
    simp [D,hh]
  have hfix (q : Fin (2*k)) : q ≠ R q := by
    intro he
    have hh := congrArg Fin.val he
    change q.val=(finRotate _ q).val at hh
    rw [ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_34_rot_val (by omega)] at hh; split at hh <;> omega
  let L := J \ {R i,R j}
  have hL : k ≤ L.card := by
    have hh := Finset.le_card_sdiff ({R i,R j} : Finset _) J
    have hp : ({R i,R j} : Finset _).card ≤ 2 := Finset.card_le_two
    dsimp [L]; omega
  have hSL : ({i,j} : Finset _) ⊆ L := by
    intro q hq; rcases Finset.mem_insert.mp hq with hqi|hq
    · subst q; exact Finset.mem_sdiff.mpr ⟨hi,by simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; exact ⟨hfix i,hir⟩⟩
    · have hqj := Finset.mem_singleton.mp hq; subst q
      exact Finset.mem_sdiff.mpr ⟨hj,by simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; exact ⟨hjr,hfix j⟩⟩
  obtain ⟨T,hST,hTL,hTc⟩ := Finset.exists_subsuperset_card_eq hSL (le_trans Finset.card_le_two (by omega : 2 ≤ k)) hL
  exact ⟨T,hTc,fun q hq => (Finset.mem_filter.mp (Finset.sdiff_subset (hTL hq))).2,
    i,hST (by simp),j,hST (by simp),hij,fun h => (Finset.mem_sdiff.mp (hTL h)).2 (Finset.mem_insert_self _ _),
    fun h => (Finset.mem_sdiff.mp (hTL h)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_50_pure_run {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k n m : ℕ) (hk : 2 ≤ k)
    (A W U : Finset V) (hAW : Disjoint A W) (hA : n+1 ≤ A.card) (hU : U ⊆ W)
    (hUA : ∀ u ∈ U, ∀ a ∈ A, G.Adj u a)
    (J : Fin k ↪ V) (K : Fin (k-1) ↪ V) (u v : V) (hu : u ∈ U) (hv : v ∈ U) (huv : u ≠ v)
    (hJ : ∀ i, J i ∈ W) (hK : ∀ i, K i ∈ W) (hJK : ∀ i j, J i ≠ K j)
    (hJu : ∀ i, J i ≠ u ∧ J i ≠ v) (hKu : ∀ i, K i ≠ u ∧ K i ≠ v)
    (hmid : ∀ i j, G.Adj (J i) (K j))
    (hfirst : G.Adj u (J ⟨0,by omega⟩)) (hlast : G.Adj (J ⟨k-1,by omega⟩) v)
    (F : Finset V) (hF : F ⊆ U) (hc : m ≤ F.card) (huF : u ∉ F) (hvF : v ∉ F)
    (hjF : ∀ i, J i ∉ F) (hkF : ∀ i, K i ∉ F) :
    (even_linked_double_star (k+1) n m).IsContained G := by
  classical
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  obtain ⟨L,hL⟩ := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_9_embed_fin (A.erase a) n (by rw [Finset.card_erase_of_mem ha]; omega)
  obtain ⟨R,hR⟩ := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_9_embed_fin F m hc
  let Xf (i : Fin (n+(k+1))) := if h : i.val < n then L ⟨i.val,h⟩ else if h : i.val < n+k then J ⟨i.val-n,by omega⟩ else a
  let Yf (i : Fin (k+1+m)) := if h0 : i.val=0 then u else if h : i.val < k then K ⟨i.val-1,by omega⟩ else if he : i.val=k then v else R ⟨i.val-(k+1),by omega⟩
  have hne {x y} (hx : x ∈ A) (hy : y ∈ W) : x ≠ y := fun he => Finset.disjoint_left.mp hAW hx (he ▸ hy)
  have hLA (i) : L i ∈ A := (Finset.mem_erase.mp (hL i)).2
  have hX0 (i : Fin (n+(k+1))) (hi : i.val < n) : Xf i=L ⟨i.val,hi⟩ := by simp [Xf,hi]
  have hX1 (i : Fin (n+(k+1))) (hi : n ≤ i.val) (hj : i.val < n+k) : Xf i=J ⟨i.val-n,by omega⟩ := by simp [Xf,show ¬i.val < n by omega,hj]
  have hX2 (i : Fin (n+(k+1))) (hi : n+k ≤ i.val) : Xf i=a := by simp [Xf,show ¬i.val < n by omega,show ¬i.val < n+k by omega]
  have hY0 (i : Fin (k+1+m)) (hi : i.val=0) : Yf i=u := by simp only [Yf,dif_pos hi]
  have hY1 (i : Fin (k+1+m)) (hi : 0 < i.val) (hj : i.val < k) : Yf i=K ⟨i.val-1,by omega⟩ := by simp only [Yf,dif_neg (show i.val ≠ 0 by omega),dif_pos hj]
  have hY2 (i : Fin (k+1+m)) (hi : i.val=k) : Yf i=v := by simp only [Yf,dif_neg (show i.val ≠ 0 by omega),dif_neg (show ¬i.val < k by omega),dif_pos hi]
  have hY3 (i : Fin (k+1+m)) (hi : k < i.val) : Yf i=R ⟨i.val-(k+1),by omega⟩ := by simp only [Yf,dif_neg (show i.val ≠ 0 by omega),dif_neg (show ¬i.val < k by omega),dif_neg (show i.val ≠ k by omega)]
  let X : Fin (n+(k+1)) ↪ V := ⟨Xf,by
    intro i j he
    rcases (show i.val < n ∨ (n ≤ i.val ∧ i.val < n+k) ∨ n+k ≤ i.val by omega) with h|⟨h,g⟩|h <;>
      rcases (show j.val < n ∨ (n ≤ j.val ∧ j.val < n+k) ∨ n+k ≤ j.val by omega) with h'|⟨h',g'⟩|h'
    all_goals first | rw [hX0 i h] at he | rw [hX1 i h g] at he | rw [hX2 i h] at he
    all_goals first | rw [hX0 j h'] at he | rw [hX1 j h' g'] at he | rw [hX2 j h'] at he
    all_goals first
      | have hh := congrArg Fin.val (L.injective he); exact Fin.ext hh
      | have hh := congrArg Fin.val (J.injective he); apply Fin.ext; dsimp at hh; omega
      | exact (hne (hLA _) (hJ _) he).elim
      | exact (hne (hLA _) (hJ _) he.symm).elim
      | exact ((Finset.mem_erase.mp (hL _)).1 he).elim
      | exact ((Finset.mem_erase.mp (hL _)).1 he.symm).elim
      | exact (hne ha (hJ _) he).elim
      | exact (hne ha (hJ _) he.symm).elim
      | apply Fin.ext; omega⟩
  let Y : Fin (k+1+m) ↪ V := ⟨Yf,by
    intro i j he
    rcases (show i.val=0 ∨ (0 < i.val ∧ i.val < k) ∨ i.val=k ∨ k < i.val by omega) with h|⟨h,g⟩|h|h <;>
      rcases (show j.val=0 ∨ (0 < j.val ∧ j.val < k) ∨ j.val=k ∨ k < j.val by omega) with h'|⟨h',g'⟩|h'|h'
    all_goals first | rw [hY0 i h] at he | rw [hY1 i h g] at he | rw [hY2 i h] at he | rw [hY3 i h] at he
    all_goals first | rw [hY0 j h'] at he | rw [hY1 j h' g'] at he | rw [hY2 j h'] at he | rw [hY3 j h'] at he
    all_goals first
      | have hh := congrArg Fin.val (K.injective he); apply Fin.ext; dsimp at hh; omega
      | have hh := congrArg Fin.val (R.injective he); apply Fin.ext; dsimp at hh; omega
      | exact (huv he).elim | exact (huv he.symm).elim
      | exact ((hKu _).1 he).elim | exact ((hKu _).1 he.symm).elim
      | exact ((hKu _).2 he).elim | exact ((hKu _).2 he.symm).elim
      | exact (huF (he ▸ hR _)).elim | exact (huF (he.symm ▸ hR _)).elim
      | exact (hvF (he ▸ hR _)).elim | exact (hvF (he.symm ▸ hR _)).elim
      | exact (hkF _ (he ▸ hR _)).elim | exact (hkF _ (he.symm ▸ hR _)).elim
      | apply Fin.ext; omega⟩
  have hYW (i) : Y i ∈ W := by
    change Yf i ∈ W
    rcases (show i.val=0 ∨ (0 < i.val ∧ i.val < k) ∨ i.val=k ∨ k < i.val by omega) with h|⟨h,g⟩|h|h
    · rw [hY0 i h]; exact hU hu
    · rw [hY1 i h g]; exact hK _
    · rw [hY2 i h]; exact hU hv
    · rw [hY3 i h]; exact hU (hF (hR _))
  apply ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_13_cross_copy (by omega : 0 < k+1) X Y
  · intro i j he; change Xf i=Yf j at he
    rcases (show i.val < n ∨ (n ≤ i.val ∧ i.val < n+k) ∨ n+k ≤ i.val by omega) with h|⟨h,g⟩|h
    · rw [hX0 i h] at he; exact hne (hLA _) (hYW j) he
    · rw [hX1 i h g] at he
      rcases (show j.val=0 ∨ (0 < j.val ∧ j.val < k) ∨ j.val=k ∨ k < j.val by omega) with h'|⟨h',g'⟩|h'|h'
      · rw [hY0 j h'] at he; exact (hJu _).1 he
      · rw [hY1 j h' g'] at he; exact hJK _ _ he
      · rw [hY2 j h'] at he; exact (hJu _).2 he
      · rw [hY3 j h'] at he; exact hjF _ (he ▸ hR _)
    · rw [hX2 i h] at he; exact hne ha (hYW j) he
  · intro i hi; change G.Adj (Yf ⟨0,by omega⟩) (Xf i)
    rw [hY0 _ rfl]
    by_cases h : i.val < n
    · rw [hX0 i h]; exact hUA _ hu _ (hLA _)
    · rw [hX1 i (by omega) (by omega)]
      have he : i.val-n=0 := by omega
      simpa only [he] using hfirst
  · intro j i hj hj' he
    change G.Adj (Yf j) (Xf i)
    by_cases h : j.val < k
    · rw [hY1 j hj h,hX1 i (by omega) (by omega)]; exact (hmid _ _).symm
    · have hjk : j.val=k := by omega
      rw [hY2 j hjk]; rcases he with hi|hi
      · rw [hX1 i (by omega) (by omega)]
        have id : i.val-n=k-1 := by omega
        simpa only [id] using hlast.symm
      · rw [hX2 i (by omega)]; exact hUA _ hv _ ha
  · intro j hj; change G.Adj (Xf ⟨n+(k+1)-1,by omega⟩) (Yf j)
    rw [hX2 _ (by dsimp; omega),hY3 j (by omega)]
    exact (hUA _ (hF (hR _)) _ ha).symm

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_51_corridor {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k n m : ℕ) (hk : 2 ≤ k)
    (A W U S D : Finset V) (hAW : Disjoint A W) (hA : n+1 ≤ A.card) (hU : U ⊆ W)
    (hUc : m+k+2 ≤ U.card) (hUA : ∀ u ∈ U, ∀ a ∈ A, G.Adj u a)
    (hS : S ⊆ W) (hD : D ⊆ W) (hSc : S.card=k) (hDc : k-1 ≤ D.card)
    (hdis : Disjoint S D) (hpure : Disjoint S U ∨ Disjoint D U)
    (u v x y : V) (hu : u ∈ U) (hv : v ∈ U) (huv : u ≠ v)
    (hus : u ∉ S) (hvs : v ∉ S) (hud : u ∉ D) (hvd : v ∉ D)
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hux : G.Adj u x) (hyv : G.Adj y v)
    (hcut : ∀ s ∈ S, ∀ z ∈ D, G.Adj s z) :
    (even_linked_double_star (k+1) n m).IsContained G := by
  classical
  have hty : Fintype.card ↥S=k := by simpa using hSc
  obtain ⟨e,he0,he1⟩ := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_38_initial_order hty (⟨0,by omega⟩ : Fin k) ⟨k-1,by omega⟩
    (fun h => by have hh := congrArg Fin.val h; dsimp at hh; omega)
    (⟨x,hx⟩ : ↥S) ⟨y,hy⟩ (fun h => hxy (congrArg Subtype.val h))
  let J := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hJ (i) : J i ∈ S := (e i).property
  obtain ⟨K,hK⟩ := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_9_embed_fin D (k-1) hDc
  let T := Finset.univ.map K
  have hT (i) : K i ∈ T := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hTD : T ⊆ D := by intro z hz; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz; exact hK i
  let F := ((U \ S) \ T) \ {u,v}
  have hF : F ⊆ U := Finset.sdiff_subset.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)
  have hc : m ≤ F.card := by
    have h1 := Finset.le_card_sdiff S U
    have h2 := Finset.le_card_sdiff T (U \ S)
    have h3 := Finset.le_card_sdiff ({u,v} : Finset V) ((U \ S) \ T)
    have hpair : ({u,v} : Finset V).card ≤ 2 := Finset.card_le_two
    have hcnt : T.card=k-1 := by simp [T]
    change m ≤ ((((U \ S) \ T) \ {u,v}) : Finset V).card
    rcases hpure with hh|hh
    · have eq1 : U \ S=U := Finset.sdiff_eq_self_of_disjoint hh.symm
      rw [eq1] at h2 h3 ⊢; omega
    · have dis : Disjoint (U \ S) T := hh.symm.mono Finset.sdiff_subset hTD
      have eq2 := Finset.sdiff_eq_self_of_disjoint dis
      rw [eq2] at h3 ⊢; omega
  apply ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_50_pure_run G k n m hk A W U hAW hA hU hUA J K u v hu hv huv
    (fun i => hS (hJ i)) (fun i => hD (hK i))
    (fun i j h => Finset.disjoint_left.mp hdis (hJ i) (h ▸ hK j))
    (fun i => ⟨fun he => hus (he ▸ hJ i),fun he => hvs (he ▸ hJ i)⟩)
    (fun i => ⟨fun he => hud (he ▸ hK i),fun he => hvd (he ▸ hK i)⟩)
    (fun i j => hcut _ (hJ i) _ (hK j))
    (by change G.Adj u (e _).val; rw [he0]; exact hux)
    (by change G.Adj (e _).val v; rw [he1]; exact hyv) F hF hc
  · exact fun h => (Finset.mem_sdiff.mp h).2 (by simp)
  · exact fun h => (Finset.mem_sdiff.mp h).2 (by simp)
  · exact fun i h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1).2 (hJ i)
  · exact fun i h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 (hT i)

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_52_pure_red_cycle {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k n m : ℕ) (hk : 3 ≤ k) (hm : 1 ≤ m)
    (r b : V) (A W U : Finset V) (hAW : Disjoint A W)
    (hrA : r ∉ A) (hrW : r ∉ W) (hbA : b ∉ A) (hbW : b ∉ W)
    (hA : n+1 ≤ A.card) (hr : ∀ a ∈ A, G.Adj r a) (hb : ∀ a ∈ A, Gᶜ.Adj b a)
    (hW : 3*k+2*m-1 ≤ W.card) (hU : U ⊆ W) (hUc : m+k+2 ≤ U.card)
    (hUr : ∀ u ∈ U, ∀ a ∈ A, G.Adj u a)
    (hUb : ∀ z ∈ W, z ∉ U → ∃ a ∈ A, Gᶜ.Adj z a)
    (Z : Fin (2*k) ↪ V) (hZ : Finset.univ.map Z ⊆ W)
    (hcyc : ∀ i, G.Adj (Z i) (Z (finRotate _ i)))
    (hexc : (Finset.univ.map Z \ U).card ≤ k-2)
    (hrest : k ≤ ((W \ U) \ Finset.univ.map Z).card) :
    (even_linked_double_star (k+1) n m).IsContained G ∨ (even_linked_double_star (k+1) n m).IsContained Gᶜ := by
  classical
  by_contra hneg
  have hav := not_or.mp hneg
  let C := Finset.univ.map Z
  let B := (W \ U) \ C
  let D := W \ C
  have hC : C.card=2*k := by simp [C]
  have hBW : B ⊆ W := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hBU : Disjoint B U := Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 h'
  have hZm (i) : Z i ∈ C := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  obtain ⟨I,hIc,hpure,i,hi,j,hj,hij,hi',hj'⟩ := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_49_select_three k hk U Z hexc
  let S := I.map Z
  have hSC : S ⊆ C := Finset.map_subset_map.mpr (Finset.subset_univ _)
  have hSc : S.card=k := by simp [S,hIc]
  have hSD : Disjoint S D := Finset.disjoint_sdiff.mono_left hSC
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have hcap (x) (hx : x ∈ S) : (D.filter (fun v => ¬Gᶜ.Adj x v)).card ≤ m-1 := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hx
    apply ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_41_sparse_flip G Gᶜ (Z t) D (fun h => (Finset.mem_sdiff.mp h).2 (hZm t))
      (fun z hn => by simp [SimpleGraph.compl_adj,hn])
    by_contra! hlarge
    obtain ⟨P,hP,hpath,hfirst,hlast⟩ := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_35_long_arc G (2*k) (by omega) Z hcyc t
    have hPC (z) : P z ∈ C := by obtain ⟨j,hj⟩ := hP z; exact hj ▸ hZm j
    apply hav.1
    apply ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_31_attach G k n m (by omega) A W r a hrA hrW ha hAW hA hr P (fun z => hZ (hPC z)) hpath
      (by rw [hfirst]; exact (hUr _ (hpure t ht) a ha).symm) D Finset.sdiff_subset
      (fun z h => (Finset.mem_sdiff.mp h).2 (hPC z))
    rw [hlast]; exact hlarge
  have hDc : k+2*m-1 ≤ D.card := by
    have hh := Finset.le_card_sdiff C W; dsimp [D]; omega
  have hno := even_linked_double_star_dense_neighbors_pure Gᶜ k n m (by omega) hm b A W S D
    hbA hbW hAW hA hb (hSC.trans hZ) Finset.sdiff_subset hSD hSc hDc hcap hav.2
  have hcut (v) (hv : v ∈ S) (w) (hw : w ∈ B) : G.Adj v w := by
    have hwd : w ∈ D := Finset.mem_sdiff.mpr ⟨hBW hw,(Finset.mem_sdiff.mp hw).2⟩
    obtain ⟨a,ha,hwa⟩ := hUb w (hBW hw) ((Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2)
    by_contra hh
    exact hno v hv w hwd ⟨fun he => Finset.disjoint_left.mp hSD hv (he ▸ hwd),hh⟩ a ha hwa
  let u := Z (finRotate (2*k) i)
  let v := Z (finRotate (2*k) j)
  have hu := hpure i hi
  have hv := hpure j hj
  have hus : u ∉ S := by
    intro h; obtain ⟨q,hq,he⟩ := Finset.mem_map.mp h
    exact hi' (Z.injective he ▸ hq)
  have hvs : v ∉ S := by
    intro h; obtain ⟨q,hq,he⟩ := Finset.mem_map.mp h
    exact hj' (Z.injective he ▸ hq)
  apply hav.1
  exact ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_51_corridor G k n m (by omega) A W U S B hAW hA hU hUc hUr (hSC.trans hZ) hBW hSc
    (Nat.le_trans (Nat.sub_le k 1) hrest) (Finset.disjoint_sdiff.mono_left hSC) (Or.inr hBU)
    u v (Z i) (Z j) hu hv (fun h => hij ((finRotate _).injective (Z.injective h)))
    hus hvs (fun h => Finset.disjoint_left.mp hBU h hu) (fun h => Finset.disjoint_left.mp hBU h hv)
    (Finset.mem_map.mpr ⟨i,hi,rfl⟩) (Finset.mem_map.mpr ⟨j,hj,rfl⟩)
    (fun h => hij (Z.injective h)) (hcyc i).symm (hcyc j) hcut

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_53_few_supported {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k n m : ℕ) (hk : 3≤k) (hm : 2 ≤ m) (r b : V) (A W B : Finset V)
    (hrA : r∉A) (hrW : r∉W) (hbA : b∉A) (hbW : b∉W) (aw : Disjoint A W)
    (ac : n+1≤A.card) (red : ∀ a∈A, G.Adj r a) (blue : ∀ a∈A, Gᶜ.Adj b a)
    (wc : 3*k+2*m-1≤W.card) (bw : B⊆W) (kb : k≤B.card) (bm : B.card < m)
    (support : ∀ w∈W, w∈B ↔ ∃ a∈A, Gᶜ.Adj w a)
    (cycle : ∀ X : Finset V, X⊆W → W.card≤X.card+2*m → ∃ Z : Fin (2*k) ↪ V, Finset.univ.map Z⊆X ∧
      ((∀ i, G.Adj (Z i) (Z (finRotate _ i))) ∨ (∀ i, Gᶜ.Adj (Z i) (Z (finRotate _ i))))) :
    (even_linked_double_star (k+1) n m).IsContained G ∨ (even_linked_double_star (k+1) n m).IsContained Gᶜ := by
  classical
  let U := W \ B
  have uc : U.card=W.card-B.card := Finset.card_sdiff_of_subset bw
  have bwu : B=W \ U := by
    ext w
    simp only [U,Finset.mem_sdiff]
    exact ⟨fun h => ⟨bw h,fun c => c.2 h⟩,fun h => Classical.byContradiction fun hn => h.2 ⟨h.1,hn⟩⟩
  have pure (w) (hu : w∈U) (a) (ha : a∈A) : G.Adj w a := by
    have ⟨hw,miss⟩ := Finset.mem_sdiff.mp hu
    by_contra h
    exact miss ((support w hw).mpr ⟨a,ha,fun eq => Finset.disjoint_left.mp aw ha (eq ▸ hw),h⟩)
  have su (w) (hw : w∈W) (neg : w∉U) := (support w hw).mp (bwu ▸ Finset.mem_sdiff.mpr ⟨hw,neg⟩ : w∈B)
  obtain ⟨F,fu,fc⟩ := Finset.exists_subset_card_eq (s:=U) (n:=m) (by omega)
  let X := U \ F
  have xc : X.card=U.card-m := by rw [show X=U \ F from rfl,Finset.card_sdiff_of_subset fu,fc]
  obtain ⟨Z,zin,col⟩ := cycle X (Finset.sdiff_subset.trans (show U⊆W from Finset.sdiff_subset)) (by omega)
  let C := Finset.univ.map Z
  have cz : C⊆U := zin.trans Finset.sdiff_subset
  have cw : C⊆W := cz.trans Finset.sdiff_subset
  have rest : k≤(B \ C).card := by
    have e : B \ C=B := Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_left.mpr (fun w wb wc' =>
      (Finset.mem_sdiff.mp (cz wc')).2 wb))
    rwa [e]
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<A.card by omega)
  rcases col with c|c
  · exact ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_52_pure_red_cycle G k n m hk (by omega) r b A W U aw hrA hrW hbA hbW ac red blue wc
      Finset.sdiff_subset (by omega) pure su Z cw c (by rw [Finset.sdiff_eq_empty_iff_subset.mpr cz];simp)
      (by rwa [←bwu])
  · exact even_linked_double_star_reserved_cycle_upper G k n m (by omega) (by omega) r b A W U B F
      hrA hrW hbA hbW aw ac red blue wc Finset.sdiff_subset bwu pure (fun w h => (support w (bw h)).mp h)
      (fu.trans Finset.sdiff_subset) fc.ge (fun w h => ⟨a,ha,pure w (fu h) a ha⟩) (Or.inr fu) Z cw
      (Finset.disjoint_left.mpr fun w hw wf => (Finset.mem_sdiff.mp (zin hw)).2 wf) (Or.inr rest) c

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_54_even_linked_double_star_mixed_support_all_leaf_counts {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k n m : ℕ) (hk : 3 ≤ k) (hm : 2 ≤ m)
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
  by_cases bm : m≤B.card
  · by_cases rm : m≤R.card
    · exact ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_48_both_reserves G k n m hk hm r b A W R B hrA hrW hbA hbW hAW hA hr hb hW hR hB hrc hbc rm bm hRdef hBdef hcycle
    · have h := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_53_few_supported Gᶜ k n m hk hm b r A W R hbA hbW hrA hrW hAW hA hb (by simpa using hr)
        hW hR hrc (by omega) (by simpa only [compl_compl] using hRdef) (by simpa only [compl_compl,or_comm] using hcycle)
      simpa only [compl_compl] using h.symm
  · exact ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_53_few_supported G k n m hk hm r b A W B hrA hrW hbA hbW hAW hA hr hb hW hB hbc (by omega) hBdef hcycle

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_55_wide_split {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p n m : ℕ) (hp : 4 ≤ p) (hm : 2 ≤ m) (hmn : m ≤ n) (arms : 3 ≤ m ∨ p-1 ≤ n)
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
    have both := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_54_even_linked_double_star_mixed_support_all_leaf_counts G (p-1) n m (by omega) (by omega)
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
    · exact ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_29_even_linked_double_star_fixed_pure_upper G p n m small.1 hmn small.2 hN P A Y H u z ha hy hdis
        hAdj zAdj hed h0 h1 hsep Finset.sdiff_subset (by omega) join
    · have card : 2*n+2*p ≤ Fintype.card V := by omega
      have sh : H⊆Aᶜ := Finset.sdiff_subset
      have ch := Finset.card_compl_add_card A
      have dh := Finset.card_sdiff_of_subset sh
      have le := Finset.card_le_card sh
      have rev := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_14_even_linked_double_star_large_pure_side Gᶜ p n m (by omega) (by omega) (by omega)
        hN A H ha (disjoint_compl_right.mono_right sh) join (by omega) (by omega) (by omega)
      simpa using rev.symm

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_56_wide_src_left {p n m : ℕ} (i : Fin (2*p)) (l : Fin n) (hi : i.val=0) :
    (even_linked_double_star p n m).Adj (.inl i) (.inr (.inl l)) :=
  ⟨by simp,Or.inl (Or.inr (.inl ⟨i,l,hi,.inl ⟨rfl,rfl⟩⟩))⟩

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_57_wide_src_path {p n m : ℕ} (i j : Fin (2*p)) (hij : i.val+1=j.val) :
    (even_linked_double_star p n m).Adj (.inl i) (.inl j) := by
  refine ⟨?_,Or.inl (Or.inl ⟨i,j,rfl,rfl,Or.inl hij⟩)⟩
  intro h; have := congrArg Fin.val (Sum.inl.inj h); omega

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_58_wide_src_right {p n m : ℕ} (i : Fin (2*p)) (l : Fin m) (hi : i.val+1=2*p) :
    (even_linked_double_star p n m).Adj (.inl i) (.inr (.inr l)) :=
  ⟨by simp,Or.inl (Or.inr (.inr ⟨i,l,hi,.inl ⟨rfl,rfl⟩⟩))⟩

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_59_wide_extension {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p n m : ℕ) (hp : 4 ≤ p) (hm : 2 ≤ m) (hmn : m ≤ n) (arms : 3 ≤ m ∨ p-1 ≤ n)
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
  have path (i j) (e : i.val+1=j.val) : G.Adj (P i) (P j) := f.toHom.map_rel' (ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_57_wide_src_path i j e)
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
      rw [←h0]; exact f.toHom.map_rel' (ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_56_wide_src_left _ i rfl)
  have tip (y) (hy : y∈Y) : y∉u::v::T ∧ G.Adj z y := by
    constructor
    · rintro h; obtain ⟨i,rfl⟩ := (mem _).mp h; exact (sep i).2 hy
    · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
      exact f.toHom.map_rel' (ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_58_wide_src_right ⟨2*(p-1)-1,by omega⟩ i (by dsimp; omega))
  obtain ⟨A,sub,size,b,hba,hbu,hloc,hb,out⟩ := even_linked_double_star_shorter_leaf_anchors
    G p n m (by omega) u v z T X Y listLen listNo listPath hz xCard yCard hxy leaf tip red
  let Q := Finset.univ.map P
  let D := (Q ∪ (X∪Y))ᶜ
  have qc : Q.card = 2*(p-1) := by simp [Q]
  have dc : p-1 ≤ D.card := by
    have h := Finset.card_compl_add_card (Q ∪ (X∪Y))
    have h1 := Finset.card_union_le Q (X∪Y)
    have h2 := Finset.card_union_le X Y; dsimp only [D]; omega
  apply ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_55_wide_split G p n m hp hm hmn arms room hN P A Y u z b size yCard (hxy.mono_left sub)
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

private theorem ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_60_even_linked_double_star_recurrence_for_arbitrary_leaf_counts (p n m : ℕ) (hp : 4 ≤ p) (hm : 2 ≤ m) (hmn : m ≤ n) (arms : 3 ≤ m ∨ p-1 ≤ n) :
    let T := even_linked_double_star p n m
    let U := even_linked_double_star (p-1) (n+2) m
    let C := cycleGraph (2*(p-1))
    simple_graph_ramsey_number T T ≤
      max (simple_graph_ramsey_number U U) (n+2*m+3+simple_graph_ramsey_number C C) := by
  classical
  let T := even_linked_double_star p n m
  let U := even_linked_double_star (p-1) (n+2) m
  let C := cycleGraph (2*(p-1))
  let b := simple_graph_ramsey_number C C
  let N := max (simple_graph_ramsey_number U U) (n+2*m+3+b)
  change simple_graph_ramsey_number T T ≤ N
  have low : 3*(p-1)-1 ≤ b := ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_27_even_cycle_lower (p-1) (by omega)
  have cn : n+2*m+3+b ≤ N := le_max_right _ _
  have sn : simple_graph_ramsey_number U U ≤ N := le_max_left _ _
  apply Nat.sInf_le
  refine ⟨by omega,?_⟩
  intro G
  have ub : max (2*(n+2)+2*(p-1)-1) (n+2+2*m+3*(p-1)-1) ≤ simple_graph_ramsey_number U U :=
    even_linked_double_star_ramsey_number_ge (p-1) (n+2) m (by omega) (by omega)
  have step (K : SimpleGraph (Fin N)) (short : U.IsContained K) : T.IsContained K ∨ T.IsContained Kᶜ := by
    apply ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_59_wide_extension K p n m hp hm hmn arms
      (Or.inr (by rw [Fintype.card_fin]; omega))
      (by rw [Fintype.card_fin]; omega) short
    intro S hS
    apply ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_26_cycle_order K (p-1) (by omega) S
    rw [Fintype.card_fin] at hS
    change b ≤ S.card; omega
  rcases simple_graph_ramsey_property_mono U U sn (ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_24_at_ramsey U) G with h|h
  · exact step G h
  · simpa using (step Gᶜ h).symm

theorem even_linked_double_star_unrestricted_spine_recurrence (p n m : ℕ) (hp : 4 ≤ p) (hm : 2 ≤ m) (hmn : m ≤ n) :
    let T := even_linked_double_star p n m
    let U := even_linked_double_star (p-1) (n+2) m
    let C := cycleGraph (2*(p-1))
    simple_graph_ramsey_number T T ≤
      max (simple_graph_ramsey_number U U) (n+2*m+3+simple_graph_ramsey_number C C) := by
  by_cases covered : 3 ≤ m ∨ p-1 ≤ n
  · exact ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_60_even_linked_double_star_recurrence_for_arbitrary_leaf_counts p n m hp hm hmn covered
  · exact ds1321_late_even_linked_double_star_unrestricted_spine_recurrence_28_even_linked_double_star_all_arm_ramsey_recurrence p n m hp hm hmn (by omega)
