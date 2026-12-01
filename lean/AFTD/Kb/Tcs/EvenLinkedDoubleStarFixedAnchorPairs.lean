import AFTD.Prelude
import AFTD.Kb.Tcs.EvenLinkedDoubleStar
import AFTD.Kb.Tcs.EvenLinkedDoubleStarLeavesOnSpine
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# even_linked_double_star_fixed_anchor_pairs

Topic: combinatorics   Node: 95351bee5409

Provenance: helper lemma. Structural reductions for OP-1853 from https://arxiv.org/abs/2611.19632, particularly its polarized pair and shorter-tree construction. The diagonal even-cycle input, where assumed, is the upper bound in https://doi.org/10.1016/0012-365X(74)90151-4.

Fix n+1 and m disjoint leaves at the ends of a simple path on 2p−2 vertices in a graph on n+2m+3p−1 vertices, with p at least two. If the corresponding linked star of path order 2p is absent, there are p−1 disjoint pairs outside the large leaf set and at least p+m−1 other vertices outside that set, each with a complement-color neighbor in every pair.
-/

open SimpleGraph Classical Fin.NatCast
open scoped BigOperators
private def ds1321_fixed_anchor_pairs_fixed_spine {V : Type*} (G : SimpleGraph V) {l : ℕ} (hl : 0 < l)
    (P : Fin l ↪ V) (A Y : Finset V) (x z : V) : Prop :=
  (∀ i j : Fin l, i.val+1=j.val → G.Adj (P i) (P j)) ∧ P ⟨0,hl⟩=x ∧ P ⟨l-1,by omega⟩=z ∧ ∀ i, P i∉A ∧ P i∉Y

private theorem ds1321_fixed_anchor_pairs_insert_vertex {V : Type*} (G : SimpleGraph V) (l : ℕ)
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

private def ds1321_fixed_anchor_pairs_pair_index {k l : ℕ} (h : 2*k ≤ l) : Fin k × Bool ↪ Fin l where
  toFun a := ⟨2*a.1.val+(if a.2 then 1 else 0),by split <;> omega⟩
  inj' := by
    rintro ⟨i,b⟩ ⟨j,c⟩ he
    have eq := congrArg Fin.val he
    change 2*i.val + (if b then 1 else 0) = 2*j.val + (if c then 1 else 0) at eq
    cases b <;> cases c <;> simp only [Bool.false_eq_true,if_false,if_true,Fin.val_mk,Nat.add_zero] at eq
    all_goals first | omega | exact Prod.ext (show i=j from Fin.ext (by change i.val=j.val; omega)) rfl

private theorem ds1321_fixed_anchor_pairs_pair_or_insert {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    {l k n m : ℕ} (hk : 1 ≤ k) (hl : 2*k ≤ l) (hl' : l ≤ 2*k+1)
    (N : ℕ) (hN : Fintype.card V=n+2*m+3*(k+1)-1) (hNl : N=k+m)
    (P : Fin l ↪ V) (A Y : Finset V) (x z : V) (hA : A.card=n+1) (hY : Y.card=m)
    (hp : ds1321_fixed_anchor_pairs_fixed_spine G (by omega : 0 < l) P A Y x z) :
    (∃ D : Finset V, D⊆Aᶜ ∧ N ≤ D.card ∧ ∃ Z : Fin k × Bool ↪ V,
      (∀ i, Z i∉A) ∧ (∀ i, Z i∉D) ∧ ∀ d∈D, ∀ i, ∃ b, Gᶜ.Adj d (Z (i,b))) ∨
      ∃ Q : Fin (l+1) ↪ V, ds1321_fixed_anchor_pairs_fixed_spine G (by omega : 0 < l+1) Q A Y x z := by
  classical
  let Z := (ds1321_fixed_anchor_pairs_pair_index hl).trans P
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
    obtain ⟨Q,hQ,h0,h1,hmem⟩ := ds1321_fixed_anchor_pairs_insert_vertex G l P hp.1 (2*i.val) (by omega) d off
      (by rw [←e0]; exact (ed false).symm) (by rw [←e1]; exact ed true)
    refine Or.inr ⟨Q,hQ,h0.trans hp.2.1,?_,?_⟩
    · simpa using h1.trans hp.2.2.1
    · intro i; rcases hmem i with ⟨j,he⟩|he
      · rw [←he]; exact hp.2.2.2 j
      · rw [he]; exact ⟨(hd _ hd').1,(hd _ hd').2.1⟩

theorem even_linked_double_star_fixed_anchor_pairs {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) (p n m : ℕ) (hp : 2 ≤ p) (hN : Fintype.card V=n+2*m+3*p-1)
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
  have hn' : Fintype.card V=n+2*m+3*(k+1)-1 := by rw [he]; exact hN
  have init : ds1321_fixed_anchor_pairs_fixed_spine G (by dsimp [k]; omega : 0 < 2*k) P A Y x z := ⟨hed,h0,h1,hsep⟩
  rcases ds1321_fixed_anchor_pairs_pair_or_insert G (by dsimp [k]; omega : 1 ≤ k) (le_refl _) (by omega) (p+m-1) hn' (by omega) P A Y x z ha hy init with h|⟨Q,hQ⟩
  · exact h
  rcases ds1321_fixed_anchor_pairs_pair_or_insert G (by dsimp [k]; omega : 1 ≤ k) (by omega : 2*k ≤ 2*k+1) (le_refl _) (p+m-1) hn' (by omega) Q A Y x z ha hy hQ with h|⟨T,hT⟩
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
