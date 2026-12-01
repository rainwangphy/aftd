import AFTD.Prelude
import AFTD.Kb.Tcs.EvenLinkedDoubleStar
import AFTD.Kb.Tcs.Order

/-!
# even_linked_double_star_isBipartiteWith

Topic: combinatorics   Node: dcfa3f6a5c41

Provenance: helper lemma. arXiv:2611.19632, Section 2

For any p ≥ 1 and natural numbers n and m, the even-linked double star S_{2p}(n, m) admits a bipartition into two disjoint sets of vertices of sizes n + p and m + p that together cover all vertices.
-/

open SimpleGraph Classical

/-- The even-linked double star S_{2p}(n, m) is bipartite with parts of cardinality n + p and m + p. -/
theorem even_linked_double_star_isBipartiteWith (p n m : ℕ) (hp : 1 ≤ p) :
    ∃ (X Y : Finset (Fin (2 * p) ⊕ Fin n ⊕ Fin m)),
      (even_linked_double_star p n m).IsBipartiteWith (X : Set (Fin (2 * p) ⊕ Fin n ⊕ Fin m)) (Y : Set (Fin (2 * p) ⊕ Fin n ⊕ Fin m)) ∧
      X ∪ Y = Finset.univ ∧ X.card = n + p ∧ Y.card = m + p := by
  classical
  let V := Fin (2*p) ⊕ Fin n ⊕ Fin m
  let parity (v : V) : Bool := match v with
    | .inl i => decide (i.val%2=1)
    | .inr (.inl _) => true
    | .inr (.inr _) => false
  let X := Finset.univ.filter fun v => parity v=true
  let Y := Xᶜ
  have mx (v : V) : v∈X ↔ parity v=true := by simp [X]
  have my (v : V) : v∈Y ↔ parity v=false := by simp [Y,mx]
  have count (b : ℕ) (hb : b < 2) : (Finset.univ.filter (fun i : Fin (2*p) => i.val%2=b)).card=p := by
    let e : Fin p ↪ Fin (2*p) := ⟨fun i => ⟨2*i.val+b,by omega⟩,fun i j eq => by
      have h := congrArg Fin.val eq; apply Fin.ext; change 2*i.val+b=2*j.val+b at h; omega⟩
    have eq : Finset.univ.filter (fun i : Fin (2*p) => i.val%2=b)=Finset.univ.map e := by
      ext i; constructor
      · intro h; have h' := (Finset.mem_filter.mp h).2
        exact Finset.mem_map.mpr ⟨⟨i.val/2,by omega⟩,Finset.mem_univ _,Fin.ext (by change 2*(i.val/2)+b=i.val; omega)⟩
      · intro h; obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change (2*j.val+b)%2=b; omega⟩
    simp [eq]
  have bip : ∀ ⦃v w : V⦄, (even_linked_double_star p n m).Adj v w → parity v≠parity w := by
    intro v w edge
    rcases edge.2 with h|h <;>
      rcases h with ⟨i,j,rfl,rfl,edge⟩ | ⟨i,j,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ | ⟨i,j,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    all_goals dsimp [parity]
    all_goals by_cases odd : i.val%2=1 <;> simp [odd] <;> omega
  have xcard : X.card=n+p := by
    let o : Fin (2*p) ↪ V := Function.Embedding.inl
    let l : Fin n ↪ V := Function.Embedding.inl.trans Function.Embedding.inr
    let O := (Finset.univ.filter (fun i : Fin (2*p) => i.val%2=1)).map o
    let L := Finset.univ.map l
    have oo (i : Fin (2*p)) : o i=Sum.inl i := rfl
    have ll (a : Fin n) : l a=Sum.inr (Sum.inl a) := rfl
    have eq : X=O∪L := by
      ext v; cases v with
      | inl i =>
        simp [X,parity,O,L,oo,ll] <;> exact ⟨fun h => ⟨i,h,rfl⟩,fun ⟨a,h,eq⟩ => Sum.inl.inj eq ▸ h⟩
      | inr v => cases v <;> simp [X,parity,O,L,oo,ll] <;> (intro x h; cases h)
    have dis : Disjoint O L := Finset.disjoint_left.mpr (by
      intro v h h'; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h; obtain ⟨j,_,eq⟩ := Finset.mem_map.mp h'; cases eq)
    rw [eq,Finset.card_union_of_disjoint dis]
    simp [O,L,count 1 (by omega),Nat.add_comm]
  refine ⟨X,Y,⟨by simpa only [Finset.disjoint_coe] using (disjoint_compl_right : Disjoint X Y),?_⟩,
    by simp [Y],xcard,?_⟩
  · intro v w e
    change (v∈X ∧ w∈Y) ∨ (v∈Y ∧ w∈X)
    simp only [mx,my]
    have ne := bip e; cases h₁ : parity v <;> cases h₂ : parity w <;> simp_all
  · have total := Finset.card_compl_add_card X
    change Y.card+X.card=Fintype.card V at total
    simp only [V,Fintype.card_sum,Fintype.card_fin,xcard] at total
    omega
