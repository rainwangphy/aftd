import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsPrivateCriticalTests
import AFTD.Kb.GameTheoryEconomics.MmsPrivateBlockerMatching
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsPrivatePairContactReserve
import AFTD.Kb.GameTheoryEconomics.MmsPrivateClearTests

/-!
# mms_private_split_reserve

Topic: fair_division   Node: 7cdd7211fc82

Provenance: original. Related work: Private label preselection for OP-4106 IN-2732, motivated by the discrete reduction of arXiv:2612.31277 and arXiv:2502.05141. See state/campaigns/subadditive_half_mms/session9.md. This is an intermediate problem introduced here.

Fix types ι, β, α, τ with decidable equality. The types ι, β, τ are finite. Set k = card ι. Assume k+2 ≤ card τ, k ≤ card β, and 0 < card β. The fixed players x of type ι have finite sets C x and P x of goods of type α, predicates W x on finite sets, and Boolean colors c x. Each alternative e of type β has finite sets p e and Q e of goods and a predicate Z e on finite sets. For every x assume mms_self_dual (C x) (W x), P x ⊆ C x and W x (P x). For all distinct x,y assume P x disjoint from C y, and if c x = c y also assume C x disjoint from C y. The p e are pairwise disjoint for distinct e. Each p e is disjoint from all P x and from Q e. Each Q e is disjoint from all C x. For each e assume mms_self_dual (p e ∪ Q e) (Z e) and Z e (Q e). Fix finite sets X of fixed players and Y of alternatives with |X| ≤ 1 and |Y| ≤ 1. For every e outside Y, every x outside X and every family D : τ → Finset α pairwise disjoint at distinct indices assume the following implication. Call H active if for some two distinct i,j in τ, W x wins on both H ∪ (P x ∩ D i) and H ∪ (P x ∩ D j). If p e is active then for every finite set H of goods at least one of p e ∩ H and p e minus H is active. Then there exists one e in β such that for every D : τ → Finset α pairwise disjoint at distinct indices there exist an index j of type τ and two families S,T of finite sets indexed by Option ι such that each W x wins on both S (some x) and T (some x), Z e wins on S none and T none, within each family sets at distinct indices are disjoint, and the intersection of the union of S with D j is disjoint from the union of T. The type τ is fixed before selecting e.
-/

theorem mms_private_split_reserve {ι β α τ : Type}
    [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq τ]
    [Fintype ι] [Fintype β] [Fintype τ]
    (C P : ι → Finset α) (W : ι → Finset α → Prop) (c : ι → Bool)
    (p : β → Finset α) (Q : β → Finset α) (Z : β → Finset α → Prop)
    (X : Finset ι) (Y : Finset β) :
    X.card ≤ 1 → Y.card ≤ 1 →
    Fintype.card ι + 2 ≤ Fintype.card τ →
    Fintype.card ι ≤ Fintype.card β → 0 < Fintype.card β →
    (∀ x, mms_self_dual (C x) (W x)) →
    (∀ x, P x ⊆ C x ∧ W x (P x)) →
    (Pairwise fun x y => Disjoint (P x) (C y)) →
    (∀ x y, x ≠ y → c x = c y → Disjoint (C x) (C y)) →
    (Pairwise fun e f => Disjoint (p e) (p f)) →
    (∀ e x, Disjoint (p e) (P x)) → (∀ e, Disjoint (p e) (Q e)) →
    (∀ e x, Disjoint (Q e) (C x)) →
    (∀ e, mms_self_dual (p e ∪ Q e) (Z e)) → (∀ e, Z e (Q e)) →
    (∀ (e : β) (x : ι) (D : τ → Finset α), e ∉ Y → x ∉ X → Pairwise (fun i j => Disjoint (D i) (D j)) →
      let active := fun H : Finset α =>
        ∃ i j, i ≠ j ∧ W x (H ∪ (P x ∩ D i)) ∧ W x (H ∪ (P x ∩ D j))
      active (p e) → ∀ H, active (p e ∩ H) ∨ active (p e \ H)) →
    ∃ e, ∀ D : τ → Finset α, (Pairwise fun i j => Disjoint (D i) (D j)) →
      ∃ (j : τ) (S T : Option ι → Finset α),
        (∀ x, W x (S (some x)) ∧ W x (T (some x))) ∧ Z e (S none) ∧ Z e (T none) ∧
        (Pairwise fun x y => Disjoint (S x) (S y)) ∧
        (Pairwise fun x y => Disjoint (T x) (T y)) ∧
        Disjoint ((Finset.univ.biUnion S) ∩ D j) (Finset.univ.biUnion T) := by
  classical
  intro hx hy size many pos dual own apart paint sep stay pq free guest ready strong
  let B : MmsPins.Board ι β α :=
    ⟨C,P,W,c,p,fun _ => ∅,Q,Z,dual,own,apart,paint,sep,stay,pq,free,guest,ready⟩
  by_contra no
  have fail : ∀ e, ∃ D : τ → Finset α, Pairwise (fun i j => Disjoint (D i) (D j)) ∧
      ¬ MmsPins.works B e D := by
    intro e
    by_contra nn
    apply no
    refine ⟨e,fun D d => Classical.byContradiction fun w => nn ⟨D,d,w⟩⟩
  choose E ds bad using fail
  obtain ⟨V,L,G,v0,t0,_,sub,_,h⟩ :=
    MmsRelay.consequences (B:=B) size many pos ds bad
  have avoid {δ : Type} [DecidableEq δ] (T H : Finset δ) (z : T.Nonempty)
      (k : H.card ≤ 1) : ∃ y ∈ T, ∀ x ∈ T, x ≠ y → x ∉ H := by
    by_cases n : ∃ t ∈ T, t ∈ H
    · obtain ⟨y,p,q⟩ := n
      exact ⟨y,p,fun x _ m r => m (Finset.card_le_one.mp k x r y q)⟩
    obtain ⟨y,p⟩ := z
    exact ⟨y,p,fun x l _ g => n ⟨x,l,g⟩⟩
  obtain ⟨r,y,rv⟩ := avoid V X v0 hx
  obtain ⟨a,u,al⟩ := avoid L Y t0 hy
  obtain ⟨f,inj,g⟩ := (h a u r y).1
  obtain ⟨x,m,i,j,n,p0,p1⟩ := MmsRelay.damage ds (fun x m => (g x m).2.2) ((h a u r y).2 f inj g)
  let e := f x
  have hot : MmsPins.active B E e x (B.p e) :=
    MmsRelay.activeWhole (sub _) (g x m).2.2
  have full : MmsPins.strong B E e x :=
    strong e x _ (al e (g x m).1 (g x m).2.1)
      (rv x (Finset.mem_erase.mp m).2 (Finset.mem_erase.mp m).1) (ds e) hot
  have t := (full (E a i)).resolve_right p0
  have v := (full (E a j)).resolve_right p1
  obtain ⟨l,_,_,p,_⟩ := t
  obtain ⟨k,b,q⟩ := MmsPins.hot.next v l
  have z := ds a n
  have w := ds e b
  have s := B.stay e x
  apply ((B.dual x).2 _).mp p
  apply (B.dual x).1 _ _ _ ((mms_self_dual_local (B.dual x) _).mpr q)
  simp only [Finset.subset_iff,Finset.disjoint_left,Finset.mem_inter,Finset.mem_union,
    Finset.mem_sdiff] at z w s ⊢
  grind
