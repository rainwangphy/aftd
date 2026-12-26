import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsPrivatePaletteReduction
import AFTD.Kb.GameTheoryEconomics.MmsPrivateFragmentSelection
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_private_fragment_reserve

Topic: fair_division   Node: 926419013cd8

Provenance: original. Related work: OP-4106, IN-2739, private two-color advance selection. See state/campaigns/subadditive_half_mms/fragments.md and twohits.md. Motivated by arXiv:2612.31277 §4 and arXiv:2502.05141. For the spread method compare arXiv:2203.13379 and arXiv:2209.11347. OP-4106, IN-2739. Alternating picks as in arXiv:2506.21493 Theorem 13 and Corollary 14, adapted to contact grants. See state/campaigns/subadditive_half_mms/picking.md.

Fix types ι, β, α, τ with decidable equality. The types ι, β, τ are finite. Set k = card ι. Assume k+2 ≤ card τ. Fix natural numbers t,d,q with 2 ≤ t, 1 ≤ k ≤ t^2, 4096*d < q, t*(65*q*t*k+1)^2 ≤ 2^d and 65*q*t*k ≤ card β. The fixed players x of type ι have finite sets C x and P x of goods of type α, predicates W x on finite sets, and Boolean colors c x. Each alternative e of type β has finite sets p e and Q e of goods and a predicate Z e on finite sets. For every x assume mms_self_dual (C x) (W x), P x ⊆ C x and W x (P x). For all distinct x,y assume P x disjoint from C y, and if c x = c y also assume C x disjoint from C y. The p e are pairwise disjoint for distinct e. Each p e is disjoint from all P x and from Q e. Each Q e is disjoint from all C x. For each e assume mms_self_dual (p e ∪ Q e) (Z e) and Z e (Q e). Then there exists one e in β such that for every D : τ → Finset α pairwise disjoint at distinct indices there exist an index j of type τ and two families S,T of finite sets indexed by Option ι such that each W x wins on both S (some x) and T (some x), Z e wins on S none and T none, within each family sets at distinct indices are disjoint, and the intersection of the union of S with D j is disjoint from the union of T. The type τ is fixed before selecting e.
-/

theorem mms_private_fragment_reserve {ι β α τ : Type}
    [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq τ]
    [Fintype ι] [Fintype β] [Fintype τ]
    (C P : ι → Finset α) (W : ι → Finset α → Prop) (c : ι → Bool)
    (p : β → Finset α) (Q : β → Finset α) (Z : β → Finset α → Prop) (t d q : ℕ) :
    Fintype.card ι + 2 ≤ Fintype.card τ →
    2 ≤ t → 0 < Fintype.card ι → Fintype.card ι ≤ t^2 →
    4096*d < q → t*(65*q*t*Fintype.card ι+1)^2 ≤ 2^d →
    65*q*t*Fintype.card ι ≤ Fintype.card β →
    (∀ x, mms_self_dual (C x) (W x)) →
    (∀ x, P x ⊆ C x ∧ W x (P x)) →
    (Pairwise fun x y => Disjoint (P x) (C y)) →
    (∀ x y, x ≠ y → c x = c y → Disjoint (C x) (C y)) →
    (Pairwise fun e f => Disjoint (p e) (p f)) →
    (∀ e x, Disjoint (p e) (P x)) → (∀ e, Disjoint (p e) (Q e)) →
    (∀ e x, Disjoint (Q e) (C x)) →
    (∀ e, mms_self_dual (p e ∪ Q e) (Z e)) → (∀ e, Z e (Q e)) →
    ∃ e, ∀ D : τ → Finset α, (Pairwise fun i j => Disjoint (D i) (D j)) →
      ∃ (j : τ) (S T : Option ι → Finset α),
        (∀ x, W x (S (some x)) ∧ W x (T (some x))) ∧ Z e (S none) ∧ Z e (T none) ∧
        (Pairwise fun x y => Disjoint (S x) (S y)) ∧
        (Pairwise fun x y => Disjoint (T x) (T y)) ∧
        Disjoint ((Finset.univ.biUnion S) ∩ D j) (Finset.univ.biUnion T) := by
  intro size t0 k0 k1 gap power m
  exact mms_private_palette_reduction C P W c p Q Z size
    (mms_private_fragment_selection (β:=β) c t d q t0 k0 k1 gap power m)
