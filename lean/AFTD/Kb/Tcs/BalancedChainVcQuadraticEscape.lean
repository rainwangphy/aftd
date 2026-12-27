import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainVcClosure
import AFTD.Kb.Tcs.BalancedChainVcLinearObstruction
import AFTD.Kb.Tcs.BalancedChainSparseGrid
import AFTD.Kb.Tcs.BalancedChainSliceExchange
import AFTD.Kb.Tcs.BalancedChainVcInterpolate
import AFTD.Kb.Tcs.BalancedChainPreviousGrid
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# balanced_chain_vc_quadratic_escape

Topic: combinatorics   Node: d9bd754dc964

Provenance: original. Related work: Step towards balanced_chain_quadratic, OP-4444, on the size question in Section 7 of arXiv:2612.39219.

For each fixed VC dimension bound r there is a positive integer q such that for every prime p larger than q and d equal to (q+1)p, any family on 2d labels serving all balanced signings with saturated chains of discrepancy at most one has at least p squared divided by two members outside every family of VC dimension at most r.
-/

open Finset in
theorem balanced_chain_vc_quadratic_escape (r : ℕ) :
    ∃ q : ℕ, 0 < q ∧ ∀ p : ℕ, p.Prime → q < p → ∀ d : ℕ, d = (q+1)*p →
      ∀ F : Finset (Finset (Fin (2*d))),
        (∀ Y : Finset (Fin (2*d)), Y.card = d →
          ∃ A : Fin (2*d+1) → Finset (Fin (2*d)), Monotone A ∧
            ∀ i, A i ∈ F ∧ (A i).card = i.val ∧
              i.val ≤ 2*(A i ∩ Y).card + 1 ∧ 2*(A i ∩ Y).card ≤ i.val + 1) →
        ∀ G : Finset (Finset (Fin (2*d))), G.vcDim ≤ r → p*p ≤ 2*(F \ G).card := by
  classical
  obtain ⟨s,close⟩ := balanced_chain_vc_closure r
  obtain ⟨c,hc,block⟩ := balanced_chain_vc_linear_obstruction s
  let q := 2*c
  have hq : 0 < q := by unfold q; omega
  refine ⟨q,hq,?_⟩
  intro p hp qp d hd F cover G hr
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨H,hs,fill⟩ := close _ G hr
  have ct : 4*p ≤ 2*d/c := by
    apply (Nat.le_div_iff_mul_le hc).mpr
    rw [hd]
    unfold q
    nlinarith
  have cn : c ≤ 2*d := by
    have := Nat.le_mul_of_pos_right (q+1) hp.pos
    have qeq : q = 2*c := rfl
    omega
  obtain ⟨T,ts,forbid⟩ := block d cn H hs
  by_contra! few
  obtain ⟨j,hj,jp,rare⟩ := balanced_chain_sparse_grid hp.two_le (F \ G) few
  let E := (F \ G).filter (fun S => S.card/2 % p = j)
  have av : ∀ S ∈ E, ¬p ∣ S.card/2 := by
    intro S h e
    have := (mem_filter.mp h).2
    rw [Nat.mod_eq_zero_of_dvd e] at this
    omega
  obtain ⟨Y,sz,small,small',no⟩ := balanced_chain_slice_exchange hq qp
    (congrArg (2*·) hd) T (ts.trans hd) E rare av
  obtain ⟨A,mono,bounds⟩ := cover Y (sz.trans hd.symm)
  obtain ⟨B,mb,bc,agree⟩ := balanced_chain_vc_interpolate G H fill A mono
    (fun i => (bounds i).2.1)
  apply forbid
  refine ⟨B,mb,?_⟩
  intro i
  refine ⟨(bc i).1,(bc i).2,?_⟩
  obtain ⟨z,le,near,grid⟩ := balanced_chain_previous_grid hj jp (2*d) i
  obtain ⟨mem,card,l,u⟩ := bounds z
  have checkpoint : A z ∈ insert ∅ (insert univ G) := by
    rcases grid with zero | ⟨even,res⟩
    · exact mem_insert.mpr (Or.inl (card_eq_zero.mp (card.trans zero)))
    · apply mem_insert_of_mem
      apply mem_insert_of_mem
      by_contra bad
      have he : A z ∈ E := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem,bad⟩,by rw [card,res]⟩
      apply no _ he
      rw [card]
      omega
  have eq := agree z checkpoint
  have inc : A z ⊆ B i := by rw [← eq]; exact mb le
  have st : (A z ∩ Y).card ≤ (B i ∩ T).card + p := by
    have sub : A z ∩ Y ⊆ (B i ∩ T) ∪ (Y \ T) := by
      intro x hx
      obtain ⟨a,y⟩ := mem_inter.mp hx
      by_cases e : x ∈ T
      · exact mem_union_left _ (mem_inter.mpr ⟨inc a,e⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨y,e⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left small' _))
  have ut : (B i ∩ T).card ≤ (A z ∩ Y).card + p + (i.val - z.val) := by
    have sub : B i ∩ T ⊆ ((A z ∩ Y) ∪ (T \ Y)) ∪ (B i \ A z) := by
      intro x hx
      obtain ⟨a,t⟩ := mem_inter.mp hx
      by_cases e : x ∈ A z
      · apply mem_union_left
        by_cases w : x ∈ Y
        · exact mem_union_left _ (mem_inter.mpr ⟨e,w⟩)
        exact mem_union_right _ (mem_sdiff.mpr ⟨t,w⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨a,e⟩)
    apply (card_le_card sub).trans
    apply (card_union_le _ _).trans
    rw [card_sdiff_of_subset inc,(bc i).2,card]
    exact Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_left small _)) _
  have zi : z.val ≤ i.val := le
  have even : z.val % 2 = 0 := by rcases grid with a|a; omega; exact a.1
  constructor <;> omega
