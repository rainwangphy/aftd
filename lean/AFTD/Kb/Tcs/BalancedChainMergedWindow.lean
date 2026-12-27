import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainPinnedLibrary
import AFTD.Kb.Tcs.BalancedChainProfilePins
import AFTD.Kb.Tcs.BalancedChainRectangleTrim
import AFTD.Kb.Tcs.BalancedChainSplitIncrement
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# balanced_chain_merged_window

Topic: combinatorics   Node: 33fb87f17909

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

For each C some positive L,M have the following property on 2(p+t) sites with p prime, 0 < h ≤ t, p ≤ 3t, 6h ≤ p, t+3h ≤ k and k+3ML+3h ≤ p. Consider at most Ch trials listing pairs of prefix families at 3M successive half-ranks starting at k with spacing L. Suppose each half-set admits a single trial and two increasing sequences of disjoint sets with the prescribed equal sizes and balanced unions. Then the sum over M consecutive triples of the sizes of any relations containing all products within the triple exceeds ChM.
-/

open Finset in
set_option maxHeartbeats 3300000 in
theorem balanced_chain_merged_window (C : ℕ) :
    ∃ L M : ℕ, 0 < L ∧ 0 < M ∧ ∀ {p t h k : ℕ} [Fact p.Prime],
      0 < h → p ≤ 3*t → h ≤ t → 6*h ≤ p → t + 3*h ≤ k → k + 3*M*L + 3*h ≤ p →
      ∀ {ι : Type} (I : Finset ι)
      (A B : ι → ℕ → Finset (Finset (Fin (2*(p+t)))))
      (E : ℕ → Finset (Finset (Fin (2*(p+t))) × Finset (Fin (2*(p+t))))),
      I.card ≤ C*h →
      (∀ r ∈ I, ∀ j < M, ∀ i ≤ 2, A r (3*j+i) ×ˢ B r (3*j+i) ⊆ E j) →
      (∀ Y : Finset (Fin (2*(p+t))), Y.card = p+t →
        ∃ r ∈ I, ∃ a b : ℕ → Finset (Fin (2*(p+t))), Monotone a ∧ Monotone b ∧
          ∀ c < 3*M, a c ∈ A r c ∧ b c ∈ B r c ∧
            (Y ∩ (a c ∪ b c)).card = k+c*L ∧
            (a c).card = k+c*L ∧ (b c).card = k+c*L ∧ Disjoint (a c) (b c)) →
      C*h*M < ∑ j ∈ range M, (E j).card := by
  classical
  obtain ⟨L,lp,lib⟩ := balanced_chain_pinned_library (2*C)
  let D := 256*L*C+1
  let H := 1536*L*D*C+1
  obtain ⟨M,mp,choosePins⟩ := balanced_chain_profile_pins (D*D) L H lp (Nat.succ_pos _)
  refine ⟨L,M,lp,mp,?_⟩
  intro p t h k _ hp tp ht six lo hi ι I A B E num full serve
  by_contra! cost
  let G := (range M).filter (fun j => (E j).card ≤ 2*C*h)
  have gs : G ⊆ range M := filter_subset _ _
  have many : M ≤ 2*G.card := by
    let T := (range M).filter (fun j => ¬ (E j).card ≤ 2*C*h)
    have ct : T.card*(2*C*h+1) ≤ C*h*M := by
      calc
        _ = ∑ _j ∈ T, (2*C*h+1) := by rw [sum_const,smul_eq_mul]
        _ ≤ ∑ j ∈ T, (E j).card := sum_le_sum fun j hj => Nat.lt_of_not_ge (mem_filter.mp hj).2
        _ ≤ ∑ j ∈ range M, (E j).card := sum_le_sum_of_subset (filter_subset _ _)
        _ ≤ _ := cost
    have cg : G.card + T.card = M :=
      (card_filter_add_card_filter_not (s := range M) (fun j => (E j).card ≤ 2*C*h)).trans
        (card_range M)
    by_contra! less
    have a := Nat.mul_le_mul_left (C*h) (show M ≤ 2*T.card by omega)
    nlinarith only [ct,a,show 0 < T.card by omega]
  let α := Fin (2*(p+t))
  let join := fun e : Finset α × Finset α => e.1 ∪ e.2
  let V := fun r c => (A r c ×ˢ B r c).image join
  have sz : Fintype.card α ≤ 8*t := by unfold α; rw [Fintype.card_fin]; omega
  obtain ⟨P,j,gj,U,_,cp,cu,small⟩ :=
    choosePins (by omega : 0 < t) sz I k V G gs many
  have jm : j < M := mem_range.mp (gs gj)
  have ej : (E j).card ≤ 2*C*h := (mem_filter.mp gj).2
  let d := fun i => 3*j+i
  obtain ⟨W,cw,hit⟩ := balanced_chain_rectangle_trim (L := L) (E j) ej
    (fun r i => A r (d i)) (fun r i => B r (d i)) U (cu.trans (Nat.mul_le_mul_left 8 num))
  have top : k+3*j*L+3*h ≤ p := by
    have := Nat.mul_le_mul_right L (Nat.mul_le_mul_left 3 jm.le)
    omega
  apply (cw.trans ht).not_gt
  apply lib hp tp ht six (by omega) top P cp ((E j).image join) W (card_image_le.trans ej)
  intro Y cy py
  obtain ⟨r,hr,a,b,ma,mb,ok⟩ := serve Y cy
  have gm : Monotone (fun c => a c ∪ b c) :=
    fun _ _ l => union_subset_union (ma l) (mb l)
  have valid (c) (hc : c < 3*M) :
      a c ∪ b c ∈ V r c ∧ (a c ∪ b c).card = 2*(k+c*L) ∧
        (Y ∩ (a c ∪ b c)).card = k+c*L := by
    obtain ⟨x,y,z,u,v,w⟩ := ok c hc
    refine ⟨mem_image.mpr ⟨(a c,b c),mem_product.mpr ⟨x,y⟩,rfl⟩,?_,z⟩
    rw [card_union_of_disjoint w,u,v,two_mul]
  have md : Monotone d := fun _ _ l => Nat.add_le_add_left l _
  apply balanced_chain_split_increment L (k+3*j*L) _ _ Y (a ∘ d) (b ∘ d) (ma.comp md) (mb.comp md)
  intro i ii
  obtain ⟨x,y,z,u,v,w⟩ := ok (d i) (by unfold d; omega)
  have eq : k+d i*L = k+3*j*L+i*L := by unfold d; ring
  rw [eq] at z u v
  have hsub : A r (d i) ×ˢ B r (d i) ⊆ E j := full r hr j jm i ii
  refine ⟨mem_image.mpr ⟨(a (d i),b (d i)),hsub (mem_product.mpr ⟨x,y⟩),rfl⟩,z,u,v,w,
    hit r i ii hsub ?_ _ x _ y⟩
  intro a1 b1
  refine small r hr Y _ gm py valid i ii (card_image_le.trans ?_)
  rw [card_product]
  exact Nat.mul_le_mul a1 b1
