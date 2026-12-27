import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainBallSelection
import AFTD.Kb.Tcs.BalancedChainAffineCover

/-!
# balanced_chain_metric_cut

Topic: combinatorics   Node: 5e3d34468b9b

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

On 2(p+t) sites with p prime and t positive pins, suppose every half-set containing the pins has intersection of size k with some member of F. If t+3h ≤ k ≤ p−3h and 6h ≤ p then F has a subfamily of size at least h with at most r+1 members in every ball of radius r for the maximum of the sizes of the directed differences.
-/

open Finset in
set_option maxHeartbeats 1700000 in
theorem balanced_chain_metric_cut {α : Type} [DecidableEq α] {p t k h : ℕ} [Fact p.Prime]
    (U P : Finset α) (hU : U.card = 2*(p+t)) (sub : P ⊆ U) (ht : P.card = t)
    (lo : t + 3*h ≤ k) (hi : k + 3*h ≤ p) (six : 6*h ≤ p)
    (F : Finset (Finset α))
    (serve : ∀ Y ⊆ U, P ⊆ Y → Y.card = p+t → ∃ X ∈ F, (Y ∩ X).card = k) :
    ∃ G ⊆ F, h ≤ G.card ∧ ∀ B : Finset α, ∀ r : ℕ,
      (G.filter (fun X => (X \ B).card ≤ r ∧ (B \ X).card ≤ r)).card ≤ r+1 := by
  classical
  obtain ⟨G,gf,good,J,_,b,r,budget,near⟩ := balanced_chain_ball_selection F
  refine ⟨G,gf,?_,good⟩
  by_contra! small
  have short (j) (hj : j ∈ J) : r j < h :=
    lt_of_lt_of_le (Nat.lt_succ_self _) ((single_le_sum (f := fun j => r j + 1)
      (fun _ _ => Nat.zero_le _) hj).trans (budget.trans small.le))
  let I := J.sigma (fun j => range (6*r j + 1))
  have ic : I.card < p := by
    calc
      _ = ∑ j ∈ J, (6*r j + 1) := by simp [I,card_sigma]
      _ ≤ ∑ j ∈ J, 6*(r j + 1) := sum_le_sum fun _ _ => by omega
      _ = 6*(∑ j ∈ J, (r j + 1)) := (mul_sum _ _ _).symm
      _ < p := by omega
  obtain ⟨V,hv,cv⟩ := exists_subset_card_eq
    (show 2*p ≤ (U \ P).card by rw [card_sdiff_of_subset sub,hU,ht]; omega)
  let a (i : Σ _ : Finset α, ℕ) (x : α) : ZMod p := if x ∈ b i.1 then 1 else 0
  let c (i : Σ _ : Finset α, ℕ) : ZMod p :=
    ((k + i.2 - 3*r i.1 - (P ∩ b i.1).card : ℕ) : ZMod p)
  apply ic.not_ge
  refine balanced_chain_affine_cover V cv I a c ?_ ?_
  · rintro ⟨j,z⟩ him
    obtain ⟨hj,hz⟩ := mem_sigma.mp him
    have rz : z < 6*r j + 1 := mem_range.mp hz
    have card : (P ∩ b j).card ≤ t := (card_le_card inter_subset_left).trans_eq ht
    have := short j hj
    change ((k + z - 3*r j - (P ∩ b j).card : ℕ) : ZMod p) ≠ 0
    exact mt (ZMod.natCast_eq_zero_iff _ _).mp
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  intro Y hy cy
  have le := hy.trans hv
  have dis : Disjoint Y P := disjoint_left.mpr (fun x hx => (mem_sdiff.mp (le hx)).2)
  have hsub : Y ∪ P ⊆ U := union_subset (fun x hx => (mem_sdiff.mp (le hx)).1) sub
  obtain ⟨X,hx,hk⟩ := serve _ hsub subset_union_right (by rw [card_union_of_disjoint dis,cy,ht])
  obtain ⟨j,hj,h1,h2⟩ := near _ hx
  have sl (A B : Finset α) :
      ((Y ∪ P) ∩ A).card ≤ ((Y ∪ P) ∩ B).card + (A \ B).card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro x hx
    obtain ⟨y,a⟩ := mem_inter.mp hx
    by_cases e : x ∈ B
    · exact mem_union_left _ (mem_inter.mpr ⟨y,e⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨a,e⟩)
  have l := sl X (b j)
  have u := sl (b j) X
  let z := ((Y ∪ P) ∩ b j).card + 3*r j - k
  have bound : z < 6*r j + 1 := by unfold z; omega
  refine ⟨⟨j,z⟩,mem_sigma.mpr ⟨hj,mem_range.mpr bound⟩,?_⟩
  have he : (Y ∩ b j).card = k + z - 3*r j - (P ∩ b j).card := by
    have w : ((Y ∪ P) ∩ b j).card = (Y ∩ b j).card + (P ∩ b j).card := by
      rw [union_inter_distrib_right,card_union_of_disjoint
        (dis.mono inter_subset_left inter_subset_left)]
    unfold z
    omega
  have eq : Y.filter (· ∈ b j) = Y ∩ b j := by ext; simp
  simp only [a,c,sum_boole,eq,he]
