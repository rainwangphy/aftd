import AFTD.Prelude
import AFTD.Kb.Tcs.UlamThreeMissingTraces
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamThreePivots
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamThreeShadowHoles
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamTransitiveChartCount
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_three_rigidity_reduction

Topic: combinatorics   Node: e5976a256edb

Provenance: helper lemma. IN-3904, OP-4544. For the t=3 two-list support approach to Conjecture 1 in arXiv:2403.02276 and the second question in arXiv:2612.40620 §6. See state/campaigns/ulam_three_anticode/riffle.md and the finite proof notes. Related global estimates in arXiv:2307.01356.

For local rigidity in the numerical two-list problem it suffices to bound pairs of lists whose every interleaving with x before y before z belongs to a small set of holes in that order. One only needs factor 25 and x alone among the three on the first list.
-/

open Finset UBound UCutRank
open scoped Classical

namespace UAlts
noncomputable section
variable {n : ℕ}

-- The three-label cylinder argument from UlamThreeTwoOrders, with a realizing
-- word supplied directly so both inclusions hold without any size assumption.
lemma tri_size (a b c : Fin n) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (hn : 3 ≤ n) :
    (tri a b c).card = n.descFactorial (n-3) := by
  let r (i : Fin n) : ℕ := if i = a then 0 else if i = b then 1 else 2
  obtain ⟨z, hz⟩ := UChart.realizing r
  have zab := hz a b (by simp [r, ab.symm])
  have zbc := hz b c (by simp [r, ab.symm, ac.symm, bc.symm])
  let Q := (univ : Pool n) \ {a,b,c}
  have size : Q.card = n-3 := by
    unfold Q
    rw [card_sdiff_of_subset (subset_univ _)]
    simp [ab, ac, bc]
  have core : univ \ Q = {a,b,c} := by ext i; simp [Q]
  have eq : tri a b c = cylinder z Q := by
    ext w
    rw [tri, mem_filter, mem_cylinder, core]
    constructor
    · rintro ⟨_, wab, wbc⟩ i hi j hj
      simp only [mem_insert, mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> omega
    · intro h
      exact ⟨mem_univ _, (h a (by simp) b (by simp)).mpr zab,
        (h b (by simp) c (by simp)).mpr zbc⟩
  rw [eq, card_cylinder, size]

end
end UAlts

open Finset UBound UCutRank
open scoped Classical
namespace UAlts
noncomputable section
variable {n : ℕ}

def Anchor (H : Fam n) (x y z : Fin n) (u : Pool n × Word n) : Prop :=
  Lead u.2 u.1 ∧ x ∈ u.1 ∧ y ∉ u.1 ∧ z ∉ u.1 ∧ pos u.2 y < pos u.2 z ∧
    ∀ w ∈ tri x y z, Same w u.2 u.1 → Same w u.2 (univ \ u.1) → w ∈ H

def Expansion (k M : ℕ) : Prop :=
  ∀ {n : ℕ} (x y z : Fin n), x ≠ y → x ≠ z → y ≠ z →
  ∀ H : Fam n, H ⊆ tri x y z → M * H.card < (tri x y z).card →
  ∀ T : Finset (Pool n × Word n), (∀ u ∈ T, Anchor H x y z u) →
      k * T.card ≤ (n+1) * H.card

lemma missing {M : ℕ} (rule : Expansion 25 M)
    (F : Fam n) (hf : Cap F) (x y z : Fin n) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (small : M * (tri x y z \ F).card < (tri x y z).card) :
    25 * (wrong F y z).card ≤ 12 * (tri x y z \ F).card := by
  have h := ulam_three_missing_traces F hf x y z xy xz yz
  have inH (u) (hu : u ∈ alt F x y z false) : Anchor (tri x y z \ F) x y z u := by
    obtain ⟨a,b,c,d,e,f⟩ := (mem_filter.mp hu).2
    refine ⟨a,b,c,d,e,?_⟩
    intro w hw p q
    exact mem_sdiff.mpr ⟨hw,fun wf => f ⟨_,wf,p.symm,q.symm⟩⟩
  have bound := rule _ _ _ xy xz yz _ sdiff_subset small _ inH
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
  linarith only [h,bound]

open UWinding

lemma reverse_lt (w : Word n) (a b : Fin n) :
    pos (reverse w) a < pos (reverse w) b ↔ pos w b < pos w a := by
  exact Fin.rev_lt_rev

lemma back {u v : Word n} {S : Pool n} (h : Same u v S) :
    Same (reverse u) (reverse v) S := by
  intro i hi j hj
  rw [reverse_lt,reverse_lt]
  exact h j hj i hi

lemma cap_back (F : Fam n) (hf : Cap F) : Cap (F.image reverse) := by
  intro S P hP
  have b := hf S (P.image reverse) (by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨v,hv,p,q⟩ := hP w hw
    obtain ⟨f,fm,rfl⟩ := mem_image.mp hv
    exact ⟨_,fm,by simpa only [rev_rev] using back p,by simpa only [rev_rev] using back q⟩)
  exact (card_image_of_injective P (Function.Involutive.injective (@rev_rev n))) ▸ b

lemma reverse_mem (F : Fam n) (w : Word n) : w ∈ F.image reverse ↔ reverse w ∈ F := by
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    simpa only [rev_rev] using hu
  intro h
  exact mem_image.mpr ⟨_,h,rev_rev w⟩

lemma wrong_back (F : Fam n) (a b : Fin n) :
    (wrong (F.image reverse) b a).card = (wrong F a b).card := by
  refine card_equiv (show Word n ≃ Word n from (show Function.Involutive (@reverse n) from
      @rev_rev n).toPerm) ?_
  intro w
  change w ∈ wrong (F.image reverse) b a ↔ reverse w ∈ wrong F a b
  simp only [wrong,mem_filter,reverse_mem,reverse_lt]

lemma holes_back (F : Fam n) (a b c : Fin n) :
    (tri c b a \ F.image reverse).card = (tri a b c \ F).card := by
  refine card_equiv (show Word n ≃ Word n from (show Function.Involutive (@reverse n) from
      @rev_rev n).toPerm) ?_
  intro w
  change w ∈ tri c b a \ F.image reverse ↔ reverse w ∈ tri a b c \ F
  simp only [mem_sdiff,tri,mem_filter,reverse_mem,reverse_lt,mem_univ]
  tauto

end
end UAlts

open UAlts

theorem ulam_three_rigidity_reduction (hyp : ∃ M : ℕ, 0 < M ∧ Expansion 25 M) :
    ∃ M : ℕ, 0 < M ∧ ∀ (n : ℕ) (_ : 3 ≤ n) (F : UBound.Fam n),
      n.descFactorial (n-3) ≤ F.card → UCutRank.Cap F →
      ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
        let C := Finset.univ.filter fun w : UBound.Word n =>
          UBound.pos w a < UBound.pos w b ∧ UBound.pos w b < UBound.pos w c
        M * (C \ F).card < C.card → F = C := by
  obtain ⟨M,mp,rule⟩ := hyp
  refine ⟨M,mp,?_⟩
  intro n hn F big cap a b c ab ac bc C small
  have size : C.card ≤ F.card := (tri_size a b c ab ac bc hn).le.trans big
  have r := missing rule F cap a b c ab ac bc small
  have eq : (tri c b a).card = C.card :=
    (tri_size c b a bc.symm ac.symm ab.symm hn).trans (tri_size a b c ab ac bc hn).symm
  have l := missing rule _ (cap_back F cap) c b a bc.symm ac.symm ab.symm (by
    rw [holes_back,eq]; exact small)
  rw [holes_back,wrong_back] at l
  have sub : F \ C ⊆ wrong F a b ∪ wrong F b c := by
    intro w hw
    obtain ⟨fw,no⟩ := mem_sdiff.mp hw
    have p : pos w a ≠ pos w b := fun h => ab (pos_inj w h)
    have q : pos w b ≠ pos w c := fun h => bc (pos_inj w h)
    simp only [wrong,mem_union,mem_filter,fw,true_and]
    change w ∉ tri a b c at no
    simp only [tri,mem_filter,mem_univ,true_and] at no
    omega
  have out := (card_le_card sub).trans (card_union_le _ _)
  change 25 * _ ≤ 12 * (C \ F).card at l r
  have cant : (F \ C).card = 0 := by
    have ineq : (C \ F).card ≤ (F \ C).card := by
      rw [card_sdiff,card_sdiff,inter_comm]
      omega
    omega
  exact eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp cant)) size
