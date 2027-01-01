import AFTD.Prelude
import AFTD.Kb.Tcs.UlamSingleExclusionBound
import AFTD.Kb.Tcs.UlamTransitiveChartCount
import AFTD.Kb.Tcs.UlamRarePositionCharge
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_single_exclusion_obstruction

Topic: combinatorics   Node: 822ee4e3646b

Provenance: helper lemma. IN-3772. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. Infinite obstruction to a single-row charging approach to local sharpness. It generalizes the phenomenon in experiments 98134 and 98161. It does not refute the diameter conjecture.

For t≥35, d≥8, n=d+t there is an anticode all of whose orders on a t-set lie within one deletion of a member. For every t-set and base order with this covering property, each individual row excludes strictly fewer extensions of the base order than there are rows not extending it.
-/

namespace ULeak
open UBound Finset
def Far {n : ℕ} (a c : Word n) (S : Pool n) (x : Fin n) : Prop :=
  Same a c (S.erase x) ∧ 1 < Nat.dist (rk a S x) (rk c S x)
end ULeak

namespace ULeak
open UBound Finset
open scoped Classical
variable {n : ℕ}

private lemma far_rank_bounds (a c : Word n) (S W : Pool n) (ws : W ⊆ S)
    {x : Fin n} (hx : x ∈ W) (same : Same a c W) :
    rk a W x ≤ rk c S x ∧ rk c S x ≤ rk a W x + (S.card - W.card) := by
  let A := W.filter fun z => pos a z < pos a x
  let C := S.filter fun z => pos c z < pos c x
  have ac : A ⊆ C := by
    intro z hz
    obtain ⟨zw, lt⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨ws zw, (same z zw x hx).mp lt⟩
  have ca : C ⊆ A ∪ (S \ W) := by
    intro z hz
    obtain ⟨zs, lt⟩ := mem_filter.mp hz
    by_cases zw : z ∈ W
    · exact mem_union_left _ (mem_filter.mpr ⟨zw, (same z zw x hx).mpr lt⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨zs, zw⟩)
  have bound := (card_le_card ca).trans (card_union_le A (S \ W))
  rw [card_sdiff_of_subset ws] at bound
  exact ⟨card_le_card ac, bound⟩

lemma far_disjoint (a c : Word n) (S : Pool n) {x y : Fin n}
    (hx : x ∈ S) (hy : y ∈ S) (fx : Far a c S x) (fy : Far a c S y) : x = y := by
  by_contra ne
  have xe : x ∈ S.erase y := mem_erase.mpr ⟨ne, hx⟩
  have ra := far_rank_bounds a a S (S.erase y) (erase_subset _ _) xe (Same.refl _ _)
  have rc := far_rank_bounds a c S (S.erase y) (erase_subset _ _) xe fy.1
  have er := card_erase_of_mem hy
  have gap := fx.2
  unfold Nat.dist at gap
  omega

private lemma far_order_card (a : Word n) (S : Pool n) :
    ((univ : Fam n).filter fun c => Same a c S).card = n.descFactorial (n-S.card) := by
  have comp : (univ : Pool n) \ (univ \ S) = S := by
    ext x
    simp
  have e : ((univ : Fam n).filter fun c => Same a c S) = cylinder a (univ \ S) := by
    ext c
    rw [mem_filter, mem_cylinder, comp, and_iff_right (mem_univ c)]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  rw [e, card_cylinder, card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]

private lemma far_few_ranks (a : Word n) (S : Pool n) (x : Fin n) (E : Fam n)
    (K : Finset ℕ) (small : K.card ≤ 6)
    (order : ∀ c ∈ E, Same a c (S.erase x))
    (inside : ∀ c ∈ E, rk c S x ∈ K) :
    E.card ≤ 6 * n.descFactorial (n-S.card) := by
  by_cases ne : E.Nonempty
  · obtain ⟨v, _, L, sub, ln, size, val⟩ := pin E ne (fun c => rk c S x) K inside small
    obtain ⟨d, hd⟩ := ln
    refine size.trans (Nat.mul_le_mul_left _ ?_)
    rw [← far_order_card d S]
    apply card_le_card
    intro c hc
    refine mem_filter.mpr ⟨mem_univ _, fillRank d c S {x} ?_ ?_⟩
    · refine ((order d (sub hd)).symm.trans (order c (sub hc))).mono ?_
      intro z hz
      obtain ⟨zs, zn⟩ := mem_sdiff.mp hz
      exact mem_erase.mpr ⟨fun e => zn (mem_singleton.mpr e), zs⟩
    intro z hz
    have zx := mem_singleton.mp (mem_inter.mp hz).2
    subst z
    exact (val d hd).trans (val c hc).symm
  simp [not_nonempty_iff_eq_empty.mp ne]

lemma far_size (a b : Word n) (S W : Pool n) (ws : W ⊆ S) (eq : S.card = W.card+2)
    {x : Fin n} (hx : x ∈ W) :
    (W.card-4) * n.descFactorial (n-S.card) ≤
      ((univ : Fam n).filter fun c => Far a c S x ∧ ¬ Same b c W).card := by
  let E := (univ : Fam n).filter fun c => Same a c (S.erase x)
  let G := (univ : Fam n).filter fun c => Far a c S x ∧ ¬ Same b c W
  let I := Icc (rk a S x - 1) (rk a S x + 1)
  let J := Icc (rk b W x) (rk b W x + 2)
  have six : (I ∪ J).card ≤ 6 := by
    refine (card_union_le I J).trans ?_
    unfold I J
    rw [Nat.card_Icc, Nat.card_Icc]
    omega
  have order (c) (hc : c ∈ E \ G) : Same a c (S.erase x) :=
    (mem_filter.mp (mem_sdiff.mp hc).1).2
  have inside (c) (hc : c ∈ E \ G) : rk c S x ∈ I ∪ J := by
    by_cases near : Nat.dist (rk a S x) (rk c S x) ≤ 1
    · unfold Nat.dist at near
      exact mem_union_left _ (mem_Icc.mpr (by omega))
    have same : Same b c W := by
      by_contra bad
      exact (mem_sdiff.mp hc).2 (mem_filter.mpr
        ⟨mem_univ _, ⟨order c hc, lt_of_not_ge near⟩, bad⟩)
    have rank := far_rank_bounds b c S W ws hx same
    exact mem_union_right _ (mem_Icc.mpr (by omega))
  have loss := (le_card_sdiff G E).trans (far_few_ranks a S x (E \ G) (I ∪ J) six order inside)
  have sn : S.card ≤ n := by simpa using card_le_card (subset_univ S)
  have count : E.card = S.card * n.descFactorial (n-S.card) := by
    unfold E
    rw [far_order_card, card_erase_of_mem (ws hx),
      show n - (S.card - 1) = n - S.card + 1 by omega,
      Nat.descFactorial_succ, show n - (n - S.card) = S.card by omega]
  change (W.card-4) * n.descFactorial (n-S.card) ≤ G.card
  by_cases large : 4 ≤ W.card
  · have split : E.card = (W.card-4) * n.descFactorial (n-S.card) +
        6 * n.descFactorial (n-S.card) := by
      rw [count, ← add_mul, show W.card - 4 + 6 = S.card by omega]
    omega
  rw [Nat.sub_eq_zero_of_le (by omega : W.card ≤ 4), zero_mul]
  exact Nat.zero_le _

end ULeak

namespace ULeak
open UBound Finset

lemma inside {n t : ℕ} (a b : Word n) (S W : Pool n) (wt : W.card = t) (ht : 4 ≤ t)
    (locality : ∀ c : Word n, UBound.dist a c S ≤ 1 → UBound.dist b c W ≤ 1) :
    W ⊆ S := by
  classical
  intro y hy
  by_contra outside
  have wc : (W.erase y).card = t - 1 := by rw [card_erase_of_mem hy, wt]
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (W.erase y).card by omega)
  obtain ⟨u, hu, v, hv, uv⟩ := one_lt_card.mp
    (show 1 < ((W.erase y).erase x).card by rw [card_erase_of_mem hx]; omega)
  obtain ⟨xy, xw⟩ := mem_erase.mp hx
  obtain ⟨ux, hu'⟩ := mem_erase.mp hu
  obtain ⟨uy, uw⟩ := mem_erase.mp hu'
  obtain ⟨vx, hv'⟩ := mem_erase.mp hv
  obtain ⟨vy, vw⟩ := mem_erase.mp hv'
  -- Place the two free symbols at extremes to reverse two disjoint comparisons.
  let r (z : Fin n) : ℕ :=
    if z = x then (if pos b x < pos b u then n + 1 else 0)
    else if z = y then (if pos b y < pos b v then n + 1 else 0)
    else pos a z + 1
  have rest (z : Fin n) (zx : z ≠ x) (zy : z ≠ y) : r z = pos a z + 1 := by
    simp [r, zx, zy]
  obtain ⟨c, ord⟩ := UChart.realizing r
  have near : UBound.dist a c S ≤ 1 := by
    have fixed (z : Fin n) (hz : z ∈ S \ ({x} : Pool n)) : r z = pos a z + 1 := by
      obtain ⟨zs, zx⟩ := mem_sdiff.mp hz
      exact rest z (fun e => zx (mem_singleton.mpr e)) (fun e => outside (e ▸ zs))
    refine (UBound.dist_le (U := {x}) ?_).trans (by simp)
    intro i hi j hj
    constructor
    · intro h
      exact ord i j (by rw [fixed i hi, fixed j hj]; omega)
    intro h
    rcases lt_trichotomy (pos a i) (pos a j) with lt | eq | gt
    · exact lt
    · exact (h.ne (congrArg (pos c) (pos_inj a eq))).elim
    · exact (h.asymm (ord j i (by rw [fixed i hi, fixed j hj]; omega))).elim
  obtain ⟨D, _, de, same⟩ := deletion b c W
  have small : D.card ≤ 1 := de.le.trans (locality c near)
  have hit (i j : Fin n) (iw : i ∈ W) (jw : j ∈ W)
      (ri : r i = if pos b i < pos b j then n + 1 else 0)
      (rj : r j = pos a j + 1) : i ∈ D ∨ j ∈ D := by
    by_contra! miss
    have agree := same i (mem_sdiff.mpr ⟨iw, miss.1⟩) j (mem_sdiff.mpr ⟨jw, miss.2⟩)
    by_cases h : pos b i < pos b j
    · have bound : pos a j < n := (a.symm j).isLt
      exact (agree.mp h).asymm (ord j i (by rw [ri, if_pos h, rj]; omega))
    · exact h (agree.mpr (ord i j (by rw [ri, if_neg h, rj]; omega)))
  have h₁ := hit x u xw uw (by simp [r]) (rest u ux uy)
  have h₂ := hit y v hy vw (by simp [r, xy.symm]) (rest v vx vy)
  rcases h₁ with dx | du <;> rcases h₂ with dy | dv
  · exact xy (card_le_one.mp small x dx y dy)
  · exact vx (card_le_one.mp small v dv x dx)
  · exact uy (card_le_one.mp small u du y dy)
  · exact uv (card_le_one.mp small u du v dv)

end ULeak

namespace ULeak
open UBound Finset
open scoped Classical

lemma defect {n t : ℕ} (a b : Word n) (S W : Pool n) (ws : W ⊆ S) (wt : W.card = t)
    (eq : S.card = t+2) :
    t*(t-4)*n.descFactorial (n-S.card) ≤
      ((univ : Fam n).filter fun c => UBound.dist a c S ≤ 1 ∧ ¬Same b c W).card := by
  let D (x : Fin n) := (univ : Fam n).filter fun c => Far a c S x ∧ ¬Same b c W
  have dis : (W : Set (Fin n)).PairwiseDisjoint D := by
    intro x hx y hy ne
    exact disjoint_left.mpr fun {c} h k =>
      ne (far_disjoint a c S (ws hx) (ws hy) (mem_filter.mp h).2.1 (mem_filter.mp k).2.1)
  calc
    _ = ∑ _x ∈ W, (W.card-4)*n.descFactorial (n-S.card) := by
      rw [sum_const,smul_eq_mul,wt,mul_assoc]
    _ ≤ ∑ x ∈ W, (D x).card := sum_le_sum fun x hx => far_size a b S W ws (by omega) hx
    _ = (W.biUnion D).card := (card_biUnion dis).symm
    _ ≤ _ := by
      apply card_le_card
      intro c hc
      obtain ⟨x,_,cx⟩ := mem_biUnion.mp hc
      obtain ⟨_,⟨same,_⟩,notpure⟩ := mem_filter.mp cx
      refine mem_filter.mpr ⟨mem_univ _,?_,notpure⟩
      rw [← Finset.sdiff_singleton_eq_erase] at same
      exact (dist_le same).trans (card_singleton x).le

lemma num {n d t : ℕ} (dn : n = d+t) (hd : 8 ≤ d) (ht : 35 ≤ t) :
    t * n.descFactorial (n-t) < n * (t*(t-4)*n.descFactorial (n-(t+2))) := by
  have eq : n.descFactorial (n-t) =
      (t+1)*(t+2)*n.descFactorial (n-(t+2)) := by
    rw [show n-t = n-(t+2)+1+1 by omega,Nat.descFactorial_succ,Nat.descFactorial_succ,
      show n-(n-(t+2)+1)=t+1 by omega,show n-(n-(t+2))=t+2 by omega,mul_assoc]
  have gt : (t+1)*(t+2) < n*(t-4) := by
    have A : 4 ≤ t := by omega
    set j := t-4
    have E : t = j+4 := by omega
    have lo := Nat.mul_le_mul_right j (show j+12 ≤ n by omega)
    rw [E]
    nlinarith
  rw [eq]
  calc
    _ < t*(n*(t-4)*n.descFactorial (n-(t+2))) :=
      Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_right gt (Nat.descFactorial_pos.mpr (Nat.sub_le _ _))) (by omega)
    _ = _ := by ring
end ULeak
open Finset UBound
open scoped Classical

theorem ulam_single_exclusion_obstruction {n d t : ℕ} (dn : n = d+t)
    (hd : 8 ≤ d) (ht : 35 ≤ t) :
    ∃ F : Fam n, Anti F d ∧
      (∃ W : Pool n, W.card = t ∧ ∃ a ∈ F, ∀ b ∈ F, UBound.dist a b W ≤ 1) ∧
      ∀ (W : Pool n) (a : Word n), W.card = t → (∀ b ∈ F, UBound.dist a b W ≤ 1) →
        ∀ b ∈ F, ((cylinder a (univ \ W)).filter fun c => ulam_lcs n b c < t).card <
          (F.filter fun c => ¬Same a c W).card := by
  obtain ⟨S,_,sz⟩ := exists_subset_card_eq
    (show t+2 ≤ (univ : Pool n).card by rw [card_univ,Fintype.card_fin]; omega)
  let w : Word n := 1
  let F := (univ : Fam n).filter fun c => UBound.dist w c S ≤ 1
  refine ⟨F,?_,?_,?_⟩
  · intro a ha b hb
    have tri := dist_triangle a w b S
    rw [dist_symm a w] at tri
    have d₁ := (mem_filter.mp ha).2
    have d₂ := (mem_filter.mp hb).2
    obtain ⟨D,ds,dc,same⟩ := deletion a b S
    have big : t ≤ (S \ D).card := by rw [card_sdiff_of_subset ds]; omega
    have le := dist_le (S := (univ : Pool n)) (U := univ \ (S \ D))
      (a := a) (b := b) (by simpa using same)
    rw [dist_univ,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at le
    omega
  · obtain ⟨W,ws,wc⟩ := exists_subset_card_eq (show t ≤ S.card by omega)
    refine ⟨W,wc,w,mem_filter.mpr ⟨mem_univ _,?_⟩,fun b hb =>
      (dist_mono _ _ ws).trans (mem_filter.mp hb).2⟩
    rw [dist_zero (Same.refl w S)]
    omega
  intro W a wt localW b hb
  have ws := ULeak.inside w a S W wt (by omega) (fun c hc =>
    localW c (mem_filter.mpr ⟨mem_univ _,hc⟩))
  have lo := ULeak.defect w a S W ws wt sz
  have hi := ulam_single_exclusion_bound a b W wt (by omega) (localW b hb)
  have neq := ULeak.num dn hd ht
  rw [← sz] at neq
  have fin := (hi.trans_lt neq).trans_le (Nat.mul_le_mul_left n lo)
  unfold F
  rw [filter_filter]
  exact lt_of_not_ge fun h => fin.not_ge (Nat.mul_le_mul_left n h)
