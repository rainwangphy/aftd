import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSparseBoxEscape
import AFTD.Kb.GameTheoryEconomics.MmsLinearBidPacking
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsQuadraticClassPacking
import AFTD.Kb.GameTheoryEconomics.MmsBudgetClassLaw
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# mms_sparse_bid_packing

Topic: fair_division   Node: c7f94227037d

Provenance: helper lemma. OP-4106, IN-2760. See state/campaigns/subadditive_half_mms/sparse_retry.md and experiment 78969. Two levels of adaptive bids for ordinary n-way shares. Compare the incidence-three case subadditive_half_mms_three_interested and the pair overlap bounds in subadditive_half_mms_large_popular_goods.

Let n ≥ 1000 and 40000000 s ≤ n. Each of n players has a monotone predicate on subsets of m goods and n pairwise disjoint classes. For every cut of one of their classes that player wins on at least one side. If each good belongs to classes of at most s players, the players have pairwise disjoint winning sets.
-/

set_option maxHeartbeats 1400000
set_option maxRecDepth 2000
namespace MmsSparseBids
open Finset MmsBids
open scoped Classical
noncomputable section
variable {X : Type} {m n L K T s b : ℕ}

def budget (b : ℕ) (a : Bool) : ℕ := if a then 100*b else b

lemma menu {N : ℕ} (f : Fin n → X → Fin m → Fin (L+2))
    (hf : ∀ j x, cost (f j x) ≤ (K : ℝ))
    (U : Fin n → Finset X) (hu : (∑ j, (U j).card) ≤ N) :
    ∃ z : Fin m → ℕ, (∑ e, z e) ≤ N*K ∧
      ∀ j, ∀ x ∈ U j, ∀ e, (f j x e : ℕ) ≤ z e := by
  have key (j) (x) : (∑ e, (f j x e : ℕ)) ≤ K := by
    have t := hf j x
    unfold cost at t
    exact_mod_cast t
  refine ⟨fun e => ∑ j, ∑ x ∈ U j, (f j x e : ℕ), ?_, fun j x hx e => ?_⟩
  · rw [sum_comm]
    refine le_trans ?_ (Nat.mul_le_mul_right K hu)
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [sum_comm]
    simpa only [sum_const, smul_eq_mul] using sum_le_sum (s:=U j) (fun x _ => key j x)
  · exact (single_le_sum (f:=fun x => (f j x e : ℕ)) (fun _ _ => Nat.zero_le _) hx).trans
      (single_le_sum (f:=fun j => ∑ x ∈ U j, (f j x e : ℕ)) (fun _ _ => Nat.zero_le _) (mem_univ j))

lemma heavy (hn : 0 < n) (hk : 0 < K) (R : Fin n → Finset (Fin m))
    (sparse : ∀ e, (univ.filter fun i => e ∈ R i).card ≤ s)
    (z : Fin m → ℕ) (hz : (∑ e, z e) ≤ 50*n*K) :
    ∃ H : Finset (Fin n), H.card ≤ 200*s ∧
      ∀ i, i ∉ H → 4 * (∑ e ∈ R i, z e) ≤ n*K := by
  let t (i : Fin n) := ∑ e ∈ R i, z e
  let H := univ.filter fun i => n*K < 4 * t i
  have tsum : ∑ i, t i ≤ s * (50*n*K) := by
    have eq (i : Fin n) : t i = ∑ e, if e ∈ R i then z e else 0 := by
      rw [← sum_filter]
      simp [t]
    simp only [eq]
    rw [sum_comm]
    refine le_trans ?_ (Nat.mul_le_mul_left s hz)
    rw [mul_sum]
    refine sum_le_sum fun e _ => ?_
    rw [← sum_filter,sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (sparse e)
  refine ⟨H,?_,fun i hi => le_of_not_gt fun a => hi (mem_filter.mpr ⟨mem_univ _,a⟩)⟩
  apply le_of_mul_le_mul_right _ (Nat.mul_pos hn hk)
  calc
    H.card * (n*K) = ∑ _i ∈ H, n*K := by simp [smul_eq_mul]
    _ ≤ ∑ i ∈ H, 4 * t i := sum_le_sum fun i hi => ((mem_filter.mp hi).2).le
    _ ≤ ∑ i, 4 * t i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = 4 * ∑ i, t i := (mul_sum _ _ _).symm
    _ ≤ 4 * (s * (50*n*K)) := Nat.mul_le_mul_left _ tsum
    _ = 200*s * (n*K) := by ring

lemma numbers {r u v : ℕ} (lo : 1000*T ≤ n) (hb : 10*m ≤ b)
    (a : Bool) (hr : r ≤ 50*n*(b+m)) (ha : a = true ∨ 4*r ≤ n*(b+m))
    (hu : u ≤ 100*T*(b+m)) (hv : v ≤ 2*T*(100*(b+m))) :
    r + u + v ≤ 51*n*(b+m) ∧ 3*(r+u+v) ≤ 2*(n*budget b a) := by
  have extra := Nat.mul_le_mul_right (b+m) lo
  have km := Nat.mul_le_mul_left n hb
  cases a <;> simp only [budget,Bool.false_eq_true, false_or, if_true, if_false] at ha ⊢ <;>
    constructor <;> nlinarith

lemma shield (hn : 0 < n) (lo : 1000*T ≤ n) (bp : 0 < b) (hb : 10*m ≤ b)
    (hL : 51*n*(b+m) ≤ L) (R : Fin n → Finset (Fin m))
    (sparse : ∀ e, (univ.filter fun i => e ∈ R i).card ≤ s)
    (f : Fin n → Bool → X → Fin m → Fin (L+2))
    (hf : ∀ j a x, cost (f j a x) ≤ ((budget b a + m : ℕ) : ℝ))
    (w : Fin n → Fin 50 → X) :
    ∃ H : Finset (Fin n), H.card ≤ 200*s ∧
      ∀ i a, (a = true ∨ i ∉ H) → ∀ U V : Fin n → Finset X,
      (∑ j, (U j).card) ≤ 100*T → (∑ j, (V j).card) ≤ 2*T →
      ∃ y : Fin m → Fin (L+1), cost y ≤ (n : ℝ)*budget b a * (2/3 : ℝ) ∧
       ∀ j (c : Bool) x, (if c then x ∈ V j else (x ∈ U j ∨ ∃ k, x = w j k)) →
         ∀ e ∈ R i, (f j c x e : ℕ) ≤ y e := by
  let P (j : Fin n) := univ.image (w j)
  have size (j) : (P j).card ≤ 50 := card_image_le.trans (by simp)
  have total : (∑ j, (P j).card) ≤ 50*n := by
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm] using
      sum_le_sum (s:=univ) (fun j _ => size j)
  have cheap (j x) : cost (f j false x) ≤ ((b+m : ℕ) : ℝ) := hf j false x
  have dear (j x) : cost (f j true x) ≤ ((100*(b+m) : ℕ) : ℝ) := by
    refine le_trans (hf j true x) ?_
    exact_mod_cast (show budget b true + m ≤ 100*(b+m) by simp [budget]; omega)
  obtain ⟨z,hz,zge⟩ := menu (fun j => f j false) cheap P total
  obtain ⟨H,hH,light⟩ := heavy hn (Nat.add_pos_left bp m) R sparse z hz
  refine ⟨H,hH,fun i a ha U V hU hV => ?_⟩
  obtain ⟨u,hu,uge⟩ := menu (fun j => f j false) cheap U hU
  obtain ⟨v,hv,vge⟩ := menu (fun j => f j true) dear V hV
  let r := ∑ e ∈ R i, z e
  have hr : r ≤ 50*n*(b+m) := le_trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)) hz
  have ha' : a = true ∨ 4*r ≤ n*(b+m) := ha.imp_right (light i)
  let Y (e : Fin m) := (if e ∈ R i then z e else 0) + u e + v e
  have eq : ∑ e, Y e = r + (∑ e, u e) + (∑ e, v e) := by
    simp only [Y,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,r]
  obtain ⟨h1,h2⟩ := numbers lo hb a hr ha' hu hv
  rw [← eq] at h1 h2
  have bound (e : Fin m) : Y e ≤ L :=
    (single_le_sum (f:=Y) (fun _ _ => Nat.zero_le _) (mem_univ e)).trans (h1.trans hL)
  refine ⟨fun e => ⟨Y e,Nat.lt_succ_iff.mpr (bound e)⟩,?_,fun j c x hx e he => ?_⟩
  · change (∑ e, (Y e : ℝ)) ≤ (n : ℝ) * budget b a * (2/3:ℝ)
    rw [← mul_div_assoc,le_div_iff₀ (by norm_num),mul_comm _ (3:ℝ),mul_comm _ (2:ℝ)]
    exact_mod_cast h2
  · change (f j c x e : ℕ) ≤ Y e
    simp only [Y,if_pos he]
    cases c
    · change x ∈ U j ∨ ∃ k, x = w j k at hx
      rcases hx with hx|⟨k,rfl⟩
      · exact (uge j x hx e).trans (by omega)
      · have hmem : w j k ∈ P j := mem_image.mpr ⟨k,mem_univ _,rfl⟩
        exact (zge j _ hmem e).trans (by omega)
    · exact (vge j x hx e).trans (by omega)

end
end MmsSparseBids

open Finset in
theorem mms_sparse_bid_packing {m n s : ℕ} (hn : 1000 ≤ n) (hs : 40000000*s ≤ n)
    {W : Fin n → Finset (Fin m) → Prop} {C : Fin n → Fin n → Finset (Fin m)}
    (mono : ∀ i S T, S ⊆ T → W i S → W i T) (h : mms_cut_blocks W C)
    (sparse : ∀ e, (univ.filter fun i => ∃ k, e ∈ C i k).card ≤ s) :
    ∃ S : Fin n → Finset (Fin m), (∀ i, W i (S i)) ∧ Pairwise fun i j => Disjoint (S i) (S j) := by
  classical
  let T := n / 1000
  have ht : 0 < T := by unfold T; omega
  have lo : 1000*T ≤ n := by unfold T; omega
  have hi : n ≤ 2000*T := by unfold T; omega
  have hs' : 40000*s ≤ T := by unfold T; omega
  have hn' : 0 < n := by omega
  let b := 10*(m+1)
  let L := 51*n*(b+m)
  let R (i : Fin n) := univ.biUnion (C i)
  have inc (i k) : C i k ⊆ R i := fun e he => mem_biUnion.mpr ⟨k,mem_univ _,he⟩
  have sp (e : Fin m) : (univ.filter fun i => e ∈ R i).card ≤ s := by
    simpa only [R,mem_biUnion,mem_univ,true_and] using sparse e
  let W' (i : Fin n) (S : Finset (Fin m)) := W i (S ∩ R i)
  have mono' (i S T) (hst : S ⊆ T) : W' i S → W' i T :=
    mono i _ _ (inter_subset_inter hst (Subset.refl _))
  have cut (i : Fin n) (k : Fin n) (S : Finset (Fin m)) :
      W' i (C i k ∩ S) ∨ W' i (C i k \ S) := by
    unfold W'
    rw [inter_eq_left.mpr (inter_subset_left.trans (inc i k)),
      inter_eq_left.mpr (sdiff_subset.trans (inc i k))]
    exact (h i).2 k S
  choose p p0 pn pc pm using fun i a =>
    MmsBudgetPlay.law L (MmsSparseBids.budget b a) hn' (W' i) (C i) (mono' i) (h i).1 (cut i)
  let X := Fin m → Fin (L+2)
  let f (i : Fin n) (a : Bool) (x : X) := if p i a x = 0 then (0 : X) else x
  have hf (i a x) : MmsBids.cost (f i a x) ≤ ((MmsSparseBids.budget b a + m : ℕ) : ℝ) := by
    unfold f
    split
    · simp [MmsBids.cost,X]; positivity
    · rename_i e
      simpa only [Nat.cast_add,Fintype.card_fin] using pc i a x e
  let bid (z : Fin n → Bool × X) (j : Fin n) := f j (z j).1 (z j).2
  let B (i : Fin n) (z : Fin n → Bool × X) := ¬W i (MmsBids.share (bid z) i)
  suffices ∃ z, ∀ i, ¬ B i z by
    obtain ⟨z,hz⟩ := this
    refine ⟨MmsBids.share (bid z),fun i => Classical.byContradiction (hz i),fun i j ne =>
      disjoint_left.mpr fun e a c => ?_⟩
    exact absurd ((mem_filter.mp a).2 j ne.symm) (not_lt.mpr ((mem_filter.mp c).2 i ne).le)
  apply mms_sparse_box_escape ht lo hi hs' p p0 pn B
  intro w
  have bp : 0 < b := by unfold b; omega
  have hb : 10*m ≤ b := by unfold b; omega
  obtain ⟨H,hH,hY⟩ := MmsSparseBids.shield hn' lo bp hb (le_refl L) R sp f hf w
  refine ⟨H,hH,fun i a ha U V hU hV => ?_⟩
  obtain ⟨y,hy,yge⟩ := hY i a ha U V hU hV
  let D (x : X) := ¬W' i (univ.filter fun e => (y e : ℕ) < f i a x e)
  refine ⟨D, ?_, fun z hz za hz' hwin => hz (mono _ _ _ ?_ hwin)⟩
  · have np : (0:ℝ) < n := by exact_mod_cast hn'
    have ap : (0:ℝ) < MmsSparseBids.budget b a := by
      exact_mod_cast (show 0 < MmsSparseBids.budget b a by cases a <;>
        simp [MmsSparseBids.budget,b])
    apply le_of_mul_le_mul_left _ (mul_pos np ap)
    refine le_trans ?_ ((pm i a y).trans hy)
    apply le_of_eq
    congr 1
    refine sum_congr rfl fun x _ => ?_
    by_cases e : p i a x = 0
    · simp [e]
    · simp only [D,f,e,if_false]
  · intro e he
    obtain ⟨hbid,hr⟩ := mem_inter.mp he
    obtain ⟨hu,hlt⟩ := mem_filter.mp hbid
    refine mem_filter.mpr ⟨hu,fun j ne => ?_⟩
    unfold bid
    rw [za]
    exact Fin.lt_def.mpr ((yge j (z j).1 (z j).2 (hz' j ne) e hr).trans_lt hlt)
