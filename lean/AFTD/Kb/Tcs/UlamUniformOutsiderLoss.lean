import AFTD.Prelude
import AFTD.Kb.Tcs.UlamUniformOrderLoss
import AFTD.Kb.Tcs.UlamExteriorExpansion
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamSharedSupports
import AFTD.Kb.Tcs.UlamLocalLinear
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamRobustPopular
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamRarePositionCharge

/-!
# ulam_uniform_outsider_loss

Topic: combinatorics   Node: b1319cc506a1

Provenance: original. Related work: IN-3890, OP-4544. A cross-family stability estimate toward arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. Theorems 1.1–1.3 of the latter concern anticodes above an exponential threshold in d. Compare ulam_sparse_deficit with its ambient logarithm. See state/campaigns/ulam_anticode_conjecture/redistribution.md.

There is a natural number T such that for all natural n,t,d with n=d+t and t≥T the following holds. Fix a t-element subset V of Fin n and a permutation v of Fin n. Let F and G be finite sets of permutations of Fin n, viewed as maps from positions to labels. Every member of F disagrees with v in relative order on V and every member of G agrees with v in relative order on V, comparing inverse images. Suppose every pair consisting of a member of F and a member of G has longest common subsequence length at least t. Put M=n!/t! and r=ceil(log₂(t+2)). Then min(M,2^(r²)|F|) ≤ 32(M−|G|).
-/

set_option maxHeartbeats 1200000
namespace USolid
open Finset UBound

-- A common order on a fixed set of positions determines each position.
private lemma slot_le {n : ℕ} {a b : Word n} {B : Pool n}
    (ord : Same a b B) (slots : B.image (pos a) = B.image (pos b))
    (i : Fin n) (hi : i ∈ B) : pos b i ≤ pos a i := by
  by_contra! lt
  let D := B.filter fun j => pos a j < pos b j
  have ne : D.Nonempty := ⟨i,mem_filter.mpr ⟨hi,lt⟩⟩
  obtain ⟨k,hk,first⟩ := D.exists_min_image (pos a) ne
  obtain ⟨kb,gap⟩ := mem_filter.mp hk
  have mem : pos a k ∈ B.image (pos b) := by
    rw [← slots]
    exact mem_image_of_mem (pos a) kb
  obtain ⟨j,jb,eq⟩ := mem_image.mp mem
  have earlier := (ord j jb k kb).mpr (eq.trans_lt gap)
  exact earlier.not_ge (first j (mem_filter.mpr ⟨jb,earlier.trans_eq eq.symm⟩))

-- Record the exterior positions and the projected word together.
private lemma projected_mass {n d : ℕ} (V : Pool n)
    (size : (univ \ V).card = d) (u : Word n → Word d)
    (recover : ∀ x y, u x = u y → Same x y (univ \ V))
    (a : Word n) (F : Fam n) (same : ∀ x ∈ F, Same x a V) :
    F.card ≤ n.choose d * (F.image u).card := by
  classical
  let B : Pool n := univ \ V
  let key (x : Word n) := (B.image (pos x),u x)
  let labels := (range n).powersetCard d ×ˢ F.image u
  have into (x : Word n) (hx : x ∈ F) : key x ∈ labels := by
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,mem_image_of_mem u hx⟩
    · exact image_subset_iff.mpr fun i _ => mem_range.mpr (x.symm i).isLt
    exact (card_image_of_injective B (show Function.Injective (pos x) from
      fun _ _ h => pos_inj x h)).trans size
  have inj : Set.InjOn key (F : Set (Word n)) := by
    intro x hx y hy eq
    have slots : B.image (pos x) = B.image (pos y) := congrArg Prod.fst eq
    have ord : Same x y B := recover x y (congrArg Prod.snd eq)
    refine UBound.fill x y B ?_ ?_
    · apply ((same x hx).trans (same y hy).symm).mono
      intro i hi
      by_contra hv
      exact (mem_sdiff.mp hi).2 (mem_sdiff.mpr ⟨mem_univ _,hv⟩)
    exact fun i hi => le_antisymm (slot_le ord.symm slots.symm i hi) (slot_le ord slots i hi)
  simpa only [labels,card_product,card_powersetCard,card_range] using
    card_le_card_of_injOn (s := F) (t := labels) key (fun x hx => into x hx) inj

lemma large {n d t J e : ℕ} (dn : n=d+t) (pay : 2^36*(J+1) ≤ e^2)
    (V : Pool n) (vt : V.card=t) (a c : Word n) (F G : Fam n)
    (same : ∀ x ∈ F, Same x a V) (pure : ∀ y ∈ G, Same y c V)
    (eq : UBound.dist c a V = e) (cross : ∀ x ∈ F, ∀ y ∈ G, t ≤ ulam_lcs n x y) :
    min (n.descFactorial d) (2^J*F.card) ≤ 4*(n.descFactorial d - G.card) := by
  classical
  let B : Pool n := univ \ V
  have size : B.card = d := by
    unfold B
    rw [card_sdiff_of_subset (subset_univ V),card_univ,Fintype.card_fin,vt]
    omega
  obtain ⟨u,emb,inside,trace,metric,_,_⟩ := ULocal.project B size
  have all : univ.image emb = B := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => inside i) ?_
    rw [card_image_of_injective _ emb.injective,card_univ,Fintype.card_fin,size]
  have recover (x y : Word n) (eq : u x = u y) : Same x y B := by
    rw [← all,← trace x y univ,eq]
    exact Same.refl _ _
  have left := projected_mass V size u recover a F same
  have right := projected_mass V size u recover c G pure
  have exterior : ∀ X ∈ F.image u, ∀ Y ∈ G.image u, e ≤ ulam_lcs d X Y := by
    intro X hX Y hY
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hX
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hY
    have transfer : UBound.dist c a V ≤ UBound.dist x y V := by
      obtain ⟨U,_,sz,matchV⟩ := deletion x y V
      have agree : Same c a (V \ U) :=
        ((pure y hy).symm.mono sdiff_subset).trans
          (matchV.symm.trans ((same x hx).mono sdiff_subset))
      exact (UBound.dist_le (U := U) agree).trans sz.le
    have dis : Disjoint V B := disjoint_left.mpr fun _ hi hb => (mem_sdiff.mp hb).2 hi
    have tot : V ∪ B = univ := union_sdiff_of_subset (subset_univ V)
    have combined := UBound.dist_add x y dis
    rw [tot,← metric x y,dist_univ (u x) (u y),dist_univ x y] at combined
    have long := cross x hx y hy
    omega
  have push := ulam_exterior_expansion pay (F.image u) (G.image u) exterior
  have mass : n.descFactorial d = n.choose d * d.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,mul_comm]
  calc
    _ ≤ n.choose d * min d.factorial (2^J*(F.image u).card) := by
      rw [mass,mul_min_of_nonneg _ _ (Nat.zero_le _),mul_left_comm (n.choose d) (2^J)]
      exact min_le_min le_rfl (Nat.mul_le_mul_left _ left)
    _ ≤ n.choose d * (4*(d.factorial - (G.image u).card)) := Nat.mul_le_mul_left _ push
    _ ≤ _ := by
      rw [mass,mul_left_comm (n.choose d) 4,Nat.mul_sub]
      exact Nat.mul_le_mul_left 4 (Nat.sub_le_sub_left right _)

end USolid

namespace USolid
open Finset UBound

-- Only the t anchors determine the displacement and its range.
private lemma select {n t r : ℕ}
    (V : Pool n) (vt : V.card=t) (c : Word n) (F : Fam n) (fn : F.Nonempty)
    (ht : 4 ≤ t) (nl : t+1 ≤ 2^r) :
    ∃ (e : ℕ) (U : Fam n) (a : Word n), U ⊆ F ∧ a ∈ U ∧ UBound.dist c a V = e ∧
      (∀ x ∈ U, Same x a V) ∧ F.card ≤ 2^(r+3*r*e)*U.card := by
  let f := fun a => UBound.dist c a V
  have inside (a) (_ : a ∈ F) : f a ∈ range (t+1) := by
    obtain ⟨T,sub,card,_⟩ := deletion c a V
    have := card_le_card sub
    apply mem_range.mpr
    unfold f
    omega
  obtain ⟨e,_,H,hf,ne,high,eq⟩ := pin F fn f _ inside (card_range (t+1)).le
  obtain ⟨U,uh,fee,same⟩ := USlice.local_split H V c vt ht (u:=e) (fun a ha => (eq a ha).le)
    H (Subset.refl H) ne
  have pos := Nat.pos_of_mul_pos_left ((card_pos.mpr ne).trans_le fee)
  obtain ⟨a,au⟩ := card_pos.mp pos
  refine ⟨e,U,a,uh.trans hf,au,eq _ (uh au),fun x hx => same x hx a au,?_⟩
  have price : 2*t*(t+1) ≤ 2^(3*r) := by
    have a1 : 2 ≤ 2^r := by omega
    have a2 : t ≤ 2^r := by omega
    have a3 : t+1 ≤ 2^r := by omega
    exact (Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3).trans_eq (by
      rw [show 3*r = r+r+r by omega,pow_add,pow_add])
  calc
    _ ≤ 2^r*((2^(3*r))^e*U.card) := high.trans (Nat.mul_le_mul nl
      (fee.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left price _))))
    _ = _ := by rw [pow_add,pow_mul _ (3*r) e,mul_assoc]

lemma threshold (T R : ℕ) :
    ∃ S : ℕ, ∀ t : ℕ, S ≤ t → T ≤ t ∧ 4 ≤ t ∧ R ≤ Nat.clog 2 (t+2) := by
  refine ⟨max T (2^R+4),?_⟩
  intro t ht
  refine ⟨(le_max_left _ _).trans ht,(Nat.le_add_left 4 _).trans ((le_max_right _ _).trans ht),?_⟩
  have h := Nat.clog_mono_right 2 (show 2^R ≤ t+2 by omega)
  rwa [Nat.clog_pow 2 R (by decide)] at h

private lemma split_price {r e : ℕ} (rp : 2^48 ≤ r) :
    2^36*(r+3*r*e+r^2+1) ≤ e^2 ∨ r+3*r*e+r^2 ≤ r^5 := by
  by_cases far : 2^42*r ≤ e
  · left
    have re : r ≤ r*e := Nat.le_mul_of_pos_right _ (by omega)
    have sqle : r^2 ≤ r*e := by rw [sq]; exact Nat.mul_le_mul_left _ (by omega)
    have fee := Nat.mul_le_mul_right e far
    rw [mul_assoc,← pow_two] at fee
    rw [mul_assoc 3]
    omega
  right
  have re : r ≤ r^2 := Nat.le_self_pow (by decide : 2 ≠ 0) r
  have low := Nat.mul_le_mul_left r (le_of_not_ge far)
  rw [mul_left_comm r (2^42),← pow_two] at low
  have high := Nat.mul_le_mul_right (r^2) rp
  rw [← pow_succ', show 2+1=3 by rfl] at high
  have grow : r^3 ≤ r^5 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [mul_assoc 3]
  omega

end USolid

open Finset UBound

theorem ulam_uniform_outsider_loss :
    ∃ T : ℕ, ∀ n t d : ℕ, n = d+t → T ≤ t →
      ∀ (V : Pool n), V.card=t → ∀ (v : Word n) (F G : Fam n),
      (∀ x ∈ F, ¬ Same x v V) → (∀ y ∈ G, Same y v V) →
      (∀ x ∈ F, ∀ y ∈ G, t ≤ ulam_lcs n x y) →
      min (n.descFactorial d) (2^((Nat.clog 2 (t+2))^2)*F.card) ≤
        32*(n.descFactorial d - G.card) := by
  classical
  obtain ⟨T,small⟩ := ulam_uniform_order_loss
  obtain ⟨S,high⟩ := USolid.threshold T (2^48)
  refine ⟨S,?_⟩
  intro n t d dn st V vt v F G out pure cross
  let r := Nat.clog 2 (t+2)
  obtain ⟨tt,ht,rp⟩ := high t st
  change 2^48 ≤ r at rp
  have nl : t+1 ≤ 2^r := le_trans (by omega : t+1 ≤ t+2) (Nat.le_pow_clog (by decide) _)
  by_cases fn : F.Nonempty
  · by_cases gn : G.Nonempty
    · obtain ⟨e,U,a,uf,au,eq,same,mass⟩ := USolid.select V vt v F fn ht nl
      have diff := out a (uf au)
      have both (x) (hx : x ∈ U) := cross x (uf hx)
      have dp : 0 < d := by
        obtain ⟨y,hy⟩ := gn
        by_contra! dz
        have h : UBound.dist a y univ = 0 := by
          rw [dist_univ]
          have := both a au y hy
          omega
        exact diff (((UBound.same_zero h).mono (subset_univ V)).trans (pure y hy))
      let J := r+3*r*e+r^2
      have rise : 2^(r^2)*F.card ≤ 2^J*U.card := by
        unfold J
        rw [add_comm,pow_add,mul_assoc]
        exact Nat.mul_le_mul_left _ mass
      refine (min_le_min le_rfl rise).trans ?_
      rcases USolid.split_price (e:=e) rp with far|near
      · exact (USolid.large dn far V vt a v U G same pure eq both).trans
          (Nat.mul_le_mul_right _ (by decide : 4 ≤ 32))
      exact (min_le_min le_rfl (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide : 0 < 2) near))).trans
          (small n t d dn tt dp V vt a v U G ⟨a,au⟩ diff same pure both)
    rw [not_nonempty_iff_eq_empty.mp gn,card_empty,Nat.sub_zero]
    exact (min_le_left _ _).trans (Nat.le_mul_of_pos_left _ (by decide))
  simp [not_nonempty_iff_eq_empty.mp fn]
