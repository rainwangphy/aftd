import AFTD.Prelude
import AFTD.Kb.Tcs.UlamWeightedPairCharge
import AFTD.Kb.Tcs.UlamSmallDeletionEncoding
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamRarePositionCharge

/-!
# ulam_frequency_encoding

Topic: combinatorics   Node: 9be6857e714f

Provenance: helper lemma. IN-3659, OP-4544. Conjecture 1 of arXiv:2403.02276. Theorems 1.1 and 1.2 and Section 6 of arXiv:2612.40620 give an exponential sufficient threshold and ask to improve it. First-round count for ulam_quadratic_concentration. The names y,v,p denote the number of union labels outside J and Hi, the number of common deletions outside Qi and Hi, and the smaller number of deletions off J and the rare set of i.

Take positive n,d and a nonempty family F. Fix two reference rows a,b, a set J of size at most 4d containing both rare sets and giving agreement off J, and a heavy pool P of size at most 1024d². For each row i use a valid split Qi,Hi of sizes q,h. Minimum aligning deletions Aᵢ,Bᵢ against a,b containing the corresponding two rare sets have size at most q+2h+k≤2d. Use fixed counts y,v,p as in ulam_small_deletion_encoding, with p≤2d. Prescribe position sets for the nonrare labels, with sum of sizes over Aᵢ at most 8192d² z for every row. Put w=|J∖Rₐ|+|J∖Rᵦ|. For s≥8193 the bound is 2^(8192h)|F| ≤ 2^(2^s) n^(q+2h+p) 2^(w+2p) (65536d²)^(y−p) 4^(h+k) 2^(2z) (8192d²)^v.
-/

section
namespace UBound
open Finset
variable {n d : ℕ}

private lemma win2_count {α β : Type*} (S : Finset α) (T : Finset β)
    (p : α → β → Prop) [∀ x y, Decidable (p x y)] (K N m : ℕ)
    (lo : ∀ y ∈ T, K ≤ N * (S.filter fun x => p x y).card)
    (up : ∀ x ∈ S, (T.filter fun y => p x y).card ≤ m) :
    K * T.card ≤ N * m * S.card := by
  have inc :
      (∑ y ∈ T, (S.filter fun x => p x y).card) =
        ∑ x ∈ S, (T.filter fun y => p x y).card := by
    simp only [card_filter]
    exact sum_comm
  calc
    K * T.card = ∑ _y ∈ T, K := by simp [mul_comm]
    _ ≤ ∑ y ∈ T, N * (S.filter fun x => p x y).card := sum_le_sum lo
    _ = N * ∑ x ∈ S, (T.filter fun y => p x y).card := by
      rw [← mul_sum, inc]
    _ ≤ N * ∑ _x ∈ S, m := Nat.mul_le_mul_left _ (sum_le_sum up)
    _ = N * m * S.card := by simp only [sum_const, smul_eq_mul]; ring

private def win2Near (F : Fam n) (d : ℕ) (x : Fin n) (k : ℕ) : Fam n :=
  F.filter fun i => Nat.dist k (pos i x) ≤ d

private def win2Hot (F : Fam n) (d : ℕ) (x : Fin n) : Finset ℕ :=
  (range n).filter fun k => F.card ≤ 1024*d * (win2Near F d x k).card

private def win2Opts (F : Fam n) (d : ℕ) (x : Fin n) : Finset ℕ :=
  (win2Hot F d x).biUnion fun k => Icc (k - 2*d) (k + 2*d)

private def win2Rare (F : Fam n) (d : ℕ) (i : Word n) : Pool n :=
  univ.filter fun x => pos i x ∉ win2Opts F d x

private def win2Sparse (F : Fam n) (d : ℕ) (i : Word n) : Pool n :=
  univ.filter fun x => 1024*d * (win2Near F d x (pos i x)).card < F.card

private lemma win2_band {k t d : ℕ} (h : Nat.dist k t ≤ d) :
    t ∈ Icc (k - 2*d) (k + 2*d) := by
  unfold Nat.dist at h
  exact mem_Icc.mpr (by omega)

private lemma win2_total (F : Fam n) (hd : 0 < d) (x : Fin n) :
    F.card * (win2Opts F d x).card ≤
      8192*d^2 * (F.filter fun i => x ∉ win2Rare F d i).card := by
  let S := F.filter fun i => x ∉ win2Rare F d i
  rw [show 8192*d^2 = 1024*d*(8*d) by ring]
  apply win2_count S (win2Opts F d x) (fun i t => Nat.dist t (pos i x) ≤ 3*d)
    F.card (1024*d) (8*d)
  · intro t ht
    obtain ⟨k,hk,hkt⟩ := mem_biUnion.mp ht
    have hot : F.card ≤ 1024*d * (win2Near F d x k).card := (mem_filter.mp hk).2
    refine hot.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro i hi
    obtain ⟨hiF,close⟩ := mem_filter.mp hi
    change Nat.dist k (pos i x) ≤ d at close
    have good : pos i x ∈ win2Opts F d x :=
      mem_biUnion.mpr ⟨k,hk,win2_band close⟩
    have inS : i ∈ S := mem_filter.mpr ⟨hiF,fun h => (mem_filter.mp h).2 good⟩
    refine mem_filter.mpr ⟨inS,?_⟩
    have interval := mem_Icc.mp hkt
    change Nat.dist t (pos i x) ≤ 3*d
    unfold Nat.dist at close ⊢
    omega
  intro i _
  refine (card_le_card (t := Icc (pos i x - 3*d) (pos i x + 3*d)) ?_).trans ?_
  · intro t ht
    have h := (mem_filter.mp ht).2
    change Nat.dist t (pos i x) ≤ 3*d at h
    unfold Nat.dist at h
    exact mem_Icc.mpr (by omega)
  rw [Nat.card_Icc]
  omega

-- A position close to either endpoint's rare position cannot itself be hot.
private lemma win2_sparse (F : Fam n) (d : ℕ) (i j : Word n) (x : Fin n)
    (hx : x ∈ win2Rare F d j) (near : Nat.dist (pos i x) (pos j x) ≤ d) :
    x ∈ win2Sparse F d i := by
  refine mem_filter.mpr ⟨mem_univ _,lt_of_not_ge ?_⟩
  intro h
  have hot : pos i x ∈ win2Hot F d x :=
    mem_filter.mpr ⟨mem_range.mpr (i.symm x).isLt,h⟩
  exact (mem_filter.mp hx).2 (mem_biUnion.mpr ⟨pos i x,hot,win2_band near⟩)

private lemma win2_sub (F : Fam n) (d : ℕ) (i : Word n) :
    win2Rare F d i ⊆ win2Sparse F d i := by
  intro x hx
  exact win2_sparse F d i i x hx (by simp [Nat.dist])

private lemma win2_few (F : Fam n) (hf : F.Nonempty) (hd : 0 < d)
    (anti : Anti F d) (i : Word n) (hi : i ∈ F) :
    (win2Sparse F d i).card ≤ d := by
  classical
  by_contra! h
  obtain ⟨X,hX,hc⟩ := exists_subset_card_eq
    (show d+1 ≤ (win2Sparse F d i).card from h)
  let V (x : Fin n) := win2Near F d x (pos i x)
  have hl : 1024*d * (X.biUnion V).card ≤ X.card * F.card := by
    calc
      _ ≤ 1024*d * ∑ x ∈ X, (V x).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ x ∈ X, 1024*d * (V x).card := mul_sum _ _ _
      _ ≤ ∑ _x ∈ X, F.card := sum_le_sum fun x hx => (mem_filter.mp (hX hx)).2.le
      _ = _ := by simp
  have he : ¬ F ⊆ X.biUnion V := by
    intro sub
    have h₁ := Nat.mul_le_mul_left (1024*d) (card_le_card sub)
    have h₂ := Nat.le_of_mul_le_mul_right (h₁.trans hl) (card_pos.mpr hf)
    omega
  obtain ⟨j,hj,miss⟩ := not_subset.mp he
  obtain ⟨D,_,hD,same⟩ := deletion i j univ
  have small : D.card ≤ d := hD.le.trans (dist_of_lcs (anti i hi j hj))
  have small' : (univ \ (univ \ D)).card ≤ d := by simpa using small
  have sub : X ⊆ D := by
    intro x hx
    by_contra hn
    have close := forced same small' (mem_sdiff.mpr ⟨mem_univ x,hn⟩)
    exact miss (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hj,close⟩⟩)
  have := card_le_card sub
  omega

private lemma win2_pair (F : Fam n) (Q H : Word n → Pool n)
    (eq : ∀ i, rareSet Q H i = win2Rare F d i)
    (i j : Word n) (h : dist i j univ ≤ d) :
    jointCost Q H i j - d ≤
      ((win2Sparse F d i).filter fun x => Nat.dist (pos i x) (pos j x) ≤ d).card := by
  let C := coverSet Q H i j
  let B := (win2Sparse F d i).filter fun x => Nat.dist (pos i x) (pos j x) ≤ d
  have far : ∀ x ∈ C \ B, d < Nat.dist (pos i x) (pos j x) := by
    intro x hx
    obtain ⟨hc,hb⟩ := mem_sdiff.mp hx
    change x ∈ rareSet Q H i ∪ rareSet Q H j at hc
    rw [eq i,eq j] at hc
    apply lt_of_not_ge
    intro near
    apply hb
    refine mem_filter.mpr ⟨?_,near⟩
    rcases mem_union.mp hc with hi|hj
    · exact win2_sub F d i hi
    exact win2_sparse F d i j x hj near
  have paid := off_bound h far
  have sub : joint Q H i j ⊆ univ \ (C \ B) := by
    intro x hx
    exact mem_sdiff.mpr ⟨mem_univ _,fun h' =>
      (mem_sdiff.mp hx).2 (mem_sdiff.mp h').1⟩
  have le := dist_mono i j sub
  have splitC := card_sdiff_add_card_inter C B
  have inside := card_le_card (show C ∩ B ⊆ B from inter_subset_right)
  change C.card + dist i j (joint Q H i j) - d ≤ B.card
  omega

private lemma win2_cost (F : Fam n) (Q H : Word n → Pool n) (hd : 0 < d)
    (anti : Anti F d) (eq : ∀ i, rareSet Q H i = win2Rare F d i)
    (i : Word n) (hi : i ∈ F) (few : (win2Sparse F d i).card ≤ d) :
    128 * (∑ j ∈ F, (jointCost Q H i j - d)) ≤ F.card := by
  let X := win2Sparse F d i
  have inc :
      (∑ j ∈ F, (X.filter fun x => Nat.dist (pos i x) (pos j x) ≤ d).card) =
        ∑ x ∈ X, (win2Near F d x (pos i x)).card := by
    simp only [win2Near,card_filter]
    exact sum_comm
  have big : 1024*d * (∑ j ∈ F, (jointCost Q H i j - d)) ≤ d * F.card := by
    calc
      _ ≤ 1024*d * ∑ j ∈ F,
          (X.filter fun x => Nat.dist (pos i x) (pos j x) ≤ d).card :=
        Nat.mul_le_mul_left _ (sum_le_sum fun j hj =>
          win2_pair F Q H eq i j (dist_of_lcs (anti i hi j hj)))
      _ = ∑ x ∈ X, 1024*d * (win2Near F d x (pos i x)).card := by
        rw [inc, mul_sum]
      _ ≤ ∑ _x ∈ X, F.card := sum_le_sum fun x hx => (mem_filter.mp hx).2.le
      _ = X.card * F.card := by simp
      _ ≤ d * F.card := Nat.mul_le_mul_right _ few
  have bound : 1024 * (∑ j ∈ F, (jointCost Q H i j - d)) ≤ F.card := by
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [← mul_assoc, mul_comm d 1024]
    exact big
  omega

lemma choice2 {n d : ℕ} (F : Fam n) (hf : F.Nonempty) (hd : 0 < d) (anti : Anti F d) :
    ∃ Q H : Word n → Pool n, ∃ P : Pool n, ∃ O : Fin n → Finset ℕ,
      P.card ≤ 1024*d^2 ∧
      (∀ i ∈ F, valid Q H P d i) ∧
      (∀ x, 1024*d * (F.filter fun i => x ∈ H i).card ≤ F.card) ∧
      (∀ i ∈ F, ∀ x ∉ rareSet Q H i, pos i x ∈ O x) ∧
      (∀ x, F.card * (O x).card ≤
        8192*d^2 * (F.filter fun i => x ∉ rareSet Q H i).card) ∧
      (∀ i ∈ F, 128 * (∑ j ∈ F, (jointCost Q H i j - d)) ≤ F.card) := by
  let N := 1024*d
  let R := win2Rare F d
  let P : Pool n := univ.filter fun x => F.card ≤ N * (F.filter fun i => x ∈ R i).card
  let Q := fun i => R i ∩ P
  let H := fun i => R i \ P
  have small := win2_few F hf hd anti
  have hr (i : Word n) (hi : i ∈ F) : (R i).card ≤ d :=
    (card_le_card (win2_sub F d i)).trans (small i hi)
  have hp : P.card ≤ 1024*d^2 := by
    have h : F.card * P.card ≤ N * d * F.card := by
      apply win2_count F P (fun i x => x ∈ R i) F.card N d
      · intro x hx
        exact (mem_filter.mp hx).2
      intro i hi
      refine (card_le_card ?_).trans (hr i hi)
      intro x hx
      exact (mem_filter.mp hx).2
    rw [mul_comm F.card,show N*d = 1024*d^2 by dsimp [N]; ring] at h
    exact Nat.le_of_mul_le_mul_right h (card_pos.mpr hf)
  have eq (i : Word n) : rareSet Q H i = win2Rare F d i := by
    change (R i ∩ P) ∪ (R i \ P) = R i
    ext x
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  have ht (x : Fin n) : N * (F.filter fun i => x ∈ H i).card ≤ F.card := by
    by_cases hx : x ∈ P
    · have hem : (F.filter fun i => x ∈ H i) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr ?_
        intro i hi
        exact (mem_sdiff.mp (mem_filter.mp hi).2).2 hx
      rw [hem,card_empty,mul_zero]
      exact Nat.zero_le _
    have hlt : N * (F.filter fun i => x ∈ R i).card < F.card :=
      lt_of_not_ge fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) hlt.le
    intro i hi
    obtain ⟨hiF,hxi⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hiF,(mem_sdiff.mp hxi).1⟩
  refine ⟨Q,H,P,win2Opts F d,hp,?_,ht,?_,?_,?_⟩
  · intro i hi
    refine ⟨inter_subset_right,disjoint_left.mpr ?_,?_⟩
    · intro x hx hp'
      exact (mem_sdiff.mp hx).2 hp'
    change (rareSet Q H i).card ≤ d
    rw [eq i]
    exact hr i hi
  · intro i _ x hx
    rw [eq i] at hx
    by_contra h
    exact hx (mem_filter.mpr ⟨mem_univ _,h⟩)
  · intro x
    have same : (F.filter fun i => x ∉ rareSet Q H i) =
        (F.filter fun i => x ∉ win2Rare F d i) := by
      ext i
      simp only [mem_filter,eq i]
    rw [same]
    exact win2_total F hd x
  intro i hi
  exact win2_cost F Q H hd anti eq i hi (small i hi)

end UBound
end

namespace UBound
open Finset

-- Bound the coefficient using the v-th term of the exponential series at b.
lemma option_choose (m b v : ℕ) (hm : 0 < m) :
    (m*b).choose v ≤ 2^(2*b) * m^v := by
  have e : Real.exp (b : ℝ) ≤ (2:ℝ)^(2*b) := by
    rw [← Real.exp_one_pow b, pow_mul (2:ℝ) 2 b]
    exact pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_one_lt_three.le.trans (by norm_num)) _
  have t := (Real.pow_div_factorial_le_exp (b : ℝ) (Nat.cast_nonneg b) v).trans e
  have p : (0:ℝ) < m := by exact_mod_cast hm
  have ch := Nat.choose_le_pow_div (α := ℝ) v (m*b)
  simp only [Nat.cast_pow, Nat.cast_mul, mul_pow] at ch
  have k : (((m*b).choose v : ℕ) : ℝ) ≤ (2:ℝ)^(2*b) * (m:ℝ)^v := by
    calc
      _ ≤ ((m:ℝ)^v * (b:ℝ)^v) / (v.factorial : ℝ) := ch
      _ = ((b:ℝ)^v / (v.factorial : ℝ)) * (m:ℝ)^v := by
        rw [div_mul_eq_mul_div, mul_comm ((m:ℝ)^v)]
      _ ≤ _ := mul_le_mul_of_nonneg_right t (pow_pos p v).le
  exact_mod_cast k

variable {n q h d v b : ℕ}

lemma restored2 (F : Fam n) (Q : Word n → Pool n) (H E : Pool n)
    (options : Fin n → Finset ℕ) (hd : 0 < d) (hn : 0 < n) (ne : F.Nonempty)
    (hh : H.card = h) (dis : Disjoint E H) (ev : E.card = q+v)
    (hq : ∀ c ∈ F, Q c ⊆ E ∧ (Q c).card = q)
    (co : ∀ a ∈ F, ∀ b ∈ F, Same a b ((univ \ H) \ E))
    (osl : ∑ x ∈ E, (options x).card ≤ 8192*d^2*b)
    (opt : ∀ a ∈ F, ∀ x ∉ Q a ∪ H, pos a x ∈ options x) :
    F.card ≤ 2^(2*b) * (8192*d^2)^v * n^(q+h) := by
  classical
  let U := Finset.sigma (α := fun _ : Fin n => ℕ) E options
  let pairAt (a : Word n) (x : Fin n) : Σ _ : Fin n, ℕ := ⟨x,pos a x⟩
  let seen (a : Word n) := (E \ Q a).image (pairAt a)
  have bound : (U.powersetCard v).card ≤ 2^(2*b) * (8192*d^2)^v := by
    have uc : U.card ≤ 8192*d^2*b := by
      unfold U
      rw [card_sigma]
      exact osl
    rw [card_powersetCard]
    exact (Nat.choose_le_choose v uc).trans (option_choose (8192*d^2) b v (by positivity))
  have mem (a : Word n) (ha : a ∈ F) : seen a ∈ U.powersetCard v := by
    apply mem_powersetCard.mpr
    constructor
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨xe,xq⟩ := mem_sdiff.mp hx
      have xh : x ∉ H := disjoint_left.mp dis xe
      exact mem_sigma.mpr ⟨xe,opt a ha x (fun h => (mem_union.mp h).elim xq xh)⟩
    · have inj : Function.Injective (pairAt a) := by
        intro x y hxy
        exact congrArg (fun z : Σ _ : Fin n, ℕ => z.1) hxy
      unfold seen
      rw [card_image_of_injective _ inj,card_sdiff_of_subset (hq a ha).1,(hq a ha).2,ev]
      omega
  obtain ⟨L,_,G,gf,gn,gs,ge⟩ := pin F ne seen (U.powersetCard v) mem bound
  obtain ⟨c,hc⟩ := id gn
  have same (a : Word n) (ha : a ∈ G) (x : Fin n) (hx : x ∈ E \ Q c) :
      pos a x = pos c x := by
    have hz : pairAt c x ∈ seen a := by
      rw [ge a ha, ← ge c hc]
      exact mem_image_of_mem _ hx
    obtain ⟨y,_,hy⟩ := mem_image.mp hz
    have yx : y = x := congrArg (fun z : Σ _ : Fin n, ℕ => z.1) hy
    subst y
    exact congrArg (fun z : Σ _ : Fin n, ℕ => z.2) hy
  have esz : (Q c ∪ H).card ≤ q+h := by
    refine (card_union_le _ _).trans ?_
    rw [(hq c (gf hc)).2,hh]
  obtain ⟨I,ig,_,isz,ip⟩ := pinVals G gn (Q c ∪ H) pos (fun _ => range n) n
    (fun a _ x _ => mem_range.mpr (a.symm x).isLt) (fun _ _ => (card_range _).le)
  have uniq : I.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha a' ha'
    apply fill a a' (H ∪ E)
    · exact (co a (gf (ig ha)) a' (gf (ig ha'))).mono (by intro x hx; simp at hx ⊢; tauto)
    intro x hx
    by_cases ht : x ∈ Q c ∪ H
    · exact ip a ha a' ha' x ht
    have xe : x ∈ E \ Q c := by simp at hx ht ⊢; tauto
    exact (same a (ig ha) x xe).trans (same a' (ig ha') x xe).symm
  have tg := isz.trans (Nat.mul_le_mul (Nat.pow_le_pow_right hn esz) uniq)
  rw [mul_one] at tg
  exact gs.trans (Nat.mul_le_mul_left _ tg)

end UBound

namespace UBound

private lemma scale2_margin {s : ℕ} (hs : 8193 ≤ s) :
    2^s + 1000*s ≤ 2^(2*s) := by
  have step : 11+s ≤ 2*s := by omega
  calc
    2^s + 1000*s ≤ 2^s + 1000*2^s :=
      Nat.add_le_add (le_refl _)
        (Nat.mul_le_mul_left _ s.lt_two_pow_self.le)
    _ = (1+1000)*2^s := by rw [add_mul, one_mul]
    _ ≤ 2^11 * 2^s := Nat.mul_le_mul_right _ (by decide)
    _ = 2^(11+s) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) step

lemma bigScale : ∃ C : ℕ, 0 < C ∧ 2^8192 ≤ C ∧ ∀ n d : ℕ, 0 < d →
    C*d^2 < n → n ≤ 2^601*d^3 →
    ∃ s : ℕ, 8193 ≤ s ∧ 2^(16*s) ≤ d ∧ d ≤ 2^(32*s) ∧ n ≤ 2^(128*s) ∧
      2^s+1000*s ≤ 2^(2*s) ∧ (2^(2*s))^6 ≤ d := by
  refine ⟨2^(601+131088), pow_pos (by decide) _,
    Nat.pow_le_pow_right (by decide) (by decide), ?_⟩
  intro n d hd low high
  have logmin : 131088 ≤ Nat.log 2 d := by
    have p : 2^601 * 2^131088 * d^2 < 2^601 * d * d^2 := by
      rw [← pow_add, mul_assoc (2^601) d, ← pow_succ' d 2]
      exact low.trans_le high
    exact Nat.le_log_of_pow_le (by decide)
      (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right p)).le
  clear low
  let s := Nat.log 2 d / 16
  have hs : 8193 ≤ s := by unfold s; omega
  have lo : 2^(16*s) ≤ d :=
    (Nat.pow_le_pow_right (by decide) (show 16*s ≤ Nat.log 2 d by unfold s; omega)).trans
      (Nat.pow_log_le_self _ hd.ne')
  have hi : d ≤ 2^(32*s) :=
    (Nat.lt_pow_of_log_lt (by decide : 1 < 2) (show Nat.log 2 d < 32*s by unfold s; omega)).le
  refine ⟨s, hs, lo, hi, ?_, scale2_margin hs, ?_⟩
  · calc
      n ≤ 2^601 * d^3 := high
      _ ≤ 2^601 * (2^(32*s))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _)
      _ = 2^(601 + 32*s*3) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  · rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (show 2*s*6 ≤ 16*s by omega)).trans lo

end UBound

namespace UBound
open Finset

-- When the base doubles, pay for the extra factor of two in each of the
-- first 2^(j+1) steps. After that, the factorial grows at least as fast.
private lemma pinH_huge_dyadic (j h : ℕ) :
    ((2 : ℕ)^j)^h ≤ 2^(2^(j+1) : ℕ) * h.factorial := by
  induction j generalizing h with
  | zero =>
    rw [pow_zero, one_pow]
    exact Nat.mul_pos (by positivity) (Nat.factorial_pos h)
  | succ j ih =>
    have early (s : ℕ) (hs : s ≤ 2^(j+1)) :
        ((2 : ℕ)^(j+1))^s ≤ 2^(2^(j+1+1) : ℕ) * s.factorial := by
      calc
        ((2 : ℕ)^(j+1))^s = 2^s * (2^j)^s := by rw [pow_succ' 2 j, mul_pow]
        _ ≤ 2^(2^(j+1) : ℕ) * (2^(2^(j+1) : ℕ) * s.factorial) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hs) (ih s)
        _ = _ := by rw [← mul_assoc, ← pow_add, ← two_mul, ← pow_succ' 2 (j+1)]
    induction h with
    | zero => exact early 0 (Nat.zero_le _)
    | succ h prev =>
      by_cases hs : h+1 ≤ 2^(j+1)
      · exact early (h+1) hs
      calc
        ((2 : ℕ)^(j+1))^(h+1) = (2^(j+1))^h * 2^(j+1) := pow_succ _ _
        _ ≤ (2^(2^(j+1+1) : ℕ) * h.factorial) * (h+1) :=
          Nat.mul_le_mul prev (lt_of_not_ge hs).le
        _ = _ := by rw [Nat.factorial_succ]; ring

lemma pinH_huge {n h s : ℕ} (hs : 8193 ≤ s) (F : Fam n) (hn : F.Nonempty) (H : Word n → Pool n)
    (he : ∀ a ∈ F, (H a).card = h) :
    ∃ L : Pool n, L.card = h ∧ ∃ G ⊆ F,
      G.Nonempty ∧ 2^(8192*h)*F.card ≤ 2^(2^s : ℕ)*n^h*G.card ∧ ∀ a ∈ G, H a = L := by
  have size : ((univ : Pool n).powersetCard h).card ≤ n.choose h := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  obtain ⟨L, hl, G, gf, gn, bd, val⟩ := pin F hn H ((univ : Pool n).powersetCard h)
    (fun a ha => mem_powersetCard.mpr ⟨subset_univ _, he a ha⟩) size
  refine ⟨L, (mem_powersetCard.mp hl).2, G, gf, gn, ?_, val⟩
  have fac : 2^(8192*h) ≤ 2^(2^s : ℕ) * h.factorial := by
    rw [pow_mul]
    have bound := pinH_huge_dyadic (s-1) h
    rw [Nat.sub_add_cancel (show 1 ≤ s by omega)] at bound
    exact le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide)
      (show 8192 ≤ s-1 by omega)) h) bound
  have mult : 2^(8192*h)*n.choose h ≤ 2^(2^s : ℕ)*n^h := by
    refine (Nat.mul_le_mul_right _ fac).trans ?_
    rw [mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
  calc
    2^(8192*h)*F.card ≤ 2^(8192*h)*(n.choose h*G.card) := Nat.mul_le_mul_left _ bd
    _ = (2^(8192*h)*n.choose h)*G.card := (mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ mult

end UBound

namespace UBound
open Finset
variable {n d k h q w y v p z : ℕ}

lemma fiber2 (F : Fam n) (a b : Word n) (A B Q : Word n → Pool n) (H : Pool n)
    (options : Fin n → Finset ℕ)
    (hd : 0 < d) (hn : 0 < n) (ne : F.Nonempty) (hh : H.card = h)
    (eq : q+2*h+k ≤ 2*d)
    (cap : ∀ i ∈ F, (A i).card ≤ q+2*h+k ∧ (B i).card ≤ q+2*h+k ∧ Same a i (univ \ A i) ∧
      Same b i (univ \ B i))
    (vg : ∀ i ∈ F, (Q i).card = q ∧ Disjoint (Q i) H ∧ Q i ∪ H ⊆ A i ∩ B i ∧
      (visible (A i) (B i) (Q i ∪ H)).card = v)
    (const : ∀ i ∈ F, ∀ j ∈ F, A i = A j ∧ B i = B j)
    (osl : ∀ i ∈ F, ∑ x ∈ A i, (options x).card ≤ 8192*d^2*z)
    (opt : ∀ i ∈ F, ∀ x ∉ Q i ∪ H, pos i x ∈ options x) :
    F.card ≤ 4^(h+k) * (2^(2*z) * (8192*d^2)^v * n^(q+h)) := by
  obtain ⟨c,hc⟩ := id ne
  have l := (cap c hc).1
  have r := (cap c hc).2.1
  obtain ⟨qc,dis,sub,vis⟩ := vg c hc
  have isz : (A c ∩ B c).card = q+h+v := by
    have inc := card_le_card sub
    unfold visible at vis
    rw [card_sdiff_of_subset sub,card_union_of_disjoint dis,qc,hh] at vis
    rw [card_union_of_disjoint dis,qc,hh] at inc
    omega
  have al := card_sdiff_add_card_inter (A c) (B c)
  have bl := card_sdiff_add_card_inter (B c) (A c)
  rw [inter_comm] at bl
  have both (i : Word n) (hi : i ∈ F) :
      Same a i (univ \ A c) ∧ Same b i (univ \ B c) := by
    rw [(const c hc i hi).1,(const c hc i hi).2]
    exact (cap i hi).2.2
  obtain ⟨G,gf,gn,gs,co⟩ := ulam_merge_orders F (A c) (B c) univ (u := h+k) ne
    (by omega) (by omega) (fun i hi j hj =>
      ⟨(both i hi).1.symm.trans (both j hj).1,(both i hi).2.symm.trans (both j hj).2⟩)
  let E := (A c ∩ B c) \ H
  have eh : E.card = q+v := by
    unfold E
    rw [card_sdiff_of_subset (Subset.trans subset_union_right sub),isz,hh]
    omega
  have info (i : Word n) (hi : i ∈ G) : Q i ⊆ E ∧ (Q i).card = q := by
    obtain ⟨qi,di,si,_⟩ := vg i (gf hi)
    refine ⟨?_,qi⟩
    unfold E
    rw [(const c hc i (gf hi)).1,(const c hc i (gf hi)).2]
    exact fun x hx => mem_sdiff.mpr
      ⟨si (mem_union_left _ hx),disjoint_left.mp di hx⟩
  have same (i : Word n) (hi : i ∈ G) (j : Word n) (hj : j ∈ G) :
      Same i j ((univ \ H) \ E) :=
    (co i hi j hj).mono (by intro x hx; simp [E] at hx ⊢; tauto)
  have es : E ⊆ A c := Subset.trans sdiff_subset inter_subset_left
  have el := (Finset.sum_le_sum_of_subset es (f := fun x => (options x).card)).trans (osl c hc)
  have eh' : Disjoint E H := disjoint_left.mpr fun _ hx h' => (mem_sdiff.mp hx).2 h'
  exact gs.trans (Nat.mul_le_mul_left _ (restored2 G Q H E options hd hn gn hh eh' eh
    info same el (fun i hi => opt i (gf hi))))

end UBound

namespace UBound
open Finset
variable {n d k h q y v p z s : ℕ}

end UBound

open Finset UBound

theorem ulam_frequency_encoding {n d k h q y v p z s : ℕ}
    (F : Fam n) (a b : Word n) (A B Q H : Word n → Pool n) (J P : Pool n)
    (options : Fin n → Finset ℕ) (hd : 0 < d) (hn : 0 < n) (ne : F.Nonempty)
    (hs : 8193 ≤ s) (eq : q+2*h+k ≤ 2*d) (pd : p ≤ 2*d)
    (hj : J.card ≤ 4*d) (hp : P.card ≤ 1024*d^2)
    (aj : rareSet Q H a ⊆ J) (bj : rareSet Q H b ⊆ J) (ag : Same a b (univ \ J))
    (ta : ∀ i ∈ F, Tight Q H a i (A i)) (tb : ∀ i ∈ F, Tight Q H b i (B i))
    (cap : ∀ i ∈ F, (A i).card ≤ q+2*h+k ∧ (B i).card ≤ q+2*h+k)
    (vg : ∀ i ∈ F, valid Q H P d i ∧ (Q i).card = q ∧ (H i).card = h)
    (numbers : ∀ i ∈ F, (extras3 (A i) (B i) J (H i)).card = y ∧
      (visible (A i) (B i) (rareSet Q H i)).card = v ∧
      (smaller (A i) (B i) J (rareSet Q H i)).card = p)
    (osl : ∀ i ∈ F, ∑ x ∈ A i, (options x).card ≤ 8192*d^2*z)
    (opt : ∀ i ∈ F, ∀ x ∉ Q i ∪ H i, pos i x ∈ options x) :
    let w := width3 J (rareSet Q H a) (rareSet Q H b)
    2^(8192*h) * F.card ≤ 2^(2^s)*n^h * (n^p * (2^(w+2*p) * (16384*(2*d)^2)^(y-p) *
      (4^(h+k) * (2^(2*z) * (8192*d^2)^v * n^(q+h))))) := by
  classical
  intro w
  obtain ⟨D,de,I,if',ine,isz,ie⟩ := pinH_huge hs F ne H (h := h) (fun i hi => (vg i hi).2.2)
  let chooseZ (i : Word n) := smaller (A i) (B i) J (rareSet Q H i)
  have sz : ((univ : Pool n).powersetCard p).card ≤ n^p := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  obtain ⟨Z,hz,K,ki,kn,ks,ke⟩ := pin I ine chooseZ _ (fun i hi =>
    mem_powersetCard.mpr ⟨subset_univ _,(numbers i (if' hi)).2.2⟩) sz
  have kf := ki.trans if'
  have zp := (mem_powersetCard.mp hz).2
  have zs (i : Word n) (hi : i ∈ K) : smaller (A i) (B i) J (Q i ∪ D) = Z := by
    rw [← ie i (ki hi)]
    exact ke i hi
  have td : 0 < 2*d := by omega
  have pj : J.card ≤ 4*(2*d) := by omega
  have pp : P.card ≤ 1024*(2*d)^2 := hp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  obtain ⟨X,xs,xg⟩ := shrink3 K a b A B Q D J Z P td pj (zp.le.trans pd) pp ag (by
    intro i hi
    have fi := kf hi
    have e := ie i (ki hi)
    have ac := ta i fi
    have bc := tb i fi
    rw [← e]
    exact ⟨(vg i fi).1.1,(cap i fi).1.trans eq,(cap i fi).2.trans eq,ac.2.1,bc.2.1,
      ⟨coverSet Q H a i,union_subset_union aj Subset.rfl,ac.1,subset_union_right,ac.minimal⟩,
      ⟨coverSet Q H b i,union_subset_union bj Subset.rfl,bc.1,subset_union_right,bc.minimal⟩⟩) zs
  have inc (i : Word n) (hi : i ∈ K) : rareSet Q H a ⊆ A i ∧ rareSet Q H b ⊆ B i ∧
      Q i ∪ D ⊆ A i ∩ B i := by
    have ac := ta i (kf hi)
    have bc := tb i (kf hi)
    rw [← ie i (ki hi)]
    exact ⟨Subset.trans subset_union_left ac.1,Subset.trans subset_union_left bc.1,
      subset_inter (Subset.trans subset_union_right ac.1) (Subset.trans subset_union_right bc.1)⟩
  have extY (i : Word n) (hi : i ∈ K) : (extras3 (A i) (B i) J D).card = y := by
    rw [← ie i (ki hi)]
    exact (numbers i (kf hi)).1
  obtain ⟨G,gk,gn,gs,ge⟩ := records3 K A B Q D _ _ J Z X td kn (rfl : width3 J
    (rareSet Q H a) (rareSet Q H b) = w) xs zp inc extY zs xg
  have gf := gk.trans kf
  have f := fiber2 G a b A B Q D options hd hn gn de eq
    (fun i hi => ⟨(cap i (gf hi)).1,(cap i (gf hi)).2,(ta i (gf hi)).2.1,(tb i (gf hi)).2.1⟩)
    (v := v) (by
      intro i hi
      have vi := vg i (gf hi)
      refine ⟨vi.2.1,?_,(inc i (gk hi)).2.2,?_⟩
      · rw [← ie i (ki (gk hi))]
        exact (vi.1.2.1.mono_right vi.1.1).symm
      rw [← ie i (ki (gk hi))]
      exact (numbers i (gf hi)).2.1) ge (fun i hi => osl i (gf hi)) (fun i hi => by
        rw [← ie i (ki (gk hi))]
        exact opt i (gf hi))
  exact isz.trans (Nat.mul_le_mul_left _ (ks.trans (Nat.mul_le_mul_left _
    (gs.trans (Nat.mul_le_mul_left _ f)))))
