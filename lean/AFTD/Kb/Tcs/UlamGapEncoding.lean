import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFrequencyEncoding
import AFTD.Kb.Tcs.UlamWeightedPairCharge
import AFTD.Kb.Tcs.UlamSmallDeletionEncoding
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamRarePositionCharge

/-!
# ulam_gap_encoding

Topic: combinatorics   Node: 057260e0d82a

Provenance: helper lemma. IN-3659, OP-4544. Conjecture 1 of arXiv:2403.02276. Theorems 1.1 and 1.2 and Section 6 of arXiv:2612.40620 give an exponential sufficient threshold and ask to improve it. Second-round count for ulam_quadratic_anticode. Here q,h are the heavy and light sizes and q+2h+k=d. For reference rows a,b with rare sets inside J, w counts the labels of J missing from each rare set with multiplicity. The counts y,v,p describe the union, intersection and smaller deletion off the specified sets, as in ulam_small_deletion_encoding.

Under the deletion-pattern and common-order assumptions of ulam_small_deletion_encoding, prescribe instead the ranks of nonrare symbols in each row after removing its rare set. Suppose the option sets have total size at most 262144d² over each Aᵢ. Then 2^(7h)|F| ≤ 2^256 n^(q+2h+p) 2^(w+2p) (16384d²)^(y−p) 4^(h+k) (262144d²)^v.
-/

noncomputable section
namespace UBound
open Finset
variable {n d m : ℕ}

private lemma gap_count {α β : Type*} (S : Finset α) (T : Finset β)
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

private def gapNear (G : Fam n) (R : Pool n) (m : ℕ) (x : Fin n) (k : ℕ) : Fam n :=
  G.filter fun i => Nat.dist k (rk i (univ \ R) x) ≤ 2*m

private def gapHot (G : Fam n) (R : Pool n) (d m : ℕ) (x : Fin n) : Finset ℕ :=
  (range (n+1)).filter fun k => G.card ≤ 1024*d * (gapNear G R m x k).card

private def gapBand (G : Fam n) (R : Pool n) (d m : ℕ) (x : Fin n) : Finset ℕ :=
  (gapHot G R d m x).biUnion fun k => Icc (k - 4*m) (k + 4*m)

private def gapOpts (G : Fam n) (R : Pool n) (d m : ℕ) (x : Fin n) : Finset ℕ :=
  (gapHot G R d m x).biUnion fun k => Icc (k - 6*m) (k + 6*m)

private def gapRare (G : Fam n) (R : Pool n) (d m : ℕ) (i : Word n) : Pool n :=
  univ.filter fun x => rk i (univ \ R) x ∉ gapBand G R d m x

private def gapSparse (G : Fam n) (R : Pool n) (d m : ℕ) (i : Word n) : Pool n :=
  univ.filter fun x => 1024*d * (gapNear G R m x (rk i (univ \ R) x)).card < G.card

private lemma gap_band {k t m : ℕ} (h : Nat.dist k t ≤ 2*m) :
    t ∈ Icc (k - 4*m) (k + 4*m) := by
  unfold Nat.dist at h
  exact mem_Icc.mpr (by omega)

private lemma gap_total (G : Fam n) (R : Pool n) (d : ℕ) (hm : 0 < m) (x : Fin n) :
    G.card * (gapOpts G R d m x).card ≤
      32768*d*m * (G.filter fun i => x ∉ gapRare G R d m i).card := by
  let S := G.filter fun i => x ∉ gapRare G R d m i
  rw [show 32768*d*m = 1024*d*(32*m) by ring]
  apply gap_count S (gapOpts G R d m x) (fun i t => Nat.dist t (rk i (univ \ R) x) ≤ 8*m)
    G.card (1024*d) (32*m)
  · intro t ht
    obtain ⟨k,hk,hkt⟩ := mem_biUnion.mp ht
    have hot : G.card ≤ 1024*d * (gapNear G R m x k).card := (mem_filter.mp hk).2
    refine hot.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro i hi
    obtain ⟨hiG,close⟩ := mem_filter.mp hi
    change Nat.dist k (rk i (univ \ R) x) ≤ 2*m at close
    have good : rk i (univ \ R) x ∈ gapBand G R d m x :=
      mem_biUnion.mpr ⟨k,hk,gap_band close⟩
    have inS : i ∈ S := mem_filter.mpr ⟨hiG,fun h => (mem_filter.mp h).2 good⟩
    refine mem_filter.mpr ⟨inS,?_⟩
    have interval := mem_Icc.mp hkt
    change Nat.dist t (rk i (univ \ R) x) ≤ 8*m
    unfold Nat.dist at close ⊢
    omega
  intro i _
  refine (card_le_card (t := Icc (rk i (univ \ R) x - 8*m) (rk i (univ \ R) x + 8*m)) ?_).trans ?_
  · intro t ht
    have h := (mem_filter.mp ht).2
    change Nat.dist t (rk i (univ \ R) x) ≤ 8*m at h
    unfold Nat.dist at h
    exact mem_Icc.mpr (by omega)
  rw [Nat.card_Icc]
  omega

private lemma gap_sparse (G : Fam n) (R : Pool n) (d : ℕ) (i j : Word n) (x : Fin n)
    (hx : x ∈ gapRare G R d m j)
    (near : Nat.dist (rk i (univ \ R) x) (rk j (univ \ R) x) ≤ 2*m) :
    x ∈ gapSparse G R d m i := by
  refine mem_filter.mpr ⟨mem_univ _,lt_of_not_ge ?_⟩
  intro h
  have size : rk i (univ \ R) x ≤ n := by
    unfold rk
    simpa only [card_univ,Fintype.card_fin] using
      card_le_card (subset_univ ((univ \ R).filter fun y => pos i y < pos i x))
  have hot : rk i (univ \ R) x ∈ gapHot G R d m x :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le size),h⟩
  exact (mem_filter.mp hx).2 (mem_biUnion.mpr ⟨_,hot,gap_band near⟩)

private lemma gap_sub (G : Fam n) (R : Pool n) (d m : ℕ) (i : Word n) :
    gapRare G R d m i ⊆ gapSparse G R d m i := by
  intro x hx
  exact gap_sparse G R d i i x hx (by simp [Nat.dist])

-- Outside the exceptional set, a single deletion has to contain all the
-- specified sparse symbols. We first apply this to d+1 symbols and then
-- to the whole sparse set.
private lemma gap_screen (G : Fam n) (R : Pool n) (Q H : Word n → Pool n)
    (hf : G.Nonempty) (hd : 0 < d) (eq : ∀ i, rareSet Q H i = gapRare G R d m i)
    (i : Word n) (ok : ∃ L ⊆ G, 128*(G.card-L.card) ≤ G.card ∧
      ∀ j ∈ L, ∃ D : Pool n, D.card ≤ d ∧ Same i j (univ \ D) ∧
        ∀ x ∉ D, Nat.dist (rk i (univ \ R) x) (rk j (univ \ R) x) ≤ 2*m) :
    (gapSparse G R d m i).card ≤ d ∧
      64 * (G.filter fun j => d < jointCost Q H i j).card ≤ G.card := by
  classical
  obtain ⟨L,lg,dense,good⟩ := ok
  let V (x : Fin n) := gapNear G R m x (rk i (univ \ R) x)
  have off (X : Pool n) (hX : X ⊆ gapSparse G R d m i) (hc : X.card ≤ d+1) :
      64 * ((G \ L) ∪ X.biUnion V).card ≤ G.card := by
    have hl : 1024*d * (X.biUnion V).card ≤ 2*d * G.card := by
      calc
        _ ≤ 1024*d * ∑ x ∈ X, (V x).card := Nat.mul_le_mul_left _ card_biUnion_le
        _ = ∑ x ∈ X, 1024*d * (V x).card := mul_sum _ _ _
        _ ≤ ∑ _x ∈ X, G.card := sum_le_sum fun x hx => (mem_filter.mp (hX hx)).2.le
        _ = X.card * G.card := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    have tiny : 1024 * (X.biUnion V).card ≤ 2 * G.card := by
      apply Nat.le_of_mul_le_mul_left _ hd
      rw [← mul_assoc, mul_comm d 1024, ← mul_assoc d 2, mul_comm d 2]
      exact hl
    have split := card_union_le (G \ L) (X.biUnion V)
    rw [card_sdiff_of_subset lg] at split
    omega
  have avoid (X : Pool n) (j : Word n) (hj : j ∈ G)
      (miss : j ∉ (G \ L) ∪ X.biUnion V) :
      ∃ D : Pool n, D.card ≤ d ∧ Same i j (univ \ D) ∧ X ⊆ D ∧
        ∀ x ∉ D, Nat.dist (rk i (univ \ R) x) (rk j (univ \ R) x) ≤ 2*m := by
    have jl : j ∈ L := by
      by_contra h
      exact miss (mem_union_left _ (mem_sdiff.mpr ⟨hj,h⟩))
    obtain ⟨D,ds,ag,near⟩ := good j jl
    refine ⟨D,ds,ag,?_,near⟩
    intro x hx
    by_contra hn
    exact miss (mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hj,near x hn⟩⟩))
  have few : (gapSparse G R d m i).card ≤ d := by
    by_contra! h
    obtain ⟨X,hX,hc⟩ := exists_subset_card_eq
      (show d+1 ≤ (gapSparse G R d m i).card from h)
    have bound := off X hX hc.le
    have he : ¬ G ⊆ (G \ L) ∪ X.biUnion V := by
      intro sub
      have sz := card_le_card sub
      have posG := card_pos.mpr hf
      omega
    obtain ⟨j,hj,miss⟩ := not_subset.mp he
    obtain ⟨D,ds,_,inc,_⟩ := avoid X j hj miss
    have := card_le_card inc
    omega
  refine ⟨few,?_⟩
  let X := gapSparse G R d m i
  refine (Nat.mul_le_mul_left 64 (card_le_card ?_)).trans (off X Subset.rfl (Nat.le_succ_of_le few))
  intro j hj
  obtain ⟨jg,bad⟩ := mem_filter.mp hj
  by_contra miss
  obtain ⟨D,ds,ag,inc,near⟩ := avoid X j jg miss
  have cv : coverSet Q H i j ⊆ D := by
    intro x hx
    change x ∈ rareSet Q H i ∪ rareSet Q H j at hx
    rw [eq i,eq j] at hx
    rcases mem_union.mp hx with hi|hj'
    · exact inc (gap_sub G R d m i hi)
    by_contra hn
    exact hn (inc (gap_sparse G R d i j x hj' (near x hn)))
  obtain ⟨A,ha⟩ := tight_exists Q H i j
  exact bad.not_ge (ha.2.2.symm.le.trans ((ha.minimal D cv ag).trans ds))

lemma gapChoice {n d m : ℕ} (G : Fam n) (R : Pool n) (hf : G.Nonempty) (hd : 0 < d)
    (hm : 0 < m) (ok : ∀ i ∈ G, ∃ L ⊆ G, 128*(G.card-L.card) ≤ G.card ∧
      ∀ j ∈ L, ∃ D : Pool n, D.card ≤ d ∧ Same i j (univ \ D) ∧
        ∀ x ∉ D, Nat.dist (rk i (univ \ R) x) (rk j (univ \ R) x) ≤ 2*m) :
    ∃ Q H : Word n → Pool n, ∃ P : Pool n, ∃ O : Fin n → Finset ℕ,
      P.card ≤ 1024*d^2 ∧
      (∀ i ∈ G, valid Q H P d i) ∧
      (∀ x, 1024*d * (G.filter fun i => x ∈ H i).card ≤ G.card) ∧
      (∀ i ∈ G, ∀ x ∉ rareSet Q H i, ∀ y : ℕ,
        Nat.dist y (rk i (univ \ R) x) ≤ 2*m → y ∈ O x) ∧
      (∀ x, G.card * (O x).card ≤
        32768*d*m * (G.filter fun i => x ∉ rareSet Q H i).card) ∧
      (∀ i ∈ G, 64 * (G.filter fun j => d < jointCost Q H i j).card ≤ G.card) := by
  classical
  let N := 1024*d
  let W := gapRare G R d m
  let P : Pool n := univ.filter fun x => G.card ≤ N * (G.filter fun i => x ∈ W i).card
  let Q := fun i => W i ∩ P
  let H := fun i => W i \ P
  have eq (i : Word n) : rareSet Q H i = gapRare G R d m i := by
    change (W i ∩ P) ∪ (W i \ P) = W i
    ext x
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  have screen (i : Word n) (hi : i ∈ G) := gap_screen G R Q H hf hd eq i (ok i hi)
  have hr (i : Word n) (hi : i ∈ G) : (W i).card ≤ d :=
    (card_le_card (gap_sub G R d m i)).trans (screen i hi).1
  have hp : P.card ≤ 1024*d^2 := by
    have h : G.card * P.card ≤ N * d * G.card := by
      apply gap_count G P (fun i x => x ∈ W i) G.card N d
      · intro x hx
        exact (mem_filter.mp hx).2
      intro i hi
      refine (card_le_card ?_).trans (hr i hi)
      intro x hx
      exact (mem_filter.mp hx).2
    rw [mul_comm G.card,show N*d = 1024*d^2 by dsimp [N]; ring] at h
    exact Nat.le_of_mul_le_mul_right h (card_pos.mpr hf)
  have ht (x : Fin n) : N * (G.filter fun i => x ∈ H i).card ≤ G.card := by
    by_cases hx : x ∈ P
    · have hem : (G.filter fun i => x ∈ H i) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr ?_
        intro i hi
        exact (mem_sdiff.mp (mem_filter.mp hi).2).2 hx
      rw [hem,card_empty,mul_zero]
      exact Nat.zero_le _
    have hlt : N * (G.filter fun i => x ∈ W i).card < G.card :=
      lt_of_not_ge fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) hlt.le
    intro i hi
    obtain ⟨hiG,hxi⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hiG,(mem_sdiff.mp hxi).1⟩
  refine ⟨Q,H,P,gapOpts G R d m,hp,?_,ht,?_,?_,?_⟩
  · intro i hi
    refine ⟨inter_subset_right,disjoint_left.mpr ?_,?_⟩
    · intro x hx hp'
      exact (mem_sdiff.mp hx).2 hp'
    change (rareSet Q H i).card ≤ d
    rw [eq i]
    exact hr i hi
  · intro i _ x hx y near
    rw [eq i] at hx
    have band : rk i (univ \ R) x ∈ gapBand G R d m x := by
      by_contra h
      exact hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    obtain ⟨k,hk,hkt⟩ := mem_biUnion.mp band
    refine mem_biUnion.mpr ⟨k,hk,mem_Icc.mpr ?_⟩
    have interval := mem_Icc.mp hkt
    unfold Nat.dist at near
    omega
  · intro x
    have same : (G.filter fun i => x ∉ rareSet Q H i) =
        (G.filter fun i => x ∉ gapRare G R d m i) := by
      ext i
      simp only [mem_filter,eq i]
    rw [same]
    exact gap_total G R d hm x
  intro i hi
  exact (screen i hi).2

end UBound
end

namespace UBound
open Finset
variable {n d m : ℕ}

lemma gapSum (G B : Fam n) (R A : Pool n) (O : Fin n → Finset ℕ)
    (Q H : Word n → Pool n) (hf : G.Nonempty) (hm : 0 < m)
    (ms : m*m ≤ d) (ad : A.card ≤ d) (ar : (A \ R).card ≤ 2*m)
    (few : d*B.card ≤ G.card)
    (good : ∀ i ∈ G \ B, (R \ rareSet Q H i).card ≤ m)
    (freq : ∀ x, G.card * (O x).card ≤
        32768*d*m * (G.filter fun i => x ∉ rareSet Q H i).card) :
    ∑ x ∈ A, (O x).card ≤ 262144*d^2 := by
  have row (i : Word n) (hi : i ∈ G) :
      (A.filter fun x => x ∉ rareSet Q H i).card ≤ 3*m+(if i ∈ B then d else 0) := by
    by_cases h : i ∈ B
    · rw [if_pos h]
      exact ((card_filter_le _ _).trans ad).trans (by omega)
    have inc : (A.filter fun x => x ∉ rareSet Q H i) ⊆ (A \ R) ∪ (R \ rareSet Q H i) := by
      intro x hx
      simp at hx ⊢
      tauto
    have := (card_le_card inc).trans (card_union_le _ _)
    have := good i (mem_sdiff.mpr ⟨hi,h⟩)
    omega
  have total : (∑ x ∈ A, (G.filter fun i => x ∉ rareSet Q H i).card) ≤ G.card*(4*m) := by
    have inc : (∑ x ∈ A, (G.filter fun i => x ∉ rareSet Q H i).card) =
        ∑ i ∈ G, (A.filter fun x => x ∉ rareSet Q H i).card := by
      simp only [card_filter]
      exact sum_comm
    rw [inc]
    calc
      _ ≤ ∑ i ∈ G, (3*m+(if i ∈ B then d else 0)) := sum_le_sum row
      _ = G.card*(3*m)+(G.filter fun i => i ∈ B).card*d := by
        rw [sum_add_distrib,← sum_filter,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul]
      _ ≤ G.card*(3*m)+B.card*d :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card (by
          intro i hi; exact (mem_filter.mp hi).2))) _
      _ ≤ G.card*(3*m)+G.card*m := Nat.add_le_add_left
        (by rw [mul_comm B.card]; exact few.trans (Nat.le_mul_of_pos_right _ hm)) _
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr hf)
  calc
    _ = ∑ x ∈ A, G.card * (O x).card := mul_sum _ _ _
    _ ≤ ∑ x ∈ A, 32768*d*m * (G.filter fun i => x ∉ rareSet Q H i).card :=
      sum_le_sum fun x _ => freq x
    _ ≤ 32768*d*m * (G.card*(4*m)) := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ total
    _ = G.card * (131072*d*(m*m)) := by ring
    _ ≤ G.card * (262144*d*d) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) ms)
    _ = _ := by ring

lemma gapMissing (D R W : Pool n) (wd : W ⊆ D) (dd : D.card ≤ d)
    (lo : d ≤ R.card+m) (sm : (R \ W).card ≤ m) :
    (D \ R).card ≤ 2*m := by
  have le := card_le_card (sdiff_subset_sdiff (Subset.refl R) wd)
  have rd := card_sdiff_add_card_inter R D
  have dr := card_sdiff_add_card_inter D R
  rw [inter_comm D R] at dr
  omega

end UBound

namespace UBound
open Finset
variable {n d : ℕ}

lemma gapSelect (G M : Fam n) (a b : Word n) (Q H : Word n → Pool n) (J : Pool n)
    (hd : 0 < d) (gm : 2*G.card ≤ 3*M.card)
    (hj : J.card ≤ 4*d)
    (aa : 64*(G.filter fun j => d < jointCost Q H a j).card ≤ G.card)
    (bb : 64*(G.filter fun j => d < jointCost Q H b j).card ≤ G.card)
    (thin : ∀ x, 1024*d * (G.filter fun i => x ∈ H i).card ≤ G.card)
    (mg : M ⊆ G) :
    ∃ L ⊆ M, G.card ≤ 4*L.card ∧ ∀ i ∈ L,
      Disjoint (H i) J ∧ jointCost Q H a i ≤ d ∧ jointCost Q H b i ≤ d := by
  classical
  let X := G.filter fun j => d < jointCost Q H a j
  let Y := G.filter fun j => d < jointCost Q H b j
  let V := J.biUnion fun x => G.filter fun i => x ∈ H i
  have bound : 256*V.card ≤ G.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*d by omega)
    rw [← mul_assoc,show 4*d*256 = 1024*d by ring]
    calc
      _ ≤ 1024*d*(∑ x ∈ J, (G.filter fun i => x ∈ H i).card) :=
        Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _x ∈ J, G.card := by rw [mul_sum]; exact sum_le_sum fun x _ => thin x
      _ = J.card*G.card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hj
  refine ⟨M \ (X ∪ Y ∪ V),sdiff_subset,?_,?_⟩
  · have := card_sdiff_add_card_inter M (X ∪ Y ∪ V)
    have := card_le_card (show M ∩ (X ∪ Y ∪ V) ⊆ X ∪ Y ∪ V from inter_subset_right)
    have := card_union_le X Y
    have := card_union_le (X ∪ Y) V
    change 64*X.card ≤ G.card at aa
    change 64*Y.card ≤ G.card at bb
    omega
  intro i hi
  obtain ⟨im,out⟩ := mem_sdiff.mp hi
  have ig := mg im
  refine ⟨disjoint_left.mpr ?_,le_of_not_gt ?_,le_of_not_gt ?_⟩
  · intro x hx hJ
    exact out (mem_union_right _ (mem_biUnion.mpr ⟨x,hJ,mem_filter.mpr ⟨ig,hx⟩⟩))
  · exact fun h => out (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ig,h⟩)))
  exact fun h => out (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ig,h⟩)))

end UBound

namespace UBound
open Finset
variable {n q h d v b : ℕ}

lemma gapRestore (F : Fam n) (Q : Word n → Pool n) (H E : Pool n)
    (options : Fin n → Finset ℕ) (hd : 0 < d) (hn : 0 < n) (ne : F.Nonempty)
    (hh : H.card = h) (dis : Disjoint E H) (ev : E.card = q+v)
    (hq : ∀ c ∈ F, Q c ⊆ E ∧ (Q c).card = q)
    (co : ∀ a ∈ F, ∀ b ∈ F, Same a b ((univ \ H) \ E))
    (osl : ∑ x ∈ E, (options x).card ≤ 262144*d^2)
    (opt : ∀ a ∈ F, ∀ x ∉ Q a ∪ H, rk a (univ \ (Q a ∪ H)) x ∈ options x) :
    F.card ≤ (262144*d^2)^v * n^(q+h) := by
  classical
  let U := Finset.sigma (α := fun _ : Fin n => ℕ) E options
  let pairAt (a : Word n) (x : Fin n) : Σ _ : Fin n, ℕ := ⟨x,rk a (univ \ (Q a ∪ H)) x⟩
  let seen (a : Word n) := (E \ Q a).image (pairAt a)
  have bound : (U.powersetCard v).card ≤ (262144*d^2)^v := by
    have uc : U.card ≤ 262144*d^2 := by
      unfold U
      rw [card_sigma]
      exact osl
    rw [card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left uc _)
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
  have incl (a : Word n) (ha : a ∈ G) : E \ Q c ⊆ E \ Q a := by
    intro x hx
    have hz : pairAt c x ∈ seen a := by
      rw [ge a ha, ← ge c hc]
      exact mem_image_of_mem _ hx
    obtain ⟨y,hy,he⟩ := mem_image.mp hz
    have yx : y = x := congrArg (fun z : Σ _ : Fin n, ℕ => z.1) he
    exact yx ▸ hy
  have fixed (a : Word n) (ha : a ∈ G) : Q a = Q c := by
    have sub : Q a ⊆ Q c := by
      intro x hx
      by_contra out
      exact (mem_sdiff.mp (incl a ha (mem_sdiff.mpr ⟨(hq a (gf ha)).1 hx,out⟩))).2 hx
    exact eq_of_subset_of_card_le sub (by rw [(hq a (gf ha)).2,(hq c (gf hc)).2])
  have same (a : Word n) (ha : a ∈ G) (x : Fin n) (hx : x ∈ E \ Q c) :
      rk a (univ \ (Q a ∪ H)) x = rk c (univ \ (Q c ∪ H)) x := by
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
    apply fill a a' (Q c ∪ H) _ (ip a ha a' ha')
    apply fillRank a a' _ E
    · exact (co a (gf (ig ha)) a' (gf (ig ha'))).mono (by intro x hx; simp at hx ⊢; tauto)
    intro x hx
    have xe : x ∈ E \ Q c := by simp at hx ⊢; tauto
    have eq := (same a (ig ha) x xe).trans (same a' (ig ha') x xe).symm
    rw [fixed a (ig ha),fixed a' (ig ha')] at eq
    exact eq
  have tg := isz.trans (Nat.mul_le_mul (Nat.pow_le_pow_right hn esz) uniq)
  rw [mul_one] at tg
  exact gs.trans (Nat.mul_le_mul_left _ tg)

end UBound

namespace UBound
open Finset
variable {n d k h q w y v p : ℕ}

lemma gapFiber (F : Fam n) (a b : Word n) (A B Q : Word n → Pool n) (H : Pool n)
    (options : Fin n → Finset ℕ)
    (hd : 0 < d) (hn : 0 < n) (ne : F.Nonempty) (hh : H.card = h)
    (eq : q+2*h+k = d)
    (cap : ∀ i ∈ F, (A i).card ≤ d ∧ (B i).card ≤ d ∧ Same a i (univ \ A i) ∧
      Same b i (univ \ B i))
    (vg : ∀ i ∈ F, (Q i).card = q ∧ Disjoint (Q i) H ∧ Q i ∪ H ⊆ A i ∩ B i ∧
      (visible (A i) (B i) (Q i ∪ H)).card = v)
    (const : ∀ i ∈ F, ∀ j ∈ F, A i = A j ∧ B i = B j)
    (osl : ∀ i ∈ F, ∑ x ∈ A i, (options x).card ≤ 262144*d^2)
    (opt : ∀ i ∈ F, ∀ x ∉ Q i ∪ H, rk i (univ \ (Q i ∪ H)) x ∈ options x) :
    F.card ≤ 4^(h+k) * ((262144*d^2)^v * n^(q+h)) := by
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
  have ea : E.card ≤ 3*d := by
    have := card_le_card (show A c ∩ B c ⊆ A c from inter_subset_left)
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
  exact gs.trans (Nat.mul_le_mul_left _ (gapRestore G Q H E options hd hn gn hh eh' eh
    info same el (fun i hi => opt i (gf hi))))

end UBound

namespace UBound
open Finset
variable {n d k h q y v p : ℕ}

end UBound

open Finset UBound

theorem ulam_gap_encoding {n d k h q y v p : ℕ}
    (F : Fam n) (a b : Word n) (A B Q H : Word n → Pool n) (J P : Pool n)
    (options : Fin n → Finset ℕ) (hd : 0 < d) (hn : 0 < n) (ne : F.Nonempty)
    (eq : q+2*h+k = d) (pd : p ≤ d)
    (hj : J.card ≤ 4*d) (hp : P.card ≤ 1024*d^2)
    (aj : rareSet Q H a ⊆ J) (bj : rareSet Q H b ⊆ J) (ag : Same a b (univ \ J))
    (ta : ∀ i ∈ F, Tight Q H a i (A i)) (tb : ∀ i ∈ F, Tight Q H b i (B i))
    (cap : ∀ i ∈ F, (A i).card ≤ d ∧ (B i).card ≤ d)
    (vg : ∀ i ∈ F, valid Q H P d i ∧ (Q i).card = q ∧ (H i).card = h)
    (numbers : ∀ i ∈ F, (extras3 (A i) (B i) J (H i)).card = y ∧
      (visible (A i) (B i) (rareSet Q H i)).card = v ∧
      (smaller (A i) (B i) J (rareSet Q H i)).card = p)
    (osl : ∀ i ∈ F, ∑ x ∈ A i, (options x).card ≤ 262144*d^2)
    (opt : ∀ i ∈ F, ∀ x ∉ Q i ∪ H i, rk i (univ \ (Q i ∪ H i)) x ∈ options x) :
    let w := width3 J (rareSet Q H a) (rareSet Q H b)
    2^(7*h) * F.card ≤ 2^256*n^h * (n^p * (2^(w+2*p) * (16384*d^2)^(y-p) *
      (4^(h+k) * ((262144*d^2)^v * n^(q+h))))) := by
  classical
  intro w
  obtain ⟨D,de,I,if',ine,isz,ie⟩ := pinH_extra F ne H (h := h) (fun i hi => (vg i hi).2.2)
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
  obtain ⟨X,xs,xg⟩ := shrink3 K a b A B Q D J Z P hd hj (zp.le.trans pd) hp ag (by
    intro i hi
    have fi := kf hi
    have e := ie i (ki hi)
    have ac := ta i fi
    have bc := tb i fi
    rw [← e]
    exact ⟨(vg i fi).1.1,(cap i fi).1,(cap i fi).2,ac.2.1,bc.2.1,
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
  obtain ⟨G,gk,gn,gs,ge⟩ := records3 K A B Q D _ _ J Z X hd kn (rfl : width3 J
    (rareSet Q H a) (rareSet Q H b) = w) xs zp inc extY zs xg
  have gf := gk.trans kf
  have f := gapFiber G a b A B Q D options hd hn gn de eq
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
