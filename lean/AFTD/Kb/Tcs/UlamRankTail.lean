import AFTD.Prelude
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamSqrtConcentration

/-!
# ulam_rank_tail

Topic: combinatorics   Node: 20c9561b91e4

Provenance: helper lemma. IN-3772. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. Counts short matches in the local step, with arbitrary shifts of the target positions. Used also with all extensions of one fixed order to exclude remaining outsiders.

Suppose a family G fixes an order on A, with at most d exterior labels. Every particular extension order fixing m more labels appears on at most a fraction 1/w^m of G. For w at least 1024d and any target rank per label, at most one eighth of the family has, for some m positive, m different exterior labels each within 3m of its target rank among A.
-/

namespace UPacket
open Finset UBound
variable {n : ℕ}

lemma rank_delta (a : Word n) {T S : Pool n} (sub : T ⊆ S) (x : Fin n) :
    rk a T x ≤ rk a S x ∧ rk a S x + T.card ≤ rk a T x + S.card := by
  have h (P : Fin n → Prop) [DecidablePred P] :
      (T.filter P).card ≤ (S.filter P).card :=
    card_le_card fun z hz => mem_filter.mpr ⟨sub (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
  refine ⟨h _,?_⟩
  let P (z : Fin n) := pos a z < pos a x
  have := h (fun z => ¬P z)
  have ht := card_filter_add_card_filter_not (s := T) P
  have hs := card_filter_add_card_filter_not (s := S) P
  change (S.filter P).card + T.card ≤ (T.filter P).card + S.card
  omega

lemma match_rank {a b : Word n} {S L : Pool n} (same : Same a b L)
    {x : Fin n} (xl : x ∈ L) :
    rk a S x + (L ∩ S).card ≤ rk b S x + S.card := by
  have eq : rk a (L ∩ S) x = rk b (L ∩ S) x := by
    unfold rk
    apply congrArg Finset.card
    apply filter_congr
    exact fun y hy => same y (mem_inter.mp hy).1 x xl
  have m := rank_delta a (show L ∩ S ⊆ S from inter_subset_right) x
  have q := rank_delta b (show L ∩ S ⊆ S from inter_subset_right) x
  omega

lemma rk_bound (a : Word n) (S : Pool n) (x : Fin n) :
    rk a S x ≤ S.card := card_le_card (filter_subset _ _)

lemma rk_mono {a : Word n} {S : Pool n} {x y : Fin n} (le : pos a x ≤ pos a y) :
    rk a S x ≤ rk a S y :=
  card_le_card fun _ hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,
    lt_of_lt_of_le (mem_filter.mp hz).2 le⟩

lemma pos_of_rk {a : Word n} {S : Pool n} {x y : Fin n} (lt : rk a S x < rk a S y) :
    pos a x < pos a y := lt_of_not_ge fun h => lt.not_ge (rk_mono h)

lemma rk_strict {a : Word n} {S : Pool n} {x y : Fin n} (xs : x ∈ S)
    (lt : pos a x < pos a y) : rk a S x < rk a S y := by
  have sub : (S.filter fun z => pos a z < pos a x) ⊆
      (S.filter fun z => pos a z < pos a y) :=
    fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,lt_trans (mem_filter.mp hz).2 lt⟩
  exact card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨x,mem_filter.mpr ⟨xs,lt⟩,by simp⟩)

end UPacket

namespace USlice
open Finset UBound
variable {n d w : ℕ}

def Uniform (G : Fam n) (A : Pool n) : Prop :=
  ∀ c ∈ G, ∀ e ∈ G, Same c e A

def Spread (G : Fam n) (A : Pool n) (w : ℕ) : Prop :=
  ∀ H ⊆ G, ∀ T : Pool n, Disjoint A T → Uniform H (A ∪ T) → w^T.card * H.card ≤ G.card

def Close (i j h : ℕ) : Prop := i ≤ j+h ∧ j ≤ i+h

def Many (a : Word n) (A : Pool n) (z : Fin n → ℕ) : Prop :=
  ∃ T : Pool n, 0 < T.card ∧ Disjoint A T ∧
    ∀ x ∈ T, Close (rk a A x) (z x) (3*T.card)
private lemma pow_le (k : ℕ) : k^k ≤ 3^k * k.factorial := by
  have e : Real.exp (k : ℝ) ≤ (3:ℝ)^k := by
    rw [← Real.exp_one_pow k]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have ratio := (Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k).trans e
  have le := (div_le_iff₀ (show (0:ℝ) < k.factorial by positivity)).mp ratio
  exact_mod_cast le

private lemma price {k : ℕ} (hk : 0 < k) (cost : 1024*d ≤ w) :
    8*2^(k+1) * d.choose k * (9*k)^k ≤ w^k := by
  have small : 8*2^(k+1) ≤ 32^k := by
    calc
      _ = 2^(3+(k+1)) := by rw [pow_add 2 3]; rfl
      _ ≤ 2^(5*k) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := by rw [pow_mul]; norm_num
  have choose : d.choose k * k.factorial ≤ d^k := by
    rw [mul_comm,← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  calc
    _ ≤ 32^k * d.choose k * (9^k*(3^k*k.factorial)) := by
      rw [mul_pow]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ small) (Nat.mul_le_mul_left _ (pow_le k))
    _ = 32^k*9^k*3^k*(d.choose k*k.factorial) := by ring
    _ ≤ 32^k*9^k*3^k*d^k := Nat.mul_le_mul_left _ choose
    _ = (32*9*3*d)^k := by simp only [mul_pow]
    _ ≤ _ := Nat.pow_le_pow_left (by omega) _

end USlice

open Finset UBound USlice
open scoped Classical

theorem ulam_rank_tail {n d w : ℕ} (G : Fam n) (A : Pool n) (z : Fin n → ℕ)
    (room : n ≤ A.card+d) (cost : 1024*d ≤ w) (fix : Uniform G A) (sp : Spread G A w) :
    8*(G.filter fun a => Many a A z).card ≤ G.card := by
  classical
  let F := G.filter fun a => Many a A z
  by_cases ne : F.Nonempty
  swap
  · change 8*F.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp ne]
  have pick (a : Word n) : ∃ T : Pool n, a ∈ F → 0 < T.card ∧ Disjoint A T ∧
      ∀ x ∈ T, Close (rk a A x) (z x) (3*T.card) := by
    by_cases h : a ∈ F
    · obtain ⟨T,tg⟩ := (mem_filter.mp h).2
      exact ⟨T,fun _ => tg⟩
    exact ⟨∅,fun u => (h u).elim⟩
  choose tag good using pick
  obtain ⟨k,L,lf,ln,bd,ke⟩ := pinNat F ne (fun a => (tag a).card)
  let R := univ \ A
  have small : R.card ≤ d := by
    unfold R
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have labels (a : Word n) (h : a ∈ L) : tag a ∈ R.powersetCard k := by
    refine mem_powersetCard.mpr ⟨?_,ke a h⟩
    intro x hx
    exact mem_sdiff.mpr ⟨mem_univ _,fun xs => disjoint_left.mp (good a (lf h)).2.1 xs hx⟩
  have cnt : (R.powersetCard k).card ≤ d.choose k := by
    rw [card_powersetCard]
    exact Nat.choose_le_choose _ small
  obtain ⟨T,tm,P,pl,pn,bd',te⟩ := pin L ln tag _ labels cnt
  have tk := (mem_powersetCard.mp tm).2
  have hits (a : Word n) (ap : a ∈ P) : 0 < T.card ∧ Disjoint A T ∧
      ∀ x ∈ T, Close (rk a A x) (z x) (3*T.card) := by
    rw [← te a ap]
    exact good a (lf (pl ap))
  obtain ⟨a,ha⟩ := id pn
  have hk : 0 < k := (hits a ha).1.trans_eq tk
  have dis := (hits a ha).2.1
  let opt (x : Fin n) := Icc (z x - 4*k) (z x + 4*k)
  have size (x : Fin n) (_ : x ∈ T) : (opt x).card ≤ 9*k := by
    unfold opt
    rw [Nat.card_Icc]
    omega
  have entry (c : Word n) (hc : c ∈ P) (x : Fin n) (xt : x ∈ T) :
      rk c (A ∪ T) x ∈ opt x := by
    have h := (hits c hc).2.2 x xt
    have delta := UPacket.rank_delta c (show A ⊆ A ∪ T from subset_union_left) x
    have tot := card_union_le A T
    exact mem_Icc.mpr (by unfold Close at h; omega)
  obtain ⟨H,hp,_,bd'',eq⟩ := pinVals P pn T (fun c => rk c (A ∪ T)) opt (9*k) entry size
  have hg : H ⊆ G := hp.trans (pl.trans (lf.trans (filter_subset _ _)))
  have compact : Uniform H (A ∪ T) := by
    intro u hu v hv
    apply fillRank u v _ T
    · apply (fix u (hg hu) v (hg hv)).mono
      exact fun x hx => (mem_union.mp (mem_sdiff.mp hx).1).resolve_right (mem_sdiff.mp hx).2
    exact fun x hx => eq u hu v hv x (mem_inter.mp hx).2
  have endbd := sp H hg T dis compact
  rw [tk] at bd'' endbd
  calc
    _ ≤ 8*(2^(k+1)*(d.choose k*((9*k)^k*H.card))) := Nat.mul_le_mul_left _
      (bd.trans (Nat.mul_le_mul_left _ (bd'.trans (Nat.mul_le_mul_left _ bd''))))
    _ = 8*2^(k+1)*d.choose k*(9*k)^k*H.card := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ (USlice.price hk cost)).trans endbd
