import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MatroidRankSaturatedPartition
import AFTD.Kb.GameTheoryEconomics.IsMatroidRankValuation
import AFTD.Kb.GameTheoryEconomics.AllocationIsEf1
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.SubmodUnionMarginalLe
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.IsSubmodular
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.HasBinaryMarginals

/-!
# transformed_matroid_rank_ef1_subsidies

Topic: fair_division   Node: ccc3ba9a095f

Provenance: original. Related work: OP-4563, IN-2947. Related to arXiv:2610.14994 Sections 2 and 5, arXiv:2612.40813 Section 1.1 and Fair and Truthful Mechanism with Limited Subsidy, Theorem 3.1 (https://www.ifaamas.org/Proceedings/aamas2022/pdfs/p534.pdf). The transforms can vary by agent and need not be linear or concave. Experiments 83087 and 83142.

For any positive number n of agents and any natural number m of goods, suppose each agent i evaluates a bundle S as f_i(r_i(S)), where r_i is a matroid rank on the goods and f_i is any nondecreasing real function on the reals. There is a complete allocation that is EF1 for these transformed values and maximizes the sum of the underlying ranks over all complete allocations. Moreover there are nonnegative subsidies and a pair of agents a,b such that each subsidy is at most the value to a of b's bundle minus the value to a of a's own bundle, and each agent values its own bundle plus its own subsidy at least as highly as any other bundle plus that bundle owner's subsidy.
-/

set_option maxHeartbeats 1800000
namespace RankMarket
open Finset
variable {n m : ℕ}

abbrev Bag (m : ℕ) := Finset (Fin m)
abbrev Counts (n : ℕ) := Fin n → ℕ
abbrev Rows (n m : ℕ) := Fin n → Bag m → ℕ

def cap (R : Rows n m) (t : Counts n) (S : Bag m) (i : Fin n) := min (R i S) (t i)
def Fits (G : Bag m) (R : Rows n m) (t : Counts n) :=
  (∑ i, t i) = G.card ∧ ∀ S ⊆ G, S.card ≤ ∑ i, cap R t S i

def Moves (G : Bag m) (R : Rows n m) (t : Counts n) (i j : Fin n) :=
  ∀ S ⊆ G, S.card = ∑ a, cap R t S a → t j ≤ R j S → t i < R i S

def nextCounts (t : Counts n) (i j : Fin n) (k : Fin n) :=
  if k = i then t k + 1 else if k = j then t k - 1 else t k

lemma sum_two {M : Type*} [AddCommMonoid M] (a : Fin n → M) {i j : Fin n} (h : i ≠ j) :
    (∑ k, a k) = (∑ k ∈ (univ.erase i).erase j, a k) + a j + a i := by
  rw [sum_erase_add _ _ (mem_erase.mpr ⟨h.symm,mem_univ j⟩),
    sum_erase_add _ _ (mem_univ i)]

lemma rest {M : Type*} [AddCommMonoid M] (t : Counts n) (i j : Fin n)
    (a : Fin n → ℕ → M) :
    (∑ k ∈ (univ.erase i).erase j, a k (nextCounts t i j k)) =
      ∑ k ∈ (univ.erase i).erase j, a k (t k) := by
  refine sum_congr rfl fun k hk => ?_
  simp [nextCounts,(mem_erase.mp hk).1,(mem_erase.mp (mem_erase.mp hk).2).1]

variable {G : Bag m} {R : Rows n m} {t : Counts n} {i j : Fin n}

lemma move_fits (fit : Fits G R t) (h : i ≠ j) (pos : 0 < t j) (mv : Moves G R t i j) :
    Fits G R (nextCounts t i j) := by
  constructor
  · rw [← fit.1, sum_two _ h, sum_two t h]
    have z := rest t i j (fun _ x => x)
    rw [z]
    simp [nextCounts,h.symm]
    omega
  intro S sub
  have lo := fit.2 S sub
  have gain := mv S sub
  rw [sum_two _ h] at lo gain ⊢
  have z := rest t i j (fun k x => min (R k S) x)
  unfold cap at lo gain ⊢
  rw [z]
  simp only [nextCounts,if_pos,if_neg h.symm]
  by_cases e : S.card =
      (∑ k ∈ (univ.erase i).erase j, min (R k S) (t k)) +
        min (R j S) (t j) + min (R i S) (t i)
  · specialize gain e
    omega
  omega

def BestCounts (G : Bag m) (R : Rows n m) (F : Fin n → ℕ → ℝ) (t : Counts n) :=
  Fits G R t ∧ ∀ u, Fits G R u →
    (∑ k, (t k)^2) ≤ (∑ k, (u k)^2) ∧
    ((∑ k, (t k)^2) = (∑ k, (u k)^2) → (∑ k, F k (u k)) ≤ ∑ k, F k (t k))

lemma choose_counts (F : Fin n → ℕ → ℝ) (seed : Fits G R t) :
    ∃ u, BestCounts G R F u := by
  classical
  let K := {u : Counts n | Fits G R u}
  have fin : K.Finite := by
    apply (Set.finite_Iic (fun _ : Fin n => G.card)).subset
    intro u hu k
    change Fits G R u at hu
    change u k ≤ G.card
    rw [← hu.1]
    exact single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (mem_univ k)
  let L := fin.toFinset
  have mem (u) : u ∈ L ↔ Fits G R u := by simp [L,K]
  let s := fun u : Counts n => ∑ k, (u k)^2
  obtain ⟨a,ha,minimal⟩ := exists_min_image L s ⟨t,(mem t).mpr seed⟩
  obtain ⟨b,hb,maximal⟩ := exists_max_image (L.filter fun u => s u = s a)
    (fun u => ∑ k, F k (u k)) ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨h,e⟩ := mem_filter.mp hb
  refine ⟨b,(mem b).mp h,fun u hu => ⟨e.le.trans (minimal u ((mem u).mpr hu)),?_⟩⟩
  exact fun eq => maximal u (mem_filter.mpr ⟨(mem u).mpr hu,eq.symm.trans e⟩)

variable {F : Fin n → ℕ → ℝ}

lemma optimal_move (opt : BestCounts G R F t) (lt : t i < t j) (mv : Moves G R t i j) :
    t j = t i + 1 ∧ F i (t i+1) - F i (t i) ≤ F j (t j) - F j (t j-1) := by
  have h : i ≠ j := fun e => lt.ne (congrArg t e)
  obtain ⟨low,high⟩ := opt.2 _ (move_fits opt.1 h (by omega) mv)
  have z := rest t i j (fun _ x => x^2)
  rw [sum_two _ h, sum_two (fun k => (nextCounts t i j k)^2) h, z] at low high
  simp only [nextCounts, if_pos, if_neg h.symm] at low
  rw [show nextCounts t i j j = t j - 1 by simp [nextCounts,h.symm],
    show nextCounts t i j i = t i + 1 by simp [nextCounts]] at high
  have eq : t j = t i + 1 := by
    have b : t j - 1 + 1 = t j := by omega
    nlinarith [congrArg (fun x : ℕ => x^2) b]
  have diff : t j - 1 = t i := by omega
  specialize high (by rw [diff,eq]; omega)
  rw [sum_two _ h, sum_two (fun k => F k (t k)) h, rest t i j F] at high
  simp only [nextCounts,if_pos,if_neg h.symm] at high
  exact ⟨eq,by linarith only [high]⟩

end RankMarket

namespace RankMarket
open Finset
variable {n m : ℕ} {r : Bag m → ℕ}

lemma truncate_matroid (h : is_matroid_rank_valuation (fun S => (r S : ℝ))) (t : ℕ) :
    is_matroid_rank_valuation (fun S => (min (r S) t : ℕ)) := by
  have step (S : Bag m) a (ha : a ∉ S) :
      r (insert a S) = r S ∨ r (insert a S) = r S + 1 := by
    rcases h.2.2 S a ha with d|d
    · left
      exact_mod_cast (show (r (insert a S) : ℝ) = r S from d)
    · right
      exact_mod_cast (show (r (insert a S) : ℝ) = r S + 1 from d)
  have z : r ∅ = 0 := by exact_mod_cast (show (r ∅ : ℝ) = 0 from h.1)
  refine ⟨by simp only [z,Nat.zero_min,Nat.cast_zero],?_,?_⟩
  · intro S T a st at'
    have le : r S ≤ r T := by exact_mod_cast rank_mono h st
    have as' : a ∉ S := fun e => at' (st e)
    have old : r (insert a T) + r S ≤ r (insert a S) + r T := by
      have e : (r (insert a T) : ℝ) + r S ≤ r (insert a S) + (r T : ℝ) := by
        linarith only [h.2.1 S T a st at']
      exact_mod_cast e
    have b := step S a as'
    have c := step T a at'
    have d : min (r (insert a T)) t + min (r S) t ≤
        min (r (insert a S)) t + min (r T) t := by omega
    have e : (↑(min (r (insert a T)) t) : ℝ) + ↑(min (r S) t) ≤
        ↑(min (r (insert a S)) t) + (↑(min (r T) t) : ℝ) := by exact_mod_cast d
    linarith only [e]
  intro S a ha
  have := step S a ha
  by_cases same : min (r (insert a S)) t = min (r S) t
  · exact Or.inl (congrArg (fun k : ℕ => (k : ℝ)) same)
  right
  have d : min (r (insert a S)) t = min (r S) t + 1 := by omega
  simp only [d,Nat.cast_add,Nat.cast_one]

variable {G : Bag m} {R : Rows n m} {t : Counts n} {C : Fin n → Bag m}

structure Layout (G : Bag m) (R : Rows n m) (t : Counts n) (C : Fin n → Bag m) : Prop where
  apart : ∀ i j, i ≠ j → Disjoint (C i) (C j)
  cover : univ.biUnion C = G
  size : ∀ i, (C i).card = t i
  full : ∀ i, R i (C i) = t i

lemma realize (hn : 0 < n) (hr : ∀ i, is_matroid_rank_valuation (fun S => (R i S : ℝ)))
    (fit : Fits G R t) : ∃ C, Layout G R t C := by
  have hall (S) (ss : S ⊆ G) : (S.card : ℝ) ≤ ∑ i, (cap R t S i : ℝ) := by
    exact_mod_cast fit.2 S ss
  obtain ⟨B,d,u,rk⟩ := rank_parts hn G (fun i S => (cap R t S i : ℝ))
    (fun i => truncate_matroid (hr i) (t i)) hall
  have capeq (i) : min (R i (B i)) (t i) = (B i).card := by
    exact_mod_cast rk i
  have up (i) : (B i).card ≤ t i := (capeq i).symm.le.trans (min_le_right _ _)
  have size (i) : (B i).card = t i := by
    by_contra e
    have low : (∑ i, (B i).card) < ∑ i, t i :=
      sum_lt_sum (fun a _ => up a) ⟨i,mem_univ _,lt_of_le_of_ne (up i) e⟩
    rw [fit.1, ← u,card_biUnion (fun a _ b _ h => d a b h)] at low
    exact lt_irrefl _ low
  refine ⟨B,d,u,size,fun i => ?_⟩
  have a : R i (B i) ≤ (B i).card := by exact_mod_cast rank_card (hr i) (B i)
  exact le_antisymm (a.trans (size i).le)
    ((size i).symm.le.trans ((capeq i).symm.le.trans (min_le_left _ _)))

lemma cut_sizes (l : Layout G R t C)
    (hr : ∀ i, is_matroid_rank_valuation (fun S => (R i S : ℝ))) (S : Bag m) (ss : S ⊆ G) :
    S.card = ∑ i, (S ∩ C i).card ∧ ∀ i, (S ∩ C i).card ≤ cap R t S i := by
  constructor
  · have eq : S = univ.biUnion (fun i => S ∩ C i) := by
      ext x
      constructor
      · intro hx
        have cov := ss hx
        rw [← l.cover] at cov
        obtain ⟨i,hi,h⟩ := mem_biUnion.mp cov
        exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨hx,h⟩⟩
      rintro hx
      obtain ⟨i,_,h⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp h).1
    exact (congrArg card eq).trans (card_biUnion fun i _ j _ e =>
      Disjoint.mono inter_subset_right inter_subset_right (l.apart i j e))
  intro i
  apply le_min _ ((card_le_card inter_subset_right).trans (l.size i).le)
  have u := submod_union_marginal_le _ (rank_mono (hr i)) (hr i).2.1
    (empty_subset S) (C i \ S)
  have c := rank_card (hr i) (C i \ S)
  have h := rank_mono (hr i) (show C i ⊆ S ∪ (C i \ S) by
    intro x hx; by_cases b : x ∈ S
    · exact mem_union.mpr (Or.inl b)
    exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hx,b⟩)))
  simp only [empty_union,(hr i).1] at u
  have d : (C i).card ≤ R i S + (C i \ S).card := by
    have z : (R i ∅ : ℝ) = 0 := (hr i).1
    have e : R i (C i) = (C i).card := (l.full i).trans (l.size i).symm
    rw [e] at h
    exact_mod_cast (show ((C i).card : ℝ) ≤ R i S + ((C i \ S).card : ℝ) by
      linarith only [u,c,h,z])
  have part := card_inter_add_card_sdiff (C i) S
  rw [inter_comm] at part
  omega

lemma tight_contains (l : Layout G R t C)
    (hr : ∀ i, is_matroid_rank_valuation (fun S => (R i S : ℝ)))
    {S : Bag m} (ss : S ⊆ G) (eq : S.card = ∑ i, cap R t S i)
    {j : Fin n} (high : t j ≤ R j S) : C j ⊆ S := by
  obtain ⟨sum,up⟩ := cut_sizes l hr S ss
  have full : (S ∩ C j).card = cap R t S j := by
    by_contra bad
    exact (sum_lt_sum (s := univ) (fun i _ => up i)
      ⟨j,mem_univ _,lt_of_le_of_ne (up j) bad⟩).ne (sum.symm.trans eq)
  rw [cap,min_eq_right high,← l.size] at full
  exact (eq_of_subset_of_card_le inter_subset_right full.ge) ▸
    (show S ∩ C j ⊆ S from inter_subset_left)

end RankMarket

namespace RankMarket
open Finset
variable {n m : ℕ} {G : Bag m} {R : Rows n m} {t : Counts n} {C : Fin n → Bag m}
    {F : Fin n → ℕ → ℝ}

lemma prices (hn : 0 < n) (hr : ∀ i, is_matroid_rank_valuation (fun S => (R i S : ℝ)))
    (l : Layout G R t C) (opt : BestCounts G R F t) (mono : ∀ i, Monotone (F i))
    (H : Fin n → Fin n → ℝ) (own : ∀ i, H i i = F i (t i))
    (up : ∀ i j, H i j ≤ F i (R i (C j))) :
    (∀ i j, t i < R i (C j) → t j = t i + 1) ∧
    ∃ (p : Fin n → ℝ) (a b : Fin n), (∀ i, 0 ≤ p i ∧ p i ≤ H a b - H a a) ∧
      ∀ i j, H i j + p j ≤ H i i + p i := by
  classical
  have card (i j) : R i (C j) ≤ t j := by
    rw [← l.size j]
    exact_mod_cast rank_card (hr i) (C j)
  have atCut (i j) (S) (ss : S ⊆ G) (e : S.card = ∑ k, cap R t S k)
      (high : t j ≤ R j S) : R i (C j) ≤ R i S := by
    exact_mod_cast rank_mono (hr i) (tight_contains l hr ss e high)
  let edge := fun i j => t i < t j ∧ Moves G R t i j
  have enter (i j) (h : t i < R i (C j)) : edge i j :=
    ⟨h.trans_le (card i j),fun S ss e hi => h.trans_le (atCut i j S ss e hi)⟩
  have step (i j) (h : edge i j) := optimal_move opt h.1 h.2
  have strict (i j) (h : t i < R i (C j)) := (step i j (enter i j h)).1
  refine ⟨strict,?_⟩
  have pass (a i j) (h : edge a i) (w : t i ≤ R i (C j)) : edge a j :=
    ⟨h.1.trans_le (w.trans (card i j)),fun S ss e hi =>
      h.2 S ss e (w.trans (atCut i j S ss e hi))⟩
  have gain (i j) : H i j ≤ F i (t i+1) := by
    apply (up i j).trans
    apply mono
    by_cases h : t i < R i (C j)
    · exact (card i j).trans (strict i j h).le
    omega
  let fee (i : Fin n) (x : Fin n × Fin n) :=
    if edge x.1 i then H x.1 x.2 - H x.1 x.1 else 0
  let z : Fin n := ⟨0,hn⟩
  have ne : (univ : Finset (Fin n × Fin n)).Nonempty := ⟨(z,z),mem_univ _⟩
  choose src _ high using fun i => exists_max_image univ (fee i) ne
  let q (i : Fin n) := fee i (src i)
  have best (i a b) : fee i (a,b) ≤ q i := high i _ (mem_univ _)
  have non (i) : 0 ≤ q i := by simpa [fee,edge] using best i i i
  have lower (i j k) (h : edge i j) : H i k - H i i ≤ q j := by
    simpa [fee,h] using best j i k
  have ceiling (i) : q i ≤ F i (t i) - F i (t i-1) := by
    unfold q fee
    split
    · rename_i h
      have lim := (step _ _ h).2
      rw [own]
      linarith only [lim,gain (src i).1 (src i).2]
    exact sub_nonneg.mpr (mono i (Nat.sub_le _ _))
  have paid (i j) : H i j + q i ≤ H i i + q j := by
    rcases lt_trichotomy (R i (C j)) (t i) with lo|eq|hi
    · have h := (up i j).trans (mono i (show R i (C j) ≤ t i-1 by omega))
      linarith only [own i,h,ceiling i,non j]
    · have h : H i j ≤ H i i := by rw [own,← eq]; exact up i j
      apply add_le_add h
      unfold q fee
      split
      · rename_i e
        exact lower _ _ _ (pass _ i j e eq.ge)
      exact non j
    have qi : q i = 0 := by
      unfold q fee
      rw [if_neg]
      intro h
      have a := (step _ _ h).1
      have b := (step _ _ (pass _ i j h hi.le)).1
      have c := strict i j hi
      omega
    linarith only [qi,lower i j j (enter i j hi)]
  obtain ⟨⟨a,b⟩,_,top⟩ := exists_max_image univ (fun x : Fin n × Fin n => H x.1 x.2 - H x.1 x.1) ne
  have bound (i) : q i ≤ H a b - H a a := by
    unfold q fee
    split
    · exact top (src i) (mem_univ _)
    simpa using top (a,a) (mem_univ _)
  refine ⟨fun i => H a b - H a a - q i,a,b,fun i =>
    ⟨sub_nonneg.mpr (bound i),sub_le_self _ (non i)⟩,?_⟩
  intro i j
  linarith only [paid i j]

end RankMarket

namespace RankMarket
open Finset
variable {n m : ℕ}

lemma allocation {Z : Fin n → Bag m} (sep : ∀ i j, i ≠ j → Disjoint (Z i) (Z j))
    (all : univ.biUnion Z = univ) : ∃ A, ∀ i, allocation_bundle A i = Z i := by
  have ex (g : Fin m) : ∃ i, g ∈ Z i := by
    have h : g ∈ univ.biUnion Z := all.symm ▸ mem_univ _
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact ⟨i,hi⟩
  choose A ha using ex
  refine ⟨A,fun i => ?_⟩
  ext g
  simp only [allocation_bundle,mem_filter,mem_univ,true_and]
  constructor
  · rintro rfl
    exact ha g
  intro hi
  by_contra e
  exact disjoint_left.mp (sep _ _ e) (ha g) hi

lemma complete (hn : 0 < n) (r : Fin n → Bag m → ℝ)
    (hr : ∀ i, is_matroid_rank_valuation (r i))
    (f : Fin n → ℝ → ℝ) (mf : ∀ i, Monotone (f i)) :
    ∃ A : Fin m → Fin n, allocation_is_ef1 (fun i S => f i (r i S)) A ∧
     (∀ Y : Fin m → Fin n, (∑ i, r i (allocation_bundle Y i)) ≤
        ∑ i, r i (allocation_bundle A i)) ∧
     ∃ (p : Fin n → ℝ) (a b : Fin n),
       (∀ i, 0 ≤ p i ∧ p i ≤ f a (r a (allocation_bundle A b)) - f a (r a (allocation_bundle A a))) ∧
       ∀ i j, f i (r i (allocation_bundle A j)) + p j ≤ f i (r i (allocation_bundle A i)) + p i := by
  classical
  obtain ⟨D,B,P,bd,bu,br,pd,pu,pr⟩ := matroid_rank_saturated_partition hn r hr
  choose R eq using fun i S => rank_nat (rank_contract (hr i) D) S
  have e (i S) : r i (D ∪ S) - r i D = (R i S : ℝ) := eq i S
  have mat (i) : is_matroid_rank_valuation (fun S => (R i S : ℝ)) := by
    simp only [← e]
    exact rank_contract (hr i) D
  let F (i : Fin n) (k : ℕ) := f i (r i D + k)
  have mon (i) : Monotone (F i) :=
    fun _ _ h => mf i (add_le_add_right (by exact_mod_cast h) _)
  have seed : Layout Dᶜ R (fun i => (P i).card) P := by
    refine ⟨pd,pu,fun _ => rfl,fun i => ?_⟩
    have a := e i (P i)
    rw [pr i,add_sub_cancel_left] at a
    exact_mod_cast a.symm
  have fits : Fits Dᶜ R (fun i => (P i).card) := by
    refine ⟨(card_biUnion (s := univ) (t := P) (fun i _ j _ ij => pd i j ij)).symm.trans
      (congrArg card pu),?_⟩
    intro S ss
    obtain ⟨count,le⟩ := cut_sizes seed mat S ss
    exact count.le.trans (sum_le_sum fun i _ => le i)
  obtain ⟨t,opt⟩ := choose_counts F fits
  obtain ⟨C,l⟩ := realize hn mat opt.1
  have bc (i j) : Disjoint (B i) (C j) := Disjoint.mono
    (rank_inside bu i) (rank_inside l.cover j) disjoint_compl_right
  obtain ⟨A,be⟩ := allocation (Z := fun j => B j ∪ C j)
    (fun i j ij => disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨bd i j ij,bc i j⟩,
        disjoint_union_right.mpr ⟨(bc j i).symm,l.apart i j ij⟩⟩) (by
      have u : (univ.biUnion fun j => B j ∪ C j) = univ.biUnion B ∪ univ.biUnion C := by
        ext x
        simp only [mem_biUnion,mem_univ,true_and,mem_union]
        exact exists_or
      rw [u,bu,l.cover,union_compl])
  have own (i) : r i (allocation_bundle A i) = r i D + (t i : ℝ) := by
    rw [be]
    have a := submod_union_marginal_le _ (rank_mono (hr i)) (hr i).2.1
      (rank_inside bu i) (C i)
    have b := rank_mono (hr i) (union_subset_union (rank_inside bu i) (Subset.refl (C i)))
    have c := e i (C i)
    rw [l.full] at c
    linarith only [a,b,c,br i]
  let H (i j : Fin n) := f i (r i (allocation_bundle A j))
  have ho (i) : H i i = F i (t i) := by simp [H,own,F]
  have hu (i j) : H i j ≤ F i (R i (C j)) := by
    apply mf
    rw [be]
    have b := rank_mono (hr i) (union_subset_union (rank_inside bu j) (Subset.refl (C j)))
    linarith only [b,e i (C j)]
  obtain ⟨strict,paid⟩ := prices hn mat l opt mon H ho hu
  refine ⟨A,?_,?_,paid⟩
  · intro i j
    by_cases h : R i (C j) ≤ t i
    · exact Or.inl ((hu i j).trans ((mon i h).trans (ho i).ge))
    have a := strict i j (lt_of_not_ge h)
    have s : (C j).card = t i + 1 := (l.size j).trans a
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (C j).card by omega)
    refine Or.inr ⟨x,by rw [be]; exact mem_union_right _ hx, mf i ?_⟩
    rw [own,be]
    have sub : (B j ∪ C j).erase x ⊆ D ∪ (C j).erase x := by
      intro y hy
      obtain ⟨ne,mem⟩ := mem_erase.mp hy
      exact mem_union.mpr ((mem_union.mp mem).imp (fun b => rank_inside bu j b)
        (fun c => mem_erase.mpr ⟨ne,c⟩))
    have b := rank_card (rank_contract (hr i) D) ((C j).erase x)
    rw [card_erase_of_mem hx,s,Nat.add_sub_cancel] at b
    linarith only [b,rank_mono (hr i) sub]
  intro Y
  have cnt : ∑ i, (allocation_bundle Y i \ D).card = Dᶜ.card := by
    have eq (i) : allocation_bundle Y i \ D = Dᶜ.filter (fun g => Y g = i) := by
      ext g
      simp [allocation_bundle,and_comm]
    simp_rw [eq]
    exact (card_eq_sum_card_fiberwise (s := Dᶜ) (f := Y) (t := univ) (fun _ _ => mem_univ _)).symm
  have hi (i) : r i (allocation_bundle Y i) ≤ r i D + ((allocation_bundle Y i \ D).card : ℝ) := by
    have a := rank_card (rank_contract (hr i) D) (allocation_bundle Y i \ D)
    have sub : allocation_bundle Y i ⊆ D ∪ (allocation_bundle Y i \ D) := by
      intro g hg
      by_cases hd : g ∈ D
      · exact mem_union.mpr (Or.inl hd)
      exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hg,hd⟩))
    linarith only [a,rank_mono (hr i) sub]
  apply (sum_le_sum (s := univ) (fun i _ => hi i)).trans
  simp_rw [own]
  rw [sum_add_distrib,sum_add_distrib,← Nat.cast_sum,← Nat.cast_sum,cnt,opt.1.1]
end RankMarket

theorem transformed_matroid_rank_ef1_subsidies {n m : ℕ} (hn : 0 < n)
    (r : Fin n → Finset (Fin m) → ℝ) (hr : ∀ i, is_matroid_rank_valuation (r i))
    (f : Fin n → ℝ → ℝ) (hf : ∀ i, Monotone (f i)) :
    ∃ A : Fin m → Fin n, allocation_is_ef1 (fun i S => f i (r i S)) A ∧
      (∀ Y : Fin m → Fin n, (∑ i, r i (allocation_bundle Y i)) ≤
        ∑ i, r i (allocation_bundle A i)) ∧
      ∃ (p : Fin n → ℝ) (a b : Fin n),
        (∀ i, 0 ≤ p i ∧ p i ≤ f a (r a (allocation_bundle A b)) - f a (r a (allocation_bundle A a))) ∧
        ∀ i j, f i (r i (allocation_bundle A j)) + p j ≤ f i (r i (allocation_bundle A i)) + p i := by
  exact RankMarket.complete hn r hr f hf
