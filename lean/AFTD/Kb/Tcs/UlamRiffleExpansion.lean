import AFTD.Prelude
import AFTD.Kb.Tcs.UlamThreeShadowHoles
import AFTD.Kb.Tcs.UlamTraceBias
import AFTD.Kb.Tcs.UlamTracePhases
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.UlamTransitiveChartCount

/-!
# ulam_riffle_expansion

Topic: combinatorics   Node: dfa350c665f1

Provenance: original. Related work: IN-3880, OP-4544. Related work arXiv:2403.02276 Conjecture 1, arXiv:2612.40620 Section 6 Problem 2 and arXiv:2307.01356 on global hypercontractivity. Proposed small-set argument in state/campaigns/ulam_three_anticode/riffle.md.

For every positive integer k there is a positive integer M independent of n with the following property. Let H be a set of less than n!/M permutations on n labels. Let T be any set of ordered pairs of lists partitioning the labels, allowing either list to be empty, such that every interleaving of each pair belongs to H. Then k times the size of T is at most (n+1) times the size of H. Each pair is encoded as the set in its first list together with the concatenation of the lists.
-/

open Finset UBound
open scoped BigOperators Classical

namespace UFans
noncomputable section

variable {n M D : ℕ}

-- Move the separator to l, leaving the other n comparison scores on the labels.
private def traceCut (a : Option (Fin n) → Fin D) (l : Option (Fin n)) : Pool n :=
  univ.filter fun i => a (Equiv.swap none l (some i)) < a l

private lemma trace_cut_card (a : Option (Fin n) → Fin D) (l : Option (Fin n)) :
    (traceCut a l).card = (univ.filter fun j => a j < a l).card := by
  calc
    _ = (univ.filter fun j => a (Equiv.swap none l j) < a l).card := by
      unfold traceCut
      rw [card_filter, card_filter, Fintype.sum_option]
      simp only [Equiv.swap_apply_left, lt_self_iff_false, if_false, zero_add]
    _ = _ := card_equiv (Equiv.swap none l) (fun j => by simp)

private lemma trace_rank (a : Option (Fin n) → Fin D) (ha : Function.Injective a)
    (S : Pool n) : ∃ l, (traceCut a l).card = S.card := by
  let E : Fin (n+1) ≃ Option (Fin n) := finSuccEquivLast
  obtain ⟨v, order⟩ := UChart.order_of_positions (fun j => (a (E j)).val)
    (fun _ _ h => E.injective (ha (Fin.ext h)))
  have size : S.card ≤ n := by simpa using card_le_univ S
  let k : Fin (n+1) := ⟨S.card, Nat.lt_succ_of_le size⟩
  refine ⟨E (v k), ?_⟩
  rw [trace_cut_card]
  calc
    _ = (univ.filter fun j => pos v j < pos v (v k)).card := by
      symm
      apply card_equiv E
      intro j
      simp only [mem_filter, mem_univ, true_and, order, Fin.lt_def]
    _ = pos v (v k) := count_preceding v (v k)
    _ = S.card := by simp [pos, k]

private lemma trace_lead {S : Pool n} {v : Word n} (hv : UCutRank.Lead v S) (i : Fin n) :
    i ∈ S ↔ pos v i < S.card := by
  let A := univ.filter fun j => pos v j < pos v i
  have hA : A.card = pos v i := count_preceding v i
  rw [← hA]
  constructor
  · intro hi
    have sub : A ⊆ S := by
      intro j hj
      by_contra hj'
      exact ((mem_filter.mp hj).2).asymm (hv i hi j hj')
    exact card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨i, hi, by simp [A]⟩)
  · intro ht
    by_contra hi
    have sub : S ⊆ A := fun j hj => mem_filter.mpr ⟨mem_univ _, hv j hj i hi⟩
    exact ht.not_ge (card_le_card sub)

private lemma trace_order (x : Fin n → Fin M) (hx : Function.Injective x) (S : Pool n) :
    ∃ w : Word n, UCutRank.Lead w S ∧ ∀ i j, (i ∈ S ↔ j ∈ S) →
      (pos w i < pos w j ↔ (x i).val < (x j).val) := by
  let key (i : Fin n) := if i ∈ S then (x i).val else M + (x i).val
  have inj : Function.Injective key := by
    intro i j he
    apply hx
    apply Fin.ext
    unfold key at he
    split_ifs at he <;> omega
  obtain ⟨w, ho⟩ := UChart.order_of_positions key inj
  refine ⟨w, ?_, ?_⟩
  · intro i hi j hj
    rw [ho]
    simp only [key, if_pos hi, if_neg hj]
    omega
  · intro i j same
    rw [ho]
    simp only [key, same]
    split <;> omega

-- p.2 takes a new label to its original label, after the separator swap.
private def traceTest (H : Fam n) (x : Fin n → Fin M) (a : Option (Fin n) → Fin D)
    (p : Option (Fin n) × Word n) : ℝ :=
  trial H (a p.1) (fun i => x (p.2 i)) (fun i => a (Equiv.swap none p.1 (some (p.2 i))))

private lemma trace_forced {H : Fam n} {T : Finset (Pool n × Word n)} (hT : Good H T)
    {x : Fin n → Fin M} (hx : Function.Injective x) (a : Option (Fin n) → Fin D)
    (p : Option (Fin n) × Word n) (u : Pool n × Word n) (hu : u ∈ T)
    (side : ∀ i, i ∈ u.1 ↔ p.2 i ∈ traceCut a p.1)
    (ord : ∀ i j, (i ∈ u.1 ↔ j ∈ u.1) →
      (pos u.2 i < pos u.2 j ↔ (x (p.2 i)).val < (x (p.2 j)).val)) :
    traceTest H x a p = 1 := by
  unfold traceTest trial mark
  apply if_pos
  refine ⟨fun _ _ h => p.2.injective (hx (Fin.ext h)), ?_⟩
  intro z hz
  have agree (i j : Fin n) (same : i ∈ u.1 ↔ j ∈ u.1) :
      pos z i < pos z j ↔ pos u.2 i < pos u.2 j := by
    refine (hz i j ?_).trans (ord i j same).symm
    have eq := (side i).symm.trans (same.trans (side j))
    simp only [traceCut, mem_filter, mem_univ, true_and] at eq
    simp only [eq]
  apply (hT u hu).2 z
  · exact fun i hi j hj => agree i j (by simp [hi, hj])
  · exact fun i hi j hj => agree i j (by simp [(mem_sdiff.mp hi).2, (mem_sdiff.mp hj).2])

-- With distinct input scores, one can encode every good trace in a trial.
-- Decoding uses the sorted word for the chosen separator and the relabeling.
private lemma trace_encode {H : Fam n} {T : Finset (Pool n × Word n)} (hT : Good H T)
    (x : Fin n → Fin M) (hx : Function.Injective x)
    (a : Option (Fin n) → Fin D) (ha : Function.Injective a) :
    ∃ E : ↥T → Option (Fin n) × Word n, Function.Injective E ∧
      ∀ u, traceTest H x a (E u) = 1 := by
  choose l size using trace_rank a ha
  choose w lead ord using fun t => trace_order x hx (traceCut a t)
  let E (u : ↥T) : Option (Fin n) × Word n :=
    (l u.val.1, u.val.2.symm.trans (w (l u.val.1)))
  have slot (u : ↥T) (i : Fin n) : pos (w (E u).1) ((E u).2 i) = pos u.val.2 i := by
    simp [E, pos]
  have side (u : ↥T) (i : Fin n) : i ∈ u.val.1 ↔ (E u).2 i ∈ traceCut a (E u).1 := by
    rw [trace_lead (hT _ u.property).1, trace_lead (lead (E u).1), slot]
    rw [show (traceCut a (E u).1).card = u.val.1.card from size u.val.1]
  refine ⟨E, ?_, ?_⟩
  · intro u v he
    apply Subtype.ext
    apply Prod.ext
    · ext i
      rw [side u i, side v i, he]
    · have eq : u.val.2.symm = v.val.2.symm := by
        apply Equiv.ext
        intro i
        apply Fin.ext
        change pos u.val.2 i = pos v.val.2 i
        rw [← slot u i, ← slot v i, he]
      exact congrArg Equiv.symm eq
  · intro u
    refine trace_forced hT hx a (E u) u.val u.property (side u) ?_
    intro i j same
    rw [← slot u i, ← slot u j]
    exact ord _ _ _ ((side u i).symm.trans (same.trans (side u j)))

private lemma trace_point {H : Fam n} {T : Finset (Pool n × Word n)} (hT : Good H T)
    (x : Fin n → Fin M) (a : Option (Fin n) → Fin D) :
    ((T.card:ℝ) / ((n+1:ℝ)*n.factorial)) *
      (mark (Function.Injective x) * mark (Function.Injective a)) ≤
      𝔼 p, traceTest H x a p := by
  have pos (p : Option (Fin n) × Word n) : 0 ≤ traceTest H x a p := by
    unfold traceTest trial mark
    split <;> norm_num
  have nn : 0 ≤ 𝔼 p, traceTest H x a p := expect_nonneg fun p _ => pos p
  by_cases hx : Function.Injective x
  · by_cases ha : Function.Injective a
    · obtain ⟨E, hinj, cov⟩ := trace_encode hT x hx a ha
      have bound : (T.card:ℝ) ≤ ∑ p, traceTest H x a p := by
        calc
          _ = ∑ u : ↥T, traceTest H x a (E u) := by simp [cov]
          _ = ∑ p ∈ univ.image E, traceTest H x a p := by rw [sum_image hinj.injOn]
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => pos p
      rw [Fintype.expect_eq_sum_div_card]
      simp only [mark, if_pos hx, if_pos ha, mul_one, Fintype.card_prod, Fintype.card_option,
        Fintype.card_fin, Word, Fintype.card_perm, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      exact div_le_div_of_nonneg_right bound (by positivity)
    · simpa only [mark, if_neg ha, mul_zero] using nn
  · simpa only [mark, if_neg hx, zero_mul, mul_zero] using nn

private lemma trace_rotate (H : Fam n) (p : Option (Fin n) × Word n) :
    (𝔼 x : Fin n → Fin M, 𝔼 a : Option (Fin n) → Fin D, traceTest H x a p) =
      𝔼 b : Fin D, 𝔼 x : Fin n → Fin M, 𝔼 a, trial H b x a := by
  let σ := (Equiv.optionCongr p.2).trans (Equiv.swap none p.1)
  let ex := Equiv.arrowCongr p.2.symm (Equiv.refl (Fin M))
  let ea := (Equiv.arrowCongr σ.symm (Equiv.refl (Fin D))).trans
    (Equiv.piOptionEquivProd (β := fun _ : Option (Fin n) => Fin D))
  calc
    _ = 𝔼 x : Fin n → Fin M, 𝔼 b : Fin D, 𝔼 a, trial H b x a := by
      refine Fintype.expect_equiv ex _ _ fun x => ?_
      rw [← eprod (fun z : Fin D × (Fin n → Fin D) => trial H z.1 (ex x) z.2)]
      refine Fintype.expect_equiv ea _ _ fun a => ?_
      change traceTest H x a p =
        trial H (a (σ none)) (fun i => x (p.2 i)) (fun i => a (σ (some i)))
      rw [show σ none = p.1 from Equiv.swap_apply_left none p.1] <;> rfl
    _ = _ := expect_comm _ _ _

lemma trace_lower [NeZero M] [NeZero D] (H : Fam n) (T : Finset (Pool n × Word n))
    (hT : Good H T) :
    (𝔼 b : Fin D, 𝔼 x : Fin n → Fin M, 𝔼 a, trial H b x a) ≥
      ((T.card:ℝ) / ((n+1:ℝ)*n.factorial)) *
      ((𝔼 x : Fin n → Fin M, mark (Function.Injective x)) *
       (𝔼 a : Option (Fin n) → Fin D, mark (Function.Injective a))) := by
  let c := (T.card:ℝ) / ((n+1:ℝ)*n.factorial)
  change c * ((𝔼 x : Fin n → Fin M, mark (Function.Injective x)) *
    (𝔼 a : Option (Fin n) → Fin D, mark (Function.Injective a))) ≤
    (𝔼 b : Fin D, 𝔼 x : Fin n → Fin M, 𝔼 a, trial H b x a)
  calc
    _ = 𝔼 x : Fin n → Fin M, 𝔼 a : Option (Fin n) → Fin D,
          c * (mark (Function.Injective x) * mark (Function.Injective a)) := by
      simp only [← mul_expect, ← expect_mul]
    _ ≤ 𝔼 x : Fin n → Fin M, 𝔼 a : Option (Fin n) → Fin D, 𝔼 p, traceTest H x a p :=
      expect_le_expect fun x _ => expect_le_expect fun a _ => trace_point hT x a
    _ = 𝔼 x : Fin n → Fin M, 𝔼 p, 𝔼 a : Option (Fin n) → Fin D, traceTest H x a p :=
      expect_congr rfl fun _ _ => expect_comm _ _ _
    _ = 𝔼 p, 𝔼 x : Fin n → Fin M, 𝔼 a : Option (Fin n) → Fin D, traceTest H x a p :=
      expect_comm _ _ _
    _ = _ := by simp only [trace_rotate, Fintype.expect_const]

end
end UFans

open Finset UBound
open scoped BigOperators Classical
namespace UFans
noncomputable section
variable {n M D Q P : ℕ} [NeZero M] [NeZero D] [NeZero P]

def side (b a : Fin D) : ℕ := if a < b then 0 else 1

lemma tails (Q : ℕ) :
    (𝔼 b : Fin D, mark (b.val < Q)) ≤ (Q:ℝ)/D := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg D)
  have em (x : Fin D) : mark (x.val < Q) = if x.val < Q then (1:ℝ) else 0 := by
    unfold mark; split_ifs <;> rfl
  simp only [em]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Fin.card_filter_val_lt]
  exact_mod_cast min_le_right _ _

lemma interior (sz : D = P*Q) (b : Fin D) (left : Q ≤ b.val) (right : Q ≤ b.rev.val) :
    Rich P (side b) := by
  have dp := NeZero.pos D
  refine ⟨fun x => by unfold side; split <;> decide,?_⟩
  intro i hi
  have cnt : Q ≤ (univ.filter (fun x => side b x = i)).card := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [show (univ.filter (fun x => side b x = 0)) = Iio b by ext; simp [side],
        Fin.card_Iio]
      exact left
    rw [show (univ.filter (fun x => side b x = 1)) = Ici b by ext; simp [side],
      Fin.card_Ici]
    change Q ≤ D - (b.val+1) at right
    omega
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,← sum_filter,sum_const,
    nsmul_eq_mul,mul_one,← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ)<D),one_mul]
  exact_mod_cast sz.le.trans (Nat.mul_le_mul_left P cnt)

lemma middle_bound {e G : ℝ} (he : 0 < e) (hg : 0 ≤ G)
    (sz : D = P*Q) (H : Fam n)
    (lo : (𝔼 x, gate M H x) ≤ G)
    (hi : ∀ c : Fin D → ℕ, Rich P c → (𝔼 x, prob M H c x) ≤ 8*e*G) :
    (𝔼 b : Fin D, 𝔼 x : Fin n → Fin M, 𝔼 a, trial H b x a) ≤
      8*e*G + 2*G/(P:ℝ) := by
  let w (b : Fin D) := mark (b.val < Q)
  have pt (b : Fin D) : (𝔼 x, prob M H (side b) x) ≤
      8*e*G + G*w b + G*w b.rev := by
    have basic := le_trans (expect_le_expect (s := univ)
      (fun x _ => (gated H (side b) x).2.1)) lo
    have nn (v) : 0 ≤ G * w v := mul_nonneg hg (mark_nn _)
    by_cases l : b.val < Q
    · rw [show w b = 1 by simp [w,mark,l]]
      linarith only [basic,nn b.rev,mul_nonneg he.le hg]
    by_cases r : b.rev.val < Q
    · rw [show w b.rev = 1 by simp only [w,mark,if_pos r]]
      linarith only [basic,nn b,mul_nonneg he.le hg]
    linarith only [hi _ (interior sz b (le_of_not_gt l) (le_of_not_gt r)), nn b, nn b.rev]
  have dp := NeZero.pos D
  have pp := NeZero.pos P
  have rat : ((Q:ℝ)/D) = 1/(P:ℝ) := by
    rw [div_eq_div_iff (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast sz.symm
  have u : (𝔼 b, w b) ≤ 1/(P:ℝ) := (tails Q).trans rat.le
  have v : (𝔼 b : Fin D, w b.rev) = 𝔼 b, w b := Fintype.expect_equiv Fin.revPerm _ _ fun _ => rfl
  refine le_trans (expect_le_expect (s := univ) fun b _ => pt b) ?_
  rw [expect_add_distrib,expect_add_distrib,Fintype.expect_const,← mul_expect,← mul_expect,v]
  have t := mul_le_mul_of_nonneg_left u hg
  simp only [div_eq_mul_inv] at t ⊢
  linarith only [t]

lemma half {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
    (sm : (Fintype.card ι:ℝ)^2 / Fintype.card A ≤ 1/2) :
    1/2 ≤ 𝔼 x : ι → A, mark (Function.Injective x) :=
  le_trans (by linarith only [sm]) iid_inj

lemma multiple (m : ℕ) (hm : 0 < m) (v h : ℝ) (hp : 0 < h) :
    ∃ N : ℕ, ∃ _ : NeZero N, m ∣ N ∧ v/N ≤ h := by
  obtain ⟨q,hq⟩ := exists_nat_gt (v/h)
  have ql : q ≤ m*(q+1) := (Nat.le_succ q).trans (Nat.le_mul_of_pos_left _ hm)
  refine ⟨m*(q+1),⟨by positivity⟩,dvd_mul_right _ _,?_⟩
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact ((div_le_iff₀ hp).mp (hq.le.trans (by exact_mod_cast ql)))

end
end UFans

open Finset UBound UFans
open scoped BigOperators Classical

lemma UFans.ratio_final {k n A T : ℕ} (hk : 0 < k)
    (base : ((T:ℝ)/((n+1:ℝ)*n.factorial)) * (1/2 * (1/2)) ≤
      8*(1/((↑(128*k:ℕ)):ℝ))*(2*(A/(n.factorial:ℝ))) +
        2*(2*(A/(n.factorial:ℝ)))/(↑(128*k:ℕ):ℝ)) :
    k*T ≤ (n+1)*A := by
  have fp := Nat.factorial_pos n
  have main : (k:ℝ)*T ≤ ((n:ℝ)+1)*A := by
    push_cast at base
    field_simp at base
    linarith only [base,show 0 ≤ ((n:ℝ)+1)*A by positivity]
  exact_mod_cast main
lemma UFans.estimate_final {n D M : ℕ} [NeZero D] [NeZero M] (H : Fam n)
    (T : Finset (Pool n × Word n)) (good : Good H T) (v : ℝ)
    (mesh : (n:ℝ)^2 / M ≤ 1/2) (color : ((n:ℝ)+1)^2 / D ≤ 1/2)
    (bound : (𝔼 b : Fin D, 𝔼 x : Fin n → Fin M, 𝔼 a, trial H b x a) ≤ v) :
    ((T.card:ℝ)/((n+1:ℝ)*n.factorial)) * (1/2 * (1/2)) ≤ v := by
  have xok : 1/2 ≤ 𝔼 x : Fin n → Fin M, mark (Function.Injective x) :=
    UFans.half (ι:=Fin n) (A:=Fin M) (by simpa only [Fintype.card_fin] using mesh)
  have bok : 1/2 ≤ 𝔼 b : Option (Fin n) → Fin D, mark (Function.Injective b) :=
    UFans.half (ι:=Option (Fin n)) (A:=Fin D) (by simpa only [Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_one] using color)
  have both := le_trans (trace_lower (M:=M) (D:=D) H T good) bound
  exact le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul xok bok (by norm_num) (le_trans (by norm_num) xok)) (by positivity)) both

theorem ulam_riffle_expansion (k : ℕ) (hk : 0 < k) :
    ∃ M : ℕ, 0 < M ∧ ∀ (n : ℕ) (H : UBound.Fam n),
      M * H.card < n.factorial → ∀ T : Finset (UBound.Pool n × UBound.Word n),
      (∀ u ∈ T, UCutRank.Lead u.2 u.1 ∧
        ∀ w : UBound.Word n, UBound.Same w u.2 u.1 →
          UBound.Same w u.2 (Finset.univ \ u.1) → w ∈ H) →
      k * T.card ≤ (n+1) * H.card := by
  let P := 128*k
  have pp : 0 < P := by unfold P; positivity
  haveI : NeZero P := ⟨pp.ne'⟩
  let e := 1/(P:ℝ)
  have ep : 0 < e := by unfold e; positivity
  obtain ⟨a,ap,m,mp,bias⟩ := ulam_trace_bias ep P
  obtain ⟨L,hL⟩ := exists_nat_gt (2/a)
  have lp : 0 < L := by exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 2/a) hL)
  refine ⟨L,lp,?_⟩
  intro n H few T good
  by_cases empty : T = ∅
  · simp [empty]
  obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr empty
  have hp : 0 < H.card := card_pos.mpr
    ⟨u.2, (good _ hu).2 _ (Same.refl _ _) (Same.refl _ _)⟩
  let h := H.card / (n.factorial:ℝ)
  have fp := Nat.factorial_pos n
  have pos : 0 < h := by unfold h; positivity
  have thin : 2*h ≤ a := by
    have p := (div_lt_iff₀ ap).mp hL
    have q : (L:ℝ)*H.card < n.factorial := by exact_mod_cast few
    unfold h
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_right p (show (0:ℝ) < H.card by positivity),
      mul_lt_mul_of_pos_left q ap]
  obtain ⟨M,zm,dv,mesh⟩ := multiple m mp ((n:ℝ)^2) (min h (1/2)) (by positivity)
  obtain ⟨D,zd,⟨Q,sz⟩,color⟩ := multiple P pp (((n:ℝ)+1)^2) (1/2) (by norm_num)
  have s : h + (n:ℝ)^2/M ≤ 2*h := by linarith only [(le_min_iff.mp mesh).1]
  have bound := middle_bound ep (show 0 ≤ 2*h by positivity) sz H
    ((gate_mean (M:=M) H).trans s)
    (fun c hc => (bias M dv H (s.trans thin) c hc).trans
      (mul_le_mul_of_nonneg_left s (by positivity)))
  exact ratio_final hk (estimate_final H T good _ (le_min_iff.mp mesh).2 color bound)
