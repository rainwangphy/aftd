import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFiveBlocks
import AFTD.Kb.Tcs.UlamPacketPair
import AFTD.Kb.Tcs.UlamFiveListPlacement
import AFTD.Kb.Tcs.UlamTransitiveChartCount
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamRankTail

/-!
# ulam_five_list_encode

Topic: combinatorics   Node: adb2cb3f58b9

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/grouping-3959.md

At t marked labels fix a placement plan and an identification of the ordinary letters and separator symbols with m labels. For any word and pivot ordinary letter one can encode five ordered lists as a valid row in the five-block theorem. Each ordinary letter belongs to the block of its gap index after cutting immediately before the pivot. Within a block the ordinary letters occur in reverse order and separators distinguish all the piece indices.
-/

set_option maxHeartbeats 800000
namespace UGapFive
open Finset UBound UPacket UFourGaps
variable {n t m : ℕ}

abbrev Outside (S : Pool n) := ↥(univ \ S : Pool n)
abbrev Flag (P : Plan t) := Σ i : Fin 5, Fin (P.count i)
abbrev Book (S : Pool n) (P : Plan t) (m : ℕ) := (Outside S ⊕ Flag P) ≃ Fin m

lemma flag_count (P : Plan t) : Fintype.card (Flag P) = t-3 := by
  unfold Flag
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,P.size]

lemma book (S : Pool n) (P : Plan S.card) (ht : 3 ≤ S.card) :
    Nonempty (Book S P (n-3)) := by
  have sn : S.card ≤ n := by simpa using card_le_univ S
  refine ⟨Fintype.equivOfCardEq ?_⟩
  rw [Fintype.card_sum,flag_count,Fintype.card_fin]
  unfold Outside
  rw [Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega

lemma outside {S : Pool n} (x : Outside S) : x.val ∉ S := (mem_sdiff.mp x.property).2

noncomputable def Plan.pick (P : Plan t) (x : ℕ) :=
  if h : x ≤ t+1 then Classical.choose (P.cover x h) else (0 : Fin 5)

lemma Plan.pick_range (P : Plan t) {x : ℕ} (h : x ≤ t+1) :
    P.base (P.pick x) ≤ x ∧ x ≤ P.base (P.pick x) + P.count (P.pick x) := by
  rw [Plan.pick,dif_pos h]
  exact Classical.choose_spec (P.cover x h)

variable {S : Pool n} {P : Plan t}
noncomputable def idx (p : Word n) (u x : Outside S) : ℕ :=
  rk p S x.val + if pos p x.val < pos p u.val then 0 else 1

lemma idx_bounds (p : Word n) (u x : Outside S) :
    rk p S x.val ≤ idx p u x ∧ idx p u x ≤ rk p S x.val + 1 ∧ idx p u x ≤ S.card+1 := by
  have := rk_bound p S x.val
  unfold idx
  split <;> omega

lemma idx_mono {p : Word n} (u : Outside S) {x y : Outside S}
    (lt : pos p x.val < pos p y.val) : idx p u x ≤ idx p u y := by
  have := rk_mono (S:=S) lt.le
  unfold idx
  split_ifs <;> omega

lemma lex (c a : Fin m → ℕ) :
    ∃ w : Word m, (∀ x y, c x < c y → pos w x < pos w y) ∧
      ∀ x y, c x = c y → a x < a y → pos w x < pos w y := by
  let R := univ.sup a
  obtain ⟨w,ord⟩ := UChart.realizing (fun x => c x * (R+1) + a x)
  refine ⟨w,?_,?_⟩
  · intro x y lt
    apply ord
    have h := Nat.mul_le_mul_right (R+1) (show c x+1 ≤ c y from lt)
    rw [Nat.succ_mul] at h
    have b : a x ≤ R := le_sup (f:=a) (mem_univ x)
    omega
  intro x y e lt
  apply ord
  rw [e]
  omega

structure Encoded (S : Pool n) (P : Plan S.card) (E : Book S P m)
    (p : Word n) (u : Outside S) (v : Row m) : Prop where
  good : Valid v
  label : ∀ x, v.1 (E (.inl x)) = P.pick (idx p u x)
  flag : ∀ b, v.1 (E (.inr b)) = b.1
  rev : ∀ x y, v.1 (E (.inl x)) = v.1 (E (.inl y)) →
    pos p x.val < pos p y.val → pos v.2 (E (.inl y)) < pos v.2 (E (.inl x))
  cut : ∀ x b, v.1 (E (.inl x)) = b.1 →
    (pos v.2 (E (.inl x)) < pos v.2 (E (.inr b)) ↔ P.base b.1 + b.2.val < idx p u x)

end UGapFive
open UBound UFourGaps UGapFive Finset

theorem ulam_five_list_encode {n m : ℕ} (S : Pool n) (P : UGapFive.Plan S.card)
    (E : UGapFive.Book S P m) (p : Word n) (u : UGapFive.Outside S) : ∃ v : Row m, UGapFive.Encoded S P E p u v := by
  classical
  let c : Fin m → Fin 5 := fun i => Sum.elim (fun x => P.pick (idx p u x))
    (fun b : UGapFive.Flag P => b.1) (E.symm i)
  let score : Fin m → ℕ := fun i => Sum.elim (fun x => 2*idx p u x)
    (fun b : UGapFive.Flag P => 2*(P.base b.1+b.2.val)+1) (E.symm i)
  let tail : Fin m → ℕ := fun i => Sum.elim (fun x : UGapFive.Outside S => n-pos p x.val)
    (fun _ => 0) (E.symm i)
  let K := univ.sup score
  obtain ⟨a,main,tie⟩ := lex (fun i => K-score i) tail
  obtain ⟨w,follow,sub⟩ := lex (fun i => (c i).val) (pos a)
  have sc (i j) (e : c i = c j) (lt : score j < score i) : pos w i < pos w j := by
    apply sub i j (congrArg Fin.val e)
    have b : score i ≤ K := le_sup (f:=score) (mem_univ i)
    exact main i j (by omega)
  refine ⟨(c,w),fun i j h => follow i j h,?_,?_,?_,?_⟩
  · intro x
    simp [c]
  · intro b
    simp [c]
  · intro x y eq lt
    apply sub _ _ (congrArg Fin.val eq.symm)
    rcases (idx_mono u lt).eq_or_lt with h|h
    · apply tie
      · simp [score,h]
      have b : pos p y.val < n := (p.symm y.val).isLt
      simp [tail]
      omega
    apply main
    have b : score (E (.inl y)) ≤ K := le_sup (f:=score) (mem_univ _)
    simp [score] at b ⊢
    omega
  intro x b eq
  change c (E (.inl x)) = b.1 at eq
  have e : c (E (.inl x)) = c (E (.inr b)) := by rw [eq]; simp [c]
  constructor
  · intro lt
    by_contra! ge
    exact lt.asymm (sc _ _ e.symm (by simp [score]; omega))
  intro lt
  exact sc _ _ e (by simp [score]; omega)
