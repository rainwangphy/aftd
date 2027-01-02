import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamExtremalReplacement
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamTranslatedReplacement
import AFTD.Kb.Tcs.UlamFoldPair
import AFTD.Kb.Tcs.UlamSupportProjection

/-!
# ulam_head_projection

Topic: combinatorics   Node: ce671784fbc0

Provenance: helper lemma. IN-4082, OP-4544. arXiv:2403.02276 Conjecture 1, arXiv:2612.40620 Section 6. Extremal-generator approach using ulam_uniform_order_gap and ulam_extremal_replacement. See state/campaigns/ulam_anticode_conjecture/slices-4082.md. Experiment 104719.

Fix a position i and a set of letters A. Suppose F consists only of permutations taking i into A and J is any family of size at least (|A|+2m·m!)(n−1)!. For every P whose membership depends only on the relative order of some at most m letters, |F ∩ P| n! ≤ |J| |P|.
-/

set_option maxHeartbeats 1600000
open Finset UBound UChoice UGapSpin UShadow
set_option maxHeartbeats 1400000
open Finset UBound UChoice UGapSpin UShadow
namespace UShadow
variable {n t m : ℕ}

def starts (i : Fin n) (A : Pool n) : Fam n :=
  univ.filter fun w : Word n => w i ∈ A

lemma mem_starts {i : Fin n} {A : Pool n} {w : Word n} :
    w ∈ starts i A ↔ w i ∈ A := by simp [starts]

lemma scale (i : Fin n) : n * (n-1).factorial = n.factorial := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => simp [Nat.factorial_succ]

lemma heads (i : Fin n) (A : Pool n) :
    (starts i A).card = A.card * (n-1).factorial := by
  classical
  let count (x : Fin n) := (univ.filter fun w : Word n => w i = x).card
  have cap (x y : Fin n) : count x ≤ count y := by
    apply card_le_card_of_injOn (fun w : Word n => w.trans (Equiv.swap x y))
    · intro w hw
      exact mem_filter.mpr ⟨mem_univ _,by
        rw [Equiv.trans_apply,(mem_filter.mp hw).2,Equiv.swap_apply_left]⟩
    · intro a _ b _ e
      apply Equiv.ext
      intro j
      exact (Equiv.swap x y).injective (DFunLike.congr_fun e j)
  have eq (x : Fin n) : count x = count i := le_antisymm (cap _ _) (cap _ _)
  have split (U : Pool n) : (starts i U).card = U.card * count i := by
    have maps : Set.MapsTo (fun w : Word n => w i) ↑(starts i U) ↑U := fun _ h => mem_starts.mp h
    rw [card_eq_sum_card_fiberwise maps]
    have fiber (x) (hx : x ∈ U) : ((starts i U).filter fun w => w i = x).card = count i := by
      rw [← eq x]
      unfold count
      apply congrArg Finset.card
      ext w
      simp only [mem_filter,mem_starts,mem_univ,true_and]
      exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hx,h⟩⟩
    rw [sum_congr rfl fiber,sum_const,smul_eq_mul]
  have q := split univ
  rw [show starts i univ = univ by ext; simp [mem_starts],all_count,
    card_univ,Fintype.card_fin,← scale i] at q
  rw [split A, ← Nat.eq_of_mul_eq_mul_left (show 0 < n from Nat.zero_lt_of_lt i.isLt) q]

lemma min_block (C : Pool n) (cm : C.card ≤ m) (P : Fam n) (hp : P.Nonempty)
    (sat : ClosedOn C P) : n.factorial ≤ m.factorial * P.card := by
  obtain ⟨a,ha⟩ := hp
  have incl : cylinder a (univ \ C) ⊆ P := by
    intro b hb
    exact sat a ha b (by simpa using mem_cylinder.mp hb)
  have le := card_le_card incl
  rw [card_cylinder,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at le
  have cn : C.card ≤ n := by simpa using card_le_univ C
  exact (UFold.factor cn).symm.le.trans (Nat.mul_le_mul (Nat.factorial_le cm) le)

lemma head_bound (i : Fin n) (A C : Pool n) (P : Fam n) (sat : ClosedOn C P) :
    n * (starts i A ∩ P).card ≤ A.card * P.card + 2*C.card*n.factorial := by
  classical
  let B := starts i A ∩ P
  let V := B \ starts i C
  have vc : V.card * (univ \ C).card ≤ P.card * A.card := by
    let f (z : Word n × Fin n) : Word n × Fin n :=
      (z.1.trans (Equiv.swap (z.1 i) z.2), z.1 i)
    have left : Function.LeftInverse f f := by
      rintro ⟨w,x⟩
      simp only [f,Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_comm x (w i),
        Equiv.trans_assoc,Equiv.swap_swap,Equiv.trans_refl]
    rw [← card_product,← card_product]
    apply card_le_card_of_injOn f _ left.injective.injOn
    rintro ⟨w,x⟩ hz
    obtain ⟨hw,hx⟩ := mem_product.mp hz
    obtain ⟨hwb,hno⟩ := mem_sdiff.mp hw
    obtain ⟨ha,hp⟩ := mem_inter.mp hwb
    have wi : w i ∉ C := fun h => hno (mem_starts.mpr h)
    have xo := (mem_sdiff.mp hx).2
    change (w.trans (Equiv.swap (w i) x), w i) ∈ P ×ˢ A
    refine mem_product.mpr ⟨sat _ hp _ ?_,mem_starts.mp ha⟩
    intro y hy z hzy
    have fix (b) (hb : b ∈ C) : Equiv.swap (w i) x b = b :=
      Equiv.swap_apply_of_ne_of_ne (fun h => wi (h ▸ hb)) (fun h => xo (h ▸ hb))
    simp only [pos,Equiv.symm_trans_apply,Equiv.symm_swap,fix y hy,fix z hzy]
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,mul_comm P.card] at vc
  have hn : C.card ≤ n := by simpa using card_le_univ C
  have small : (B ∩ starts i C).card ≤ (starts i C).card := card_le_card inter_subset_right
  rw [heads] at small
  have cost : n * (B ∩ starts i C).card ≤ C.card * n.factorial := by
    exact (Nat.mul_le_mul_left n small).trans_eq (by rw [mul_left_comm,scale i])
  have vcost := Nat.mul_le_mul_right C.card (cap_all V)
  rw [mul_comm n.factorial] at vcost
  have join : V.card + (B ∩ starts i C).card = B.card := card_sdiff_add_card_inter _ _
  have cv : n * V.card = V.card * (n-C.card) + V.card * C.card := by
    rw [← mul_add, Nat.sub_add_cancel hn,mul_comm]
  change n * B.card ≤ _
  rw [← join, mul_add,cv,mul_assoc]
  omega
end UShadow

theorem ulam_head_projection {n m : ℕ} (i : Fin n) (A : Pool n) (F J : Fam n)
    (sub : F ⊆ starts i A)
    (room : (A.card + 2*m*m.factorial)*(n-1).factorial ≤ J.card) :
    Flat m F J := by
  intro C cm P sat
  by_cases hp : P.Nonempty
  · have base := head_bound i A C P sat
    have mcost : 2*C.card*n.factorial ≤ 2*m*m.factorial*P.card :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 cm) (min_block C cm P hp sat)).trans_eq (by ring)
    have cap := Nat.mul_le_mul_left n (card_le_card (inter_subset_inter sub (Subset.refl P)))
    have b : n * (F ∩ P).card ≤ (A.card + 2*m*m.factorial) * P.card := by
      rw [add_mul]
      omega
    calc
      _ = (n * (F ∩ P).card) * (n-1).factorial := by rw [← scale i]; ring
      _ ≤ ((A.card + 2*m*m.factorial) * P.card) * (n-1).factorial := Nat.mul_le_mul_right _ b
      _ = (A.card + 2*m*m.factorial) * (n-1).factorial * P.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ room
  · simp [not_nonempty_iff_eq_empty.mp hp]
