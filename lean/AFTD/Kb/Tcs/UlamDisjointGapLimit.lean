import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamExtremalReplacement
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamTranslatedReplacement
import AFTD.Kb.Tcs.UlamMarkKernel
import AFTD.Kb.Tcs.UlamUniformOrderGap
import AFTD.Kb.Tcs.UlamProjectLayoutLink
import AFTD.Kb.Tcs.UlamFoldPair
import AFTD.Kb.Tcs.UlamFullLayoutRigidity
import AFTD.Kb.Tcs.UlamSupportProjection
import AFTD.Kb.Tcs.UlamLayoutRigidity
import AFTD.Kb.Tcs.UlamPeelColors
import AFTD.Kb.Tcs.UlamFewHolesLayoutRate
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLayoutProgram

/-!
# ulam_disjoint_gap_limit

Topic: combinatorics   Node: eb341df3af1d

Provenance: helper lemma. IN-4082, OP-4544. arXiv:2403.02276 Conjecture 1, arXiv:2612.40620 Section 6. Extremal-generator approach using ulam_uniform_order_gap and ulam_extremal_replacement. See state/campaigns/ulam_anticode_conjecture/slices-4082.md. Experiment 104719.

Let 3 ≤ t ≤ n and let J be an anticode of diameter at most n−t. Suppose K is a uniform constant for the incompatible order gap at s anchors, valid across all alphabet sizes and required common lengths at least three. Then (2K+1)|J| ≤ K n!.
-/

set_option maxHeartbeats 1600000
open Finset UBound UChoice UGapSpin UShadow
namespace UShadow

def Uniform (s K : ℕ) : Prop :=
  ∀ {n t : ℕ}, 3 ≤ t → ∀ (C : Pool n), C.card = s →
    ∀ (p w : Word n), (¬ ∃ S ⊆ C, t ≤ S.card ∧ Same p w S) →
    ∀ A B : Fam n, (∀ a ∈ A, Same a p C) → (∀ b ∈ B, Same b w C) →
    (∀ a ∈ A, ∀ b ∈ B, t ≤ ulam_lcs n a b) →
    min A.card B.card ≤ K * (n.descFactorial (n-s) - (A.card+B.card))

end UShadow
open UShadow

theorem ulam_disjoint_gap_limit {n t s K : ℕ} (ht : 3 ≤ t) (tn : t ≤ n)
    (J : Fam n) (hj : Anti J (n-t)) (gap : Uniform s K) :
    J.card + K*(2*J.card) ≤ K*n.factorial := by
  classical
  let e : Fin n ↪ Fin (n+s) :=
    ⟨fun i => ⟨s+i.val,by omega⟩,by
      intro i j eq
      have ev : s+i.val = s+j.val := congrArg (fun k : Fin (n+s) => k.val) eq
      exact Fin.ext (Nat.add_left_cancel ev)⟩
  let C : Pool (n+s) := univ \ univ.image e
  have sc : C.card = s := by
    unfold C
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ e.injective]
    simp
  have out (i : Fin n) : e i ∉ C := fun h =>
    (mem_sdiff.mp h).2 (mem_image_of_mem e (mem_univ i))
  let F : Fam (n+s) := univ.filter fun w => UGapRestrict.proj e w ∈ J
  have memF (w) : w ∈ F ↔ UGapRestrict.proj e w ∈ J := by
    simp only [F,mem_filter,mem_univ,true_and]
  let L := (n+s).descFactorial (n+s-n)
  let N := (n+s).descFactorial (n+s-s)
  have lf : L * n.factorial = (n+s).factorial := by
    rw [mul_comm]
    exact UFold.factor (show n ≤ n+s by omega)
  have nf : N * s.factorial = (n+s).factorial := by
    rw [mul_comm]
    exact UFold.factor (show s ≤ n+s by omega)
  have lift : L * J.card ≤ F.card := by
    have sub : (univ \ F).image (UGapRestrict.proj e) ⊆ univ \ J := by
      intro y hy
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
      exact mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_sdiff.mp hw).2 ((memF w).mpr h)⟩
    have cap : (univ \ F).card ≤ L * (univ \ J).card :=
      (UChoice.project_cap e _).trans (Nat.mul_le_mul_left L (card_le_card sub))
    have total : (univ \ F).card + F.card = L * (univ \ J).card + L * J.card := by
      rw [← Nat.mul_add,card_sdiff_add_card_eq_card (subset_univ F),
        card_sdiff_add_card_eq_card (subset_univ J),all_count,all_count,lf]
    omega
  let A := fun q : Word (n+s) => F.filter (fun a => Same a q C)
  have inside (q) : ∀ a ∈ A q, Same a q C := fun _ h => (mem_filter.mp h).2
  have enough (q : Word (n+s)) : L * J.card ≤ (A q).card * s.factorial := by
    let D := cylinder q (univ \ C)
    have order (y) (hy : y ∈ D) : Same y q C := by
      have h := mem_cylinder.mp hy
      rwa [show univ \ (univ \ C) = C by ext; simp] at h
    have full : ULay.Full D C := by
      refine (UAllMarks.cover C rfl D ?_).2 (card_cylinder q (univ \ C)).ge
      intro x hx y hy keep
      exact Agree.fill (S:=C) keep ((order x hx).trans (order y hy).symm)
    have cover : F ⊆ (A q).biUnion (line C F) := by
      intro x hx
      obtain ⟨y,hy,keep⟩ := full x
      have eq : UGapRestrict.proj e x = UGapRestrict.proj e y := by
        refine UBound.fill _ _ ∅ ?_ (by simp)
        intro i _ j _
        rw [UGapRestrict.proj_lt,UGapRestrict.proj_lt,keep _ (out i),keep _ (out j)]
      have yf : y ∈ F := by
        rw [memF,← eq]
        exact (memF x).mp hx
      refine mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨yf,order y hy⟩,mem_line.mpr ⟨hx,?_⟩⟩
      exact Agree.symm (S:=C) keep
    refine lift.trans ((card_le_card cover).trans (card_biUnion_le.trans ?_))
    calc
      _ ≤ ∑ _a ∈ A q, C.card.factorial :=
        sum_le_sum fun a _ => UGapNeighbors.cap C F a
      _ = _ := by rw [sum_const,Nat.nsmul_eq_mul,sc]
  let p : Word (n+s) := 1
  let w : Word (n+s) := Fin.revPerm.trans p
  have bad : ¬ ∃ S ⊆ C, t ≤ S.card ∧ Same p w S := by
    rintro ⟨S,_,sz,co⟩
    exact (reverse_small p (show 2 ≤ t by omega)).not_ge
      (meet_iff.mp ⟨S,subset_univ _,sz,co⟩)
  have cross : ∀ a ∈ A p, ∀ b ∈ A w, t ≤ ulam_lcs (n+s) a b := by
    intro a ha b hb
    have h := hj _ ((memF a).mp (mem_filter.mp ha).1) _
      ((memF b).mp (mem_filter.mp hb).1)
    rw [Nat.sub_sub_self tn] at h
    exact h.trans (UGapRestrict.lift_lcs e a b)
  let m := min (A p).card (A w).card
  let z := (A p).card + (A w).card
  have bound : m ≤ K * (N-z) :=
    gap ht C sc p w bad (A p) (A w) (inside p) (inside w) cross
  have charge : m + K*(2*m) ≤ K*N := by
    by_cases le : z ≤ N
    · have small : 2*m ≤ z := by
        rw [two_mul]
        exact Nat.add_le_add (min_le_left _ _) (min_le_right _ _)
      calc
        _ ≤ K * (N-z) + K * z := Nat.add_le_add bound (Nat.mul_le_mul_left K small)
        _ = K*N := by rw [← Nat.mul_add,Nat.sub_add_cancel le]
    have zero : m = 0 := by
      rw [Nat.sub_eq_zero_of_le (le_of_not_ge le),Nat.mul_zero] at bound
      exact Nat.eq_zero_of_le_zero bound
    simp [zero]
  have lb : L * J.card ≤ m * s.factorial := by
    unfold m
    rcases le_total (A p).card (A w).card with h|h
    · rw [min_eq_left h]
      exact enough p
    rw [min_eq_right h]
    exact enough w
  have lp : 0 < L := Nat.descFactorial_pos.mpr (Nat.sub_le _ _)
  apply Nat.le_of_mul_le_mul_left _ lp
  calc
    _ = L*J.card + K*(2*(L*J.card)) := by ring
    _ ≤ m*s.factorial + K*(2*(m*s.factorial)) :=
      Nat.add_le_add lb (Nat.mul_le_mul_left K (Nat.mul_le_mul_left 2 lb))
    _ = (m+K*(2*m))*s.factorial := by ring
    _ ≤ (K*N)*s.factorial := Nat.mul_le_mul_right _ charge
    _ = K*(L*n.factorial) := by rw [mul_assoc,nf,lf]
    _ = L*(K*n.factorial) := by ring
