import AFTD.Prelude
import AFTD.Kb.Tcs.UlamLayoutOrderApproximation
import AFTD.Kb.Tcs.UlamSharedMarkCopies
import AFTD.Kb.Tcs.UlamDisjointLayoutOrders
import AFTD.Kb.Tcs.UlamCanonicalLayoutDensity
import AFTD.Kb.Tcs.UlamProjectLayoutLink
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamLayoutExpansionThin
import AFTD.Kb.Tcs.UlamTraceIsoperimetry
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamTraceBias

/-!
# ulam_layout_powers

Topic: combinatorics   Node: 15ac4cb1efb2

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/powers-3959.md

For fixed t≥39 and any natural r there exists a positive real C with the following property. At any t marks S on n letters, suppose A,B satisfy UGapOrbit.Forces S A B, so the linked neighbors of A lie in B. Let a,b be the densities of the two full lifts. Then a≤b and at some t marks T in an alphabet of size N there are sets X,Y satisfying UGapOrbit.Forces T X Y. The density of the lift of X is at least a^r−C(b−a) and the density of the lift of Y is at most a^r+C(b−a).
-/

set_option maxHeartbeats 900000
namespace UGapPower
open Finset UBound UGapRestrict UGapSpin UGapOrbit UVote UGapMass
open scoped Classical BigOperators
noncomputable section
variable {r n N d : ℕ} {S : Pool n} {T : Pool N}

def repeatSet (S : Pool n) (T : Pool N) (e : Fin r → Fin n ↪ Fin N) (A : Fam n) : Fam N :=
  (reps T).filter fun w => ∀ j, UGapRestrict.proj (e j) w ∈ up S A

lemma raised (e : Fin r → Fin n ↪ Fin N) (eq : ∀ j, S.image (e j) = T)
    {A B : Fam n} (f : UGapOrbit.Forces S A B) :
    UGapOrbit.Forces T (repeatSet S T e A) (repeatSet S T e B) := by
  refine ⟨filter_subset _ _,filter_subset _ _,?_⟩
  intro p h q hq edge
  refine mem_filter.mpr ⟨hq,fun j => UGapMass.mem_up.mpr (f.2.2 _
    (UGapMass.mem_up.mp ((mem_filter.mp h).2 j)) _ (UGapMass.mem _ _) ?_)⟩
  have link := ulam_project_layout_link (e j) S (p:=p) (q:=q) (by rwa [eq])
  intro a b pa qb
  exact link a b ((UGapMass.agree _ _).symm.trans pa) ((UGapMass.agree _ _).symm.trans qb)

lemma reads (e : Fin r → Fin n ↪ Fin N) (eq : ∀ j, S.image (e j) = T)
    (A : Fam n) (w : Word N) :
    w ∈ up T (repeatSet S T e A) ↔ ∀ j, UGapRestrict.proj (e j) w ∈ up S A := by
  rw [UGapMass.mem_up,repeatSet,mem_filter,and_iff_right (UGapMass.mem _ _)]
  refine forall_congr' fun j => ?_
  have h := UGapRestrict.agree (e j) S (a:=canon T w) (b:=w) (by rw [eq]; exact UGapMass.agree _ _)
  rw [UGapMass.mem_up,UGapMass.mem_up,UGapMass.same h]

lemma unit (A : Fam n) : 0 ≤ density A ∧ density A ≤ 1 := by
  rw [← UVote.average_mem]
  refine ⟨expect_nonneg (fun _ _ => UFans.mark_nn _),expect_le univ_nonempty fun v _ => ?_⟩
  unfold UFans.mark
  split <;> norm_num

lemma mean {α : Type} [Fintype α] (f g h : α → ℝ)
    (le : ∀ x, |f x - g x| ≤ h x) :
    |(𝔼 x, f x) - (𝔼 x, g x)| ≤ 𝔼 x, h x := by
  rw [← expect_sub_distrib,abs_le]
  constructor
  · rw [← expect_neg_distrib]
    exact expect_le_expect fun x _ => (abs_le.mp (le x)).1
  exact expect_le_expect fun x _ => (abs_le.mp (le x)).2

lemma points (P Q : Prop) : |UFans.mark P - UFans.mark Q| ≤ UFans.mark (¬ (P ↔ Q)) := by
  by_cases a : P <;> by_cases b : Q <;> norm_num [UFans.mark,a,b]

lemma first (i : Fin d ↪ Fin n) (A : Fam n) (H : Fam d) :
    |density A - density H| ≤ density (UGapOrbit.error i A H) := by
  rw [← UVote.average_mem A,← UGapBlocks.one i H,← UVote.average_mem]
  refine mean _ _ _ (fun w => ?_)
  rw [UGapOrbit.error_iff]
  exact points _ _

lemma pow_diff {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (r : ℕ) :
    |x^r-y^r| ≤ r*|x-y| := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ]
    calc
      _ = |(x^r-y^r)*x + y^r*(x-y)| := by congr 1; ring
      _ ≤ |(x^r-y^r)*x| + |y^r*(x-y)| := abs_add_le _ _
      _ ≤ |x^r-y^r| * 1 + 1*|x-y| := by
        rw [abs_mul,abs_mul,abs_of_nonneg hx.1,abs_of_nonneg (pow_nonneg hy.1 r)]
        exact add_le_add (mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (pow_le_one₀ hy.1 hy.2) (abs_nonneg _))
      _ ≤ _ := by linarith

lemma joint (i : Fin d ↪ Fin n) (e : Fin r → Fin n ↪ Fin N) (eq : ∀ j, S.image (e j) = T)
    (ds : ∀ j l, j ≠ l → ∀ x y, (i.trans (e j)) x ≠ (i.trans (e l)) y)
    (A : Fam n) (H : Fam d) :
    |density (up T (repeatSet S T e A)) - (density H)^r| ≤
      r * density (UGapOrbit.error i (up S A) H) := by
  let E := UGapOrbit.error i (up S A) H
  have bound : (𝔼 w : Word N, ∑ j, UFans.mark (UGapRestrict.proj (e j) w ∈ E)) =
       r * density E := by
    rw [expect_sum_comm]
    simp only [UGapBlocks.one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← UVote.average_mem,← ulam_disjoint_layout_orders (fun j => i.trans (e j)) ds H,← bound]
  refine mean _ _ _ (fun w => ?_)
  rw [reads e eq]
  refine (points _ _).trans ?_
  let R (j) := UFans.mark (UGapRestrict.proj (e j) w ∈ E)
  have nn (j) (_ : j ∈ univ) : 0 ≤ R j := UFans.mark_nn _
  by_cases id : ∀ j, UGapRestrict.proj (e j) w ∉ E
  · have iff : (∀ j, UGapRestrict.proj (e j) w ∈ up S A) ↔
        (∀ j, UGapRestrict.proj (i.trans (e j)) w ∈ H) := by
      refine forall_congr' fun j => ?_
      have := not_not.mp (mt UGapOrbit.error_iff.mpr (id j))
      rwa [UGapRestrict.twice] at this
    unfold UFans.mark
    rw [if_neg (show ¬ ¬ ((∀ j, UGapRestrict.proj (e j) w ∈ up S A) ↔
       ∀ j, UGapRestrict.proj (i.trans (e j)) w ∈ H) from not_not.mpr iff)]
    exact sum_nonneg nn
  obtain ⟨j,hj⟩ := not_forall.mp id
  have one : R j = 1 := by simp [R,UFans.mark,not_not.mp hj]
  refine le_trans (b:=R j) ?_ (single_le_sum nn (mem_univ j))
  rw [one]
  unfold UFans.mark
  split <;> norm_num

lemma many (i : Fin d ↪ Fin n) (e : Fin r → Fin n ↪ Fin N) (eq : ∀ j, S.image (e j) = T)
    (ds : ∀ j l, j ≠ l → ∀ x y, (i.trans (e j)) x ≠ (i.trans (e l)) y)
    (A : Fam n) (H : Fam d) :
    |density (up T (repeatSet S T e A)) - (density (up S A))^r| ≤
      2*r*density (UGapOrbit.error i (up S A) H) := by
  have a := joint i e eq ds A H
  have b := (pow_diff (unit (up S A)) (unit H) r).trans
    (mul_le_mul_of_nonneg_left (first i (up S A) H) (by positivity))
  rw [abs_sub_comm ((density (up S A))^r)] at b
  exact (abs_sub_le _ ((density H)^r) _).trans (by linarith)


lemma reverse_error (i : Fin d ↪ Fin n) (S : Pool n) (A : Fam n) (H : Fam d) :
    UGapOrbit.error i (up S (reps S \ A)) H =
    UGapOrbit.error i (up S A) (univ \ H) := by
  ext w
  simp only [UGapOrbit.error_iff,UGapMass.mem_up,mem_sdiff,mem_univ,UGapMass.mem,true_and]
  tauto

lemma complement (S : Pool n) (A : Fam n) :
    density (up S (reps S \ A)) = 1 - density (up S A) := by
  rw [← UVote.average_mem,← UVote.average_mem,← Fintype.expect_const (ι:=Word n) (1 : ℝ),
    ← expect_sub_distrib]
  refine expect_congr rfl fun w _ => ?_
  simp only [UGapMass.mem_up,mem_sdiff,UGapMass.mem,true_and]
  by_cases h : canon S w ∈ A <;> simp [UFans.mark,h]

end
end UGapPower
open Finset UBound UGapOrbit UGapPower UGapMass UVote
open scoped Classical

theorem ulam_layout_powers (t : ℕ) (ht : 39 ≤ t) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ S : Pool n, S.card = t →
      ∀ A B : Fam n, UGapOrbit.Forces S A B →
        let a := UVote.density (UGapMass.up S A)
        let b := UVote.density (UGapMass.up S B)
        a ≤ b ∧ ∃ (N : ℕ) (T : Pool N) (X Y : Fam N),
          T.card = t ∧ UGapOrbit.Forces T X Y ∧
          a^r - C*(b-a) ≤ UVote.density (UGapMass.up T X) ∧
          UVote.density (UGapMass.up T Y) ≤ a^r + C*(b-a) := by
  obtain ⟨C,cp,good⟩ := ulam_layout_order_approximation t ht
  refine ⟨2*r*C+r+1,by positivity,?_⟩
  intro n S st A B f a b
  obtain ⟨i,im,all⟩ := good n S st
  obtain ⟨le,H,h⟩ := all A B f
  obtain ⟨_,G,g⟩ := all _ _ (UGapOrbit.back f)
  rw [UGapPower.reverse_error,UGapPower.complement,UGapPower.complement,sub_sub_sub_cancel_left] at g
  obtain ⟨N,T,e,ts,eq,ds⟩ := ulam_shared_mark_copies S i im r
  refine ⟨le,N,T,UGapPower.repeatSet S T e A,UGapPower.repeatSet S T e B,ts.trans st,
    UGapPower.raised e eq f,?_⟩
  have lhs := (UGapPower.many i e eq ds A H).trans
    (mul_le_mul_of_nonneg_left h (by positivity))
  have rhs := (UGapPower.many i e eq ds B (univ \ G)).trans
    (mul_le_mul_of_nonneg_left g (by positivity))
  have comp := UGapPower.pow_diff (UGapPower.unit (up S B)) (UGapPower.unit (up S A)) r
  rw [abs_of_nonneg (sub_nonneg.mpr le)] at comp
  dsimp only [a,b]
  constructor
  · linarith only [(abs_le.mp lhs).1,le, mul_nonneg (Nat.cast_nonneg r) (sub_nonneg.mpr le)]
  linarith only [(abs_le.mp rhs).2,(abs_le.mp comp).2,le]
