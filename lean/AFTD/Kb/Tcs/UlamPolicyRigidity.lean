import AFTD.Prelude
import AFTD.Kb.Tcs.UlamEndRank
import AFTD.Kb.Tcs.UlamSaturatedAdjacency
import AFTD.Kb.Tcs.UlamGapRigidity
import AFTD.Kb.Tcs.UlamPeakPolicy
import AFTD.Kb.Tcs.UlamAdaptiveExtension
import AFTD.Kb.Tcs.UlamInsertionGame
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamThreeTwoOrders
import AFTD.Kb.Tcs.UlamLayoutRigidity
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# ulam_policy_rigidity

Topic: combinatorics   Node: 493e9b2c2e86

Provenance: original. Related work: OP-4544, IN-4040. arXiv:2403.02276 Conjecture 1 at common length three, arXiv:2612.40620 Section 6. Rank sums in ulam_three_anticode. Use the marked-gap count and rigidity criterion from IN-4026. For the four-list comparison and two endpoint tests see state/campaigns/ulam_three_anticode/rank-lists.md.

For n≥3 take a permutation family F satisfying Anti F (n−3), meaning any two members share an ordered triple. Let V : Fam n → Pool n → ℕ satisfy UGapMark.Policy 1 V. Fix distinct x and y. Suppose 2 times V (UPlayStep.openSide F x y) {x,y} is at least (n+1) descending n−2, where openSide is the subfamily in which x precedes y. If also |F| is at least n descending n−3, then there exist Q : Pool n and z : Word n satisfying both Q.card = n−3 and F = cylinder z Q.
-/

open UBound Finset UGapMark ULay UStar UBnd
namespace UPlayStep
open scoped Classical List
variable {n : ℕ}

def Bond (x y : Fin n) (P Q : Word n) (init : ℕ) : Prop :=
  ∀ S : Pool n, x ∈ S → y ∈ S → ∀ z : Fin n, z ∉ S →
    ∃ (d e : ℕ) (M : ℕ → ℕ), d ≤ S.card ∧ e ≤ S.card ∧
      (S.card = 2 → d = init) ∧
      Set.BijOn M (↑((range (S.card+1)).erase d)) (↑((range (S.card+1)).erase e)) ∧
      rk P S z ≠ d ∧ M (rk P S z) = rk Q S z ∧
      ∀ a b : Word n, Same a P S → Same b Q S →
        ((rk a S z ≠ d ∧ rk b S z = e) ∨
         (rk a S z = d ∧ rk b S z ≠ e) ∨
         (rk a S z ≠ d ∧ rk b S z = M (rk a S z))) →
          (insert z S).card ≤ UBound.dist a b (insert z S) + 2
end UPlayStep

open Finset

namespace UPlayStep

lemma force {m L d e r : ℕ} (m2 : 2 ≤ m) (hd : d ≤ m) (he : e ≤ m)
    (A B : ℕ → ℕ) (matchup : ℕ → ℕ)
    (bijection : Set.BijOn matchup (↑((range (m+1)).erase d)) (↑((range (m+1)).erase e)))
    (ha : ∀ i ≤ m, i ≠ d → A i + B e ≤ L)
    (hb : ∀ i ≤ m, i ≠ e → A d + B i ≤ L)
    (pair : ∀ i ≤ m, i ≠ d → A i + B (matchup i) ≤ L)
    (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m)
    (full : (m+2)*L ≤ ((∑ t ∈ range (m+1), A t) + A i) +
      ((∑ t ∈ range (m+1), B t) + B j))
    (base : m = 2 → ∃ k ≤ m, k ≠ d ∧ A i ≤ A k)
    (hr : r ≤ m) (rd : r ≠ d) : A r + B (matchup r) = L := by
  let X := (range (m+1)).erase d
  let Y := (range (m+1)).erase e
  let P (t : ℕ) := A t + B (matchup t)
  have dm : d ∈ range (m+1) := mem_range.mpr (Nat.lt_succ_of_le hd)
  have em : e ∈ range (m+1) := mem_range.mpr (Nat.lt_succ_of_le he)
  have size : X.card = m := by
    unfold X
    rw [card_erase_of_mem dm, card_range, Nat.add_sub_cancel]
  have reindex : (∑ t ∈ X, B (matchup t)) = ∑ t ∈ Y, B t :=
    sum_nbij matchup (fun _ ht => bijection.mapsTo ht) bijection.injOn bijection.surjOn
      (fun _ _ => rfl)
  have tally : (∑ t ∈ range (m+1), A t) + (∑ t ∈ range (m+1), B t) =
      (∑ t ∈ X, P t) + (A d + B e) := by
    unfold P
    rw [sum_add_distrib, reindex, ← sum_erase_add _ A dm, ← sum_erase_add _ B em]
    exact add_add_add_comm _ _ _ _
  rw [Nat.add_mul] at full
  -- Any excess on the two omitted entries costs that much on every matched pair.
  let z := A d + B e - L
  have cost (t : ℕ) (ht : t ∈ X) : P t + z ≤ L := by
    obtain ⟨td,tr⟩ := mem_erase.mp ht
    have tm := Nat.le_of_lt_succ (mem_range.mp tr)
    have hy : matchup t ∈ Y := bijection.mapsTo ht
    obtain ⟨te,ts⟩ := mem_erase.mp hy
    have h₁ := ha t tm td
    have h₂ := hb (matchup t) (Nat.le_of_lt_succ (mem_range.mp ts)) te
    have h₃ := pair t tm td
    unfold P z
    omega
  have budget := sum_le_sum cost
  simp only [sum_add_distrib, sum_const, size, Nat.nsmul_eq_mul] at budget
  have left : A i + B e ≤ L + z := by
    by_cases h : i = d
    · rw [h]
      unfold z
      omega
    exact (ha i hi h).trans (Nat.le_add_right _ _)
  have right : A d + B j ≤ L + z := by
    by_cases h : j = e
    · rw [h]
      unfold z
      omega
    exact (hb j hj h).trans (Nat.le_add_right _ _)
  have zero : z = 0 := by
    by_cases h : m = 2
    · obtain ⟨k,hk,kd,ik⟩ := base h
      have hl := ha k hk kd
      have twice : m * z = 2 * z := by rw [h]
      omega
    · have triple := Nat.mul_le_mul_right z (show 3 ≤ m by omega)
      omega
  have rx : r ∈ X := mem_erase.mpr ⟨rd, mem_range.mpr (Nat.lt_succ_of_le hr)⟩
  have cap (t : ℕ) (ht : t ∈ X) : P t ≤ L := by
    have := cost t ht
    omega
  refine le_antisymm (cap r rx) ?_
  by_contra! strict
  have drop : (∑ t ∈ X, P t) < ∑ _t ∈ X, L := sum_lt_sum cap ⟨r,rx,strict⟩
  rw [sum_const, size, Nat.nsmul_eq_mul] at drop
  omega

end UPlayStep

open Finset UBound UGapMark UStar ULay UBnd
namespace UPlayStep
open scoped Classical List
variable {n : ℕ} {V : Fam n → Pool n → ℕ} {x y : Fin n}
set_option maxHeartbeats 1200000

def Paid (V : Fam n → Pool n → ℕ) (F : Fam n) (S : Pool n) (z : Fin n) (i : ℕ) :=
  V F S ≤ (∑ r ∈ range (S.card+1), branches V F S z r) + branches V F S z i

private lemma branch_total (pol : Policy 1 V) (k : ℕ) {S : Pool n} {z : Fin n}
    (sz : (insert z S).card + k = n) {P Q : Word n}
    {F G : Fam n} (fp : ∀ f ∈ F, Same f P S) (gq : ∀ g ∈ G, Same g Q S)
    (co : ∀ f ∈ F, ∀ g ∈ G, 3 ≤ ulam_lcs n f g) (r s : ℕ)
    (opp : ∀ a b : Word n, Same a P S → Same b Q S → rk a S z = r → rk b S z = s →
      (insert z S).card ≤ UBound.dist a b (insert z S) + 2) :
    branches V F S z r + branches V G S z s ≤ (n+1).descFactorial k := by
  by_cases ha : (slice F S z r).Nonempty
  · obtain ⟨a,aa⟩ := ha
    by_cases hb : (slice G S z s).Nonempty
    · obtain ⟨b,bb⟩ := hb
      obtain ⟨fa,ra⟩ := mem_filter.mp aa
      obtain ⟨gb,rb⟩ := mem_filter.mp bb
      exact UGapMark.pair pol (r:=2) (by decide) k _ sz a b
        (opp a b (fp a fa) (gq b gb) ra rb) _ _
        (fun _ hf => fixed fp aa hf) (fun _ hg => fixed gq bb hg)
        (fun f hf g hg => co f (mem_filter.mp hf).1 g (mem_filter.mp hg).1)
    simp only [branches,not_nonempty_iff_eq_empty.mp hb,pol.2.1,add_zero]
    exact cap pol k _ sz a _ (fun _ hf => fixed fp aa hf)
  simp only [branches,not_nonempty_iff_eq_empty.mp ha,pol.2.1,zero_add]
  by_cases hb : (slice G S z s).Nonempty
  · obtain ⟨b,bb⟩ := hb
    exact cap pol k _ sz b _ (fun _ hg => fixed gq bb hg)
  rw [not_nonempty_iff_eq_empty.mp hb,pol.2.1]
  exact Nat.zero_le _

private lemma same_after {F : Fam n} {S : Pool n} {z : Fin n} {P : Word n}
    (fp : ∀ f ∈ F, Same f P S) : ∀ f ∈ slice F S z (rk P S z), Same f P (insert z S) := by
  intro f hf
  have h : ∀ a ∈ insert P F, Same a P S := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact Same.refl _ _
    exact fp _ ha
  have hp : P ∈ slice (insert P F) S z (rk P S z) :=
    mem_filter.mpr ⟨mem_insert_self _ _,rfl⟩
  exact fixed h hp (mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp hf).1,(mem_filter.mp hf).2⟩)

private lemma terminal_eq {P f : Word n} (h : Same f P univ) : f = P := by
  have he : f ∈ cylinder P ∅ := mem_cylinder.mpr (by simpa using h)
  have hp : P ∈ cylinder P ∅ := mem_cylinder.mpr (Same.refl P _)
  exact card_le_one.mp (by simp [card_cylinder] : (cylinder P ∅).card ≤ 1) f he P hp

lemma descend (pol : Policy 1 V) {P Q : Word n} {init : ℕ} (rule : Bond x y P Q init)
    (k : ℕ) (S : Pool n) (sz : S.card + k = n) (xs : x ∈ S) (ys : y ∈ S) (m2 : 2 ≤ S.card)
    (F G : Fam n) (fp : ∀ f ∈ F, Same f P S) (gq : ∀ g ∈ G, Same g Q S)
    (co : ∀ f ∈ F, ∀ g ∈ G, 3 ≤ ulam_lcs n f g)
    (sat : (n+1).descFactorial k ≤ V F S + V G S)
    (start : S.card = 2 → ∃ z ∉ S, ∃ i ≤ S.card, ∃ j ≤ S.card,
      Paid V F S z i ∧ Paid V G S z j ∧ i ≠ init) :
    P ∈ F ∨ Q ∈ G := by
  induction k generalizing S F G with
  | zero =>
    have allS : S = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin]; omega)
    subst S
    by_cases ha : F.Nonempty
    · obtain ⟨f,hf⟩ := ha
      exact .inl ((terminal_eq (fp f hf)) ▸ hf)
    by_cases hb : G.Nonempty
    · obtain ⟨g,hg⟩ := hb
      exact .inr ((terminal_eq (gq g hg)) ▸ hg)
    rw [not_nonempty_iff_eq_empty.mp ha,not_nonempty_iff_eq_empty.mp hb,pol.2.1,
      Nat.descFactorial_zero] at sat
    omega
  | succ k ih =>
    obtain ⟨z,hz,i,hi,j,hj,fi,gj,first⟩ :
        ∃ z ∉ S, ∃ i ≤ S.card, ∃ j ≤ S.card, Paid V F S z i ∧ Paid V G S z j ∧
          (S.card = 2 → i ≠ init) := by
      by_cases e : S.card = 2
      · obtain ⟨z,hz,i,hi,j,hj,fi,gj,ini⟩ := start e
        exact ⟨z,hz,i,hi,j,hj,fi,gj,fun _ => ini⟩
      obtain ⟨z,hz,l⟩ := pol.2.2 S (by omega)
      obtain ⟨i,hi,fi⟩ := l F
      obtain ⟨j,hj,gj⟩ := l G
      exact ⟨z,hz,i,by omega,j,by omega,by simpa [Paid] using fi,by simpa [Paid] using gj,
        fun h => (e h).elim⟩
    obtain ⟨d,e,M,hd,he,base,bij,ok,toQ,opp⟩ := rule S xs ys z hz
    have sz' : (insert z S).card = S.card + 1 := card_insert_of_notMem hz
    have next : (insert z S).card + k = n := by omega
    rw [Nat.descFactorial_succ,show n+1-k = S.card+2 by omega] at sat
    have equ := force m2 hd he (branches V F S z) (branches V G S z) M bij
      (fun a _ ad => branch_total pol k next fp gq co a e fun f g h l fa ge =>
        opp f g h l (.inl ⟨fa.trans_ne ad,ge⟩))
      (fun b _ be => branch_total pol k next fp gq co d b fun f g h l fd gb =>
        opp f g h l (.inr (.inl ⟨fd,gb.trans_ne be⟩)))
      (fun a _ ad => branch_total pol k next fp gq co a (M a) fun f g h l fa gm =>
        opp f g h l (.inr (.inr ⟨fa.trans_ne ad,by rw [fa,gm]⟩)))
      i j hi hj (sat.trans (Nat.add_le_add fi gj))
      (fun h => ⟨i,hi,by rw [base h]; exact first h,le_rfl⟩)
      (UPacket.rk_bound P S z) ok
    rw [toQ] at equ
    have h := ih (insert z S) next (mem_insert_of_mem xs) (mem_insert_of_mem ys)
      (by omega) _ _ (same_after fp) (same_after gq)
      (fun f hf g hg => co f (mem_filter.mp hf).1 g (mem_filter.mp hg).1) equ.ge
      (fun eq => by omega)
    exact h.imp (fun hp => (mem_filter.mp hp).1) (fun hq => (mem_filter.mp hq).1)
end UPlayStep

open UBound Finset UGapMark ULay UStar UBnd
namespace UPlayStep
open scoped Classical List
variable {n : ℕ}

private def edgeOpp (a b : Word n) (A : Pool n) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, pos a i < pos a j ↔ pos b j < pos b i

private lemma edgeSum {a b : Word n} {A : Pool n} {z : Fin n}
    (za : z ∉ A) (h : edgeOpp a b (insert z A)) :
    rk a A z + rk b A z = A.card := by
  have eq : (A.filter fun i => pos b i < pos b z) =
      A.filter fun i => ¬ pos a i < pos a z := by
    apply filter_congr
    intro i hi
    have ne : pos a i ≠ pos a z := fun e => za (pos_inj a e ▸ hi)
    have rel := h z (mem_insert_self _ _) i (mem_insert_of_mem hi)
    omega
  unfold rk
  rw [eq]
  exact card_filter_add_card_filter_not (s:=A) (fun i => pos a i < pos a z)

-- Reverse the second order before using the one-letter rank extension lemma.
private lemma edgeAdd {a b : Word n} {A : Pool n} {z : Fin n}
    (za : z ∉ A) (h : edgeOpp a b A) (s : rk a A z + rk b A z = A.card) :
    edgeOpp a b (insert z A) := by
  let q : Word n := Fin.revPerm.trans b
  have rev (i j : Fin n) : pos q i < pos q j ↔ pos b j < pos b i := by
    change (b.symm i).rev < (b.symm j).rev ↔ b.symm j < b.symm i
    exact Fin.rev_lt_rev
  have eq : rk a A z = rk q A z := by
    have ss := edgeSum (a:=q) (b:=b) za (fun i _ j _ => rev i j)
    omega
  have old : Same a q A := fun i hi j hj => (h i hi j hj).trans (rev i j).symm
  have ext : Same a q (insert z A) := by
    refine fillRank a q (insert z A) {z} (old.mono ?_) ?_
    · intro i hi
      obtain ⟨hi,hz⟩ := mem_sdiff.mp hi
      exact (mem_insert.mp hi).resolve_left (fun e => hz (mem_singleton.mpr e))
    · intro i hi
      have iz := mem_singleton.mp (mem_inter.mp hi).2
      subst i
      simpa [rk,filter_insert] using eq
  exact fun i hi j hj => (ext i hi j hj).trans (rev i j)

private lemma edgeCover {a b : Word n} {S A B : Pool n}
    (cov : S ⊆ A ∪ B) (ha : edgeOpp a b A) (hb : edgeOpp a b B) :
    S.card ≤ UBound.dist a b S + 2 := by
  obtain ⟨D,ds,sz,agree⟩ := deletion a b S
  have one (V : Pool n) (h : edgeOpp a b V) : ((S \ D) ∩ V).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨ip,iv⟩ := mem_inter.mp hi
    obtain ⟨jp,jv⟩ := mem_inter.mp hj
    have ord := agree i ip j jp
    have opp := h i iv j jv
    exact pos_inj b (by omega)
  have sub : S \ D ⊆ ((S \ D) ∩ A) ∪ ((S \ D) ∩ B) := by
    intro i hi
    rcases mem_union.mp (cov (mem_sdiff.mp hi).1) with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨hi,h⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hi,h⟩)
  have small := ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add (one A ha) (one B hb))
  rw [card_sdiff_of_subset ds] at small
  omega

private lemma edgeBroken {a b : Word n} {A : Pool n} {t z : Fin n}
    (zt : z ≠ t) (h : edgeOpp a b A)
    (bad : ¬ (pos a t < pos a z ↔ pos b t < pos b z)) :
    (insert z (insert t A)).card ≤ UBound.dist a b (insert z (insert t A)) + 2 := by
  refine edgeCover (B:={t,z}) ?_ h ?_
  · intro i hi
    simp only [mem_insert,mem_union,mem_singleton] at hi ⊢
    tauto
  intro i hi j hj
  have ne₁ : pos a z ≠ pos a t := fun e => zt (pos_inj a e)
  have ne₂ : pos b z ≠ pos b t := fun e => zt (pos_inj b e)
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> omega

-- The parameter c counts the endpoint when it precedes all ordinary labels.
private lemma edgeRank {A : Pool n} {t z : Fin n} (a : Word n) {c d : ℕ}
    (ta : t ∉ A) (cd : (c = 1 ∧ d = 0) ∨ (c = 0 ∧ d = A.card+1))
    (edge : ∀ i ∈ A, pos a t < pos a i ↔ c = 1) :
    (rk a (insert t A) z ≠ d ↔ (pos a t < pos a z ↔ c = 1)) ∧
    (rk a (insert t A) z ≠ d → rk a (insert t A) z = rk a A z + c) := by
  have plus : rk a (insert t A) z = rk a A z + if pos a t < pos a z then 1 else 0 := by
    unfold rk
    have out : t ∉ A.filter (fun i => pos a i < pos a z) := fun ht => ta (mem_filter.mp ht).1
    by_cases h : pos a t < pos a z
    · simp only [filter_insert, if_pos h, card_insert_of_notMem out]
    · simp only [filter_insert, if_neg h, add_zero]
  by_cases h : pos a t < pos a z
  · rw [if_pos h] at plus
    rcases cd with h1 | h0
    · omega
    have eq : rk a A z = A.card := by
      unfold rk
      rw [filter_true_of_mem]
      intro i hi
      have ih := edge i hi
      omega
    omega
  rw [if_neg h] at plus
  rcases cd with h1 | h0
  · have eq : rk a A z = 0 := by
      unfold rk
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨ia,iz⟩ := mem_filter.mp hi
      exact h (((edge i ia).mpr h1.1).trans iz)
    omega
  have sz := UPacket.rk_bound a A z
  omega

private lemma edgeMatchBij {c d m : ℕ}
    (cd : (c = 1 ∧ d = 0) ∨ (c = 0 ∧ d = m+1)) :
    Set.BijOn (fun i => m+c+c-i) (↑((range (m+1+1)).erase d))
      (↑((range (m+1+1)).erase d)) := by
  let L := (range (m+1+1)).erase d
  let M (i : ℕ) := m+c+c-i
  have inv (i : ℕ) (hi : i ∈ L) : M i ∈ L ∧ M (M i) = i := by
    simp only [L,M,mem_erase,mem_range] at hi ⊢
    rcases cd with h | h <;> omega
  refine ⟨fun i hi => (inv i hi).1,?_,?_⟩
  · intro i hi j hj eq
    exact ((inv i hi).2.symm.trans (congrArg M eq)).trans (inv j hj).2
  intro i hi
  exact ⟨M i,(inv i hi).1,(inv i hi).2⟩

set_option maxHeartbeats 1000000 in
private lemma edgeBond {x y t : Fin n} {P Q : Word n} {init c : ℕ}
    (te : t = x ∨ t = y) (ci : (c = 1 ∧ init = 0) ∨ (c = 0 ∧ init = 2))
    (left : ∀ i, i ≠ t → (pos P t < pos P i ↔ c = 1))
    (right : ∀ i, i ≠ t → (pos Q t < pos Q i ↔ c = 1))
    (rev : ∀ i, i ≠ t → ∀ j, j ≠ t → (pos P i < pos P j ↔ pos Q j < pos Q i)) :
    Bond x y P Q init := by
  intro S xs ys z zs
  have ts : t ∈ S := by rcases te with rfl | rfl <;> assumption
  have zt : z ≠ t := fun e => zs (e.symm ▸ ts)
  let A := S.erase t
  have ta : t ∉ A := notMem_erase _ _
  have sub : A ⊆ S := erase_subset _ _
  have za : z ∉ A := fun h => zs (sub h)
  have re : insert t A = S := insert_erase ts
  have sz : A.card + 1 = S.card := (card_insert_of_notMem ta).symm.trans (congrArg card re)
  have other (i) (hi : i ∈ A) : i ≠ t := (mem_erase.mp hi).1
  let d := if c = 1 then 0 else S.card
  let M (i : ℕ) := A.card + c + c - i
  have cd : (c = 1 ∧ d = 0) ∨ (c = 0 ∧ d = A.card+1) := by
    dsimp [d]
    split <;> omega
  have bound : d ≤ S.card := by omega
  have ends (a : Word n) (edge : ∀ i ∈ A, pos a t < pos a i ↔ c = 1) :
      (rk a S z ≠ d ↔ (pos a t < pos a z ↔ c = 1)) ∧
      (rk a S z ≠ d → rk a S z = rk a A z + c) := by
    rw [← re]
    exact edgeRank (z:=z) a ta cd edge
  have ep := ends P (fun i hi => left i (other i hi))
  have eq := ends Q (fun i hi => right i (other i hi))
  have vp := ep.1.mpr (left z zt)
  have vq := eq.1.mpr (right z zt)
  refine ⟨d,d,M,bound,bound,by omega,?_,vp,?_,?_⟩
  · rw [← sz]
    exact edgeMatchBij cd
  · have out (i) (hi : i ∈ insert z A) : i ≠ t := by
      rcases mem_insert.mp hi with rfl | hi
      · exact zt
      exact other _ hi
    have rs := edgeSum (a:=P) (b:=Q) za (fun i hi j hj => rev i (out i hi) j (out j hj))
    have p := ep.2 vp
    have q := eq.2 vq
    dsimp [M]
    omega
  intro a b ha hb matchCase
  have oa := ends a (fun i hi => (ha t ts i (sub hi)).trans (left i (other i hi)))
  have ob := ends b (fun i hi => (hb t ts i (sub hi)).trans (right i (other i hi)))
  have old : edgeOpp a b A := by
    intro i hi j hj
    exact (ha i (sub hi) j (sub hj)).trans
      ((rev i (other i hi) j (other j hj)).trans (hb j (sub hj) i (sub hi)).symm)
  have broken (diff : ¬ (rk a S z ≠ d ↔ rk b S z ≠ d)) :
      (insert z S).card ≤ UBound.dist a b (insert z S) + 2 := by
    rw [← re]
    apply edgeBroken zt old
    intro h
    apply diff
    exact oa.1.trans ((iff_congr h Iff.rfl).trans ob.1.symm)
  rcases matchCase with ⟨va,db⟩ | ⟨da,vb⟩ | ⟨va,mb⟩
  · exact broken (fun h => (h.mp va) db)
  · exact broken (fun h => (h.mpr vb) da)
  dsimp [M] at mb
  have limit := UPacket.rk_bound a S z
  have vb : rk b S z ≠ d := by rcases cd with h | h <;> omega
  have rs : rk a A z + rk b A z = A.card := by
    have pa := oa.2 va
    have pb := ob.2 vb
    rcases cd with h | h <;> omega
  rw [← re]
  refine edgeCover (B:={t}) ?_ (edgeAdd za old rs) ?_
  · intro i hi
    simp only [mem_insert,mem_union,mem_singleton] at hi ⊢
    rcases hi with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  intro i hi j hj
  rw [mem_singleton.mp hi,mem_singleton.mp hj]
  simp

private lemma edgeOrdered (w : Word n) :
    (line w).Pairwise (fun i j => pos w i < pos w j) := by
  rw [line, ← List.ofFn_eq_map, List.pairwise_ofFn]
  intro i j lt
  simpa only [pos, Equiv.symm_apply_apply] using (Fin.lt_def.mp lt)

private lemma edgeLines {U : Row n} {t : Fin n} {P Q : Word n}
    (all : ∀ i, i ≠ t → i ∈ U)
    (p : U.Pairwise (fun i j => pos P i < pos P j))
    (q : U.reverse.Pairwise (fun i j => pos Q i < pos Q j)) :
    ∀ i, i ≠ t → ∀ j, j ≠ t → (pos P i < pos P j ↔ pos Q j < pos Q i) := by
  intro i it j jt
  have r := List.pairwise_reverse.mp q
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp (all i it)
  obtain ⟨l,rfl⟩ := List.mem_iff_get.mp (all j jt)
  rcases lt_trichotomy k l with h | h | h
  · exact iff_of_true (p.rel_get_of_lt h) (r.rel_get_of_lt h)
  · subst l
    simp
  exact iff_of_false (lt_asymm (p.rel_get_of_lt h)) (lt_asymm (r.rel_get_of_lt h))

lemma end_first {x y : Fin n} {P Q : Word n} {U : Row n} (xy : x ≠ y)
    (p : line P = x :: U) (q : line Q = x :: U.reverse) : Bond x y P Q 0 := by
  clear xy
  have head (a : Word n) (V : Row n) (e : line a = x :: V) :
      (∀ i, i ≠ x → i ∈ V) ∧ (∀ i, i ≠ x → (pos a x < pos a i ↔ (1:ℕ) = 1)) ∧
      V.Pairwise (fun i j => pos a i < pos a j) := by
    have all (i) (ix : i ≠ x) : i ∈ V := by
      have ai := (line_perm a).symm.subset (List.mem_finRange i)
      rw [e, List.mem_cons] at ai
      exact ai.resolve_left ix
    have h := edgeOrdered a
    rw [e] at h
    obtain ⟨lt,ord⟩ := List.pairwise_cons.mp h
    exact ⟨all,fun i ix => iff_of_true (lt i (all i ix)) rfl,ord⟩
  obtain ⟨all,lp,pp⟩ := head P U p
  obtain ⟨_,lq,qq⟩ := head Q U.reverse q
  exact edgeBond (t:=x) (c:=1) (Or.inl rfl) (Or.inl ⟨rfl,rfl⟩) lp lq
    (edgeLines (P:=P) (Q:=Q) all pp qq)

lemma end_last {x y : Fin n} {P Q : Word n} {U : Row n} (xy : x ≠ y)
    (p : line P = U ++ [y]) (q : line Q = U.reverse ++ [y]) : Bond x y P Q 2 := by
  clear xy
  have tail (a : Word n) (V : Row n) (e : line a = V ++ [y]) :
      (∀ i, i ≠ y → i ∈ V) ∧ (∀ i, i ≠ y → (pos a y < pos a i ↔ (0:ℕ) = 1)) ∧
      V.Pairwise (fun i j => pos a i < pos a j) := by
    have all (i) (iy : i ≠ y) : i ∈ V := by
      have ai := (line_perm a).symm.subset (List.mem_finRange i)
      rw [e, List.mem_append,List.mem_singleton] at ai
      exact ai.resolve_right iy
    have h := edgeOrdered a
    rw [e] at h
    obtain ⟨ord,_,lt⟩ := List.pairwise_append.mp h
    exact ⟨all,fun i iy => iff_of_false (lt_asymm (lt i (all i iy) y (by simp))) (by omega),ord⟩
  obtain ⟨all,lp,pp⟩ := tail P U p
  obtain ⟨_,lq,qq⟩ := tail Q U.reverse q
  exact edgeBond (t:=y) (c:=0) (Or.inr rfl) (Or.inr ⟨rfl,rfl⟩) lp lq
    (edgeLines (P:=P) (Q:=Q) all pp qq)

end UPlayStep

open UBound Finset UGapMark ULay UStar UBnd
namespace UPlayStep
open scoped Classical List
variable {n : ℕ}

private lemma adj_line_order (P : Word n) :
    (line P).Pairwise (fun i j => pos P i < pos P j) := by
  rw [line, ← List.ofFn_eq_map, List.pairwise_ofFn]
  intro i j lt
  simpa only [pos, Equiv.symm_apply_apply] using (Fin.lt_def.mp lt)

-- Deleting either endpoint leaves opposite orders.
private def AdjOpp (P Q : Word n) (x : Fin n) : Prop :=
  ∀ i j, i ≠ x → j ≠ x → i ≠ j → (pos P i < pos P j ↔ ¬ pos Q i < pos Q j)

private lemma adj_opposite {x : Fin n} {P Q : Word n} {U : Row n}
    (l : U <+ line P) (r : U.reverse <+ line Q)
    (cov : ∀ i, i ≠ x → i ∈ U) : AdjOpp P Q x := by
  have pa := (adj_line_order P).sublist l
  have pb := List.pairwise_reverse.mp ((adj_line_order Q).sublist r)
  intro i j ix jx ij
  obtain ⟨u, rfl⟩ := List.mem_iff_get.mp (cov i ix)
  obtain ⟨v, rfl⟩ := List.mem_iff_get.mp (cov j jx)
  rcases lt_trichotomy u v with h | h | h
  · exact iff_of_true (pa.rel_get_of_lt h) (not_lt_of_ge (pb.rel_get_of_lt h).le)
  · exact (ij (congrArg U.get h)).elim
  · exact iff_of_false (not_lt_of_ge (pa.rel_get_of_lt h).le)
      (not_not_intro (pb.rel_get_of_lt h))

private lemma adj_opposites {x y : Fin n} {P Q : Word n} {A C : Row n}
    (p : line P = row x y A [] C) (q : line Q = row x y C.reverse [] A.reverse) :
    AdjOpp P Q x ∧ AdjOpp P Q y := by
  have all (i : Fin n) : i ∈ A ∨ i = x ∨ i = y ∨ i ∈ C := by
    have h : i ∈ line P := (line_perm _).symm.subset (List.mem_finRange _)
    simpa only [p, row, List.append_assoc, List.cons_append, List.nil_append,
      List.mem_append, List.mem_cons] using h
  constructor
  · refine adj_opposite (U := A ++ (y :: C)) ?_ ?_ ?_
    · simpa only [p, row, List.append_assoc, List.cons_append, List.nil_append] using
        (List.sublist_cons_self x (y :: C)).append_left A
    · simpa only [q, row, List.reverse_append, List.reverse_cons, List.append_assoc,
        List.cons_append, List.nil_append] using
        (List.sublist_cons_self x (y :: A.reverse)).append_left C.reverse
    · intro i h
      simpa only [List.mem_append, List.mem_cons, h, false_or] using all i
  · refine adj_opposite (U := A ++ (x :: C)) ?_ ?_ ?_
    · simpa only [p, row, List.append_assoc, List.cons_append, List.nil_append] using
        (List.Sublist.cons_cons x (List.sublist_cons_self y C)).append_left A
    · simpa only [q, row, List.reverse_append, List.reverse_cons, List.append_assoc,
        List.cons_append, List.nil_append] using
        (List.Sublist.cons_cons x (List.sublist_cons_self y A.reverse)).append_left C.reverse
    · intro i h
      simpa only [List.mem_append, List.mem_cons, h, false_or] using all i

private lemma adj_sides {x y : Fin n} {P : Word n} {A C : Row n}
    (p : line P = row x y A [] C) :
    pos P x < pos P y ∧ ∀ t, t ≠ x → t ≠ y → pos P t < pos P x ∨ pos P y < pos P t := by
  have pw := adj_line_order P
  simp only [p, row, List.append_assoc, List.cons_append, List.nil_append] at pw
  have g := List.pairwise_append.mp pw
  have h := List.pairwise_cons.mp g.2.1
  refine ⟨h.1 y (by simp), ?_⟩
  intro t tx ty
  have mem : t ∈ line P := (line_perm _).symm.subset (List.mem_finRange _)
  simp only [p, row, List.append_assoc, List.cons_append, List.nil_append,
    List.mem_append, List.mem_cons, tx, ty, false_or] at mem
  exact mem.imp (fun a => g.2.2 t a x (by simp)) (fun c => (List.pairwise_cons.mp h.2).1 t c)

private lemma adj_consecutive {S : Pool n} {x y : Fin n} {P : Word n} {A C : Row n}
    (xs : x ∈ S) (p : line P = row x y A [] C) : rk P S x + 1 = rk P S y := by
  obtain ⟨lt, sides⟩ := adj_sides p
  have ne : x ∉ S.filter (fun t => pos P t < pos P x) := by simp
  have eq : insert x (S.filter fun t => pos P t < pos P x) =
      S.filter fun t => pos P t < pos P y := by
    ext t
    by_cases tx : t = x
    · subst t
      simp [xs, lt]
    have same : pos P t < pos P y ↔ pos P t < pos P x := by
      by_cases ty : t = y
      · subst t
        omega
      rcases sides t tx ty with h | h <;> omega
    simp only [mem_insert, mem_filter, tx, false_or, same]
  exact (card_insert_of_notMem ne).symm.trans (congrArg Finset.card eq)

-- At y the two predecessor sets cover everything except y and overlap only at x.
private lemma adj_central_sum {S : Pool n} {x y : Fin n} {P Q : Word n}
    (xs : x ∈ S) (ys : y ∈ S) (xy : x ≠ y) (left : pos P x < pos P y)
    (right : pos Q x < pos Q y) (ox : AdjOpp P Q x) :
    rk P S y + rk Q S y = S.card := by
  let L := S.filter fun t => pos P t < pos P y
  let R := S.filter fun t => pos Q t < pos Q y
  have un : L ∪ R = S.erase y := by
    ext i
    by_cases ix : i = x
    · subst i
      simp [L, R, xs, xy, left]
    by_cases iy : i = y
    · subst i
      simp [L, R]
    simp only [L, R, mem_union, mem_filter, mem_erase, ox i y ix xy.symm iy]
    tauto
  have inter : L ∩ R = {x} := by
    ext i
    by_cases ix : i = x
    · subst i
      simp [L, R, xs, left, right]
    by_cases iy : i = y
    · subst i
      simp [L, R, ix]
    simp only [L, R, mem_inter, mem_filter, mem_singleton, ox i y ix xy.symm iy]
    tauto
  change L.card + R.card = S.card
  rw [← card_union_add_card_inter, un, inter, card_singleton, card_erase_add_one ys]

private lemma adj_outer_sum {S : Pool n} {x y z : Fin n} {P Q : Word n}
    (xs : x ∈ S) (ys : y ∈ S) (zs : z ∉ S) (xy : x ≠ y)
    (ox : AdjOpp P Q x) (oy : AdjOpp P Q y) :
    rk P S z + rk Q S z = S.card := by
  have zx : z ≠ x := fun eq => zs (eq.symm ▸ xs)
  have zy : z ≠ y := fun eq => zs (eq.symm ▸ ys)
  have f : (S.filter fun i => pos P i < pos P z) =
      S.filter fun i => ¬ pos Q i < pos Q z := by
    apply filter_congr
    intro i hi
    have iz : i ≠ z := fun eq => zs (eq ▸ hi)
    by_cases ix : i = x
    · subst i
      exact oy x z xy zy iz
    exact ox i z ix zx iz
  unfold rk
  rw [f, add_comm, card_filter_add_card_filter_not]

private lemma adj_reflect {k d e : ℕ} (h : d + e = k) :
    Set.BijOn (fun i => k - i) (↑((range (k+1)).erase d)) (↑((range (k+1)).erase e)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    simp only [mem_coe, mem_erase, mem_range] at hi ⊢
    omega
  · intro i hi j hj eq
    simp only [mem_coe, mem_erase, mem_range] at hi hj
    change k - i = k - j at eq
    omega
  · intro i hi
    simp only [mem_coe, mem_erase, mem_range] at hi
    refine ⟨k-i, ?_, by change k - (k - i) = i; omega⟩
    simp only [mem_coe, mem_erase, mem_range]
    omega

-- Any common triple after insertion must use the new letter and both endpoints.
private lemma adj_triple {S : Pool n} {x y z : Fin n} {P Q a b : Word n}
    (ox : AdjOpp P Q x) (oy : AdjOpp P Q y) (ap : Same a P S) (bq : Same b Q S)
    (large : UBound.dist a b (insert z S) + 2 < (insert z S).card) :
    (pos a x < pos a z ↔ pos b x < pos b z) ∧ (pos a y < pos a z ↔ pos b y < pos b z) := by
  obtain ⟨D, sub, size, agree⟩ := deletion a b (insert z S)
  let T := insert z S \ D
  have big : 2 < T.card := by
    have eq := card_sdiff_add_card_eq_card sub
    dsimp [T]
    omega
  have tiny {t : Fin n} (opp : AdjOpp P Q t) : ((T.erase z).erase t).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨it, hi⟩ := mem_erase.mp hi
    obtain ⟨jt, hj⟩ := mem_erase.mp hj
    obtain ⟨iz, hi⟩ := mem_erase.mp hi
    obtain ⟨jz, hj⟩ := mem_erase.mp hj
    have si : i ∈ S := (mem_insert.mp (mem_sdiff.mp hi).1).resolve_left iz
    have sj : j ∈ S := (mem_insert.mp (mem_sdiff.mp hj).1).resolve_left jz
    by_contra ij
    have eq := (ap i si j sj).symm.trans ((agree i hi j hj).trans (bq i si j sj))
    have contra := eq.symm.trans (opp i j it jt ij)
    exact iff_not_self contra
  have small {t : Fin n} (opp : AdjOpp P Q t) : (T.erase z).card ≤ 2 ∧ t ∈ T := by
    have bound := tiny opp
    have lb : T.card - 1 ≤ (T.erase z).card := pred_card_le_card_erase
    rw [card_erase_eq_ite] at bound
    split at bound
    · rename_i h
      exact ⟨by omega, (mem_erase.mp h).2⟩
    · omega
  obtain ⟨two, xt⟩ := small ox
  have yt := (small oy).2
  have zt : z ∈ T := by
    by_contra h
    rw [erase_eq_of_notMem h] at two
    omega
  exact ⟨agree x xt z zt, agree y yt z zt⟩

private lemma adj_threshold {S : Pool n} {x z : Fin n} {a P : Word n}
    (xs : x ∈ S) (ap : Same a P S) :
    pos a x < pos a z ↔ rk P S x < rk a S z := by
  have eq : rk a S x = rk P S x := by
    unfold rk
    apply congrArg Finset.card
    exact filter_congr fun i hi => ap i hi x xs
  rw [← eq]
  exact ⟨UPacket.rk_strict xs, UPacket.pos_of_rk⟩

lemma adjacent {x y : Fin n} {P Q : Word n} {A C : Row n} (xy : x ≠ y)
    (p : line P = row x y A [] C) (q : line Q = row x y C.reverse [] A.reverse) :
    Bond x y P Q 1 := by
  intro S xs ys z zs
  obtain ⟨ox, oy⟩ := adj_opposites p q
  have hp := adj_consecutive xs p
  have hq := adj_consecutive xs q
  have sum := adj_central_sum xs ys xy (adj_sides p).1 (adj_sides q).1 ox
  refine ⟨rk P S y, rk Q S y, fun i => S.card - i, UPacket.rk_bound _ _ _,
    UPacket.rk_bound _ _ _, ?_, adj_reflect sum, ?_, ?_, ?_⟩
  · omega
  · have zx : z ≠ x := fun eq => zs (eq.symm ▸ xs)
    have zy : z ≠ y := fun eq => zs (eq.symm ▸ ys)
    rcases (adj_sides p).2 z zx zy with h | h
    · have le := UPacket.rk_mono (S := S) h.le
      omega
    · exact (UPacket.rk_strict ys h).ne'
  · have other := adj_outer_sum xs ys zs xy ox oy
    change S.card - rk P S z = rk Q S z
    omega
  · intro a b ap bq slots
    by_contra! large
    obtain ⟨hx, hy⟩ := adj_triple ox oy ap bq large
    rw [adj_threshold xs ap, adj_threshold xs bq] at hx
    rw [adj_threshold ys ap, adj_threshold ys bq] at hy
    have bound := UPacket.rk_bound a S z
    dsimp only at slots
    rcases slots with h | h | h <;> omega

end UPlayStep

open Finset UBound UGapMark UStar ULay UBnd URankEnds
namespace UPlayStep
open scoped Classical List
variable {n : ℕ} {x y : Fin n}

private lemma in_order (P : Word n) :
    (line P).Pairwise (fun i j => pos P i < pos P j) := by
  rw [line, ← List.ofFn_eq_map, List.pairwise_ofFn]
  intro i j hij
  simpa only [pos, Equiv.symm_apply_apply] using (Fin.lt_def.mp hij)

private lemma front {P : Word n} {U : Row n} (xy : x ≠ y) (p : line P = x :: U) :
    pos P x < pos P y := by
  have h := in_order P
  have m := (line_perm P).symm.subset (List.mem_finRange y)
  rw [p] at m h
  exact (List.pairwise_cons.mp h).1 y ((List.mem_cons.mp m).resolve_left xy.symm)

private lemma rear {P : Word n} {U : Row n} (xy : x ≠ y) (p : line P = U ++ [y]) :
    pos P x < pos P y := by
  have h := in_order P
  have m := (line_perm P).symm.subset (List.mem_finRange x)
  rw [p] at m h
  exact (List.pairwise_append.mp h).2.2 x
    ((List.mem_append.mp m).resolve_right (fun e => xy (List.mem_singleton.mp e))) y (by simp)

private lemma side {P : Word n} {A C : Row n} (p : line P = row x y A [] C) :
    pos P x < pos P y := by
  have h := in_order P
  rw [p] at h
  simp only [row,List.append_assoc,List.cons_append,List.nil_append] at h
  exact (List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).1 _ (by simp)

def openSide (F : Fam n) (x y : Fin n) := F.filter fun f => pos f x < pos f y

lemma agrees {F : Fam n} {P : Word n} (l : pos P x < pos P y) :
    ∀ f ∈ openSide F x y, Same f P {x,y} := by
  intro f hf i hi j hj
  have k : pos f x < pos f y := (mem_filter.mp hf).2
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> omega

lemma alternative {V : Fam n → Pool n → ℕ} (pol : Policy 1 V)
    (hn : 3 ≤ n) (F : Fam n) (ha : Anti F (n-3)) (xy : x ≠ y)
    (full : (n+1).descFactorial (n-2) ≤ 2 * V (openSide F x y) {x,y}) :
    Ends F x y ∨ UBnd.sat F x y := by
  let S : Pool n := {x,y}
  have sz : S.card = 2 := by simp [S,xy]
  let H := openSide F x y
  obtain ⟨z,hz,l⟩ := pol.2.2 S (by omega)
  obtain ⟨i,hi,paid⟩ := l H
  rw [one_mul] at paid
  have wins {A B : Row n} {j : ℕ} (hj : i ≠ j) (na : nice A) (nb : nice B)
      (lead : ∀ P Q : Word n, line P = A → line Q = B →
        pos P x < pos P y ∧ pos Q x < pos Q y ∧ Bond x y P Q j) : hit F A ∨ hit F B := by
    obtain ⟨P,p⟩ := line_surj na
    obtain ⟨Q,q⟩ := line_surj nb
    obtain ⟨lp,lq,rule⟩ := lead P Q p q
    have co (a) (fa : a ∈ H) (b) (fb : b ∈ H) : 3 ≤ ulam_lcs n a b := by
      have := ha a (mem_filter.mp fa).1 b (mem_filter.mp fb).1
      omega
    rw [two_mul] at full
    have h := descend pol rule (n-2) S (by omega) (by simp [S]) (by simp [S]) sz.ge H H
      (agrees lp) (agrees lq) co full (fun _ => ⟨z,hz,i,by omega,i,by omega,paid,paid,hj⟩)
    exact h.imp (fun hp => ⟨P,(mem_filter.mp hp).1,p⟩) (fun hq => ⟨Q,(mem_filter.mp hq).1,q⟩)
  by_cases middle : i = 1
  · left
    constructor
    · intro U h
      exact wins (j:=0) (by omega) h ((List.reverse_perm _).cons x |>.trans h)
        (fun P Q p q => ⟨front xy p,front xy q,end_first xy p q⟩)
    · intro U h
      exact wins (j:=2) (by omega) h (((List.reverse_perm _).append_right [y]).trans h)
        (fun P Q p q => ⟨rear xy p,rear xy q,end_last xy p q⟩)
  right
  intro A C h
  have nb : nice (row x y C.reverse [] A.reverse) := by
    refine List.Perm.trans ?_ h
    apply List.perm_iff_count.mpr
    intro t
    simp only [row,List.count_append,List.count_reverse]
    omega
  exact wins middle h nb fun P Q p q => ⟨side p,side q,adjacent xy p q⟩

end UPlayStep
open UPlayStep

theorem ulam_policy_rigidity {n : ℕ} (hn : 3 ≤ n) (F : Fam n) (ha : Anti F (n-3))
    {V : Fam n → Pool n → ℕ} (pol : Policy 1 V) (x y : Fin n) (xy : x ≠ y)
    (full : (n+1).descFactorial (n-2) ≤ 2 * V (openSide F x y) {x,y})
    (big : n.descFactorial (n-3) ≤ F.card) :
    ∃ (Q : Pool n) (z : Word n), Q.card = n-3 ∧ F = cylinder z Q := by
  rcases alternative pol hn F ha xy full with ends | adj
  · have r := ulam_end_rank hn xy F ha ends
    have cost : (∑ w ∈ F, pos w y) ≤ (∑ w ∈ F, pos w x) + ∑ w ∈ F, (pos w y - pos w x) := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun w _ => by omega
    exact (ulam_gap_rigidity hn xy F ha
      (by nlinarith only [r,cost,Nat.mul_le_mul_left (n+1) big])).2.2 big
  obtain ⟨z,xz,yz,a,e⟩ := ulam_saturated_adjacency hn F ha x y xy adj big
  refine ⟨_,a,?_,e⟩
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  simp [xy,xz.symm,yz.symm]
