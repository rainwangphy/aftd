import AFTD.Prelude
import AFTD.Kb.Tcs.UlamRankLift
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ulam_mean_rank_limit

Topic: combinatorics   Node: 2f320727f942

Provenance: helper lemma. OP-4544, IN-4040. arXiv:2403.02276 Conjecture 1 at common length three, arXiv:2612.40620 Section 6. Mean rank test in the campaign for ulam_three_anticode.

For each k suppose that at some size N≥k every triple-sharing family F has two labels whose one-based rank sums A,B satisfy k(3(N+1)|F|+2A)≤k(2(N+1)T+2B)+(N+1)T, where T is N descending N−3. Then for every n≥3 and every triple-sharing family on n labels some distinct x,y satisfy 3(n+1)|F|+2 sum pos(x) ≤ 2(n+1)n!/6 + 2 sum pos(y).
-/

open Finset UBound
set_option maxHeartbeats 800000

namespace URankLimit
variable {n : ℕ}
def ranks (F : Fam n) (x : Fin n) := ∑ w ∈ F, (pos w x + 1)

lemma sum_rank (hn : 3 ≤ n) (F : Fam n) :
    2 * (∑ x, ranks F x) = n * ((n+1) * F.card) := by
  unfold ranks
  rw [sum_comm,mul_sum]
  have each (w : Word n) : 2 * (∑ x, (pos w x + 1)) = n * (n+1) := by
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    rw [show (∑ x, pos w x) = ∑ x ∈ range n, x from by
      unfold pos
      rw [Equiv.sum_comp w.symm Fin.val, sum_fin_eq_sum_range]
      exact sum_congr rfl fun x h => by simp [mem_range.mp h]]
    rw [mul_add, mul_comm 2 (∑ x ∈ range n, x),sum_range_id_mul_two]
    have h := congrArg (n * ·) (show n - 1 + 1 = n by omega)
    nlinarith only [h]
  simp_rw [each]
  rw [sum_const,smul_eq_mul]
  ring

lemma extremes (hn : 3 ≤ n) (F : Fam n) :
    ∃ x y : Fin n, x ≠ y ∧ 2 * ranks F x ≤ (n+1)*F.card ∧
      (n+1)*F.card ≤ 2 * ranks F y ∧ ∀ z, ranks F x ≤ ranks F z ∧ ranks F z ≤ ranks F y := by
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨x,_,hx⟩ := exists_min_image univ (ranks F) univ_nonempty
  obtain ⟨y,_,hy⟩ := exists_max_image univ (ranks F) univ_nonempty
  have lo : ∀ z, ranks F x ≤ ranks F z := fun z => hx z (mem_univ _)
  have hi : ∀ z, ranks F z ≤ ranks F y := fun z => hy z (mem_univ _)
  have hh : 2 * ranks F x ≤ (n+1)*F.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
    rw [← sum_rank hn, mul_left_comm]
    exact Nat.mul_le_mul_left _ (by simpa using sum_le_sum (s:=univ) (f:=fun _ => ranks F x) (g:=ranks F) (fun z _ => lo z))
  have gg : (n+1)*F.card ≤ 2 * ranks F y := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
    rw [← sum_rank hn, mul_left_comm n 2]
    exact Nat.mul_le_mul_left _ (by simpa using sum_le_sum (s:=univ) (f:=ranks F) (g:=fun _ => ranks F y) (fun z _ => hi z))
  by_cases h : x = y
  · subst y
    let z : Fin n := ⟨if x.val = 0 then 1 else 0, by split <;> omega⟩
    have eq : ranks F z = ranks F x := le_antisymm (hi z) (lo z)
    have ne : x ≠ z := by
      intro q
      have t := congrArg Fin.val q
      dsimp [z] at t
      split at t <;> omega
    refine ⟨x,z,ne,hh,by rw [eq]; exact gg, fun t => ⟨lo t,?_⟩⟩
    rw [eq]
    exact hi t
  exact ⟨x,y,h,hh,gg,fun z => ⟨lo z,hi z⟩⟩

def test (k n : ℕ) : Prop := ∀ F : Fam n, Anti F (n-3) →
  ∃ x y : Fin n, k * (3*(n+1)*F.card + 2 * ranks F x) ≤
    k * (2*(n+1)*n.descFactorial (n-3) + 2 * ranks F y) + (n+1)*n.descFactorial (n-3)

lemma lower {k : ℕ} (hn : 3 ≤ n) (h : test k (n+1)) : test k n := by
  intro F hf
  obtain ⟨P,hP,hc,old,new⟩ := ulam_rank_lift F hn hf
  obtain ⟨a,b,hab⟩ := h P hP
  obtain ⟨x,y,_,hx,hy,all⟩ := extremes hn F
  have ll (i : Fin (n+1)) : (n+2) * ranks F x ≤ ranks P i := by
    cases i using Fin.cases with
    | zero =>
      change 2 * ranks P 0 = _ at new
      nlinarith only [new, Nat.mul_le_mul_left (n+2) hx]
    | succ z =>
      rw [show ranks P z.succ = _ from old z]
      exact Nat.mul_le_mul_left _ (all z).1
  have uu (i : Fin (n+1)) : ranks P i ≤ (n+2) * ranks F y := by
    cases i using Fin.cases with
    | zero =>
      change 2 * ranks P 0 = _ at new
      nlinarith only [new,Nat.mul_le_mul_left (n+2) hy]
    | succ z =>
      rw [show ranks P z.succ = _ from old z]
      exact Nat.mul_le_mul_left _ (all z).2
  refine ⟨x,y,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n+2 by omega)
  rw [hc, show n+1-3=n-3+1 by omega, Nat.succ_descFactorial_succ] at hab
  nlinarith only [hab,Nat.mul_le_mul_left (2*k) (ll a),Nat.mul_le_mul_left (2*k) (uu b)]

lemma descend {n N k : ℕ} (hn : 3 ≤ n) (hN : n ≤ N) (h : test k N) : test k n := by
  induction N, hN using Nat.le_induction with
  | base => exact h
  | succ m le ih => exact ih (lower (by omega) h)

end URankLimit

open URankLimit

theorem ulam_mean_rank_limit
    (h : ∀ k : ℕ, ∃ N : ℕ, k ≤ N ∧ URankLimit.test k N) :
    ∀ n : ℕ, 3 ≤ n → ∀ F : Fam n, Anti F (n-3) →
      ∃ x y : Fin n, x ≠ y ∧
        3 * (n+1) * F.card + 2 * (∑ w ∈ F, pos w x) ≤
        2 * (n+1) * n.descFactorial (n-3) + 2 * (∑ w ∈ F, pos w y) := by
  intro n hn F ha
  let k := (n+1)*n.descFactorial (n-3) + n + 1
  obtain ⟨N,le,hN⟩ := h k
  obtain ⟨a,b,hab⟩ := descend hn (by dsimp [k] at le; omega) hN F ha
  obtain ⟨x,y,ne,_,_,hi⟩ := extremes hn F
  refine ⟨x,y,ne,?_⟩
  have ab : 3*(n+1)*F.card + 2 * ranks F a ≤
      2*(n+1)*n.descFactorial (n-3) + 2 * ranks F b := by
    by_contra! l
    have hl := Nat.mul_le_mul_left k (Nat.succ_le_of_lt l)
    rw [Nat.mul_succ] at hl
    have kk : (n+1)*n.descFactorial (n-3) < k := by dsimp [k]; omega
    omega
  have h1 := (hi a).1
  have h2 := (hi b).2
  simp only [URankLimit.ranks, sum_add_distrib,sum_const,smul_eq_mul,mul_one] at ab h1 h2
  omega
