import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056LargeAlphabetPenultimateObstruction
import AFTD.Kb.Tcs.Op1056LargestOnlyCarryOneLiftObstruction
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Op1056TightPenultimateSquareCriterion
import AFTD.Kb.Tcs.SimpleGraphHasWellCoveredPowers
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# op1056_penultimate_small_box_of_local_prime_intervals

Topic: combinatorics   Node: 3b332ea28b8f

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. The sparse case has a direct reverse checksum. In the dense case B+d is at least A+2d−1. Repetition bounds allow at most four binary digits and twenty-seven ternary digits, yielding 3n≤B+35.

Let n≥2 with n sorted information alphabets followed by d and q, all at least two. Write B for the total information deficit. Assume d≤B, q≥B+d and well-coveredness of all positive powers. Let N≥25 dominate n+2 and all information sizes and suppose each integer x from 25 through N admits a prime in [x,6x/5]. Then n≤62, each information alphabet is below max(n+2,25), 5q<12 max(n+2,25), and q≤153.
-/

namespace WCPStable
open WCPSquare WCPShortLift
theorem tally {n : ℕ} (a : Fin (n+2) → ℕ) (lo : ∀ i,2 ≤ a i)
    (counts : (Finset.univ.filter (fun i => info a i=2)).card ≤ 4 ∧ (Finset.univ.filter (fun i => info a i=3)).card ≤ 27) :
    3*n ≤ (∑ i,(info a i-1))+35 := by
  classical
  let head (q : ℕ) := Finset.univ.filter (fun i => info a i=q)
  obtain ⟨s2,s3⟩ := counts
  change (head 2).card ≤ 4 at s2
  change (head 3).card ≤ 27 at s3
  have adj (q : ℕ) : (∑ i : Fin n,if info a i=q then 1 else 0)=(head q).card := by
    simp [head,Finset.sum_boole]
  have le := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    (show 3 ≤ (info a i-1)+(if info a i=2 then 1 else 0)+(if info a i=2 then 1 else 0)+
      (if info a i=3 then 1 else 0) by
      have h : 2 ≤ info a i:=lo _; split_ifs <;> omega))
  simp only [Finset.sum_add_distrib,adj,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at le
  omega


theorem local_box
    (N : ℕ) (gaps : ∀ x : ℕ,25 ≤ x → x ≤ N → ∃ p : ℕ,p.Prime ∧ x ≤ p ∧ 5*p ≤ 6*x)
    (n : ℕ) (hn : 2 ≤ n) (a : Fin (n+2) → ℕ) (lo : ∀ i,2 ≤ a i) (mono : Monotone a)
    (fail : check₁ a ≤ ∑ i,(info a i-1)) (last : (∑ i,(info a i-1))+check₁ a ≤ check₂ a)
    (base : 25 ≤ N) (width : n+2 ≤ N) (digits : ∀ i,info a i ≤ N)
    (sq : simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) 2))
    (counts : (Finset.univ.filter (fun i => info a i=2)).card ≤ 4 ∧ (Finset.univ.filter (fun i => info a i=3)).card ≤ 27) :
    n ≤ 62 ∧ (∀ i,info a i < max (n+2) 25) ∧ 5*check₂ a < 12*max (n+2) 25 ∧ check₂ a ≤ 153 := by
  classical
  let h : Fin n := ⟨n-1,by omega⟩
  let A:=info a h
  let d:=check₁ a
  let B:=∑ i,(info a i-1)
  let X:=max (n+2) 25
  have hval : h.val=n-1:=rfl
  have di (i : Fin n) : info a i ≤ d := mono (show i.castSucc.castSucc ≤ (Fin.last n).castSucc from i.isLt.le)
  have order : Monotone (info a) := fun _ _ le => mono (show _ from le)
  have large (i : Fin n) : info a i ≤ A := order (show i ≤ h by have := i.isLt; change i.val ≤ h.val; omega)
  have dpos : 2 ≤ d := lo _
  have Ap : 2 ≤ A := lo _
  have Ad : A ≤ d := di h
  have dense : A-1+d ≤ B := by
    by_contra! bad
    apply op1056_largest_only_carry_one_lift_obstruction n a (fun i => lo _) order di fail (by omega) last _ sq
    intro i j ij jb
    have jh : j < h := by change j.val < h.val; omega
    have nh : h∉({i,j} : Finset (Fin n)) := by simp [Ne.symm (ij.trans jh).ne, Ne.symm jh.ne]
    have sum : (info a h-1)+((info a i-1)+(info a j-1))  ≤  B := by
      have u := Finset.sum_le_sum_of_subset (f:=fun k => info a k-1)
        (Finset.subset_univ (insert h ({i,j} : Finset (Fin n))))
      simpa only [Finset.sum_insert nh,Finset.sum_pair ij.ne,B] using u
    change (A-1)+((info a i-1)+(info a j-1)) ≤ B at sum
    change _ < d; omega
  have AX : A < X := by
    by_contra! big
    have x25 : 25 ≤ A := (le_max_right _ _).trans big
    obtain ⟨p,pr,ap,pc⟩:=gaps A x25 (digits h)
    have len : n+2 ≤ p := (le_max_left _ _).trans (big.trans ap)
    have room : 2*p ≤ check₂ a := by
      change B+d ≤ check₂ a at last
      omega
    exact prime a hn lo mono fail pr len (fun i => (large i).trans ap) room sq
  obtain ⟨p,pr,xp,pc⟩ := gaps X (le_max_right _ _) (max_le width base)
  have qsmall : check₂ a < 2*p := by
    by_contra! room
    exact prime a hn lo mono fail pr ((le_max_left _ _).trans xp) (fun i => ((large i).trans AX.le).trans xp) room sq
  have five : 5*check₂ a < 12*X := by omega
  have tally' := WCPStable.tally a lo counts
  change 3*n ≤ B+35 at tally'
  change B+d ≤ check₂ a at last
  have nlim : n ≤ 62 := by dsimp [X] at five; omega
  refine ⟨nlim,fun i => (large i).trans_lt AX,five,?_⟩
  dsimp [X] at five
  omega

end WCPStable

open WCPSquare WCPShortLift

theorem op1056_penultimate_small_box_of_local_prime_intervals
    (N : ℕ) (gaps : ∀ x : ℕ,25 ≤ x → x ≤ N → ∃ p : ℕ,p.Prime ∧ x ≤ p ∧ 5*p ≤ 6*x)
    (n : ℕ) (hn : 2 ≤ n) (a : Fin (n+2) → ℕ) (lo : ∀ i,2 ≤ a i) (mono : Monotone a)
    (fail : check₁ a ≤ ∑ i,(info a i-1)) (last : (∑ i,(info a i-1))+check₁ a ≤ check₂ a)
    (base : 25 ≤ N) (width : n+2 ≤ N) (digits : ∀ i,info a i ≤ N)
    (wc : simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a)) :
    n ≤ 62 ∧ (∀ i,info a i < max (n+2) 25) ∧ 5*check₂ a < 12*max (n+2) 25 ∧ check₂ a ≤ 153 := by
  exact WCPStable.local_box N gaps n hn a lo mono fail last base width digits (wc 2 (by decide)) (WCPShortLift.caps a lo wc)
