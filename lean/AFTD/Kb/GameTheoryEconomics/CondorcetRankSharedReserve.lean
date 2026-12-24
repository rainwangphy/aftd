import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankCappedAllocation
import AFTD.Kb.GameTheoryEconomics.CondorcetRankCappedProtection
import AFTD.Kb.GameTheoryEconomics.CondorcetRankCappedCrossing
import AFTD.Kb.GameTheoryEconomics.CondorcetRankCappedTangents
import AFTD.Kb.GameTheoryEconomics.CondorcetRankReserveFloor
import AFTD.Kb.GameTheoryEconomics.CondorcetRankCappedPrice

/-!
# condorcet_rank_shared_reserve

Topic: social_choice   Node: 67dd47f0dba0

Provenance: helper lemma. OP-4157, IN-2651. Studying simultaneous rank replies to four candidates. This is part of the independent attempt on condorcet_dimension_le_four motivated by the opposition bounds in https://hexagonmath.org/pdf/2611.00898v1 and https://arxiv.org/abs/2506.22133. See state/campaigns/condorcet_four_tools/reserve.md.

Let n and k be natural numbers, u>0 with n u = 1 and k u = .499. The real masses p on bins 0 through n−1 sum to one, lie in [0,4u], and the sum below each cutoff i≤n lies between (iu)^4 and iu. There exists a nonnegative joint mass matrix J on these bins with row sums p, column sums u, and mass at least .501 where the column is at least the row. For every cutoff a≤n and weights f in [0,1] on the rows with p-weighted mass at least (au)^3 in total, the sum of J entries multiplied by their row weights f over columns below a must be at least au−.499 whenever either of two conditions holds. The first condition is p-weighted mass at least (bu)^6 below each b≤a. The second is p-weighted mass at least (bu)^7 below each b≤a and f at most au on every row.
-/

open Finset RankSlab
namespace CapRun
noncomputable section
set_option maxHeartbeats 1100000
variable {n k i j : ℕ} {p w c h f : ℕ → ℝ} {u t x q : ℝ}

lemma exactMix (t : init≤k*u) (p : ℕ → ℝ) (j : ℕ) :
    mix p u k j=p j := by
  rw [mix,min_eq_left t,div_self (by norm_num [init] : init≠0),mul_one,sub_add_cancel]

lemma diagonal (J : ℕ → ℕ → ℝ) :
    (∑ j ∈ range n, ∑ i ∈ range (j+1), J i j) =
      ∑ i ∈ range n, (G (J i) n-G (J i) i) := by
  have split (j : ℕ) (hj : j < n) :
      (∑ i ∈ range (j+1), J i j) = ∑ i ∈ range n, if i≤j then J i j else 0 := by
    rw [← sum_filter]
    congr 1
    ext i; simp; omega
  rw [sum_congr rfl (fun j hj => split j (mem_range.mp hj)),sum_comm]
  apply sum_congr rfl
  intro i hi
  have eq : (range n).filter (fun j => i≤j) = Ico i n := by ext j; simp [and_comm]
  rw [← sum_filter,eq,eq_sub_iff_add_eq,add_comm]
  exact cut _ (mem_range.mp hi).le

lemma joint {J : ℕ → ℕ → ℝ} (plan : Build n p u n J)
    (tot : n*u=1) (one : G p n=1) (hp : ∀ i < n, 0≤p i) (hu : 0 < u) :
    (∀ i < n, G (J i) n=p i) ∧
    (501/1000 ≤ ∑ j ∈ range n, ∑ i ∈ range (j+1), J i j) := by
  obtain ⟨c,h,T,e⟩ := plan.2.2 n le_rfl
  have t : init ≤ n*u := by rw [tot]; norm_num [init]
  have z := T.mass
  rw [max_eq_right t,tot,sub_self] at z
  have rows (i : ℕ) (hi : i < n) : G (J i) n=p i := by
    have r := (sum_eq_zero_iff_of_nonneg (s:=range n) (f:=h)
      (fun j hj => T.zero j (mem_range.mp hj))).mp z i (mem_range.mpr hi)
    rw [e i hi,exactMix t,r,sub_zero]
  refine ⟨rows,?_⟩
  rw [diagonal]
  have goal : ∑ i ∈ range n, inc W p i = 501/1000 := by
    rw [← G,telesc,one]
    norm_num [W,P]
  rw [← goal]
  apply sum_le_sum
  intro i hi
  have inn := mem_range.mp hi
  obtain ⟨c',h',T',e'⟩ := plan.2.2 i inn.le
  rw [rows _ inn,e' _ inn]
  linarith only [T'.wait i inn le_rfl,(mix_bound (k:=i) (hp _ inn) hu).1]

lemma guardOf {b : Bool} (T : Trace n p u k c h) (kn : k≤n) (hu : 0 < u)
    (fp : ∀ j < n, 0 ≤ f j) (hp : ∀ j < n, 0 ≤ p j)
    (tangent : ∀ t, 0 ≤ t → B b t ≤ (if b then t^7 else t^6))
    (law : ∀ j≤k, (if b then (j*u)^7 else (j*u)^6) ≤ G (CapRun.wt f p) j)
    (j : ℕ) (jn : j < n) (jump : ∀ v < j, c v < c j) (cp : 0 < c j) :
    B b (S n p c (max init (k*u)) j) ≤ G (CapRun.wt f p) j := by
  have jk : j≤k := by
    by_contra! kj
    have lt := jump k kj
    rw [T.free k le_rfl,T.free j kj.le] at lt
    exact lt_irrefl _ lt
  have sl := (costs b (x:=1) (by norm_num)).1.le
  have t := T.time j jn jump cp
  rcases le_total init (j*u) with e|e
  · rw [max_eq_right e] at t
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right t (root b)) sl).trans
      ((tangent (j*u) (by positivity)).trans (law j jk))
  rw [max_eq_left e] at t
  have r := (costs b (x:=1) (by norm_num)).2.2.2
  exact (mul_nonpos_of_nonneg_of_nonpos sl (sub_nonpos.mpr (t.trans r))).trans
    (pos (p:=CapRun.wt f p) (n:=n) (fun i hi => mul_nonneg (fp i hi) (hp i hi)) jn.le)

lemma applyPlan {J : ℕ → ℕ → ℝ} {b : Bool}
    (plan : Build n p u n J) (one : G p n=1)
    (topLaw : ∀ j≤n, j*u ≤ RankSlab.top (G p j))
    (tangent : ∀ t, 0 ≤ t → B b t ≤ (if b then t^7 else t^6))
    (hu : 0 < u) (hp : ∀ j < n, 0 ≤ p j) (kn : k≤n)
    (fp : ∀ j < n, 0≤f j) (fc : ∀ j < n, f j≤cap b (k*u))
    (total : (k*u)^3≤G (CapRun.wt f p) n)
    (law : ∀ j≤k, (if b then (j*u)^7 else (j*u)^6) ≤ G (CapRun.wt f p) j) :
    k*u-499/1000 ≤ ∑ i ∈ range n, f i*G (J i) k := by
  by_cases xl : 499/1000 ≤ k*u
  · have tu : init ≤ k*u := by unfold init; linarith
    obtain ⟨c,h,T,e⟩ := plan.2.2 k kn
    have l := guardOf T kn hu fp hp tangent law
    rw [max_eq_right tu] at l
    apply le_trans (condorcet_rank_capped_protection hp one topLaw T kn xl (max_eq_right tu).symm fp fc total l)
    unfold G
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro i hi
    rw [show (∑ j ∈ range k, J i j)=p i-h i from
      (e _ (mem_range.mp hi)).trans (by rw [exactMix tu]),CapRun.wt,CapRun.wt,mul_sub]
  apply le_trans (b:=0) (by linarith)
  exact sum_nonneg fun i hi => mul_nonneg (fp i (mem_range.mp hi)) (sum_nonneg
    fun j hj => plan.1 i (mem_range.mp hi) j ((mem_range.mp hj).trans_le kn))

end
end CapRun

open CapRun

theorem condorcet_rank_shared_reserve (n k : ℕ) (u : ℝ) (p : ℕ → ℝ)
    (hu : 0 < u) (tot : n*u=1) (ku : k*u=499/1000)
    (hp : ∀ i<n, 0 ≤ p i ∧ p i ≤ 4*u) (sum : (∑ i ∈ range n, p i)=1)
    (law : ∀ i ≤ n, (i*u)^4 ≤ ∑ j ∈ range i, p j)
    (upper : ∀ i ≤ n, (∑ j ∈ range i, p j) ≤ i*u) :
    ∃ J : ℕ → ℕ → ℝ,
      (∀ i<n, ∀ j<n, 0 ≤ J i j) ∧
      (∀ i<n, (∑ j ∈ range n, J i j)=p i) ∧
      (∀ j<n, (∑ i ∈ range n, J i j)=u) ∧
      (501/1000 ≤ ∑ j ∈ range n, ∑ i ∈ range (j+1), J i j) ∧
      ∀ a ≤ n, ∀ f : ℕ → ℝ, (∀ i<n, 0 ≤ f i ∧ f i ≤ 1) →
        (a*u)^3 ≤ ∑ i ∈ range n, f i*p i →
        ((∀ b ≤ a, (b*u)^6 ≤ ∑ i ∈ range b, f i*p i) ∨
          ((∀ b ≤ a, (b*u)^7 ≤ ∑ i ∈ range b, f i*p i) ∧
           (∀ i<n, f i ≤ a*u))) →
        a*u-499/1000 ≤ ∑ i ∈ range n, f i*(∑ j ∈ range a, J i j) := by
  have pn : ∀ i < n, 0 ≤ p i := fun i hi => (hp i hi).1
  have bounds (i : ℕ) (hi : i≤n) :
      i*u-499/1000 ≤ W (G p i) ∧ i*u ≤ RankSlab.top (G p i) :=
    condorcet_rank_reserve_floor (i*u) (G p i) (by positivity) (law i hi)
  obtain ⟨J,h⟩ := condorcet_rank_capped_allocation pn sum hu tot (fun i hi => (bounds i hi).1) (le_refl n)
  obtain ⟨rows,diag⟩ := joint h tot sum pn hu
  refine ⟨J,h.1,rows,h.2.1,diag,?_⟩
  intro a an f fp mass e
  have topLaw := fun (i : ℕ) (hi : i≤n) => (bounds i hi).2
  rcases e with l|⟨l,cap'⟩
  · exact applyPlan (b:=false) h sum topLaw (condorcet_rank_capped_tangents false) hu pn an
      (fun i hi => (fp i hi).1) (fun i hi => (fp i hi).2) mass l
  exact applyPlan (b:=true) h sum topLaw (condorcet_rank_capped_tangents true) hu pn an
    (fun i hi => (fp i hi).1) cap' mass l
