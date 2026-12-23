import AFTD.Prelude

/-!
# condorcet_rank_private_redraw_obstruction

Topic: social_choice   Node: 369c5d81f65e

Provenance: helper lemma. OP-4157, IN-2651. Studying simultaneous rank replies to four candidates. This is part of the independent attempt on condorcet_dimension_le_four motivated by the opposition bounds in https://hexagonmath.org/pdf/2611.00898v1 and https://arxiv.org/abs/2506.22133. See state/campaigns/condorcet_four_tools/redraw_tests.md.

There exists a weighted list D of ordered pairs of nested counts in groups of three and four, of total weight 100 million, with the endpoint product moment lower bounds and singleton equalities of RankPrivate.valid at .60 and .75. For every number j from zero through nine the sum of the scaled redraw charges RankPrivate.costs j weighted by D is at most 998 times 20^7 times the total weight times binom(9,j). For every real d between zero and one the sum of these weighted charges multiplied by d^j times (1−d)^(9−j) is at most 998 times 20^7 times the total weight.
-/

namespace RankPrivate
structure Orbit where
  low3 : ℕ
  mid3 : ℕ
  low4 : ℕ
  mid4 : ℕ
  weight : ℕ

abbrev Law := List Orbit

def mass : Law → (Orbit → ℕ) → ℕ
  | [], _ => 0
  | r::D, f => r.weight*f r + mass D f

def law : Law := [
  ⟨3,3,4,4,2919375⟩,⟨3,3,3,4,6984900⟩,⟨3,3,2,4,8185050⟩,
  ⟨3,3,1,4,2837700⟩,⟨3,3,0,4,672975⟩,⟨2,3,2,3,5281200⟩,
  ⟨2,3,1,3,7834800⟩,⟨2,2,4,4,10040625⟩,⟨2,2,3,3,18546975⟩,
  ⟨2,2,0,3,1496400⟩,⟨1,3,3,3,7471500⟩,⟨1,2,3,3,1556625⟩,
  ⟨1,2,2,2,10156250⟩,⟨1,1,2,2,9615625⟩,⟨0,2,0,0,390625⟩,
  ⟨0,1,1,1,4446875⟩,⟨0,0,2,2,1321875⟩,⟨0,0,1,1,240625⟩]

def ordered (D : Law) : Prop :=
  ∀ r ∈ D, r.low3 ≤ r.mid3 ∧ r.mid3 ≤ 3 ∧ r.low4 ≤ r.mid4 ∧ r.mid4 ≤ 4

def moment (D : Law) (A B : Orbit → ℕ) (t i j : ℕ) : Prop :=
  let l := 20^(i+j)*mass D (fun r => (A r).choose i * (B r).choose j)
  let u := mass D (fun _ => 1)*t^(i+j)*Nat.choose 3 i*Nat.choose 4 j
  u ≤ l ∧ (i+j=1 → u=l)
def valid (D : Law) : Prop :=
  ∀ i : Fin 4, ∀ j : Fin 5, moment D Orbit.low3 Orbit.low4 12 i j ∧
    moment D Orbit.mid3 Orbit.mid4 15 i j

-- In a group of size n, e private draws and l ranks under the specified cutoff.
-- The common denominator is 20^n, including the n-e ranks that were kept.
def below (n e l t : ℕ) : ℕ := Nat.choose l (n-e)*t^e*20^(n-e)
def ways (n e : ℕ) : ℕ := Nat.choose n e*20^n

-- Units of 1000 * 20^7.  The two fresh credits allow an extra 1/100 for discretization.
def price (j e f : ℕ) (r : Orbit) :=
  let u := ways 3 e
  let v := ways 4 f
  let a := below 3 e r.low3 12
  let b := below 3 e r.mid3 15
  let x := below 4 f r.low4 12
  let y := below 4 f r.mid4 15
  let z := u*v
  let neither := 650*z + 1000*(v*a+u*y+a*x-a*y)
  let first := 535*z + u*(375*x+200*y) + 600*v*a
  let last := 635*z + v*(375*a+200*b)
  if e+f=j then neither else if e+f+1=j then first+last else
    if e+f+2=j then last else 0

def costs (j : ℕ) (r : Orbit) : ℕ :=
  (List.range 4).foldl (fun s e =>
    (List.range 5).foldl (fun w f => w+price j e f r) s) 0
def tight (D : Law) : Prop :=
  ∀ j : Fin 10, mass D (costs j) ≤
    998*20^7*mass D (fun _ => 1)*Nat.choose 9 j

noncomputable def mean (D : Law) (d : ℝ) :=
  ∑ j ∈ Finset.range 10, d^j*(1-d)^(9-j)*(mass D (costs j) : ℝ)

lemma every (D : Law) (h : tight D) (d : ℝ) (hd : 0≤d) (dl : d≤1) :
    mean D d ≤ (998*20^7*mass D (fun _ => 1) : ℝ) := by
  let w : ℝ := 998*20^7*mass D (fun _ => 1)
  have eq : (∑ j ∈ Finset.range 10, d^j*(1-d)^(9-j)*(Nat.choose 9 j : ℝ)) = 1 := by
    rw [show 10=9+1 by rfl,← add_pow]
    norm_num
  calc
    mean D d ≤ ∑ j ∈ Finset.range 10, (d^j*(1-d)^(9-j)*(Nat.choose 9 j : ℝ))*w := by
      apply Finset.sum_le_sum
      intro j hj
      have e : (mass D (costs j) : ℝ) ≤ w * (Nat.choose 9 j : ℝ) := by
        unfold w
        exact_mod_cast h ⟨j,Finset.mem_range.mp hj⟩
      have p := sub_nonneg.mpr dl
      rw [mul_assoc _ (Nat.choose 9 j : ℝ) w,mul_comm (Nat.choose 9 j : ℝ) w]
      exact mul_le_mul_of_nonneg_left e (by positivity)
    _ = _ := by rw [← Finset.sum_mul,eq,one_mul]

set_option maxHeartbeats 2500000
set_option maxRecDepth 4000
lemma order_ok : ordered law := by
  simp [ordered,law]
lemma moments_ok : valid law := by unfold valid moment; decide +kernel
lemma costs_ok : tight law := by unfold tight; decide +kernel
end RankPrivate

theorem condorcet_rank_private_redraw_obstruction :
    ∃ D : RankPrivate.Law, RankPrivate.ordered D ∧ RankPrivate.mass D (fun _ => 1)=100000000 ∧ RankPrivate.valid D ∧ RankPrivate.tight D ∧
      ∀ d : ℝ, 0 ≤ d → d ≤ 1 →
        RankPrivate.mean D d ≤ (998*20^7*RankPrivate.mass D (fun _ => 1) : ℝ) := by
  exact ⟨RankPrivate.law,RankPrivate.order_ok,by decide +kernel,RankPrivate.moments_ok,RankPrivate.costs_ok,RankPrivate.every _ RankPrivate.costs_ok⟩
