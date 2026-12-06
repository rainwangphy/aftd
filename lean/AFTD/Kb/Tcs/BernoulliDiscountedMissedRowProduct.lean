import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteBernoulliRowCoverageProductBound
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# bernoulli_discounted_missed_row_product

Topic: combinatorics   Node: 08b8ff52af47

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

Under independent marks, a row missed at discount a and a hit row at weight one give an expected product at least the product of the row marginals, for 0≤a≤1.
-/

open Finset
namespace TransversalBernoulli
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable def soft (a : ℝ) (E Q : Finset V) : ℝ := if Disjoint Q E then a else 1
theorem soft_product (a p : ℝ) (a0 : 0≤a) (a1 : a≤1) (p0 : 0≤p) (p1 : p≤1) (F : Finset (Finset V)) :
    ∏ E∈F,(1-(1-a)*(1-p)^E.card) ≤ avg p univ (fun Q => a^(F.filter (fun E => Disjoint E Q)).card) := by
  classical
  let g (J : Finset (Finset V)) (Q : Finset V) := ∏ E∈J,soft a E Q
  have sf0 (E : Finset V) : 0 ≤ soft a E := by
    intro Q; change 0 ≤ soft a E Q; unfold soft; split <;> linarith
  have sfm (E : Finset V) : Monotone (soft a E) := by
    intro X Y xy
    by_cases d : Disjoint Y E
    · simp [soft,d,d.mono_left xy]
    · by_cases h : Disjoint X E <;> simp [soft,d,h,a1]
  have g0 (J : Finset (Finset V)) : 0 ≤ g J := fun Q => prod_nonneg (fun E _ => sf0 E Q)
  have gm (J : Finset (Finset V)) : Monotone (g J) := by
    intro X Y xy; exact prod_le_prod (fun E _ => sf0 E X) (fun E _ => sfm E xy)
  have marg (E : Finset V) : avg p univ (soft a E)=1-(1-a)*(1-p)^E.card := by
    let f (Q : Finset V) : ℝ := if Disjoint Q E then 1 else 0
    have b : avg p univ f = (1-p)^E.card := by simpa [f] using avoid p univ E
    have c : avg p univ (soft a E) = avg p univ (fun Q => 1-f Q*(1-a)) := by
      apply congr_on; intro Q _; by_cases e : Disjoint Q E <;> simp [soft,f,e]
    rw [c,complement,scalar,b]; ring
  have gp (J : Finset (Finset V)) : ∏ E∈J,(1-(1-a)*(1-p)^E.card) ≤ avg p univ (g J) := by
    induction J using Finset.induction_on with
    | empty => simp [g,const]
    | @insert E J h ih =>
      have pos : 0≤avg p (univ : Finset V) (soft a E) := by
        rw [←const p (univ : Finset V) 0]
        exact mono p p0 p1 univ (fun Q _ => sf0 E Q)
      rw [prod_insert h,←marg]
      refine (mul_le_mul_of_nonneg_left ih pos).trans ((positive_association p0 p1 _ _ (sf0 E) (g0 J) (sfm E) (gm J)).trans_eq ?_)
      apply congr_on; intro Q _; simp [g,prod_insert h]
  refine (gp F).trans_eq ?_
  apply congr_on; intro Q _
  have eq (E : Finset V) : soft a E Q = if Disjoint E Q then a else 1 := by
    simp [soft,disjoint_comm]
  simp only [g,eq,←Finset.prod_filter,prod_const]
end TransversalBernoulli

open TransversalBernoulli Finset in
open scoped Classical in
theorem bernoulli_discounted_missed_row_product {V : Type*} [Fintype V] [DecidableEq V] (a p : ℝ) (a0 : 0≤a) (a1 : a≤1) (p0 : 0≤p) (p1 : p≤1) (F : Finset (Finset V)) :
    ∏ E∈F,(1-(1-a)*(1-p)^E.card) ≤ avg p univ (fun Q => a^(F.filter (fun E => Disjoint E Q)).card) := by
  exact TransversalBernoulli.soft_product a p a0 a1 p0 p1 F
