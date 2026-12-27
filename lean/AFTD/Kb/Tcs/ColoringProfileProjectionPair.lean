import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileRunningToNested

/-!
# coloring_profile_projection_pair

Topic: information   Node: 2ad71c577a49

Provenance: helper lemma. OP-4256, IN-2886. Unequal sizes, toward coloring_profile_nested_shared_optimum. Whole-row deletion at the first zero from OP-3937, motivated by arXiv:2612.27023 Theorem IV.13 and arXiv:2612.29650 Theorem 11. Demote the ordinary part of R and the part of Q outside R separately. Use their respective smaller-row bounds without taking a common budget. The one-step gain then has effective size s+B and real load k plus the old common charge and the covariance. This is the basic pair recursion of experiment 84416. Refinements in 84420 and 84423 also keep the nonlinear gains of neighboring cliques.

Let z>0, F be a family of rows, R a new row and G any ordinary set. Suppose W on F and W' after inserting R satisfy the signed recurrence. Suppose W is positive everywhere and W' is positive on G. Write Q for the complement of G, s=|R|z, k=|Q∩R|z. Suppose the charges on Q at G and on R at its complement in the old system are at most A,B respectively. If 1−s−B+k>0, there is a real l between k and k+min(A,B) for which the new charge on Q at G is at most A+l/(1−s−B+l)−l.
-/

namespace ColoringProjection
open Finset

lemma pair_cut {n : ℕ} {F : Finset (Finset (Fin n))} {G D I O : Finset (Fin n)}
    {z : ℝ} {W : Finset (Fin n) → ℝ} (zp : 0 < z) (r : Rec F z W)
    (pos : ∀ S, 0 < W S) (gd : Disjoint G D) (io : Disjoint I O) :
    charge F W z G I + cross F W z G D O + charge F W z G O ≤
      charge F W z (G ∪ D) (I ∪ O) := by
  rw [split_charge io]
  have lift := charge_mono (G := G) (D := D) (O := I) zp r pos
  have lift' := charge_mono (G := G) (D := D) (O := O) zp r pos
  have d := demote (O := O) zp r pos gd
  linarith only [d,lift,mul_nonneg zp.le (sub_nonneg.mpr lift')]

lemma pair_scalar {H x y C k p Y A B : ℝ}
    (hn : 0 ≤ H) (xn : 0 ≤ x) (yn : 0 ≤ y) (cn : 0 ≤ C) (kn : 0 ≤ k)
    (bb : H+C+x ≤ B) (aa : H+C+y ≤ A)
    (ev : (1-(p+x))*Y = H+k*(p+x)+(1-(p+x))*y+C)
    (pp : 0 < 1-(p+x)) (trial : 0 < 1-(k+p)-B+k) :
    ∃ l : ℝ, k ≤ l ∧ l ≤ k+min A B ∧
      Y ≤ A + l/(1-(k+p)-B+l)-l := by
  let l := k+H+C
  have kl : k ≤ l := by unfold l; linarith only [hn,cn]
  have high : l ≤ k+min A B := by
    rw [add_min]
    exact le_min (by unfold l; linarith only [aa,yn]) (by unfold l; linarith only [bb,xn])
  have pos : 0 < 1-(k+p)-B+l := by linarith only [trial,kl]
  have sub : 1-(k+p)-B+l ≤ 1-(p+x) := by unfold l; linarith only [bb]
  have frac : Y+k-y = l/(1-(p+x)) := by
    rw [eq_div_iff pp.ne']
    unfold l
    linarith only [ev]
  have cmp := div_le_div_of_nonneg_left (kn.trans kl) pos sub
  have gain : y+l ≤ k+A := by unfold l; linarith only [aa]
  exact ⟨l,kl,high,by linarith only [frac,gain,cmp]⟩

end ColoringProjection

set_option maxHeartbeats 1200000

open ColoringProjection Finset in
theorem coloring_profile_projection_pair {n : ℕ} {F : Finset (Finset (Fin n))}
    {G R : Finset (Fin n)} {z A B : ℝ} {W W' : Finset (Fin n) → ℝ}
    (zp : 0 < z) (r : Rec F z W) (pos : ∀ S, 0 < W S)
    (r' : Rec (insert R F) z W') (pp : 0 < W' G)
    (a : charge F W z G (univ \ G) ≤ A) (b : charge F W z (univ \ R) R ≤ B)
    (trial : 0 < 1-(R.card:ℝ)*z-B+(((univ \ G) ∩ R).card:ℝ)*z) :
    let k := (((univ \ G) ∩ R).card:ℝ)*z
    ∃ l : ℝ, k ≤ l ∧ l ≤ k+min A B ∧
      charge (insert R F) W' z G (univ \ G) ≤ A+l/(1-(R.card:ℝ)*z-B+l)-l := by
  intro k
  let T := G \ R
  let Q := univ \ G
  let I := Q ∩ R
  let O := Q \ R
  let D := G ∩ R
  obtain ⟨gd,go,_,_,di,io,_,card⟩ := partitions G R
  change Disjoint T D at gd
  change Disjoint T O at go
  change Disjoint D I at di
  change Disjoint I O at io
  change I.card + D.card = R.card at card
  have ad := pair_cut zp r pos gd io
  have bo := pair_cut zp r pos go di.symm
  have c : 0 ≤ cross F W z T D O := by
    unfold cross
    exact mul_nonneg zp.le (sum_nonneg fun y _ =>
      mul_nonneg zp.le (sum_nonneg fun x _ => covar_nonneg zp r pos T x y))
  rw [show T ∪ D = G by ext; simp only [T,D,mem_union,mem_sdiff,mem_inter]; tauto,
      show I ∪ O = univ \ G by ext; simp only [I,O,Q,mem_union,mem_sdiff,mem_inter]; tauto] at ad
  rw [show T ∪ O = univ \ R by ext; simp only [T,O,Q,mem_union,mem_sdiff,mem_univ]; tauto,
      show I ∪ D = R by ext; simp only [I,D,Q,mem_union,mem_sdiff,mem_inter,mem_univ]; tauto,
      cross_reverse] at bo
  have size : (R.card:ℝ)*z = k + (D.card:ℝ)*z := by
    change (R.card:ℝ)*z = (I.card:ℝ)*z + (D.card:ℝ)*z
    rw [← add_mul,← Nat.cast_add,card]
  have rem : 0 < 1-((D.card:ℝ)*z+charge F W z T D) := by
    have cp := pp
    rw [eval_row r r' pos] at cp
    exact pos_of_mul_pos_left cp (pos _).le
  change 0 < 1-(R.card:ℝ)*z-B+k at trial
  rw [size] at trial ⊢
  exact pair_scalar (nonneg_charge zp r pos T I) (nonneg_charge zp r pos T D)
    (nonneg_charge zp r pos T O) c (show 0 ≤ k by unfold k; positivity)
    (bo.trans b) (ad.trans a) (eval_queries r r' pos G pp) rem trial
