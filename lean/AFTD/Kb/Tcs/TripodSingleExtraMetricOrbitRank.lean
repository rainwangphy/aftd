import AFTD.Prelude
import AFTD.Kb.Tcs.TreeTwoPointHullCard
import AFTD.Kb.Tcs.TripodOrderedFourTokenColumnRank
import AFTD.Kb.Tcs.TripodOrderedSpanColumn
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull

/-!
# tripod_single_extra_metric_orbit_rank

Topic: graphs   Node: 4cac85b7eb8d

Provenance: helper lemma. Ordered single-extra rank on the three-arm cores of arXiv:2612.02091v1, Appendix L.1.

Fix three positive integer arm lengths A at least B at least C. For each candidate hub or (arm length,tip distance) class take four points in a finite unit-edge tree whose pair distances and distances to the center realize the indicated tripod with one extra site in that class. Form the column by summing arbitrary tests of its actual two- and three-point hull sizes over all 24 labelled orders. For any finite set of distinct valid classes these columns are rationally linearly independent.
-/

open Finset SimpleGraph

noncomputable def tripodGraphRecord {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (t : Fin 4 → V) (p : Equiv.Perm (Fin 4)) : ℕ × ℕ :=
  ((tree_metric_hull G ((univ.erase (p 3)).image t)).card-1,
   (tree_metric_hull G {t (p 0),t (p 1)}).card-1)

theorem tripod_metric_omission_span {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (ht : G.IsTree) (o : V) (t : Fin 4 → V) (a b c r : ℕ) (hr : r ≤ a)
    (hcenter : ∀ i, G.dist o (t i) = ![a,b,c,a-r] i)
    (hpair : ∀ i j, G.dist (t i) (t j) = tripodTokenPairDistance a b c r i j) (i : Fin 4) :
    (tree_metric_hull G ((univ.erase i).image t)).card = 1+tripodOmissionSpan a b c r i := by
  have rev (j) : G.dist (t j) o= ![a,b,c,a-r] j := (G.dist_comm (u := t j) (v := o)).trans (hcenter j)
  have e0 : univ.erase (0:Fin 4)={1,2,3} := by decide
  have e1 : univ.erase (1:Fin 4)={0,2,3} := by decide
  have e2 : univ.erase (2:Fin 4)={0,1,3} := by decide
  have e3 : univ.erase (3:Fin 4)={0,1,2} := by decide
  fin_cases i
  · change (tree_metric_hull G ((univ.erase (0:Fin 4)).image t)).card=1+tripodOmissionSpan a b c r 0
    rw [e0]; simp only [image_insert,image_singleton]
    rw [tree_three_point_median_hull G ht o]
    all_goals simp [hcenter,rev,hpair,tripodTokenPairDistance,tripodOmissionSpan] <;> omega
  · change (tree_metric_hull G ((univ.erase (1:Fin 4)).image t)).card=1+tripodOmissionSpan a b c r 1
    rw [e1]; simp only [image_insert,image_singleton]
    rw [tree_three_point_median_hull G ht (t 3)]
    all_goals simp [hpair,tripodTokenPairDistance,tripodOmissionSpan] <;> omega
  · change (tree_metric_hull G ((univ.erase (2:Fin 4)).image t)).card=1+tripodOmissionSpan a b c r 2
    rw [e2]; simp only [image_insert,image_singleton]
    rw [tree_three_point_median_hull G ht (t 3)]
    all_goals simp [hpair,tripodTokenPairDistance,tripodOmissionSpan] <;> omega
  · change (tree_metric_hull G ((univ.erase (3:Fin 4)).image t)).card=1+tripodOmissionSpan a b c r 3
    rw [e3]; simp only [image_insert,image_singleton]
    rw [tree_three_point_median_hull G ht o]
    all_goals simp [hcenter,rev,hpair,tripodTokenPairDistance,tripodOmissionSpan] <;> omega

theorem tripod_metric_permutation_column {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (ht : G.IsTree) (o : V) (t : Fin 4 → V) (a b c r : ℕ) (hr : r ≤ a)
    (hcenter : ∀ i, G.dist o (t i) = ![a,b,c,a-r] i)
    (hpair : ∀ i j, G.dist (t i) (t j) = tripodTokenPairDistance a b c r i j) (Q : ℕ → ℕ → ℚ) :
    (∑ p : Equiv.Perm (Fin 4),Q (tripodGraphRecord G t p).1 (tripodGraphRecord G t p).2)=
    2*tripodArmColumn a b c r Q := by
  rw [←tripod_ordered_span_column]
  apply sum_congr rfl; intro p _
  simp [tripodGraphRecord,tripodFourRecord,tripod_metric_omission_span G ht o t a b c r hr hcenter hpair,
    tree_two_point_hull_card G ht,hpair]

def tripodCellParameters (A B C : ℕ) (x : ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if x.1=0 then (A,B,C,A) else if x.1=A then (A,B,C,x.2)
  else if x.1=B then (B,A,C,x.2) else (C,A,B,x.2)

open Finset SimpleGraph in
theorem tripod_single_extra_metric_orbit_rank {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (ht : G.IsTree) (o : V) (A B C : ℕ) (hc : 0<C) (hbc : C ≤ B) (hab : B ≤ A)
    (S : Finset (ℕ × ℕ)) (valid : ∀ x ∈ S, tripodValid A B C x) (t : (ℕ × ℕ) → Fin 4 → V)
    (hmetric : ∀ x ∈ S, let (a,b,c,r) := tripodCellParameters A B C x
      (∀ i, G.dist o (t x i)= ![a,b,c,a-r] i) ∧
      (∀ i j, G.dist (t x i) (t x j)=tripodTokenPairDistance a b c r i j))
    (w : (ℕ × ℕ) → ℚ) (obs : ∀ Q : ℕ → ℕ → ℚ, (∑ x ∈ S, w x *
      ∑ p : Equiv.Perm (Fin 4), Q (tripodGraphRecord G (t x) p).1 (tripodGraphRecord G (t x) p).2)=0) :
    ∀ x ∈ S, w x=0 := by
  apply tripod_ordered_four_token_column_rank A B C hc hbc hab S valid w
  intro Q
  have hh (x) (hx : x∈S) :
      (∑ p : Equiv.Perm (Fin 4),Q (tripodGraphRecord G (t x) p).1 (tripodGraphRecord G (t x) p).2) =
      2*tripodCellColumn A B C x Q := by
    have hm := hmetric x hx
    have hv := valid x hx
    dsimp only [tripodCellParameters] at hm
    unfold tripodCellColumn
    split_ifs at * <;> apply tripod_metric_permutation_column G ht o _ _ _ _ _ _ hm.1 hm.2 <;>
      rcases hv with he|⟨hl,hr⟩ <;> first | omega | simp_all
  have h := obs Q
  have he := sum_congr (s₁:=S) rfl (fun x hx => congrArg (w x * ·) (hh x hx))
  rw [he] at h
  simp_rw [mul_left_comm (w _) (2:ℚ)] at h
  rw [←mul_sum] at h
  linarith
