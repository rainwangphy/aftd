import AFTD.Prelude

/-!
# ejr_pool_order_overrun

Topic: social_choice   Node: 3922fd9d9569

Provenance: helper lemma. IN-3681, OP-22. The global reserve insertion algorithm from experiments 96460 and 96464 is refuted in 96515 and 96517. Use two disjoint copies of a six-type path with vertex populations 1,4,5,5,4,1 each. Compare the aggregate constraint in ejr_pair_reserves. Only the mixed demands through size nine are used.

On two copies of the five-edge path in EJRPathOrder there do not exist priority vectors p,q and sequences X,Y of edge counts satisfying adheres p X and adheres q Y whose combined count at size nine is at most nine. The capacities are 1,2,1,2,1, edge populations 5,9,10,9,5, and the electorate size is 40. For each edge the counts start at zero and at each size one through nine equal the maximum of the preceding count and the positive shortfall of the current capped lower quota after crediting the larger number of hits at either endpoint from strictly earlier edges in that priority order.
-/

namespace EJRPathOrder
open Finset
abbrev Position := Fin 5
abbrev Row := Position → ℕ
def weights : Row := ![5,9,10,9,5]
def capacity : Row := ![1,2,1,2,1]
def demand (i : Position) (k : ℕ) := min (capacity i) (k*weights i/40)
def prior (p x : Row) (a i : Position) := if p a < p i then x a else 0
def given (p x : Row) : Row :=
  ![prior p x 1 0, max (prior p x 0 1) (prior p x 2 1),
    max (prior p x 1 2) (prior p x 3 2),max (prior p x 4 3) (prior p x 2 3),prior p x 3 4]

def adheres (p : Row) (X : ℕ → Row) : Prop :=
  (∀ i, X 0 i = 0) ∧ ∀ k, k < 9 → ∀ i,
    X (k+1) i = max (X k i) (demand i (k+1) - given p (X (k+1)) i)

lemma sizes {p : Row} {X : ℕ → Row} (ok : adheres p X) (i : Position) (k : ℕ) (hk : k ≤ 9) :
    X k i ≤ demand i k ∧ ∀ j ≤ k, X j i ≤ X k i := by
  induction k with
  | zero => exact ⟨by rw [ok.1]; omega,fun j h => by rw [Nat.eq_zero_of_le_zero h]⟩
  | succ k ih =>
    obtain ⟨le,h⟩ := ih (by omega)
    have grow : demand i k ≤ demand i (k+1) := min_le_min le_rfl
      (Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    refine ⟨?_,?_⟩
    · rw [ok.2 k hk]
      omega
    intro j hj
    rcases hj.eq_or_lt with eq|lt
    · rw [eq]
    exact (h j (by omega)).trans (by rw [ok.2 k hk]; exact le_max_left _ _)

lemma started {p : Row} {X : ℕ → Row} (ok : adheres p X) (i : Position)
    (k : ℕ) (hk : k ≤ 9) (pos : 0 < X k i) :
    ∃ j ≤ k, given p (X j) i < demand i j := by
  induction k with
  | zero => rw [ok.1] at pos; omega
  | succ k ih =>
    by_cases old : 0 < X k i
    · obtain ⟨j,h,t⟩ := ih (by omega) old
      exact ⟨j,by omega,t⟩
    exact ⟨k+1,le_rfl,by rw [ok.2 k hk] at pos; omega⟩

lemma centre {p : Row} {X : ℕ → Row} (ok : adheres p X) : 1 ≤ X 4 2 := by
  have a : X 4 1 ≤ 0 := (sizes ok 1 4 (by decide)).1
  have b : X 4 3 ≤ 0 := (sizes ok 3 4 (by decide)).1
  have step : X 4 2 = max (X 3 2) (1 - max (prior p (X 4) 1 2) (prior p (X 4) 3 2)) :=
    ok.2 3 (by decide) 2
  unfold prior at step
  split_ifs at step <;> omega

lemma side {p : Row} {X : ℕ → Row} (ok : adheres p X) (u d : Position)
    (cu : capacity u = 1) (c8 : demand u 8 = 1) (cd : capacity d = 2) (wd : weights d = 9)
    (outer : ∀ x, given p x u = prior p x d u)
    (inner : ∀ x, given p x d = max (prior p x u d) (prior p x 2 d)) :
    2 ≤ X 9 u + X 9 d := by
  have one : X 9 u ≤ 1 := (sizes ok u 9 le_rfl).1.trans ((min_le_left _ _).trans_eq cu)
  have two : X 9 2 ≤ 1 := (sizes ok 2 9 le_rfl).1
  have s := ok.2 8 (by decide) d
  rw [inner,show demand d 9 = 2 by rw [demand,cd,wd]; decide] at s
  norm_num at s
  by_cases y : 0 < X 9 u
  · unfold prior at s
    split_ifs at s <;> omega
  have z := ok.2 7 (by decide) u
  rw [outer,c8] at z
  norm_num at z
  have h := (sizes ok u 9 le_rfl).2 8 (by decide)
  have xd : 0 < X 8 d := by unfold prior at z; split at z <;> omega
  obtain ⟨j,le,high⟩ := started ok d 8 (by decide) xd
  rw [inner,demand,cd,wd] at high
  have e : 4 ≤ j := by omega
  have c := (centre ok).trans ((sizes ok 2 j (by omega)).2 _ e)
  unfold prior at high s
  split_ifs at high s <;> omega

lemma cost {p : Row} {X : ℕ → Row} (ok : adheres p X) : 5 ≤ ∑ i, X 9 i := by
  have l := side ok 0 1 rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
  have r := side ok 4 3 rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
  have c := (centre ok).trans ((sizes ok 2 9 le_rfl).2 4 (by decide))
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change 5 ≤ X 9 0 + (X 9 1 + (X 9 2 + (X 9 3 + X 9 4)))
  omega
end EJRPathOrder

open EJRPathOrder Finset

theorem ejr_pool_order_overrun :
    ¬ ∃ (p q : Row) (X Y : ℕ → Row), adheres p X ∧ adheres q Y ∧
      (∑ i, X 9 i) + (∑ i, Y 9 i) ≤ 9 := by
  rintro ⟨p,q,X,Y,h,t,le⟩
  have a := cost h
  have b := cost t
  omega
