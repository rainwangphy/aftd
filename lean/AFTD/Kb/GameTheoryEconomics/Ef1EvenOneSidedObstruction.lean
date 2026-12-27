import AFTD.Prelude

/-!
# ef1_even_one_sided_obstruction

Topic: fair_division   Node: 034a711018ef

Provenance: helper lemma. Obstruction to strengthening the monochromatic deletion method for OP-4560. Experiment 82785 supplied the five-item model. The auxiliary model_valid checks an explicit valuation satisfying the hypotheses for every n.

For even n at least four with n+1 items, let all agents use the same valuation. All singletons have distinct values below empty, and every larger set beats empty. In every allocation, some observer requires a deletion from its own slot for one comparison and a deletion from a rival slot for another, or fails even with either option. Thus fixing a deletion side separately for each observer cannot guarantee EF1.
-/

namespace EfOneSided
open Finset

/-- An explicit common valuation realizing the three hypotheses. -/
noncomputable def model (n : ℕ) (S : Finset (Fin (n+1))) : ℝ :=
  if S = ∅ then ((n+1 : ℕ) : ℝ)
  else if S.card = 1 then ((∑ g ∈ S, g.val : ℕ) : ℝ)
  else ((n+2 : ℕ) : ℝ)

lemma model_valid (n : ℕ) :
    (∀ x y : Fin (n+1), x ≠ y → model n {x} ≠ model n {y}) ∧
    (∀ x : Fin (n+1), model n {x} < model n ∅) ∧
    (∀ S : Finset (Fin (n+1)), 2 ≤ S.card → model n ∅ < model n S) := by
  refine ⟨?_,?_,?_⟩
  · intro x y ne e
    have h : x.val = y.val := by simpa [model] using e
    exact ne (Fin.ext h)
  · intro x
    have h : (x.val : ℝ) < ((n+1 : ℕ) : ℝ) := Nat.cast_lt.mpr x.isLt
    simpa [model] using h
  intro S hs
  have hn : S ≠ ∅ := by
    intro e
    simp [e] at hs
  have h1 : S.card ≠ 1 := by omega
  have h : ((n+1 : ℕ) : ℝ) < ((n+2 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
  simpa [model,hn,h1] using h

variable {n : ℕ} {A : Fin n → Finset (Fin (n+1))}
    {v : Finset (Fin (n+1)) → ℝ} {S : Finset (Fin (n+1))}

/-- Outside any specified slot there is still a slot with at most one item. -/
lemma another (hn : 4 ≤ n) (tot : (∑ i, (A i).card) = n+1) (i : Fin n) :
    ∃ j, j ≠ i ∧ (A j).card ≤ 1 := by
  by_contra! miss
  have eq : (∑ j ∈ univ.erase i, (A j).card) + (A i).card = n+1 :=
    (sum_erase_add univ (fun j => (A j).card) (mem_univ i)).trans tot
  have h : (n-1)*2 ≤ ∑ j ∈ univ.erase i, (A j).card := by
    calc
      (n-1)*2 = ∑ _j ∈ univ.erase i, (2 : ℕ) := by simp
      _ ≤ _ := sum_le_sum (fun j hj => miss j (mem_erase.mp hj).1)
  omega

lemma large (tot : (∑ i, (A i).card) = n+1) : ∃ l, 2 ≤ (A l).card := by
  by_contra! miss
  have h : (∑ i, (A i).card) ≤ ∑ _i : Fin n, (1 : ℕ) :=
    sum_le_sum (fun i _ => by have := miss i; omega)
  rw [tot] at h
  simpa using h

lemma oddSingle (he : Even n) (tot : (∑ i, (A i).card) = n+1)
    (cap : ∀ i, (A i).card ≤ 2) : ∃ i, (A i).card = 1 := by
  by_contra miss
  have double (i : Fin n) : (A i).card = 2 * ((A i).card / 2) := by
    have h := cap i
    have e : (A i).card ≠ 1 := fun g => miss ⟨i,g⟩
    omega
  have h : n+1 = 2 * (∑ i, (A i).card / 2) := by
    calc
      n+1 = ∑ i, (A i).card := tot.symm
      _ = ∑ i, 2 * ((A i).card / 2) := sum_congr rfl (fun i _ => double i)
      _ = _ := by rw [Finset.mul_sum]
  obtain ⟨m,hm⟩ := he
  omega

lemma small (hs : ∀ x, v {x} < v ∅) (h : S.card ≤ 1) : v S ≤ v ∅ := by
  rcases Nat.eq_zero_or_pos S.card with e|e
  · rw [card_eq_zero.mp e]
  obtain ⟨x,hx⟩ := card_eq_one.mp (show S.card = 1 by omega)
  rw [hx]
  exact (hs x).le

lemma smallErase (hs : ∀ x, v {x} < v ∅) (h : S.card ≤ 1) (x : Fin (n+1)) :
    v S ≤ v (S.erase x) := by
  by_cases e : x ∈ S
  · have z : (S.erase x).card = 0 := by rw [card_erase_of_mem e]; omega
    rw [card_eq_zero.mp z]
    exact small hs h
  rw [erase_eq_of_notMem e]

lemma smallUnequal (hd : ∀ x y, x ≠ y → v {x} ≠ v {y}) (hs : ∀ x, v {x} < v ∅)
    {i j : Fin n} (hi : (A i).card = 1) (hj : (A j).card ≤ 1)
    (dis : Disjoint (A i) (A j)) : v (A i) ≠ v (A j) := by
  obtain ⟨x,hx⟩ := card_eq_one.mp hi
  rcases Nat.eq_zero_or_pos (A j).card with h|h
  · rw [hx,card_eq_zero.mp h]
    exact (hs x).ne
  obtain ⟨y,hy⟩ := card_eq_one.mp (show (A j).card = 1 by omega)
  rw [hx,hy] at dis ⊢
  exact hd x y (fun g => disjoint_left.mp dis (mem_singleton_self x) (mem_singleton.mpr g))

end EfOneSided

open EfOneSided Finset in
theorem ef1_even_one_sided_obstruction (n : ℕ) (hn : 4 ≤ n) (he : Even n)
    (v : Finset (Fin (n+1)) → ℝ)
    (hd : ∀ x y : Fin (n+1), x ≠ y → v {x} ≠ v {y})
    (hs : ∀ x : Fin (n+1), v {x} < v ∅)
    (hp : ∀ S : Finset (Fin (n+1)), 2 ≤ S.card → v ∅ < v S)
    (A : Fin n → Finset (Fin (n+1)))
    (dis : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (tot : (∑ i, (A i).card) = n+1) :
    ∃ i j l : Fin n, v (A i) < v (A j) ∧ (∀ x, v (A i) < v ((A j).erase x)) ∧
      v (A i) < v (A l) ∧ ∀ x, v ((A i).erase x) < v (A l) := by
  obtain ⟨l,hl⟩ := large tot
  have own (i : Fin n) (hi : (A i).card ≤ 1) :
      v (A i) < v (A l) ∧ ∀ x, v ((A i).erase x) < v (A l) :=
    ⟨lt_of_le_of_lt (small hs hi) (hp _ hl),
      fun x => lt_of_le_of_lt (small (S:=(A i).erase x) hs (card_erase_le.trans hi)) (hp _ hl)⟩
  by_cases cap : ∀ j, (A j).card ≤ 2
  · obtain ⟨i,hi⟩ := oddSingle he tot cap
    obtain ⟨j,ji,hj⟩ := another hn tot i
    have ne := smallUnequal hd hs hi hj (dis i j (Ne.symm ji))
    rcases lt_or_gt_of_ne ne with g|g
    · exact ⟨i,j,l,g,fun x => lt_of_lt_of_le g (smallErase hs hj x),own i hi.le⟩
    exact ⟨j,i,l,g,fun x => lt_of_lt_of_le g (smallErase hs hi.le x),own j hj⟩
  push Not at cap
  obtain ⟨j,hj⟩ := cap
  obtain ⟨i,_,hi⟩ := another hn tot j
  have high := hp (A j) (by omega)
  refine ⟨i,j,l,lt_of_le_of_lt (small hs hi) high,?_,own i hi⟩
  intro x
  exact lt_of_le_of_lt (small hs hi) (hp ((A j).erase x) (le_trans (by omega : 2 ≤ (A j).card - 1)
    pred_card_le_card_erase))
