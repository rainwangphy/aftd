import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.UnitBallotsOfThreeRanks
import AFTD.Kb.GameTheoryEconomics.UnitBallotPrefixSlack
import AFTD.Kb.Tcs.TournamentDegreeVectorRealizable
import AFTD.Kb.GameTheoryEconomics.BordaScore
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# unit_ballots_of_grouped_pairing

Topic: social_choice   Node: 38e3af9ea8bd

Provenance: helper lemma. OP-3476, Section 10, Conjecture 1 of arXiv:2612.15764, https://arxiv.org/pdf/2612.15764#page=17. This is a helper for a construction by assigning one low slot and a pair of other slots to each candidate, counting opponents ranked below.

Fix n. Assume the grouped pairing property for every monotone list e of n natural numbers whose prefix sums dominate the zero-based indices with equality on the full list and which has no jump of two at an adjacent pair ending at j with n minus j divisible by three. The property reserves floor((n minus one minus i) divided by three) for each i and assigns two more ranks in Fin n of at least floor(n divided by three), with row sum n minus one plus e(i) and total multiplicity three per rank. Then every nondecreasing tournament outdegree sequence d on Fin n has three ballots with no unanimous comparison and scores n minus one plus d.
-/

theorem unit_ballots_of_grouped_pairing (n : ℕ)
    (pair : (∀ e : Fin n → ℕ, Monotone e →
      (∀ k : ℕ, 0 ≤ ∑ i : Fin n, if i.val < k then (e i : ℤ) - i.val else 0) →
      (∑ i : Fin n, ((e i : ℤ) - i.val)) = 0 →
      (∀ i j : Fin n, i.val + 1 = j.val → (n - j.val) % 3 = 0 → e j ≠ e i + 2) →
      ∃ a b : Fin n → Fin n,
        (∀ i, n/3 ≤ (a i).val ∧ n/3 ≤ (b i).val) ∧
        (∀ i, (n-1-i.val)/3 + (a i).val + (b i).val = n-1+e i) ∧
        ∀ j : Fin n, (∑ i : Fin n, ((if (n-1-i.val)/3 = j.val then 1 else 0) +
          (if a i = j then 1 else 0) + (if b i = j then 1 else 0))) = 3))
    (d : Fin n → ℕ) (hs : Monotone d) (h : tournament_degree_vector_realizable n d) :
    ∃ P : Fin 3 → Equiv.Perm (Fin n),
      (∀ x y : Fin n, x ≠ y → ∃ v : Fin 3, P v x < P v y) ∧
      ∀ x : Fin n, borda_score 3 n P x = n - 1 + d x := by
  classical
  let R (i j : Fin n) := i.val + 1 = j.val ∧ (n - j.val) % 3 = 0 ∧ d j = d i + 2
  have sep (i j k : Fin n) (a : R i j) (b : R j k) : False := by
    unfold R at *
    omega
  let S (i j : Fin n) := R i j ∨ R j i ∨ (i = j ∧ ∀ x, ¬ R i x ∧ ¬ R x i)
  have ex (i : Fin n) : ∃ j : Fin n, S i j := by
    by_cases l : ∃ j, R i j
    · obtain ⟨j,hj⟩ := l
      exact ⟨j,Or.inl hj⟩
    by_cases r : ∃ j, R j i
    · obtain ⟨j,hj⟩ := r
      exact ⟨j,Or.inr (Or.inl hj)⟩
    exact ⟨i,Or.inr (Or.inr ⟨rfl,fun x => ⟨fun z => l ⟨x,z⟩,fun z => r ⟨x,z⟩⟩⟩)⟩
  choose p sp using ex
  have fwd (i j : Fin n) (z : R i j) : p i = j ∧ p j = i := by
    constructor
    · rcases sp i with a|a|a
      · exact Fin.ext (a.1.symm.trans z.1)
      · exact (sep _ _ _ a z).elim
      · exact ((a.2 j).1 z).elim
    · rcases sp j with a|a|a
      · exact (sep _ _ _ z a).elim
      · have := a.1
        have := z.1
        omega
      · exact ((a.2 i).2 z).elim
  have inv (i) : p (p i) = i := by
    rcases sp i with a|a|a
    · exact (fwd _ _ a).2
    · exact (fwd _ _ a).1
    · rw [← a.1,← a.1]
  let P : Equiv.Perm (Fin n) := ⟨p,p,inv,inv⟩
  let t (i : Fin n) : Fin n := ⟨(n-1-i.val)/3,by omega⟩
  let e (i : Fin n) := d i + (t i).val - (t (p i)).val
  have transfer (i j) (a : R i j) :
      e i = d i + 1 ∧ e j + 1 = d j ∧ e i = e j ∧ (t i).val = (t j).val + 1 := by
    unfold e
    rw [(fwd i j a).1,(fwd i j a).2]
    unfold R at a
    simp only [t]
    omega
  have fix (i) (hi : i = p i) : e i = d i := by simp [e,← hi]
  have eq (i) : e i + (t (p i)).val = d i + (t i).val := by
    rcases sp i with a|a|a
    · have := transfer _ _ a
      omega
    · have := transfer _ _ a
      omega
    · rw [fix i a.1,← a.1]
  have upper (i j) (ij : i < j) : e i ≤ d j := by
    rcases sp i with a|a|a
    · have := transfer _ _ a
      have x := a.1
      have y := a.2.2
      have := hs (show p i ≤ j by omega)
      omega
    · have := transfer _ _ a
      exact le_trans (by omega) (hs ij.le)
    · rw [fix i a.1]
      exact hs ij.le
  have es : Monotone e := by
    intro i j ij
    rcases ij.eq_or_lt with eq'|lt
    · exact le_of_eq (congrArg e eq')
    rcases sp j with a|a|a
    · have := transfer _ _ a
      exact le_trans (upper i j lt) (by omega)
    · have x := a.1
      by_cases u : i = p j
      · exact le_of_eq (u ▸ (transfer _ _ a).2.2.1)
      have := transfer _ _ a
      exact le_trans (upper i (p j) (by omega)) (by omega)
    · rw [fix j a.1]
      exact upper i j lt
  have good (i j : Fin n) (ij : i.val + 1 = j.val) (m : (n-j.val)%3 = 0) :
      e j ≠ e i + 2 := by
    by_cases u : d j = d i + 2
    · have := transfer i j ⟨ij,m,u⟩
      omega
    have fi : i = p i := by
      rcases sp i with a|a|a
      · have : p i = j := Fin.ext (a.1.symm.trans ij)
        exact (u (this ▸ a.2.2)).elim
      · have := a.2.1
        omega
      · exact a.1
    have fj : j = p j := by
      rcases sp j with a|a|a
      · have := a.2.1
        have := a.1
        omega
      · have := a.1
        have : p j = i := by omega
        exact (u (this ▸ a.2.2)).elim
      · exact a.1
    rwa [fix i fi,fix j fj]
  obtain ⟨hp,hz⟩ := unit_ballot_prefix_slack n d h
  have ep (k : ℕ) : 0 ≤ ∑ i : Fin n, if i.val < k then (e i : ℤ) - i.val else 0 := by
    let Δ (i : Fin n) := (if i.val < k then (e i : ℤ) - i.val else 0) -
      (if i.val < k then (d i : ℤ) - i.val else 0)
    have nn (i) : 0 ≤ Δ i + Δ (P i) := by
      change 0 ≤ Δ i + Δ (p i)
      unfold Δ
      rcases sp i with a|a|a
      · have := transfer _ _ a
        have := a.1
        split_ifs <;> omega
      · have := transfer _ _ a
        have := a.1
        split_ifs <;> omega
      · rw [← a.1,fix i a.1]
        simp
    have w := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => nn i)
    rw [Finset.sum_add_distrib,Equiv.sum_comp P Δ] at w
    unfold Δ at w
    rw [Finset.sum_sub_distrib] at w
    have := hp k
    omega
  have ez : (∑ i : Fin n, ((e i : ℤ) - i.val)) = 0 := by
    have w : ∀ i, (e i : ℤ) - i.val =
        (d i : ℤ) - i.val + (t i).val - (t (P i)).val := by
      intro i
      have := eq i
      change (e i : ℤ) - i.val = (d i : ℤ) - i.val + (t i).val - (t (p i)).val
      omega
    simp_rw [w]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,hz,
      Equiv.sum_comp P (fun i => ((t i).val : ℤ))]
    omega
  obtain ⟨a,b,bd,tot,cnt⟩ := pair e es ep ez good
  apply unit_ballots_of_three_ranks n d (fun i => t (p i)) a b
  · intro i
    have := bd i
    simp only [Fin.le_def,t]
    omega
  · intro i j gap
    have ij : i < j := lt_of_not_ge (fun ji => by have := hs ji; omega)
    have close (x) : (p x).val ≤ x.val + 1 ∧ x.val ≤ (p x).val + 1 := by
      rcases sp x with u|u|u
      · have := u.1
        omega
      · have := u.1
        omega
      · rw [← u.1]
        omega
    have le : p i ≤ p j := by
      by_contra! bad
      have := close i
      have := close j
      have u : p i = j := by omega
      rcases sp i with z|z|z
      · have eq' := z.2.2
        rw [u] at eq'
        omega
      · have := z.1
        omega
      · have := z.1
        omega
    simp only [Fin.le_def,t]
    omega
  · intro i
    have := eq i
    have u := tot i
    simp only [t] at *
    omega
  · intro j
    have perm := Equiv.sum_comp P (fun i => if t i = j then (1:ℕ) else 0)
    change (∑ i, if t (p i) = j then 1 else 0) = ∑ i, if t i = j then 1 else 0 at perm
    simp only [Finset.sum_add_distrib,perm]
    simpa only [Finset.sum_add_distrib,t,Fin.ext_iff] using cnt j
