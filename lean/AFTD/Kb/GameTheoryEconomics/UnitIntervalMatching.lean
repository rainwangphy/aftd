import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# unit_interval_matching

Topic: social_choice   Node: ca05b44804dd

Provenance: helper lemma. OP-3476, arXiv:2612.15764 §10, Conjecture 1, https://arxiv.org/pdf/2612.15764#page=17. Interval construction for matching equal multiplicities of positive and negative deviations. Empty rows are allowed.

Let s be a nondecreasing vector of natural numbers on Fin k. There is a permutation p of Fin k such that for each j in Fin k the number of rows i with s(i) ≤ j ≤ i is p(j)+1 minus s(p(j)) using truncated subtraction.
-/

theorem unit_interval_matching (k : ℕ) (s : Fin k → ℕ)
    (hs : Monotone s) :
    ∃ p : Equiv.Perm (Fin k), ∀ j,
      (Finset.univ.filter fun i : Fin k => s i ≤ j.val ∧ j.val < i.val + 1).card =
        (p j).val + 1 - s (p j) := by
  classical
  let cols (j : Fin k) := Finset.univ.filter fun i : Fin k => s i ≤ j.val ∧ j.val < i.val + 1
  let c (j : Fin k) := (cols j).card
  let r (i : Fin k) := i.val + 1 - s i
  have shift (j : Fin k) (t : ℕ) : t < c j ↔ ∃ i : Fin k, i.val = j.val + t ∧ t < r i := by
    constructor
    · intro gt
      by_contra hn
      have tiny : (cols j).card ≤ (Finset.range t).card := by
        apply Finset.card_le_card_of_injOn (fun i : Fin k => i.val - j.val)
        · intro i hi
          have ⟨a,b⟩ := (Finset.mem_filter.mp hi).2
          apply Finset.mem_range.mpr
          by_contra! hh
          let x : Fin k := ⟨j.val + t,by omega⟩
          have hxi : x ≤ i := by change j.val + t ≤ i.val; omega
          have hx := hs hxi
          apply hn
          refine ⟨x,rfl,?_⟩
          unfold r
          have : x.val = j.val + t := rfl
          omega
        · intro i hi l hl e
          have := (Finset.mem_filter.mp hi).2
          have := (Finset.mem_filter.mp hl).2
          dsimp at e
          omega
      rw [Finset.card_range] at tiny
      exact gt.not_ge tiny
    · rintro ⟨i,hi,hr⟩
      have sub : Finset.Icc j i ⊆ cols j := by
        intro x hx
        obtain ⟨a,b⟩ := Finset.mem_Icc.mp hx
        have := hs b
        simp only [r] at hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
      have := Finset.card_le_card sub
      rw [Fin.card_Icc] at this
      unfold c
      omega
  have tail (t : ℕ) :
      (Finset.univ.filter fun j => t < c j).card =
      (Finset.univ.filter fun i => t < r i).card := by
    have ok (j) (h : j ∈ Finset.univ.filter fun j => t < c j) : j.val + t < k := by
      obtain ⟨i,hi,_⟩ := (shift j t).mp (Finset.mem_filter.mp h).2
      omega
    refine Finset.card_bij (fun j hj => (⟨j.val+t,ok j hj⟩ : Fin k)) ?_ ?_ ?_
    · intro j hj
      obtain ⟨i,hi,hr⟩ := (shift j t).mp (Finset.mem_filter.mp hj).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rwa [show (⟨j.val+t,ok j hj⟩ : Fin k) = i from Fin.ext hi.symm]
    · intro i _ j _ e
      have ee := congrArg Fin.val e
      dsimp at ee
      omega
    · intro i hi
      have hr : t < r i := (Finset.mem_filter.mp hi).2
      have le : t ≤ i.val := by unfold r at hr; omega
      let j : Fin k := ⟨i.val-t, by omega⟩
      have e : i.val = j.val + t := by dsimp [j]; omega
      have hj := (shift j t).mpr ⟨i,e,hr⟩
      exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,Fin.ext e.symm⟩
  have splitCard (g : Fin k → ℕ) (t : ℕ) :
      (Finset.univ.filter fun i => g i = t).card +
        (Finset.univ.filter fun i => t < g i).card =
        (Finset.univ.filter fun i => t ≤ g i).card := by
    have h := Finset.card_filter_add_card_filter_not
      (s:=Finset.univ.filter fun i => t ≤ g i) (fun i => g i = t)
    simp only [Finset.filter_filter] at h
    simpa only [show ∀ i, (t ≤ g i ∧ g i = t) ↔ g i = t by intro; omega,
      show ∀ i, (t ≤ g i ∧ ¬ g i = t) ↔ t < g i by intro; omega] using h
  have eqCard (t : ℕ) : Fintype.card {i // c i = t} = Fintype.card {i // r i = t} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    apply Nat.add_right_cancel (m := (Finset.univ.filter fun i => t < c i).card)
    rw [splitCard c t,tail t,splitCard r t]
    cases t with
    | zero => simp
    | succ a => simpa only [Nat.succ_le_iff] using tail a
  let e (t : ℕ) := Fintype.equivOfCardEq (eqCard t)
  exact ⟨Equiv.ofFiberEquiv e, fun j => (Equiv.ofFiberEquiv_map e j).symm⟩
