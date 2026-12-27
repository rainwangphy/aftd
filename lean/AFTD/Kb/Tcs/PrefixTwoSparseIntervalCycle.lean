import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# prefix_two_sparse_interval_cycle

Topic: combinatorics   Node: ed868901458b

Provenance: original. Related work: OP-4561, IN-2865. The one-sided interval condition of arXiv:2202.02217 section 4 and the transversal approach in section 3 of https://heguo.site/files/papers/intersectionsofmatroids.pdf. Finite cycle and missing filling-face certificate on the family of all legal incoming sets. For normalized transfers divide the weights and bound by four.

For every natural m at least four, there are weights taking values one and two on natural indices, and a subset U of size m+1 of the first 2m+1 indices. For each j in U give positive signs to U with j removed and negative signs elsewhere. Every half-open interval of the first 2m+1 indices then has signed sum at most m. Each set of m−1 natural indices is contained in an even number of these sets obtained by deleting one member of U. For some j in U, every strict superset Q of U with j removed within the first 2m+1 indices gives full signed sum greater than m when members of Q have positive signs and all others negative signs.
-/

open Finset

private theorem pf_ramp (m : ℕ) (hm : 4 ≤ m) :
    ∃ (T : Finset ℕ) (u : ℕ), T ⊆ range (2*m+1) ∧ T.card = m ∧
      u < 2*m+1 ∧ u ∉ T ∧
      (∀ l r : ℕ, l ≤ r → r ≤ 2*m+1 →
        (∑ i ∈ Ico l r, if i ∈ T then (2 : ℤ) else -1) ≤ (m : ℤ)) ∧
      (∑ i ∈ Ico 0 (2*m+1), if i ∈ T then (2 : ℤ) else -1) = (m : ℤ) - 1 ∧
      (∀ j ∈ T, ∀ l r : ℕ, l ≤ r → r ≤ 2*m+1 → u ∈ Ico l r → j ∉ Ico l r →
        (∑ i ∈ Ico l r, if i ∈ T then (2 : ℤ) else -1) ≤ (m : ℤ) - 2) := by
  -- Repeat (+2, -1) for m-1 pairs, then append (-1, -1, +2).
  let S := (range (m - 1)).image (fun j : ℕ => 2*j)
  let T := insert (2*m) S
  have hS (i : ℕ) : i ∈ S ↔ i + 2 < 2*m ∧ i = 2*(i/2) := by
    simp only [S, mem_image, mem_range]
    constructor
    · rintro ⟨j, hj, he⟩
      omega
    · intro hi
      exact ⟨i/2, by omega, by omega⟩
  have hT (i : ℕ) : i ∈ T ↔ i = 2*m ∨ i + 2 < 2*m ∧ i = 2*(i/2) := by
    simp only [T, mem_insert, hS]
  have hsub : T ⊆ range (2*m+1) := by
    intro i hi
    rw [hT] at hi
    rw [mem_range]
    omega
  have hcard : T.card = m := by
    have hout : 2*m ∉ S := by rw [hS]; omega
    have hinj : Function.Injective (fun j : ℕ => 2*j) := by
      intro i j hij
      change 2*i = 2*j at hij
      omega
    unfold T
    rw [card_insert_of_notMem hout]
    unfold S
    rw [card_image_of_injective _ hinj, card_range]
    omega
  have hu : 2*m-1 ∉ T := by rw [hT]; omega
  -- On the alternating part the prefix is 2k minus three per completed pair.
  let P (k : ℕ) : ℤ :=
    if k + 2 ≤ 2*m then 2*(k : ℤ) - 3*((k/2 : ℕ) : ℤ)
    else if k ≤ 2*m then 3*(m : ℤ) - 3 - (k : ℤ) else (m : ℤ) - 1
  have hstep (i : ℕ) (hi : i < 2*m+1) :
      (if i ∈ T then (2 : ℤ) else -1) = P (i+1) - P i := by
    simp only [hT, P]
    split_ifs <;> omega
  have hsum (l r : ℕ) (hl : l ≤ r) (hr : r ≤ 2*m+1) :
      (∑ i ∈ Ico l r, if i ∈ T then (2 : ℤ) else -1) = P r - P l := by
    calc
      _ = ∑ i ∈ Ico l r, (P (i+1) - P i) := by
        refine sum_congr rfl ?_
        intro i hi
        exact hstep i (lt_of_lt_of_le (mem_Ico.mp hi).2 hr)
      _ = _ := Finset.sum_Ico_sub P hl
  have hb (k : ℕ) : 0 ≤ P k ∧ P k ≤ (m : ℤ) := by
    unfold P
    split_ifs <;> omega
  have hp (k : ℕ) (hk : 0 < k) : 1 ≤ P k := by
    unfold P
    split_ifs <;> omega
  have hzero : P 0 = 0 := by unfold P; split_ifs <;> omega
  have hlast : P (2*m+1) = (m : ℤ) - 1 := by unfold P; split_ifs <;> omega
  have hprev : P (2*m) = (m : ℤ) - 3 := by unfold P; split_ifs <;> omega
  refine ⟨T, 2*m-1, hsub, hcard, by omega, hu, ?_, ?_, ?_⟩
  · intro l r hl hr
    rw [hsum l r hl hr]
    have hlo := (hb l).1
    have hhi := (hb r).2
    omega
  · rw [hsum 0 (2*m+1) (Nat.zero_le _) le_rfl, hzero, hlast, sub_zero]
  · intro j hj l r hl hr hmem hmiss
    rw [hsum l r hl hr]
    simp only [mem_Ico] at hmem hmiss
    have hjlt := mem_range.mp (hsub hj)
    by_cases hend : r = 2*m+1
    · have hpos : 0 < l := by omega
      have hpl := hp l hpos
      rw [hend, hlast]
      omega
    · have he : r = 2*m := by omega
      have hlo := (hb l).1
      rw [he, hprev]
      omega

open Finset

private theorem pf_cycle (m : ℕ) (U : Finset ℕ) (hu : U.card = m+1)
    (W : Finset ℕ) (hw : W.card + 1 = m) :
    Even (U.filter (fun j => W ⊆ U.erase j)).card := by
  by_cases h : W ⊆ U
  · have hf : U.filter (fun j => W ⊆ U.erase j) = U \ W := by
      ext j
      simp only [mem_filter, subset_erase, h, true_and, mem_sdiff]
    rw [hf, card_sdiff_of_subset h]
    exact ⟨1, by omega⟩
  · have hf : U.filter (fun j => W ⊆ U.erase j) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro j _ hj
      exact h (subset_erase.mp hj).1
    rw [hf, card_empty]
    exact ⟨0, rfl⟩

private theorem pf_adjust (w : ℕ → ℤ) (A F : Finset ℕ) (j : ℕ) (a : j ∉ A) :
    (∑ i ∈ F, if i ∈ insert j A then w i else -w i) =
    (∑ i ∈ F, if i ∈ A then w i else -w i) + (if j ∈ F then 2*w j else 0) := by
  have h : (if j ∈ F then 2*w j else 0) =
      ∑ i ∈ F, if j = i then 2*w j else 0 := by rw [sum_ite_eq]
  rw [h,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  by_cases b : j = i
  · subst i
    simp [a]; ring
  simp [Ne.symm b,b]

theorem prefix_two_sparse_interval_cycle (m : ℕ) (hm : 4 ≤ m) :
    ∃ (w : ℕ → ℤ) (U : Finset ℕ),
      (∀ i, w i = 1 ∨ w i = 2) ∧ U ⊆ Finset.range (2*m+1) ∧ U.card = m+1 ∧
      (∀ j ∈ U, ∀ l r : ℕ, l ≤ r → r ≤ 2*m+1 →
        (∑ i ∈ Finset.Ico l r, if i ∈ U.erase j then w i else -w i) ≤ (m:ℤ)) ∧
      (∀ W : Finset ℕ, W.card + 1 = m → Even (U.filter (fun j => W ⊆ U.erase j)).card) ∧
      ∃ j ∈ U, ∀ Q ⊆ Finset.range (2*m+1), U.erase j ⊂ Q →
        (m:ℤ) < ∑ i ∈ Finset.Ico 0 (2*m+1), if i ∈ Q then w i else -w i := by
  obtain ⟨T,u,sub,card,hu,nu,safe,full,hskip⟩ := pf_ramp m hm
  let w (i : ℕ) : ℤ := if i ∈ T then 2 else 1
  have wt (i) : w i = 1 ∨ w i = 2 := by unfold w; split <;> simp
  have rewriteT (F : Finset ℕ) :
      (∑ i ∈ F, if i ∈ T then w i else -w i) = ∑ i ∈ F, if i ∈ T then (2:ℤ) else -1 := by
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ T <;> simp [w,h]
  have sz : (insert u T).card = m+1 := by rw [card_insert_of_notMem nu,card]
  refine ⟨w,insert u T,wt,insert_subset (mem_range.mpr hu) sub,sz,?_,pf_cycle m _ sz,
    u,mem_insert_self _ _,?_⟩
  · intro j hj l r lr hr
    rcases mem_insert.mp hj with eq|inT
    · subst j
      rw [erase_insert nu,rewriteT]
      exact safe l r lr hr
    have ne : j ≠ u := by rintro rfl; exact nu inT
    have e : (insert u T).erase j = insert u (T.erase j) := by
      ext i
      simp only [mem_erase,mem_insert]
      grind
    have z := pf_adjust w (T.erase j) (Ico l r) j (notMem_erase _ _)
    rw [insert_erase inT,rewriteT] at z
    rw [e,pf_adjust w _ _ u (fun h => nu (mem_erase.mp h).2)]
    have wj : w j = 2 := if_pos inT
    have wu : w u = 1 := if_neg nu
    rw [wj] at z
    rw [wu]
    have b := safe l r lr hr
    split_ifs at z ⊢ <;> first | omega | (have v := hskip j inT l r lr hr (by assumption) (by assumption); omega)
  · intro Q hQ incl
    rw [erase_insert nu] at incl
    obtain ⟨i,iq,it⟩ := exists_of_ssubset incl
    have inside : i ∈ Ico 0 (2*m+1) := mem_Ico.mpr ⟨Nat.zero_le _,mem_range.mp (hQ iq)⟩
    have small := insert_subset iq (le_of_lt incl)
    have z := pf_adjust w T (Ico 0 (2*m+1)) i it
    rw [rewriteT,full,if_pos inside,show w i = 1 from if_neg it] at z
    refine lt_of_lt_of_le (b := ∑ t ∈ Ico 0 (2*m+1), if t ∈ insert i T then w t else -w t) ?_ ?_
    · omega
    refine sum_le_sum ?_
    intro t _
    have h := wt t
    by_cases e : t ∈ insert i T
    · rw [if_pos e,if_pos (small e)]
    rw [if_neg e]
    split <;> omega
