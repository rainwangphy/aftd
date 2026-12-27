import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# balanced_chain_vc_interpolate

Topic: combinatorics   Node: cf05c755d936

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, on the size question in Section 7 of arXiv:2612.39219.

If H contains each union of a member of F with a label-order initial segment of a member of F, also allowing empty or full endpoints in these unions, any saturated chain can be replaced by one in H agreeing at every rank originally belonging to F and at both endpoints.
-/

open Finset in
theorem balanced_chain_vc_interpolate {n : ℕ} (F H : Finset (Finset (Fin n)))
    (hc : ∀ X ∈ insert ∅ (insert univ F), ∀ Y ∈ insert ∅ (insert univ F),
      ∀ i : ℕ, X ∪ (Y.filter fun x => x.val < i) ∈ H)
    (A : Fin (n+1) → Finset (Fin n)) (ha : Monotone A)
    (sz : ∀ i, (A i).card = i.val) :
    ∃ B : Fin (n+1) → Finset (Fin n), Monotone B ∧
      (∀ i, B i ∈ H ∧ (B i).card = i.val) ∧
      ∀ i, A i ∈ insert ∅ (insert univ F) → B i = A i := by
  classical
  let P := fun i => A i ∈ insert ∅ (insert univ F)
  have start : P 0 := by
    have h0 : A 0 = ∅ := card_eq_zero.mp (sz 0)
    simp [P,h0]
  have finish : P (Fin.last n) := by
    have hend : A (Fin.last n) = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [sz,card_univ,Fintype.card_fin,Fin.val_last]
    simp [P,hend]
  -- Take the nearest checkpoint on each side, allowing equality.
  have left (i : Fin (n+1)) : ∃ l, P l ∧ l ≤ i ∧ ∀ j, P j → j ≤ i → j ≤ l := by
    let S := univ.filter fun j => P j ∧ j ≤ i
    have ne : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_univ _,start,Fin.zero_le _⟩⟩
    have top := (mem_filter.mp (S.max'_mem ne)).2
    exact ⟨S.max' ne,top.1,top.2,fun j hj le => S.le_max' j (mem_filter.mpr ⟨mem_univ _,hj,le⟩)⟩
  have right (i : Fin (n+1)) : ∃ r, P r ∧ i ≤ r ∧ ∀ j, P j → i ≤ j → r ≤ j := by
    let S := univ.filter fun j => P j ∧ i ≤ j
    have ne : S.Nonempty :=
      ⟨Fin.last n,mem_filter.mpr ⟨mem_univ _,finish,Fin.le_last _⟩⟩
    have bot := (mem_filter.mp (S.min'_mem ne)).2
    exact ⟨S.min' ne,bot.1,bot.2,fun j hj le => S.min'_le j (mem_filter.mpr ⟨mem_univ _,hj,le⟩)⟩
  choose L pL lo latest using left
  choose R pR hi earliest using right
  let path := fun (X Y : Finset (Fin n)) (t : ℕ) => X ∪ (Y.filter fun x => x.val < t)
  have ordered (X Y : Finset (Fin n)) {s t : ℕ} (st : s ≤ t) :
      path X Y s ⊆ path X Y t := by
    apply union_subset_union_right
    intro x hx
    obtain ⟨hy,hx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hy,lt_of_lt_of_le hx st⟩
  -- Each increase of the cutoff introduces at most one element.
  have step (X Y : Finset (Fin n)) (t : ℕ) :
      (path X Y (t+1)).card ≤ (path X Y t).card + 1 := by
    let U := univ.filter fun x : Fin n => x.val = t
    have small : U.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      exact Fin.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    have inc : path X Y (t+1) ⊆ path X Y t ∪ U := by
      intro x hx
      rcases mem_union.mp hx with h | h
      · exact mem_union_left _ (mem_union_left _ h)
      obtain ⟨hy,lt⟩ := mem_filter.mp h
      by_cases e : x.val = t
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hy,by omega⟩))
    exact (card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add_left small _))
  have reach (i : Fin (n+1)) : ∃ t, (path (A (L i)) (A (R i)) t).card = i.val := by
    let f := fun t => (path (A (L i)) (A (R i)) t).card
    have h0 : f 0 ≤ i.val := by
      have e : path (A (L i)) (A (R i)) 0 = A (L i) := by
        ext x
        simp [path]
      unfold f
      rw [e,sz]
      exact lo i
    have hit : ∃ t, i.val ≤ f t := by
      have s : A (R i) ⊆ path (A (L i)) (A (R i)) n := by
        intro x hx
        exact mem_union_right _ (mem_filter.mpr ⟨hx,x.isLt⟩)
      refine ⟨n, le_trans ?_ (card_le_card s)⟩
      rw [sz]
      exact hi i
    refine ⟨Nat.find hit,le_antisymm ?_ (Nat.find_spec hit)⟩
    change f (Nat.find hit) ≤ i.val
    cases e : Nat.find hit with
    | zero => exact h0
    | succ t =>
      have hprev : ¬ i.val ≤ f t := Nat.find_min hit (show t < Nat.find hit by rw [e]; omega)
      exact (step _ _ t).trans (Nat.succ_le_of_lt (lt_of_not_ge hprev))
  choose cut size using reach
  let B := fun i => path (A (L i)) (A (R i)) (cut i)
  have lower (i) : A (L i) ⊆ B i := subset_union_left
  have upper (i) : B i ⊆ A (R i) :=
    union_subset (ha ((lo i).trans (hi i))) (filter_subset _ _)
  refine ⟨B,?_,fun i => ⟨hc _ (pL i) _ (pR i) (cut i),size i⟩,?_⟩
  · intro i j ij
    by_cases sep : R i ≤ L j
    · exact (upper i).trans ((ha sep).trans (lower j))
    -- Without a checkpoint separating i and j, both ranks lie on the same path.
    have jl : L j ≤ i := le_of_not_ge (fun h => sep (earliest i _ (pL j) h))
    have ir : j ≤ R i := le_of_not_ge (fun h => sep (latest j _ (pR i) h))
    have el : L i = L j :=
      le_antisymm (latest j _ (pL i) ((lo i).trans ij)) (latest i _ (pL j) jl)
    have er : R i = R j :=
      le_antisymm (earliest i _ (pR j) (ij.trans (hi j))) (earliest j _ (pR i) ir)
    rcases le_total (cut i) (cut j) with h | h
    · unfold B
      rw [el,er]
      exact ordered _ _ h
    · have sub : B j ⊆ B i := by
        unfold B
        rw [el,er]
        exact ordered _ _ h
      have le : (B i).card ≤ (B j).card := (size i).trans_le (le_trans ij (size j).ge)
      exact (eq_of_subset_of_card_le sub le).symm.subset
  · intro i pi
    have eq : L i = i := le_antisymm (lo i) (latest i i pi le_rfl)
    have sub : A i ⊆ B i := by simpa only [eq] using lower i
    exact (eq_of_subset_of_card_le sub ((size i).trans (sz i).symm).le).symm
