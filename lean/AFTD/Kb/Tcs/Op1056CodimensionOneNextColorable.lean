import AFTD.Prelude
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Support

/-!
# op1056_codimension_one_next_colorable

Topic: combinatorics   Node: b7e1e64a8bb1

Provenance: helper lemma. The distance-support degree method in https://arxiv.org/html/2611.03956, Lemma 5.10.

In any product of at least two nontrivial complete graphs, every code of minimum distance at least n−1 has its exact-distance-(n−1) conflict graph colorable using one plus the product degree colors.
-/

def op1056_codimension_one_next_colorable_remove_val
    (m : ℕ) (hm : 2 ≤ m) (x v : Fin m) : Fin (m - 1) :=
  if h : v.val < x.val then
    ⟨v.val, by have hv := v.isLt; have hx := x.isLt; omega⟩
  else
    ⟨v.val - 1, by have hv := v.isLt; have hx := x.isLt; omega⟩

lemma op1056_codimension_one_next_colorable_remove_val_inj_on_ne
    (m : ℕ) (hm : 2 ≤ m) (x v w : Fin m)
    (hv : v ≠ x) (hw : w ≠ x)
    (h : op1056_codimension_one_next_colorable_remove_val m hm x v =
      op1056_codimension_one_next_colorable_remove_val m hm x w) : v = w := by
  apply Fin.ext
  unfold op1056_codimension_one_next_colorable_remove_val at h
  split_ifs at h <;> have hval := congrArg Fin.val h <;> simp at hval <;> omega

theorem op1056_codimension_one_next_colorable_greedy {α : Type*} [DecidableEq α]
    (R : α → α → Prop) [DecidableRel R] (D : ℕ)
    (hsym : ∀ x y, R x y → R y x) (hirr : ∀ x, ¬ R x x)
    (S : Finset α)
    (hdeg : ∀ x ∈ S, (S.filter (fun y => y ≠ x ∧ R x y)).card ≤ D) :
    ∃ c : α → Fin (1 + D), ∀ x ∈ S, ∀ y ∈ S, R x y → c x ≠ c y := by
  classical
  have main : ∀ S : Finset α,
      (∀ x ∈ S, (S.filter (fun y => y ≠ x ∧ R x y)).card ≤ D) →
      ∃ c : α → Fin (1 + D), ∀ x ∈ S, ∀ y ∈ S, R x y → c x ≠ c y := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro _
        refine ⟨fun _ => 0, ?_⟩
        simp
    | insert v s hv ih =>
        intro hdeg
        have hdeg_s : ∀ x ∈ s, (s.filter (fun y => y ≠ x ∧ R x y)).card ≤ D := by
          intro x hx
          refine (Finset.card_le_card ?_).trans (hdeg x (Finset.mem_insert_of_mem hx))
          intro y hy
          simp only [Finset.mem_filter] at hy ⊢
          exact ⟨Finset.mem_insert_of_mem hy.1, hy.2⟩
        obtain ⟨c, hc⟩ := ih hdeg_s
        let B : Finset (Fin (1 + D)) := (s.filter (fun y => R v y)).image c
        have hBcard : B.card ≤ D := by
          refine (Finset.card_image_le).trans ?_
          refine (Finset.card_le_card ?_).trans (hdeg v (Finset.mem_insert_self v s))
          intro y hy
          simp only [Finset.mem_filter] at hy ⊢
          exact ⟨Finset.mem_insert_of_mem hy.1, (fun h => hv (h ▸ hy.1)), hy.2⟩
        have hBlt : B.card < (Finset.univ : Finset (Fin (1 + D))).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hBlt
        let c' : α → Fin (1 + D) := fun x => if x = v then k else c x
        refine ⟨c', ?_⟩
        intro x hx y hy hR
        by_cases hxv : x = v
        · have hRvy : R v y := hxv ▸ hR
          by_cases hyv : y = v
          · rw [hyv] at hRvy
            exact (hirr v hRvy).elim
          · have hys : y ∈ s := by
              rw [Finset.mem_insert] at hy
              exact hy.resolve_left hyv
            have hyB : c y ∈ B := by
              simp only [B, Finset.mem_image, Finset.mem_filter]
              exact ⟨y, ⟨hys, hRvy⟩, rfl⟩
            have hx' : c' x = k := by simp [c', hxv]
            have hy' : c' y = c y := by simp [c', hyv]
            rw [hx', hy']
            exact fun h => hk (h ▸ hyB)
        · have hxs : x ∈ s := by
              rw [Finset.mem_insert] at hx
              exact hx.resolve_left hxv
          by_cases hyv : y = v
          · have hRxv : R x v := hyv ▸ hR
            have hvx : R v x := hsym x v hRxv
            have hxB : c x ∈ B := by
              simp only [B, Finset.mem_image, Finset.mem_filter]
              exact ⟨x, ⟨hxs, hvx⟩, rfl⟩
            have hx' : c' x = c x := by simp [c', hxv]
            have hy' : c' y = k := by simp [c', hyv]
            rw [hx', hy']
            exact fun h => hk (h ▸ hxB)
          · have hys : y ∈ s := by
              rw [Finset.mem_insert] at hy
              exact hy.resolve_left hyv
            simpa only [c', if_neg hxv, if_neg hyv] using hc x hxs y hys hR
  exact main S hdeg

theorem op1056_codimension_one_next_colorable_degree_bound
    (n : ℕ) (hn : 2 ≤ n)
    (a : Fin n → ℕ) (ha : ∀ i, 2 ≤ a i)
    (C : Finset (∀ i, Fin (a i)))
    (hsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → n - 2 < hammingDist x y)
    (x : ∀ i, Fin (a i)) :
    (C.filter (fun y => y ≠ x ∧ hammingDist x y = n - 1)).card ≤ ∑ i, (a i - 1) := by
  classical
  let σ : Equiv.Perm (Fin n) := finRotate n
  have hσfix : ∀ i : Fin n, σ i ≠ i := by
    intro i
    have hsupp : i ∈ σ.support := by
      have h := support_finRotate_of_le hn
      simp only [σ]
      rw [h]
      simp
    exact Equiv.Perm.mem_support.mp hsupp
  let agreeSet : (∀ i, Fin (a i)) → Finset (Fin n) := fun y =>
    Finset.univ.filter (fun i => x i = y i)
  have agreeCard : ∀ y : ∀ i, Fin (a i), hammingDist x y = n - 1 → (agreeSet y).card = 1 := by
    intro y h
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n => x i = y i)
    have hpart' : (agreeSet y).card + hammingDist x y = n := by
      simpa [agreeSet, hammingDist, Fintype.card_fin] using hpart
    omega
  let N := C.filter (fun y => y ≠ x ∧ hammingDist x y = n - 1)
  let coord : {y // y ∈ N} → Fin n := fun y =>
    (Finset.card_eq_one.mp (agreeCard y.1 (Finset.mem_filter.mp y.2).2.2)).choose
  have coord_spec : ∀ y : {y // y ∈ N}, agreeSet y.1 = {coord y} := by
    intro y
    exact (Finset.card_eq_one.mp (agreeCard y.1 (Finset.mem_filter.mp y.2).2.2)).choose_spec
  have coord_agree : ∀ y : {y // y ∈ N}, x (coord y) = y.1 (coord y) := by
    intro y
    have hmem : coord y ∈ agreeSet y.1 := by
      rw [coord_spec y]
      simp
    simpa [agreeSet] using hmem
  have coord_unique : ∀ y : {y // y ∈ N}, ∀ i : Fin n, x i = y.1 i → i = coord y := by
    intro y i hi
    have hmem : i ∈ agreeSet y.1 := by simp [agreeSet, hi]
    rw [coord_spec y] at hmem
    simpa using hmem
  have coord_sigma_ne : ∀ y : {y // y ∈ N}, y.1 (σ (coord y)) ≠ x (σ (coord y)) := by
    intro y heq
    have heq' : x (σ (coord y)) = y.1 (σ (coord y)) := heq.symm
    have hsame := coord_unique y (σ (coord y)) heq'
    exact hσfix (coord y) hsame
  let ρ : {y // y ∈ N} → (Σ i : Fin n, Fin (a (σ i) - 1)) :=
    fun y => ⟨coord y,
      op1056_codimension_one_next_colorable_remove_val
        (a (σ (coord y))) (ha (σ (coord y))) (x (σ (coord y))) (y.1 (σ (coord y)))⟩
  have hinj : Function.Injective ρ := by
    intro y z hρ
    apply Subtype.ext
    have hyM := Finset.mem_filter.mp y.2
    have hzM := Finset.mem_filter.mp z.2
    have hyC : y.1 ∈ C := hyM.1
    have hzC : z.1 ∈ C := hzM.1
    have hci : coord y = coord z := congrArg Sigma.fst hρ
    dsimp only [ρ] at hρ
    rw [← hci] at hρ
    have hval : op1056_codimension_one_next_colorable_remove_val
          (a (σ (coord y))) (ha (σ (coord y)))
          (x (σ (coord y))) (y.1 (σ (coord y))) =
        op1056_codimension_one_next_colorable_remove_val
          (a (σ (coord y))) (ha (σ (coord y)))
          (x (σ (coord y))) (z.1 (σ (coord y))) := by
      injection hρ
    have hz_sigma_ne' : z.1 (σ (coord y)) ≠ x (σ (coord y)) := by
      rw [hci]
      exact coord_sigma_ne z
    have hyzσ : y.1 (σ (coord y)) = z.1 (σ (coord y)) :=
      op1056_codimension_one_next_colorable_remove_val_inj_on_ne _ _ _ _ _
        (coord_sigma_ne y) hz_sigma_ne' hval
    have hz_agree' : x (coord y) = z.1 (coord y) := by
      rw [hci]
      exact coord_agree z
    have hyz_i : y.1 (coord y) = z.1 (coord y) := by
      rw [← coord_agree y, hz_agree']
    by_contra hyz
    have hsep_yz := hsep y.1 hyC z.1 hzC hyz
    have hdist_le : hammingDist y.1 z.1 ≤ n - 2 := by
      have hsub : (Finset.univ.filter (fun j : Fin n => y.1 j ≠ z.1 j)) ⊆
          ((Finset.univ : Finset (Fin n)).erase (coord y)).erase (σ (coord y)) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · intro hjs
          apply hj
          rw [hjs]
          exact hyzσ
        · intro hji
          apply hj
          rw [hji]
          exact hyz_i
      have hcard : (((Finset.univ : Finset (Fin n)).erase (coord y)).erase (σ (coord y))).card = n - 2 := by
        have hmem : σ (coord y) ∈ (Finset.univ : Finset (Fin n)).erase (coord y) := by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          exact hσfix (coord y)
        rw [Finset.card_erase_of_mem hmem]
        rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
        simp [Fintype.card_fin]
        omega
      have := Finset.card_le_card hsub
      simpa [hammingDist, hcard] using this
    omega
  have hle : Fintype.card {y // y ∈ N} ≤ Fintype.card (Σ i : Fin n, Fin (a (σ i) - 1)) :=
    Fintype.card_le_of_injective ρ hinj
  rw [Fintype.card_coe] at hle
  have htarget : Fintype.card (Σ i : Fin n, Fin (a (σ i) - 1)) = ∑ i, (a i - 1) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Equiv.sum_comp σ (fun i => a i - 1)
  simpa [N, htarget] using hle

theorem op1056_codimension_one_next_colorable (n : ℕ) (hn : 2 ≤ n)
    (a : Fin n → ℕ) (ha : ∀ i, 2 ≤ a i)
    (C : Finset (∀ i, Fin (a i)))
    (hsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → n - 2 < hammingDist x y) :
    ∃ f : (∀ i, Fin (a i)) → Fin (1 + ∑ i, (a i - 1)),
      ∀ x ∈ C, ∀ y ∈ C, hammingDist x y = n - 1 → f x ≠ f y := by
  classical
  let R : (∀ i, Fin (a i)) → (∀ i, Fin (a i)) → Prop :=
    fun x y => hammingDist x y = n - 1
  have hsym : ∀ x y, R x y → R y x := by
    intro x y h
    change hammingDist y x = n - 1
    rw [hammingDist_comm]
    exact h
  have hirr : ∀ x, ¬ R x x := by
    intro x h
    change hammingDist x x = n - 1 at h
    rw [hammingDist_self] at h
    omega
  have hdeg : ∀ x ∈ C, (C.filter (fun y => y ≠ x ∧ R x y)).card ≤ ∑ i, (a i - 1) := by
    intro x _
    exact op1056_codimension_one_next_colorable_degree_bound n hn a ha C hsep x
  exact op1056_codimension_one_next_colorable_greedy R (∑ i, (a i - 1)) hsym hirr C hdeg
