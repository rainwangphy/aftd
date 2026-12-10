import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsIndependenceSystem
import AFTD.Kb.GameTheoryEconomics.IsKSystemOn
import AFTD.Kb.Optimization.KSystemFeasibleCardLeMulBasis

/-!
# p_system_prefix_partition

Topic: submodular   Node: 55458a26202d

Provenance: formalization of a published result. Source: arXiv:2612.12415 Lemma 5

Combinatorial Prefix Partition for p-Systems (arXiv:2612.12415, Lemma 5). Let α be a type with decidable equality, I an independence system on Finset α, p a natural number, and E a finite subset of α on which I is a p-system (is_k_system_on I (p : ℝ) E). Let s : Fin t → α be an injective sequence whose image is contained in E, and let T ⊆ E be a finite subset such that I T holds and the image of s is a basis of (image s univ ∪ T). Then there exists a family of pairwise disjoint finite subsets T_part : Fin t → Finset α partitioning T (so univ.biUnion T_part = T) such that for every i : Fin t, |T_part i| ≤ p, and for every e ∈ T_part i, e is not in the prefix (univ.filter (· < i)).image s and insert e ((univ.filter (· < i)).image s) satisfies I.
-/

open Finset

/-- The set of elements of `U \ A` whose addition to `A` keeps independence. -/
private noncomputable def psp_ext_set {α : Type*} [DecidableEq α] (I : Finset α → Prop) (A U : Finset α) :
    Finset α := by
  classical
  exact (U \ A).filter (fun e => I (insert e A))

/-- A subset of `psp_ext_set I A U` of size `min p |psp_ext_set I A U|`. -/
private noncomputable def psp_pick {α : Type*} [DecidableEq α] (I : Finset α → Prop) (p : ℕ)
    (A U : Finset α) : Finset α :=
  if h : p ≤ (psp_ext_set I A U).card then (Finset.exists_subset_card_eq h).choose
  else psp_ext_set I A U

/-- `psp_pick` is contained in the extendable set. -/
private lemma psp_pick_subset {α : Type*} [DecidableEq α] (I : Finset α → Prop) (p : ℕ)
    (A U : Finset α) : psp_pick I p A U ⊆ psp_ext_set I A U := by
  unfold psp_pick
  split_ifs with h
  · exact (Finset.exists_subset_card_eq h).choose_spec.1
  · exact subset_rfl

/-- `psp_pick` has at most `p` elements. -/
private lemma psp_pick_card_le {α : Type*} [DecidableEq α] (I : Finset α → Prop) (p : ℕ)
    (A U : Finset α) : (psp_pick I p A U).card ≤ p := by
  unfold psp_pick
  split_ifs with h
  · exact le_of_eq (Finset.exists_subset_card_eq h).choose_spec.2
  · exact le_of_lt (Nat.not_le.1 h)

/-- When the extendable set has at least `p` elements, `psp_pick` has exactly `p`. -/
private lemma psp_pick_card_of_le {α : Type*} [DecidableEq α] (I : Finset α → Prop) (p : ℕ)
    (A U : Finset α) (h : p ≤ (psp_ext_set I A U).card) : (psp_pick I p A U).card = p := by
  unfold psp_pick
  rw [dif_pos h]
  exact (Finset.exists_subset_card_eq h).choose_spec.2

/-- When the extendable set has fewer than `p` elements, `psp_pick` is that whole set. -/
private lemma psp_pick_eq_of_not_le {α : Type*} [DecidableEq α] (I : Finset α → Prop) (p : ℕ)
    (A U : Finset α) (h : ¬ p ≤ (psp_ext_set I A U).card) : psp_pick I p A U = psp_ext_set I A U := by
  unfold psp_pick
  rw [dif_neg h]

/-- Membership in `psp_pick`: inside `U`, outside `A`, and extending `A` independently. -/
private lemma psp_pick_mem {α : Type*} [DecidableEq α] (I : Finset α → Prop) (p : ℕ)
    (A U : Finset α) {e : α} (he : e ∈ psp_pick I p A U) : e ∈ U ∧ e ∉ A ∧ I (insert e A) := by
  have h := psp_pick_subset I p A U he
  simp only [psp_ext_set, Finset.mem_filter, Finset.mem_sdiff] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Characterization of the extendable set. -/
private lemma psp_ext_set_mem {α : Type*} [DecidableEq α] (I : Finset α → Prop) (A U : Finset α)
    {e : α} : e ∈ psp_ext_set I A U ↔ e ∈ U ∧ e ∉ A ∧ I (insert e A) := by
  simp [psp_ext_set, Finset.mem_filter, Finset.mem_sdiff, and_assoc]

/-- The prefix of an injective sequence has exactly `n` elements. -/
private lemma psp_pref_card {α : Type*} [DecidableEq α] {t : ℕ} (s : Fin t → α)
    (hs : Function.Injective s) :
    ∀ n ≤ t, ((univ.filter (fun k : Fin t => (k:ℕ) < n)).image s).card = n := by
  intro n hn
  rw [Finset.card_image_of_injOn (fun a _ b _ hab => hs hab)]
  have hfilter : (univ.filter (fun k : Fin t => (k:ℕ) < n))
      = (univ : Finset (Fin n)).image (fun k : Fin n => (⟨k.1, lt_of_lt_of_le k.2 hn⟩ : Fin t)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hk
      exact ⟨⟨k.1, hk⟩, by simp⟩
    · rintro ⟨a, -, rfl⟩
      simp
  rw [hfilter, Finset.card_image_of_injOn]
  · simp
  · intro a _ b _ hab
    have h : (a : ℕ) = (b : ℕ) := congrArg (fun x : Fin t => (x : ℕ)) hab
    exact Fin.ext h

open Finset in
/-- Combinatorial Prefix Partition for p-Systems (arXiv:2612.12415 Lemma 5): partition of T into parts of size at most p extending prefixes of S. -/
theorem p_system_prefix_partition {α : Type*} [DecidableEq α]
    (I : Finset α → Prop) (hI : is_independence_system I)
    (p : ℕ) (E : Finset α) (hp : is_k_system_on I (p : ℝ) E)
    {t : ℕ} (s : Fin t → α) (hs : Function.Injective s)
    (T : Finset α) (hT : I T)
    (hSE : univ.image s ⊆ E) (hTE : T ⊆ E)
    (hbasis : univ.image s ⊆ univ.image s ∪ T ∧ I (univ.image s) ∧
      ∀ B' : Finset α, B' ⊆ univ.image s ∪ T → I B' → univ.image s ⊆ B' → B' = univ.image s) :
    ∃ T_part : Fin t → Finset α,
      (∀ i j : Fin t, i ≠ j → Disjoint (T_part i) (T_part j)) ∧
      univ.biUnion T_part = T ∧
      (∀ i : Fin t, (T_part i).card ≤ p) ∧
      ∀ (i : Fin t) (e : α), e ∈ T_part i →
        e ∉ (univ.filter (· < i)).image s ∧ I (insert e ((univ.filter (· < i)).image s)) := by
  classical
  let S : Finset α := univ.image s
  have hSe : S ⊆ E := hSE
  have hIS : I S := hbasis.2.1
  have hbas : S ⊆ S ∪ T ∧ I S ∧ ∀ B' : Finset α, B' ⊆ S ∪ T → I B' → S ⊆ B' → B' = S :=
    ⟨Finset.subset_union_left, hIS, hbasis.2.2⟩
  have hcardS : S.card = t := by
    show (univ.image s).card = t
    rw [Finset.card_image_of_injective univ hs, Finset.card_univ, Fintype.card_fin]
  let pref : ℕ → Finset α := fun n => (univ.filter (fun k : Fin t => (k : ℕ) < n)).image s
  have pref_sub : ∀ n, pref n ⊆ S := by
    intro n e he
    show e ∈ univ.image s
    simp only [pref, Finset.mem_image] at he
    obtain ⟨k, -, hk⟩ := he
    exact Finset.mem_image.2 ⟨k, Finset.mem_univ k, hk⟩
  have pref_indep : ∀ n, I (pref n) := fun n => hI.2 S (pref n) hIS (pref_sub n)
  have pref_card : ∀ n ≤ t, (pref n).card = n := fun n hn => psp_pref_card s hs n hn
  have pref_fin : ∀ i : Fin t, pref (i:ℕ) = (univ.filter (· < i)).image s := by
    intro i
    show (univ.filter (fun k : Fin t => (k : ℕ) < (i:ℕ))).image s = (univ.filter (· < i)).image s
    congr 1
  let W : ℕ → Finset α := fun j => Nat.rec T (fun j Wj => Wj \ psp_pick I p (pref (t - 1 - j)) Wj) j
  have W_zero : W 0 = T := rfl
  have W_succ : ∀ j, W (j+1) = W j \ psp_pick I p (pref (t - 1 - j)) (W j) := fun j => rfl
  let Tp : Fin t → Finset α := fun i => psp_pick I p (pref (i:ℕ)) (W (t - 1 - (i:ℕ)))
  have hTpsubW : ∀ j : Fin t, Tp j ⊆ W (t - 1 - (j:ℕ)) := fun j =>
    (psp_pick_subset I p (pref (j:ℕ)) (W (t - 1 - (j:ℕ)))).trans
      (fun x hx => ((psp_ext_set_mem I (pref (j:ℕ)) (W (t - 1 - (j:ℕ)))).1 hx).1)
  have W_sub : ∀ j, W j ⊆ T := by
    intro j
    induction j with
    | zero => exact subset_rfl
    | succ k ih =>
      rw [W_succ k]
      exact (Finset.sdiff_subset).trans ih
  have hcardW : ∀ j, j ≤ t → (W j).card ≤ p * (t - j) := by
    intro j
    induction j with
    | zero =>
      intro _
      show T.card ≤ p * t
      have hST : S ∪ T ⊆ E := Finset.union_subset hSe hTE
      have h := k_system_feasible_card_le_mul_basis I hI (p:ℝ) E hp (S ∪ T) S T hST hbas Finset.subset_union_right hT
      rw [hcardS] at h
      exact_mod_cast h
    | succ k ih =>
      intro hk
      have hkt : k < t := by omega
      have ihk := ih (by omega)
      by_cases hcase : p ≤ (psp_ext_set I (pref (t - 1 - k)) (W k)).card
      · have hpicksub : psp_pick I p (pref (t - 1 - k)) (W k) ⊆ W k :=
          (psp_pick_subset I p _ _).trans (fun x hx => ((psp_ext_set_mem I (pref (t - 1 - k)) (W k)).1 hx).1)
        have hTpc : (psp_pick I p (pref (t - 1 - k)) (W k)).card = p :=
          psp_pick_card_of_le I p _ _ hcase
        have hcs : (W (k+1)).card + (psp_pick I p (pref (t - 1 - k)) (W k)).card = (W k).card := by
          rw [W_succ k]
          exact Finset.card_sdiff_add_card_eq_card hpicksub
        have hmul : p * (t - k) = p * (t - (k+1)) + p := by
          have h1 : t - k = (t - (k+1)) + 1 := by omega
          rw [h1, Nat.mul_add, Nat.mul_one]
        omega
      · have hpick : psp_pick I p (pref (t - 1 - k)) (W k) = psp_ext_set I (pref (t - 1 - k)) (W k) :=
          psp_pick_eq_of_not_le I p _ _ hcase
        have hkey : ∀ e ∈ W (k+1), e ∉ pref (t - 1 - k) → ¬ I (insert e (pref (t - 1 - k))) := by
          intro e he heA hIe
          rw [W_succ k, hpick, Finset.mem_sdiff] at he
          exact he.2 ((psp_ext_set_mem I _ _).2 ⟨he.1, heA, hIe⟩)
        have hbas' : pref (t - 1 - k) ⊆ pref (t - 1 - k) ∪ W (k+1) ∧ I (pref (t - 1 - k)) ∧
            ∀ B' : Finset α, B' ⊆ pref (t - 1 - k) ∪ W (k+1) → I B' → pref (t - 1 - k) ⊆ B' →
              B' = pref (t - 1 - k) := by
          refine ⟨Finset.subset_union_left, pref_indep _, ?_⟩
          intro B' hB' hIB' hsub'
          refine Finset.Subset.antisymm ?_ hsub'
          intro e he
          by_contra heA
          have heU : e ∈ pref (t - 1 - k) ∪ W (k+1) := hB' he
          rw [Finset.mem_union] at heU
          have heW : e ∈ W (k+1) := by
            rcases heU with h | h
            · exact absurd h heA
            · exact h
          refine hkey e heW heA ?_
          exact hI.2 B' _ hIB' (by
            intro x hx
            rcases Finset.mem_insert.1 hx with rfl | hx
            · exact he
            · exact hsub' hx)
        have hsubE : pref (t - 1 - k) ∪ W (k+1) ⊆ E :=
          Finset.union_subset ((pref_sub _).trans hSe) ((W_sub (k+1)).trans hTE)
        have hkmain := k_system_feasible_card_le_mul_basis I hI (p:ℝ) E hp
          (pref (t - 1 - k) ∪ W (k+1)) (pref (t - 1 - k)) (W (k+1)) hsubE hbas'
          Finset.subset_union_right (hI.2 T (W (k+1)) hT (W_sub (k+1)))
        have hfin : (W (k+1)).card ≤ p * (pref (t - 1 - k)).card := by exact_mod_cast hkmain
        have hArith : (pref (t - 1 - k)).card = t - (k+1) := by
          rw [pref_card _ (by omega)]
          omega
        rw [hArith] at hfin
        exact hfin
  have hWiff : ∀ j, j ≤ t → ∀ e : α, e ∈ W j ↔ e ∈ T ∧ ∀ i : Fin t, e ∈ Tp i → (i : ℕ) < t - j := by
    intro j
    induction j with
    | zero =>
      intro _ e
      rw [W_zero]
      constructor
      · intro he
        exact ⟨he, fun i _ => by simp⟩
      · intro h
        exact h.1
    | succ k ih =>
      intro hk e
      have hkt : k < t := by omega
      have ihk := ih (by omega)
      let ii : Fin t := ⟨t - 1 - k, by omega⟩
      have hii : (ii : ℕ) = t - 1 - k := rfl
      have hstep : W (k+1) = W k \ Tp ii := by
        rw [W_succ k]
        congr 1
        show psp_pick I p (pref (t - 1 - k)) (W k) = psp_pick I p (pref (↑ii)) (W (t - 1 - (↑ii)))
        rw [show t - 1 - (↑ii) = k from by omega]
      rw [hstep, Finset.mem_sdiff]
      constructor
      · rintro ⟨heW, heii⟩
        obtain ⟨heT, hc⟩ := (ihk e).1 heW
        refine ⟨heT, fun i hi => ?_⟩
        have h1 : (i:ℕ) < t - k := hc i hi
        by_contra hcon
        have h2 : i = ii := Fin.ext (by omega)
        rw [h2] at hi
        exact heii hi
      · rintro ⟨heT, hc⟩
        have hmem : e ∈ W k := by
          refine (ihk e).2 ⟨heT, fun i hi => ?_⟩
          have := hc i hi
          omega
        refine ⟨hmem, ?_⟩
        intro h
        have := hc ii h
        omega
  have hWt : W t = ∅ := by
    have h := hcardW t le_rfl
    rw [Nat.sub_self, Nat.mul_zero] at h
    exact Finset.card_eq_zero.1 (Nat.le_zero.1 h)
  refine ⟨Tp, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro e hi hj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hiW : e ∈ W (t - 1 - (i:ℕ)) := hTpsubW i hi
      have hcond := (hWiff (t - 1 - (i:ℕ)) (by omega) e).1 hiW
      have h2 := hcond.2 j hj
      have hi1 : t - (t - 1 - (i:ℕ)) = (i:ℕ) + 1 := by omega
      have hlt' : (i:ℕ) < (j:ℕ) := hlt
      omega
    · have hjW : e ∈ W (t - 1 - (j:ℕ)) := hTpsubW j hj
      have hcond := (hWiff (t - 1 - (j:ℕ)) (by omega) e).1 hjW
      have h2 := hcond.2 i hi
      have hj1 : t - (t - 1 - (j:ℕ)) = (j:ℕ) + 1 := by omega
      have hlt' : (j:ℕ) < (i:ℕ) := hlt
      omega
  · ext e
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨i, -, hi⟩
      exact W_sub (t - 1 - (i:ℕ)) (hTpsubW i hi)
    · intro he
      by_contra hcon
      have hmem : e ∈ W t := by
        refine (hWiff t le_rfl e).2 ⟨he, fun i hi => ?_⟩
        exact absurd ⟨i, Finset.mem_univ i, hi⟩ hcon
      rw [hWt] at hmem
      exact absurd hmem (by simp)
  · intro i
    exact psp_pick_card_le I p (pref (i:ℕ)) (W (t - 1 - (i:ℕ)))
  · intro i e he
    exact ⟨by rw [← pref_fin i]; exact (psp_pick_mem I p _ _ he).2.1,
           by rw [← pref_fin i]; exact (psp_pick_mem I p _ _ he).2.2⟩
