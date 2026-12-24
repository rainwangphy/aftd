import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_distinct_failure_lower_bound

Topic: fair_division   Node: 480f8a8ce549

Provenance: helper lemma. Sharpness construction in state/campaigns/subadditive_half_mms/many_rows.md, experiment 76219. For the general allocation question see arXiv:2612.31277 §4.

For every k ≥ 0 and n ≥ 1 there are k+3 agents each with n disjoint classes of goods governed by monotone self-dual rules, and a family of n^(k+1) label tuples with pairwise distinct predicates in each tuple but no disjoint winning sets.
-/

lemma mms_distinct_failure_lower_bound_majority_self_dual {α : Type} [DecidableEq α]
    (C : Finset α) (hodd : Odd C.card) :
    mms_self_dual C (fun S : Finset α => C.card < 2 * (S ∩ C).card) := by
  constructor
  · intro S T hST h
    have hcard : (S ∩ C).card ≤ (T ∩ C).card := by
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_inter] at hx ⊢
      exact ⟨hST hx.1, hx.2⟩
    omega
  · intro S
    have hle : (S ∩ C).card ≤ C.card := by
      apply Finset.card_le_card
      intro x hx
      exact (Finset.mem_inter.mp hx).2
    have hsub : (C \ S) ∩ C = C \ S := by
      rw [Finset.inter_eq_left]
      exact Finset.sdiff_subset
    dsimp only
    rw [hsub, Finset.card_sdiff]
    rcases hodd with ⟨r, hr⟩
    omega

theorem mms_distinct_failure_lower_bound (k n : ℕ) (hn : 0 < n) :
    ∃ (m : ℕ) (C : Fin (k+3) → Fin n → Finset (Fin m))
      (W : Fin (k+3) → Fin n → Finset (Fin m) → Prop)
      (E : Finset (Fin (k+3) → Fin n)),
      (∀ i, Pairwise fun j l => Disjoint (C i j) (C i l)) ∧
      (∀ i j, mms_self_dual (C i j) (W i j)) ∧
      (∀ p ∈ E, (Pairwise fun i j => W i (p i) ≠ W j (p j)) ∧
        ¬∃ X : Fin (k+3) → Finset (Fin m), (∀ i, W i (p i) (X i)) ∧
          Pairwise fun i j => Disjoint (X i) (X j)) ∧
      E.card = n^(k+1) := by
  classical
  let m := n * (k + 4)
  let block : Fin n → Fin (k + 4) → Fin m := fun j t => finProdFinEquiv (j, t)
  let fourGoods : Fin n → Finset (Fin m) := fun j =>
    (Finset.univ : Finset (Fin 4)).image (fun r : Fin 4 =>
      block j ⟨r.1, by omega⟩)
  let C : Fin (k + 3) → Fin n → Finset (Fin m) := fun a j =>
    Fin.addCases
      (fun i : Fin k => ({block j ⟨i.1 + 4, by omega⟩} : Finset (Fin m)))
      (fun t : Fin 3 => (fourGoods j).erase (block j ⟨t.1, by omega⟩))
      a
  let W : Fin (k + 3) → Fin n → Finset (Fin m) → Prop :=
    fun a j S => (C a j).card < 2 * (S ∩ C a j).card
  let triple : Fin n → Fin 3 → Fin n := fun j _ => j
  let toTuple : Fin n × (Fin k → Fin n) → (Fin (k + 3) → Fin n) :=
    fun x => Fin.append x.2 (triple x.1)
  let E : Finset (Fin (k + 3) → Fin n) :=
    (Finset.univ : Finset (Fin n × (Fin k → Fin n))).image toTuple

  have hcardfour : ∀ j, (fourGoods j).card = 4 := by
    intro j
    dsimp [fourGoods]
    rw [Finset.card_image_of_injective]
    · simp
    · intro r s h
      have hp := finProdFinEquiv.injective h
      have h2 : (⟨r.1, by omega⟩ : Fin (k + 4)) = ⟨s.1, by omega⟩ := congrArg Prod.snd hp
      have h3 : r.1 = s.1 := congrArg (fun z : Fin (k + 4) => z.val) h2
      exact Fin.ext h3

  have hCleft : ∀ (i : Fin k) (j : Fin n), (C (Fin.castAdd 3 i) j).card = 1 := by
    intro i j
    dsimp [C]
    simp

  have hCright : ∀ (t : Fin 3) (j : Fin n), (C (Fin.natAdd k t) j).card = 3 := by
    intro t j
    dsimp [C]
    simp only [Fin.addCases_right]
    rw [Finset.card_erase_of_mem]
    · rw [hcardfour j]
    · dsimp [fourGoods]
      rw [Finset.mem_image]
      refine ⟨⟨t.1, by omega⟩, Finset.mem_univ _, ?_⟩
      rfl

  have hCodd : ∀ a j, Odd (C a j).card := by
    intro a
    refine Fin.addCases (motive := fun a => ∀ j, Odd (C a j).card) ?_ ?_ a
    · intro i j
      rw [hCleft i j]
      exact ⟨0, rfl⟩
    · intro t j
      rw [hCright t j]
      exact ⟨1, rfl⟩

  refine ⟨m, C, W, E, ?_, ?_, ?_, ?_⟩
  · intro a
    refine Fin.addCases
      (motive := fun a => Pairwise fun j l => Disjoint (C a j) (C a l)) ?_ ?_ a
    · intro i j l hjl
      rw [Finset.disjoint_left]
      intro g hgj hgl
      dsimp [C] at hgj hgl
      rw [Fin.addCases_left] at hgj hgl
      simp only [Finset.mem_singleton] at hgj hgl
      have hp := finProdFinEquiv.injective (hgj.symm.trans hgl)
      exact hjl (congrArg Prod.fst hp)
    · intro t j l hjl
      rw [Finset.disjoint_left]
      intro g hgj hgl
      dsimp [C] at hgj hgl
      rw [Fin.addCases_right] at hgj hgl
      have hgj' : g ∈ fourGoods j := (Finset.mem_erase.mp hgj).2
      have hgl' : g ∈ fourGoods l := (Finset.mem_erase.mp hgl).2
      dsimp [fourGoods] at hgj' hgl'
      rw [Finset.mem_image] at hgj' hgl'
      rcases hgj' with ⟨r, -, hr⟩
      rcases hgl' with ⟨s, -, hs⟩
      have hp := finProdFinEquiv.injective (hr.trans hs.symm)
      exact hjl (congrArg Prod.fst hp)

  · intro a j
    exact mms_distinct_failure_lower_bound_majority_self_dual (C a j) (hCodd a j)

  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨⟨j, q⟩, -, rfl⟩
    have hp_left : ∀ i : Fin k, toTuple (j, q) (Fin.castAdd 3 i) = q i := by
      intro i
      dsimp [toTuple, triple]
      rw [Fin.append_left]
    have hp_right : ∀ t : Fin 3, toTuple (j, q) (Fin.natAdd k t) = j := by
      intro t
      dsimp [toTuple, triple]
      rw [Fin.append_right]

    have hLL : ∀ {i i' : Fin k}, i ≠ i' →
        W (Fin.castAdd 3 i) (q i) ≠ W (Fin.castAdd 3 i') (q i') := by
      intro i i' hii'
      let x : Fin m := block (q i) ⟨i.1 + 4, by omega⟩
      have hslot : (⟨i.1 + 4, by omega⟩ : Fin (k + 4)) ≠
          ⟨i'.1 + 4, by omega⟩ := by
        intro hs
        apply hii'
        apply Fin.ext
        have hv := congrArg (fun z : Fin (k + 4) => z.val) hs
        dsimp at hv
        omega
      have hxy : x ≠ block (q i') ⟨i'.1 + 4, by omega⟩ := by
        intro h
        apply hslot
        have hp' := finProdFinEquiv.injective h
        exact congrArg Prod.snd hp'
      have htrue : W (Fin.castAdd 3 i) (q i) {x} := by
        dsimp [x]
        dsimp [W, C]
        rw [Fin.addCases_left]
        simp
      have hfalse : ¬ W (Fin.castAdd 3 i') (q i') {x} := by
        dsimp [W, C]
        rw [Fin.addCases_left]
        simp [hxy]
      intro hfun
      rw [hfun] at htrue
      exact hfalse htrue

    have hLR : ∀ (i : Fin k) (t : Fin 3),
        W (Fin.castAdd 3 i) (q i) ≠ W (Fin.natAdd k t) j := by
      intro i t
      let x : Fin m := block (q i) ⟨i.1 + 4, by omega⟩
      have hxCnot : x ∉ C (Fin.natAdd k t) j := by
        dsimp [x, C]
        rw [Fin.addCases_right]
        intro hx
        have hxfour : (block (q i) ⟨i.1 + 4, by omega⟩ : Fin m) ∈ fourGoods j :=
          (Finset.mem_erase.mp hx).2
        dsimp [fourGoods] at hxfour
        rw [Finset.mem_image] at hxfour
        rcases hxfour with ⟨r, -, hr⟩
        have hp' := finProdFinEquiv.injective hr
        have hslot : (⟨r.1, by omega⟩ : Fin (k + 4)) =
            ⟨i.1 + 4, by omega⟩ := congrArg Prod.snd hp'
        have hv := congrArg (fun z : Fin (k + 4) => z.val) hslot
        dsimp at hv
        omega
      have htrue : W (Fin.castAdd 3 i) (q i) {x} := by
        dsimp [x, W, C]
        rw [Fin.addCases_left]
        simp
      have hfalse : ¬ W (Fin.natAdd k t) j {x} := by
        have hinter0 : ({x} ∩ C (Fin.natAdd k t) j).card = 0 := by
          rw [Finset.card_eq_zero]
          rw [Finset.eq_empty_iff_forall_notMem]
          intro y hy
          rw [Finset.mem_inter, Finset.mem_singleton] at hy
          exact hxCnot (hy.1 ▸ hy.2)
        dsimp [W]
        rw [hCright t j, hinter0]
        simp
      intro hfun
      rw [hfun] at htrue
      exact hfalse htrue

    have hRR : ∀ {t t' : Fin 3}, t ≠ t' →
        W (Fin.natAdd k t) j ≠ W (Fin.natAdd k t') j := by
      intro t t' ht
      let xT : Fin m := block j ⟨t.1, by omega⟩
      let xT' : Fin m := block j ⟨t'.1, by omega⟩
      let x3 : Fin m := block j ⟨3, by omega⟩
      have hxTT' : xT ≠ xT' := by
        intro h
        apply ht
        have hp' := finProdFinEquiv.injective h
        have hs : (⟨t.1, by omega⟩ : Fin (k + 4)) =
            ⟨t'.1, by omega⟩ := congrArg Prod.snd hp'
        exact Fin.ext (congrArg (fun z : Fin (k + 4) => z.val) hs)
      have hx3T : x3 ≠ xT := by
        intro h
        have hp' := finProdFinEquiv.injective h
        have hs : (⟨3, by omega⟩ : Fin (k + 4)) =
            ⟨t.1, by omega⟩ := congrArg Prod.snd hp'
        have hv := congrArg (fun z : Fin (k + 4) => z.val) hs
        dsimp at hv
        omega
      have hx3T' : x3 ≠ xT' := by
        intro h
        have hp' := finProdFinEquiv.injective h
        have hs : (⟨3, by omega⟩ : Fin (k + 4)) =
            ⟨t'.1, by omega⟩ := congrArg Prod.snd hp'
        have hv := congrArg (fun z : Fin (k + 4) => z.val) hs
        dsimp at hv
        omega
      have hmem_four : ∀ {u : Fin 3}, block j ⟨u.1, by omega⟩ ∈ fourGoods j := by
        intro u
        dsimp [fourGoods]
        rw [Finset.mem_image]
        exact ⟨⟨u.1, by omega⟩, Finset.mem_univ _, rfl⟩
      have hmem3 : x3 ∈ fourGoods j := by
        dsimp [x3, fourGoods]
        rw [Finset.mem_image]
        exact ⟨⟨3, by omega⟩, Finset.mem_univ _, rfl⟩
      have hxT'_in_Ct : xT' ∈ C (Fin.natAdd k t) j := by
        dsimp [C, xT']
        rw [Fin.addCases_right]
        exact Finset.mem_erase.mpr ⟨hxTT'.symm, hmem_four⟩
      have hx3_in_Ct : x3 ∈ C (Fin.natAdd k t) j := by
        dsimp [C, x3]
        rw [Fin.addCases_right]
        exact Finset.mem_erase.mpr ⟨hx3T, hmem3⟩
      have hxT'_notin_Ct' : xT' ∉ C (Fin.natAdd k t') j := by
        dsimp [C, xT']
        rw [Fin.addCases_right]
        intro h
        exact (Finset.mem_erase.mp h).1 rfl
      have hx3_in_Ct' : x3 ∈ C (Fin.natAdd k t') j := by
        dsimp [C, x3]
        rw [Fin.addCases_right]
        exact Finset.mem_erase.mpr ⟨hx3T', hmem3⟩
      have htrue : W (Fin.natAdd k t) j {xT', x3} := by
        dsimp [W]
        rw [hCright t j]
        have hsub : ({xT', x3} : Finset (Fin m)) ⊆
            {xT', x3} ∩ C (Fin.natAdd k t) j := by
          intro y hy
          simp only [Finset.mem_inter]
          refine ⟨hy, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact hxT'_in_Ct
          · exact hx3_in_Ct
        have hcard2 : (2 : ℕ) ≤ ({xT', x3} ∩ C (Fin.natAdd k t) j).card := by
          calc 2 = ({xT', x3} : Finset (Fin m)).card := (Finset.card_pair hx3T'.symm).symm
            _ ≤ _ := Finset.card_le_card hsub
        omega
      have hfalse : ¬ W (Fin.natAdd k t') j {xT', x3} := by
        dsimp [W]
        rw [hCright t' j]
        have hsub : ({xT', x3} ∩ C (Fin.natAdd k t') j) ⊆ {x3} := by
          intro y hy
          simp only [Finset.mem_inter] at hy
          have hyS : y = xT' ∨ y = x3 := by simpa using hy.1
          rcases hyS with rfl | rfl
          · exact False.elim (hxT'_notin_Ct' hy.2)
          · simp
        have hcardle : ({xT', x3} ∩ C (Fin.natAdd k t') j).card ≤ 1 := by
          calc _ ≤ ({x3} : Finset (Fin m)).card := Finset.card_le_card hsub
            _ = 1 := by simp
        omega
      intro hfun
      rw [hfun] at htrue
      exact hfalse htrue

    constructor
    · intro a
      refine Fin.addCases (motive := fun a =>
        ∀ b, a ≠ b → W a (toTuple (j, q) a) ≠ W b (toTuple (j, q) b)) ?_ ?_ a
      · intro i b
        refine Fin.addCases (motive := fun b =>
          Fin.castAdd 3 i ≠ b →
          W (Fin.castAdd 3 i) (toTuple (j, q) (Fin.castAdd 3 i)) ≠
            W b (toTuple (j, q) b)) ?_ ?_ b
        · intro i' hab
          have hii' : i ≠ i' := fun h => hab (by rw [h])
          rw [hp_left i, hp_left i']
          exact hLL hii'
        · intro t _
          rw [hp_left i, hp_right t]
          exact hLR i t
      · intro t b
        refine Fin.addCases (motive := fun b =>
          Fin.natAdd k t ≠ b →
          W (Fin.natAdd k t) (toTuple (j, q) (Fin.natAdd k t)) ≠
            W b (toTuple (j, q) b)) ?_ ?_ b
        · intro i _
          rw [hp_right t, hp_left i]
          exact (hLR i t).symm
        · intro t' hab
          have htt' : t ≠ t' := fun h => hab (by rw [h])
          rw [hp_right t, hp_right t']
          exact hRR htt'
    · rintro ⟨X, hX, dX⟩
      let A : Fin 3 → Finset (Fin m) := fun t =>
        X (Fin.natAdd k t) ∩ C (Fin.natAdd k t) j
      have hA2 : ∀ t : Fin 3, 2 ≤ (A t).card := by
        intro t
        have hWt : W (Fin.natAdd k t) j (X (Fin.natAdd k t)) := by
          have := hX (Fin.natAdd k t)
          simpa [hp_right t] using this
        dsimp [A]
        dsimp [W] at hWt
        rw [hCright t j] at hWt
        omega
      have hA_disj : ∀ {t t' : Fin 3}, t ≠ t' → Disjoint (A t) (A t') := by
        intro t t' htt'
        have hne : Fin.natAdd k t ≠ Fin.natAdd k t' := by
          intro h
          exact htt' ((Fin.natAdd_inj k).mp h)
        have hd := dX hne
        exact Finset.disjoint_of_subset_left (Finset.inter_subset_left)
          (Finset.disjoint_of_subset_right (Finset.inter_subset_left) hd)
      have h01 : Disjoint (A 0) (A 1) := hA_disj (by decide)
      have h02 : Disjoint (A 0) (A 2) := hA_disj (by decide)
      have h12 : Disjoint (A 1) (A 2) := hA_disj (by decide)
      have hcard_union : (A 0 ∪ A 1 ∪ A 2).card =
          (A 0).card + (A 1).card + (A 2).card := by
        rw [Finset.card_union_of_disjoint]
        · rw [Finset.card_union_of_disjoint h01]
        · exact Finset.disjoint_union_left.mpr ⟨h02, h12⟩
      have hA_sub : ∀ t : Fin 3, A t ⊆ fourGoods j := by
        intro t x hx
        have hxC : x ∈ C (Fin.natAdd k t) j := (Finset.mem_inter.mp hx).2
        dsimp [C] at hxC
        rw [Fin.addCases_right] at hxC
        exact (Finset.mem_erase.mp hxC).2
      have hunion_sub : A 0 ∪ A 1 ∪ A 2 ⊆ fourGoods j := by
        apply Finset.union_subset
        · apply Finset.union_subset
          · exact hA_sub 0
          · exact hA_sub 1
        · exact hA_sub 2
      have hle : (A 0 ∪ A 1 ∪ A 2).card ≤ 4 := by
        calc _ ≤ (fourGoods j).card := Finset.card_le_card hunion_sub
          _ = 4 := hcardfour j
      have h0 := hA2 0
      have h1 := hA2 1
      have h2 := hA2 2
      omega

  · have htoTuple_inj : Function.Injective toTuple := by
      rintro ⟨j, q⟩ ⟨j', q'⟩ h
      apply Prod.ext
      · have h0 := congrFun h (Fin.natAdd k (0 : Fin 3))
        dsimp [toTuple] at h0
        rw [Fin.append_right, Fin.append_right] at h0
        simpa [triple] using h0
      · funext i
        have h0 := congrFun h (Fin.castAdd 3 i)
        dsimp [toTuple] at h0
        rw [Fin.append_left, Fin.append_left] at h0
        exact h0
    dsimp [E]
    rw [Finset.card_image_of_injective _ htoTuple_inj]
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [pow_succ]
    exact Nat.mul_comm _ _
