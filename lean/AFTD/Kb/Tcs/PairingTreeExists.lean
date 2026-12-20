import AFTD.Prelude
import AFTD.Kb.Tcs.ComparisonTree
import AFTD.Kb.Tcs.ComparisonTreeSelectsRank
import AFTD.Kb.Tcs.ComparisonTreeSelectsMediocre
import AFTD.Kb.Tcs.ComparisonTreeDepth
import AFTD.Kb.Tcs.PairingMediocreRankBound
import AFTD.Kb.Tcs.ComparisonTreeEval
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# pairing_tree_exists

Topic: algorithms   Node: 612060b3029a

Provenance: helper lemma. arXiv:2612.27009 Lemma 5 (Pairing)

For any nonnegative integers $k$ and $j$, given a comparison decision tree $T$ on $N = k + j + 1$ elements that correctly selects the element of rank $j$, there exists a comparison decision tree $T'$ on $2N$ elements that selects a $(k, 2j+1)$-mediocre element with depth at most $N + \text{depth}(T)$.
-/

private def pairing_tree_exists_translate {n m : ℕ} (w : Fin n → Fin m) :
    ComparisonTree n → ComparisonTree m
  | ComparisonTree.leaf i => ComparisonTree.leaf (w i)
  | ComparisonTree.branch i j L R =>
      ComparisonTree.branch (w i) (w j)
        (pairing_tree_exists_translate w L)
        (pairing_tree_exists_translate w R)

private lemma pairing_tree_exists_translate_eval {n m : ℕ} {α : Type} [LinearOrder α]
    (w : Fin n → Fin m) (v : Fin m → α) (T : ComparisonTree n) :
    comparison_tree_eval v (pairing_tree_exists_translate w T) =
      w (comparison_tree_eval (fun i => v (w i)) T) := by
  induction T with
  | leaf i => simp [pairing_tree_exists_translate, comparison_tree_eval]
  | branch i j L R ihL ihR =>
      simp only [pairing_tree_exists_translate, comparison_tree_eval]
      by_cases h : v (w i) < v (w j)
      · simp [h, ihL]
      · simp [h, ihR]

private def pairing_tree_exists_build (N : ℕ) (T : ComparisonTree N) :
    (r m : ℕ) → m + r = N → (Fin m → Fin (2 * N)) → (Fin m → Fin (2 * N)) →
      ComparisonTree (2 * N)
  | 0, m, h, w, _ =>
      let hm : m = N := by omega
      pairing_tree_exists_translate (n := N) (m := 2 * N)
        (fun i => w (finCongr hm.symm i)) T
  | r + 1, m, h, w, l =>
      let a : Fin (2 * N) := ⟨2 * m, by omega⟩
      let b : Fin (2 * N) := ⟨2 * m + 1, by omega⟩
      ComparisonTree.branch a b
        (pairing_tree_exists_build N T r (m + 1) (by omega)
          (Fin.snoc w b) (Fin.snoc l a))
        (pairing_tree_exists_build N T r (m + 1) (by omega)
          (Fin.snoc w a) (Fin.snoc l b))

private def pairing_tree_exists_pair_state {N : ℕ}
    (σ : Equiv.Perm (Fin (2 * N))) (m : ℕ)
    (w l : Fin m → Fin (2 * N)) : Prop :=
  Function.Injective w ∧ Function.Injective l ∧
  (∀ i j, w i ≠ l j) ∧
  (∀ i, σ (l i) < σ (w i)) ∧
  (∀ i, (w i).val < 2 * m ∧ (l i).val < 2 * m)

private lemma pairing_tree_exists_pair_state_zero {N : ℕ}
    (σ : Equiv.Perm (Fin (2 * N))) :
    pairing_tree_exists_pair_state σ 0
      (fun i : Fin 0 => Fin.elim0 i) (fun i : Fin 0 => Fin.elim0 i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i

private lemma pairing_tree_exists_pair_state_snoc {N m : ℕ}
    (σ : Equiv.Perm (Fin (2 * N)))
    (w l : Fin m → Fin (2 * N))
    (hs : pairing_tree_exists_pair_state σ m w l)
    (x y : Fin (2 * N))
    (hx_lo : 2 * m ≤ x.val) (hx_hi : x.val < 2 * m + 2)
    (hy_lo : 2 * m ≤ y.val) (hy_hi : y.val < 2 * m + 2)
    (hxy : x ≠ y) (hpair : σ y < σ x) :
    pairing_tree_exists_pair_state σ (m + 1) (Fin.snoc w x) (Fin.snoc l y) := by
  rcases hs with ⟨hwinj, hlinj, hdisj, hord, hbound⟩
  have hx_not : x ∉ Set.range w := by
    rintro ⟨i, hi⟩
    have hb := (hbound i).1
    have hv : x.val = (w i).val := by rw [← hi]
    omega
  have hy_not : y ∉ Set.range l := by
    rintro ⟨i, hi⟩
    have hb := (hbound i).2
    have hv : y.val = (l i).val := by rw [← hi]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Fin.snoc_injective_of_injective hwinj hx_not
  · exact Fin.snoc_injective_of_injective hlinj hy_not
  · intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [Fin.snoc_last]
        exact hxy
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]
        intro heq
        have hb := (hbound j').2
        have hv : x.val = (l j').val := by rw [heq]
        omega
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]
        intro heq
        have hb := (hbound i').1
        have hv : (w i').val = y.val := by rw [heq]
        omega
      · simp only [Fin.snoc_castSucc]
        exact hdisj i' j'
  · intro i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp only [Fin.snoc_last]
      exact hpair
    · simp only [Fin.snoc_castSucc]
      exact hord i'
  · intro i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp only [Fin.snoc_last]
      constructor <;> omega
    · simp only [Fin.snoc_castSucc]
      have hb := hbound i'
      constructor <;> omega

private lemma pairing_tree_exists_build_spec (N : ℕ) (T : ComparisonTree N) :
    ∀ (σ : Equiv.Perm (Fin (2 * N))) (r m : ℕ) (h : m + r = N)
      (w l : Fin m → Fin (2 * N)),
      pairing_tree_exists_pair_state σ m w l →
      ∃ (w' l' : Fin N → Fin (2 * N)),
        pairing_tree_exists_pair_state σ N w' l' ∧
        comparison_tree_eval σ
            (pairing_tree_exists_build N T r m h w l) =
          w' (comparison_tree_eval (fun i : Fin N => σ (w' i)) T) := by
  intro σ r
  induction r with
  | zero =>
      intro m h w l hs
      have hm : m = N := by omega
      subst m
      refine ⟨w, l, hs, ?_⟩
      simp [pairing_tree_exists_build, pairing_tree_exists_translate_eval]
  | succ r ih =>
      intro m h w l hs
      let a : Fin (2 * N) := ⟨2 * m, by omega⟩
      let b : Fin (2 * N) := ⟨2 * m + 1, by omega⟩
      have ha_val : a.val = 2 * m := rfl
      have hb_val : b.val = 2 * m + 1 := rfl
      have hab : a ≠ b := by
        intro heq
        have hv : a.val = b.val := congrArg Fin.val heq
        omega
      change ∃ (w' l' : Fin N → Fin (2 * N)),
        pairing_tree_exists_pair_state σ N w' l' ∧
        comparison_tree_eval σ
          (ComparisonTree.branch a b
            (pairing_tree_exists_build N T r (m + 1) (by omega)
              (Fin.snoc w b) (Fin.snoc l a))
            (pairing_tree_exists_build N T r (m + 1) (by omega)
              (Fin.snoc w a) (Fin.snoc l b))) =
          w' (comparison_tree_eval (fun i : Fin N => σ (w' i)) T)
      by_cases hlt : σ a < σ b
      · have hsL : pairing_tree_exists_pair_state σ (m + 1)
            (Fin.snoc w b) (Fin.snoc l a) := by
          apply pairing_tree_exists_pair_state_snoc σ w l hs b a
          · omega
          · omega
          · omega
          · omega
          · exact Ne.symm hab
          · exact hlt
        obtain ⟨w', l', hs', heval⟩ :=
          ih (m + 1) (by omega) (Fin.snoc w b) (Fin.snoc l a) hsL
        refine ⟨w', l', hs', ?_⟩
        simp only [comparison_tree_eval]
        simp [hlt, heval]
      · have hba : σ b < σ a := by
          have hσab : σ a ≠ σ b := fun heq => hab (σ.injective heq)
          rcases lt_or_gt_of_ne hσab with h | h
          · exact (hlt h).elim
          · exact h
        have hsR : pairing_tree_exists_pair_state σ (m + 1)
            (Fin.snoc w a) (Fin.snoc l b) := by
          apply pairing_tree_exists_pair_state_snoc σ w l hs a b
          · omega
          · omega
          · omega
          · omega
          · exact hab
          · exact hba
        obtain ⟨w', l', hs', heval⟩ :=
          ih (m + 1) (by omega) (Fin.snoc w a) (Fin.snoc l b) hsR
        refine ⟨w', l', hs', ?_⟩
        simp only [comparison_tree_eval]
        simp [hlt, heval]

private lemma pairing_tree_exists_translate_depth {n m : ℕ} (w : Fin n → Fin m)
    (T : ComparisonTree n) :
    comparison_tree_depth (pairing_tree_exists_translate w T) =
      comparison_tree_depth T := by
  induction T with
  | leaf i => simp [pairing_tree_exists_translate, comparison_tree_depth]
  | branch i j L R ihL ihR =>
      simp [pairing_tree_exists_translate, comparison_tree_depth, ihL, ihR]

private lemma pairing_tree_exists_build_depth (N : ℕ) (T : ComparisonTree N) :
    ∀ (r m : ℕ) (h : m + r = N) (w l : Fin m → Fin (2 * N)),
      comparison_tree_depth (pairing_tree_exists_build N T r m h w l) ≤
        r + comparison_tree_depth T := by
  intro r
  induction r with
  | zero =>
      intro m h w l
      simp [pairing_tree_exists_build, pairing_tree_exists_translate_depth]
  | succ r ih =>
      intro m h w l
      change comparison_tree_depth
        (ComparisonTree.branch (⟨2 * m, by omega⟩ : Fin (2 * N))
          (⟨2 * m + 1, by omega⟩ : Fin (2 * N))
          (pairing_tree_exists_build N T r (m + 1) (by omega)
            (Fin.snoc w (⟨2 * m + 1, by omega⟩ : Fin (2 * N)))
            (Fin.snoc l (⟨2 * m, by omega⟩ : Fin (2 * N))))
          (pairing_tree_exists_build N T r (m + 1) (by omega)
            (Fin.snoc w (⟨2 * m, by omega⟩ : Fin (2 * N)))
            (Fin.snoc l (⟨2 * m + 1, by omega⟩ : Fin (2 * N))))) ≤
        (r + 1) + comparison_tree_depth T
      simp only [comparison_tree_depth]
      have hl := ih (m + 1) (by omega)
        (Fin.snoc w (⟨2 * m + 1, by omega⟩ : Fin (2 * N)))
        (Fin.snoc l (⟨2 * m, by omega⟩ : Fin (2 * N)))
      have hr := ih (m + 1) (by omega)
        (Fin.snoc w (⟨2 * m, by omega⟩ : Fin (2 * N)))
        (Fin.snoc l (⟨2 * m + 1, by omega⟩ : Fin (2 * N)))
      omega

private lemma pairing_tree_exists_eval_eq_of_order_equiv {n : ℕ}
    {α β : Type} [LinearOrder α] [LinearOrder β]
    (f : Fin n → α) (g : Fin n → β)
    (h : ∀ i j, f i < f j ↔ g i < g j)
    (T : ComparisonTree n) :
    comparison_tree_eval f T = comparison_tree_eval g T := by
  induction T with
  | leaf i => simp [comparison_tree_eval]
  | branch i j L R ihL ihR =>
      simp only [comparison_tree_eval]
      by_cases hlt : f i < f j
      · have hlt' : g i < g j := (h i j).mp hlt
        simp [hlt, hlt', ihL]
      · have hlt' : ¬ g i < g j := fun hg => hlt ((h i j).mpr hg)
        simp [hlt, hlt', ihR]

private lemma pairing_tree_exists_perm_order_iso_of_injective {n : ℕ} {α : Type} [LinearOrder α]
    (f : Fin n → α) (hf : Function.Injective f) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i j, f i < f j ↔ τ i < τ j := by
  let p : Equiv.Perm (Fin n) := Tuple.sort f
  let τ : Equiv.Perm (Fin n) := p.symm
  have hmono : ∀ x y : Fin n, x ≤ y → f (p x) ≤ f (p y) :=
    Tuple.monotone_sort f
  refine ⟨τ, ?_⟩
  intro i j
  constructor
  · intro hij
    have hne : τ i ≠ τ j := by
      intro heq
      have hpq : p (τ i) = p (τ j) := congrArg p heq
      have hpi : p (τ i) = i := p.apply_symm_apply i
      have hpj : p (τ j) = j := p.apply_symm_apply j
      have : i = j := by rw [← hpi, ← hpj, hpq]
      subst this
      exact (lt_irrefl (f i)) hij
    rcases lt_or_gt_of_ne hne with h | h
    · exact h
    · have hle0 := hmono (τ j) (τ i) h.le
      have hpi : p (τ i) = i := p.apply_symm_apply i
      have hpj : p (τ j) = j := p.apply_symm_apply j
      have hle : f j ≤ f i := by simpa [hpi, hpj] using hle0
      exact (not_le_of_gt hij hle).elim
  · intro hτ
    have hle0 := hmono (τ i) (τ j) hτ.le
    have hpi : p (τ i) = i := p.apply_symm_apply i
    have hpj : p (τ j) = j := p.apply_symm_apply j
    have hle : f i ≤ f j := by simpa [hpi, hpj] using hle0
    exact lt_of_le_of_ne hle (by
      intro heq
      have : i = j := hf heq
      subst this
      exact (lt_irrefl (τ i)) hτ)

private lemma pairing_tree_exists_card_filter_perm_lt {n : ℕ}
    (τ : Equiv.Perm (Fin n)) (c : Fin n) :
    (Finset.univ.filter (fun i => τ i < c)).card = c.val := by
  have hset : (Finset.univ.filter (fun i : Fin n => τ i < c)) =
      (Finset.univ.filter (fun x : Fin n => x < c)).map τ.symm.toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    constructor
    · intro hx
      exact ⟨τ x, by simpa using hx, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  rw [hset, Finset.card_map]
  have hI : (Finset.univ.filter (fun x : Fin n => x < c)) = Finset.Iio c := by
    ext x; simp
  rw [hI, Fin.card_Iio]

private lemma pairing_tree_exists_card_filter_perm_gt {n : ℕ}
    (τ : Equiv.Perm (Fin n)) (c : Fin n) :
    (Finset.univ.filter (fun i => c < τ i)).card = n - 1 - c.val := by
  have hset : (Finset.univ.filter (fun i : Fin n => c < τ i)) =
      (Finset.univ.filter (fun x : Fin n => c < x)).map τ.symm.toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    constructor
    · intro hx
      exact ⟨τ x, by simpa using hx, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  rw [hset, Finset.card_map]
  have hI : (Finset.univ.filter (fun x : Fin n => c < x)) = Finset.Ioi c := by
    ext x; simp
  rw [hI, Fin.card_Ioi]

/-- A decision tree selecting rank j on N keys yields a tree on 2N keys selecting a (k, 2j+1)-mediocre element with N extra comparisons. -/
theorem pairing_tree_exists (k j : ℕ) (T : ComparisonTree (k + j + 1))
    (hT : comparison_tree_selects_rank T (⟨j, by omega⟩ : Fin (k + j + 1))) :
    ∃ T' : ComparisonTree (2 * (k + j + 1)),
      comparison_tree_selects_mediocre T' k (2 * j + 1) ∧
      comparison_tree_depth T' ≤ (k + j + 1) + comparison_tree_depth T := by
  let N := k + j + 1
  let empty : Fin 0 → Fin (2 * N) := fun i => Fin.elim0 i
  let T' : ComparisonTree (2 * N) :=
    pairing_tree_exists_build N T N 0 (by omega) empty empty
  have hT'medi : comparison_tree_selects_mediocre T' k (2 * j + 1) := by
    intro σ
    obtain ⟨w, l, hs, heval⟩ :=
      pairing_tree_exists_build_spec N T σ N 0 (by omega) empty empty
        (pairing_tree_exists_pair_state_zero σ)
    rcases hs with ⟨hwinj, hlinj, hdisj, hord, hbound⟩
    let f : Fin N → Fin (2 * N) := fun i => σ (w i)
    have hf_inj : Function.Injective f := by
      intro a b hab
      have hw : w a = w b := σ.injective hab
      exact hwinj hw
    obtain ⟨τ, hordτ⟩ := pairing_tree_exists_perm_order_iso_of_injective f hf_inj
    let mstar : Fin N := comparison_tree_eval f T
    have hmstar : τ mstar = (⟨j, by omega⟩ : Fin N) := by
      have hf_eq : comparison_tree_eval f T = comparison_tree_eval (⇑τ) T :=
        pairing_tree_exists_eval_eq_of_order_equiv f (⇑τ) hordτ T
      simp only [mstar]
      rw [hf_eq]
      exact hT τ
    have hlo_eq : (Finset.univ.filter (fun m => f m < f mstar)).card = j := by
      have hpred : (Finset.univ.filter (fun m => f m < f mstar)) =
          (Finset.univ.filter (fun m => τ m < τ mstar)) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hordτ m mstar
      rw [hpred, hmstar]
      simpa using pairing_tree_exists_card_filter_perm_lt τ
        (⟨j, by omega⟩ : Fin N)
    have hhi_eq : (Finset.univ.filter (fun m => f mstar < f m)).card = k := by
      have hpred : (Finset.univ.filter (fun m => f mstar < f m)) =
          (Finset.univ.filter (fun m => τ mstar < τ m)) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hordτ mstar m
      rw [hpred, hmstar]
      rw [pairing_tree_exists_card_filter_perm_gt τ (⟨j, by omega⟩ : Fin N)]
      change N - 1 - j = k
      dsimp [N]
      omega
    have hlo : j ≤ Finset.card
        (Finset.filter (fun m => σ (w m) < σ (w mstar)) Finset.univ) := by
      have : Finset.card
          (Finset.filter (fun m => σ (w m) < σ (w mstar)) Finset.univ) = j := by
        simpa [f] using hlo_eq
      omega
    have hhi : k ≤ Finset.card
        (Finset.filter (fun m => σ (w mstar) < σ (w m)) Finset.univ) := by
      have : Finset.card
          (Finset.filter (fun m => σ (w mstar) < σ (w m)) Finset.univ) = k := by
        simpa [f] using hhi_eq
      omega
    have hpb := pairing_mediocre_rank_bound N k j w l hwinj hlinj hdisj
      σ hord mstar hlo hhi
    rw [show comparison_tree_eval σ T' = w mstar from heval]
    exact hpb
  refine ⟨T', hT'medi, ?_⟩
  have hdepth := pairing_tree_exists_build_depth N T N 0 (by omega) empty empty
  simpa [T', N] using hdepth
