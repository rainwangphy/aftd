import AFTD.Prelude

/-!
# finite_weight_cutoff_packing

Topic: graphs   Node: 0939ba3db271

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

Let S and J be finite sets of naturals with nonnegative real weights w and capacities c respectively. Let H,K be naturals and ε positive. For each r in S suppose the sum of w over smaller elements of S plus ε is strictly below the sum over p in J of the positive parts of c(p)−w(r). Suppose also that the total capacity below H is strictly below the total weight of items t ≤ K with w(t) ≤ ε/H. Then some map a sends S into J within every capacity and sends only items at most K to bins below H.
-/

theorem finite_weight_cutoff_packing (S J : Finset ℕ) (w c : ℕ → ℝ)
    (H K : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hw : ∀ r ∈ S, 0 ≤ w r) (hc : ∀ p ∈ J, 0 ≤ c p)
    (reserve : ∀ r ∈ S, (∑ t ∈ S.filter (fun t => t < r), w t) + ε <
      ∑ p ∈ J, max (c p - w r) 0)
    (heavy : (∑ p ∈ J.filter (fun p => p < H), c p) <
      ∑ t ∈ S.filter (fun t => t ≤ K ∧ w t ≤ ε / (H:ℝ)), w t) :
    ∃ a : ℕ → ℕ, (∀ r ∈ S, a r ∈ J) ∧
      (∀ p ∈ J, (∑ r ∈ S.filter (fun r => a r = p), w r) ≤ c p) ∧
      ∀ r ∈ S, a r < H → r ≤ K := by
  classical
  let δ := ε / (H:ℝ)
  let B := J.filter (fun p => p < H)
  let T := S.filter (fun t => t ≤ K ∧ w t ≤ δ)
  have hδ : 0 ≤ δ := div_nonneg hε.le (Nat.cast_nonneg _)
  have waste : ∑ _p ∈ B, δ ≤ ε := by
    have le : B.card ≤ H := by
      have sub : B ⊆ Finset.range H :=
        fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      simpa using Finset.card_le_card sub
    rw [Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (show (B.card:ℝ) ≤ H by exact_mod_cast le) hδ).trans ?_
    by_cases e : (H:ℝ) = 0
    · rw [e,zero_mul]
      exact hε.le
    exact (mul_div_cancel₀ ε e).le
  have aux (A : Finset ℕ) (sub : A ⊆ S)
      (down : ∀ r ∈ A, ∀ t ∈ S, t < r → t ∈ A) :
      ∃ a : ℕ → ℕ, (∀ r ∈ A, a r ∈ J) ∧
        (∀ p ∈ J, (∑ r ∈ A.filter (fun r => a r = p), w r) ≤ c p) ∧
        (∀ r ∈ A, a r < H → r ≤ K) ∧
        (∀ t ∈ T, t ∈ A → H ≤ a t → ∀ q ∈ B,
          c q ≤ (∑ k ∈ A.filter (fun k => a k = q), w k) + δ) := by
    induction A using Finset.induction_on_max with
    | empty => exact ⟨id,by simp,by simpa using hc,by simp,by simp⟩
    | insert r A hs ih =>
      have hr : r ∉ A := fun h => (hs _ h).false
      have hrs := sub (Finset.mem_insert_self r A)
      have sA : A ⊆ S := (Finset.subset_insert _ _).trans sub
      have eq : S.filter (fun t => t < r) = A := by
        ext t
        constructor
        · intro ht
          obtain ⟨ht,htr⟩ := Finset.mem_filter.mp ht
          exact (Finset.mem_insert.mp (down _ (Finset.mem_insert_self _ _) t ht htr)).resolve_left
            htr.ne
        exact fun ht => Finset.mem_filter.mpr ⟨sA ht,hs _ ht⟩
      have lower : ∀ u ∈ A, ∀ t ∈ S, t < u → t ∈ A := by
        intro u hu t ht htu
        rw [← eq]
        exact Finset.mem_filter.mpr ⟨ht,htu.trans (hs _ hu)⟩
      obtain ⟨a,ha,cap,cut,prio⟩ := ih sA lower
      let load (p : ℕ) := ∑ k ∈ A.filter (fun t => a t = p), w k
      have place : ∃ p ∈ J, w r + load p ≤ c p ∧ (p < H → r ≤ K) ∧
          (r ∈ T → H ≤ p → ∀ q ∈ B, c q ≤ load q + δ) := by
        by_cases small : r ≤ K ∧ ∃ p ∈ B, w r + load p ≤ c p
        · obtain ⟨hk,p,hp,hfit⟩ := small
          obtain ⟨hp,hlt⟩ := Finset.mem_filter.mp hp
          exact ⟨p,hp,hfit,fun _ => hk,fun _ h => (hlt.not_ge h).elim⟩
        have block (q : ℕ) (hq : q ∈ B) (hk : r ≤ K) : c q < w r + load q :=
          lt_of_not_ge fun h => small ⟨hk,q,hq,h⟩
        have near (q : ℕ) (hq : q ∈ B) : c q - w r ≤ load q + δ := by
          by_cases hk : r ≤ K
          · linarith only [block q hq hk,hδ]
          have subT : T ⊆ A := by
            intro t ht
            obtain ⟨ht,hk',_⟩ := Finset.mem_filter.mp ht
            rw [← eq]
            exact Finset.mem_filter.mpr ⟨ht,hk'.trans_lt (lt_of_not_ge hk)⟩
          have witness : ∃ t ∈ T, H ≤ a t := by
            by_contra! hh
            have mapT : ∀ t ∈ T, a t ∈ B :=
              fun t ht => Finset.mem_filter.mpr ⟨ha t (subT ht),hh t ht⟩
            apply heavy.not_ge
            change (∑ t ∈ T, w t) ≤ ∑ p ∈ B, c p
            rw [← Finset.sum_fiberwise_of_maps_to mapT w]
            apply Finset.sum_le_sum
            intro p hp
            refine le_trans ?_ (cap p (Finset.mem_filter.mp hp).1)
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset_filter _ subT)
              (fun t ht _ => hw t (sA (Finset.mem_filter.mp ht).1))
          obtain ⟨t,ht,hle⟩ := witness
          exact (sub_le_self _ (hw r hrs)).trans (prio t ht (subT ht) hle q hq)
        have big : ∃ p ∈ J, H ≤ p ∧ w r + load p ≤ c p := by
          by_contra! h
          have lr (p : ℕ) (hp : p ∈ J) :
              max (c p - w r) 0 ≤ load p + (if p < H then δ else 0) := by
            have hn : 0 ≤ load p := Finset.sum_nonneg fun t ht => hw t
              (sA (Finset.mem_filter.mp ht).1)
            split
            next hlt => exact max_le (near p (Finset.mem_filter.mpr ⟨hp,hlt⟩)) (add_nonneg hn hδ)
            next hge => rw [add_zero]; exact max_le (by linarith only [h p hp (le_of_not_gt hge)]) hn
          have hres := reserve r hrs
          rw [eq] at hres
          apply hres.not_ge
          refine (Finset.sum_le_sum lr).trans ?_
          rw [Finset.sum_add_distrib,← Finset.sum_filter]
          exact add_le_add (le_of_eq (Finset.sum_fiberwise_of_maps_to ha w)) waste
        obtain ⟨p,hp,hge,hfit⟩ := big
        refine ⟨p,hp,hfit,fun h => (h.not_ge hge).elim,?_⟩
        intro ht _ q hq
        obtain ⟨_,hk,hsize⟩ := Finset.mem_filter.mp ht
        linarith only [block q hq hk,hsize]
      obtain ⟨p,hp,hfit,hcut,hprio⟩ := place
      let b := Function.update a r p
      have hb (t : ℕ) (ht : t ∈ A) : b t = a t :=
        Function.update_of_ne (hs _ ht).ne _ _
      have br : b r = p := by simp [b]
      have mono (q : ℕ) : load q ≤ ∑ t ∈ (insert r A).filter (fun t => b t = q), w t := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro t ht
          obtain ⟨ht,he⟩ := Finset.mem_filter.mp ht
          exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem ht,(hb t ht).trans he⟩
        exact fun t ht _ => hw t (sub (Finset.mem_filter.mp ht).1)
      refine ⟨b,?_,?_,?_,?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl|ht
        · rwa [br]
        rw [hb t ht]
        exact ha _ ht
      · intro q hq
        have same : A.filter (fun t => b t = q) = A.filter (fun t => a t = q) :=
          Finset.filter_congr fun t ht => by rw [hb t ht]
        rw [Finset.filter_insert,same,br]
        split
        next h =>
          subst q
          rw [Finset.sum_insert (fun h => hr (Finset.mem_filter.mp h).1)]
          exact hfit
        exact cap q hq
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl|ht
        · rwa [br]
        rw [hb t ht]
        exact cut _ ht
      intro t ht ht' htge q hq
      refine le_trans ?_ (add_le_add (mono q) le_rfl)
      rcases Finset.mem_insert.mp ht' with rfl|ht'
      · rw [br] at htge
        exact hprio ht htge q hq
      rw [hb t ht'] at htge
      exact prio t ht ht' htge q hq
  obtain ⟨a,ha,cap,cut,_⟩ := aux S (Finset.Subset.refl S) (fun _ _ _ ht _ => ht)
  exact ⟨a,ha,cap,cut⟩
