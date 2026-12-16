import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.TraceNoClashTeachingOneStableTwo
import AFTD.Kb.Tcs.Order
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.M

/-!
# stable_compression_of_class_card_lt_two_pow

Topic: learning   Node: 761a9aafd712

Provenance: helper lemma. Serves stable_compression_le_trace_no_clash_teaching_log (OP-3800).

Let X be a finite set, H a set of functions X → Bool and k a natural number. If H has fewer than 2^(k+1) members, then has_stable_sample_compression H k. A sample is a finite set S of labelled examples (x,b) in X × Bool; it is realizable by H if some h in H has h(x) = b for every (x,b) in S. has_stable_sample_compression H k means: there is one map A from finite sets of labelled examples to functions X → Bool such that for every sample S realizable by H, A(S) agrees with every example of S, and some C ⊆ S with at most k examples satisfies A(R) = A(S) for every R with C ⊆ R ⊆ S. A(S) need not lie in H.
-/

open TraceTeachingStable in
theorem stable_rules_of_ncard {X : Type*} [Fintype X] (k : ℕ) :
    ∀ (n : ℕ) (K : Set (X → Bool)) (W : Finset X) (δ : X → Bool), W.card = n →
    K.ncard < 2 ^ (k + 1) →
    ∃ L : List (Rule X), (∀ c ∈ L, c.1.card ≤ k) ∧
      ∀ S, is_realizable_sample K S → Live W δ S → Covers L S := by
  classical
  induction k with
  | zero =>
    intro n K W δ _ hc
    rcases K.eq_empty_or_nonempty with rfl | ⟨g, hg⟩
    · exact ⟨[], by simp, fun S ⟨h, hh, _⟩ _ => hh.elim⟩
    · refine ⟨[(∅, g)], by simp, fun S ⟨h, hh, hS⟩ _ =>
        ⟨[], (∅, g), [], rfl, by simp, by simp, fun e he => ?_⟩⟩
      have : h = g := (Set.ncard_le_one (Set.toFinite K)).1 (by omega) h hh g hg
      rw [← this]; exact hS e he
  | succ k ihk =>
    intro n
    induction n with
    | zero =>
      intro K W δ hW _
      refine ⟨[(∅, δ)], by simp, fun S _ hl => ⟨[], (∅, δ), [], rfl, by simp, by simp, fun e he => ?_⟩⟩
      rw [Finset.card_eq_zero] at hW
      subst hW
      exact ((hl e he).resolve_left (by simp)).symm
    | succ n ih =>
      intro K W δ hW hc
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < W.card by omega)
      have hsum : (half K x true).ncard + (half K x false).ncard = K.ncard := by
        rw [← Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
        · congr 1; ext h
          simp only [half, Set.mem_union, Set.mem_ofPred_eq]
          cases h x <;> simp
        · rw [Set.disjoint_left]; rintro h ⟨_, h1⟩ ⟨_, h2⟩; rw [h1] at h2; simp at h2
      obtain ⟨v, hv⟩ : ∃ v, (half K x v).ncard < 2 ^ (k + 1) := by
        by_contra hcon
        push Not at hcon
        have := hcon true; have := hcon false
        rw [pow_succ] at hc; omega
      obtain ⟨L, hL1, hL2⟩ := ihk _ (half K x v) W δ rfl hv
      obtain ⟨M, hM1, hM2⟩ := ih K (W.erase x) (Function.update δ x (!v))
        (by rw [Finset.card_erase_of_mem hx]; omega) hc
      refine ⟨L.map (fun c => (insert (x, v) c.1, c.2)) ++ M, ?_, ?_⟩
      · intro c hc
        rcases List.mem_append.1 hc with hc | hc
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
          exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hL1 d hd))
        · exact hM1 c hc
      · intro S hS hl
        by_cases hm : (x, v) ∈ S
        · apply covers_append_left
          obtain ⟨h, hh, hc⟩ := hS
          obtain ⟨L₁, c, L₂, rfl, h1, h2, h3⟩ := hL2 S ⟨h, ⟨hh, hc _ hm⟩, hc⟩ hl
          refine ⟨L₁.map (fun c => (insert (x, v) c.1, c.2)), (insert (x, v) c.1, c.2),
            L₂.map (fun c => (insert (x, v) c.1, c.2)), by simp,
            Finset.insert_subset hm h1, ?_, h3⟩
          intro d hd
          obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
          exact fun hs => h2 d' hd' ((Finset.subset_insert _ _).trans hs)
        · refine covers_append_right ?_ (hM2 S hS (live_erase hl hm))
          intro d hd
          obtain ⟨d', _, rfl⟩ := List.mem_map.1 hd
          exact fun hs => hm (hs (Finset.mem_insert_self _ _))

theorem stable_compression_of_class_card_lt_two_pow {X : Type*} [Fintype X] (H : Set (X → Bool)) (k : ℕ)
    (hH : H.ncard < 2 ^ (k + 1)) : has_stable_sample_compression H k := by
  obtain ⟨L, h1, h2⟩ := stable_rules_of_ncard k _ H Finset.univ (fun _ => false) rfl hH
  exact TraceTeachingStable.stable_of_rules H k L h1
    fun S hS => h2 S hS (fun e _ => Or.inl (Finset.mem_univ _))
