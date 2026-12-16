import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.HasStableSampleCompression

/-!
# stable_compression_of_domain_card_le_two_mul

Topic: learning   Node: 7f6df9298669

Provenance: original. Related work: AFTD open problem OP-3800 (a question raised here, building on arXiv:2612.23478, Lemma 39 and Theorem 2); an upper bound depending only on the domain size, not stated in the paper.

Let X be a finite set, H any class (a set, possibly empty) of functions X → Bool, and k a natural number. If X has at most 2k elements, then has_stable_sample_compression H k. A sample is a finite set S of labelled examples (x,b) in X × Bool; it is realizable by H if some h in H has h(x) = b for every (x,b) in S. has_stable_sample_compression H k means: there is one map A from finite sets of labelled examples to functions X → Bool such that for every sample S realizable by H, A(S) agrees with every example of S, and some C ⊆ S with at most k examples satisfies A(R) = A(S) for every R with C ⊆ R ⊆ S. A(S) need not lie in H.
-/

theorem stable_compression_of_domain_card_le_two_mul {X : Type*} [Fintype X] (H : Set (X → Bool)) (k : ℕ)
    (hX : Fintype.card X ≤ 2 * k) : has_stable_sample_compression H k := by
  classical
  obtain ⟨e⟩ : Nonempty (X ↪ Fin k × Bool) :=
    Function.Embedding.nonempty_of_card_le (by simpa [mul_comm] using hX)
  let P : X → X → Prop := fun z w => (e w).1 = (e z).1 ∧ (e w).2 = !(e z).2
  have Pu : ∀ z w w', P z w → P z w' → w = w' := fun z w w' h h' =>
    e.injective (Prod.ext (h.1.trans h'.1.symm) (h.2.trans h'.2.symm))
  have Ps : ∀ z w, P z w → P w z := fun z w h => ⟨h.1.symm, by rw [h.2]; simp⟩
  let A : Finset (X × Bool) → X → Bool := fun S z =>
    if (z, true) ∈ S then true else if (z, false) ∈ S then false else
    if ∃ w, P z w ∧ (w, true) ∈ S then (e z).2 else
    if ∃ w, P z w ∧ (w, false) ∈ S then !(e z).2 else false
  refine ⟨A, fun S hS => ?_⟩
  obtain ⟨h, -, hh⟩ := hS
  have val : ∀ z b, (z, b) ∈ S → b = h z := fun z b hz => (hh _ hz).symm
  have Alab : ∀ R ⊆ S, ∀ z, (z, h z) ∈ R → A R z = h z := by
    intro R hR z hz
    cases hb : h z
    · have : (z, true) ∉ R := fun h' => by have := val _ _ (hR h'); simp [hb] at this
      rw [hb] at hz
      simp [A, this, hz]
    · rw [hb] at hz
      simp [A, hz]
  have Apar : ∀ R ⊆ S, ∀ z w, (z, h z) ∉ R → P z w → (w, h w) ∈ R →
      A R z = ((e z).2 == h w) := by
    intro R hR z w hz hw hwR
    have n : ∀ b, (z, b) ∉ R := fun b hb => hz (by have := val _ _ (hR hb); rwa [← this])
    cases hb : h w
    · have : ¬ ∃ w, P z w ∧ (w, true) ∈ R := by
        rintro ⟨w', h1, h2⟩
        have := val _ _ (hR h2)
        rw [Pu z w' w h1 hw, hb] at this; simp at this
      have t : ∃ w, P z w ∧ (w, false) ∈ R := ⟨w, hw, hb ▸ hwR⟩
      simp only [A, n, this, t, if_true, if_false]; cases (e z).2 <;> rfl
    · have t : ∃ w, P z w ∧ (w, true) ∈ R := ⟨w, hw, hb ▸ hwR⟩
      simp only [A, n, t, if_true, if_false]; cases (e z).2 <;> rfl
  have Anon : ∀ R ⊆ S, ∀ z, (z, h z) ∉ R → (∀ w, P z w → (w, h w) ∉ R) → A R z = false := by
    intro R hR z hz hw
    have n : ∀ w, (w, h w) ∉ R → ∀ b, (w, b) ∉ R := fun w hz b hb =>
      hz (by have := val _ _ (hR hb); rwa [← this])
    have m : ∀ b, ¬ ∃ w, P z w ∧ (w, b) ∈ R := fun b ⟨w, h1, h2⟩ => n w (hw w h1) b h2
    simp only [A, n z hz, m, if_false]
  let C := S.filter (fun a => ∀ w, P a.1 w → (w, h w) ∈ S → ((e a.1).2 == h w) = !(h a.1))
  have mC : ∀ z, (z, h z) ∈ C ↔ (z, h z) ∈ S ∧
      ∀ w, P z w → (w, h w) ∈ S → ((e z).2 == h w) = !(h z) := fun z => by simp [C]
  refine ⟨fun a ha => ?_, C, Finset.filter_subset _ _, ?_, fun R h1 h2 => ?_⟩
  · have := val a.1 a.2 ha
    rw [this]; exact Alab S subset_rfl _ (this ▸ ha)
  · have : C.card ≤ (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_le_card_of_injOn (fun a => (e a.1).1) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
      rintro ⟨z, b⟩ hz ⟨w, c⟩ hw hzw
      have hz := Finset.mem_coe.1 hz
      have hw := Finset.mem_coe.1 hw
      have sz := (Finset.mem_filter.1 hz).1
      have sw := (Finset.mem_filter.1 hw).1
      obtain rfl := val _ _ sz
      obtain rfl := val _ _ sw
      simp only at hzw
      by_cases hs : (e w).2 = (e z).2
      · rw [e.injective (Prod.ext hzw.symm hs)]
      · have p : P z w := ⟨hzw.symm, by revert hs; cases (e w).2 <;> cases (e z).2 <;> simp⟩
        have a1 := ((mC z).1 hz).2 w p sw
        have a2 := ((mC w).1 hw).2 z (Ps _ _ p) sz
        rw [p.2] at a2
        revert a1 a2
        cases (e z).2 <;> cases h w <;> cases h z <;> simp
    simpa using this
  · funext z
    by_cases hz : (z, h z) ∈ S
    · rw [Alab S subset_rfl z hz]
      by_cases hr : (z, h z) ∈ R
      · exact Alab R h2 z hr
      · have nc : (z, h z) ∉ C := fun hc => hr (h1 hc)
        rw [mC] at nc
        push Not at nc
        obtain ⟨w, p, hw, ne⟩ := nc hz
        have wc : (w, h w) ∈ C := by
          rw [mC]
          refine ⟨hw, fun z' p' _ => ?_⟩
          rw [Pu w z' z p' (Ps _ _ p), p.2]
          revert ne
          cases (e z).2 <;> cases h w <;> cases h z <;> simp
        rw [Apar R h2 z w hr p (h1 wc)]
        revert ne
        cases ((e z).2 == h w) <;> cases h z <;> simp
    · have hr : (z, h z) ∉ R := fun h' => hz (h2 h')
      by_cases hw : ∃ w, P z w ∧ (w, h w) ∈ S
      · obtain ⟨w, p, hw⟩ := hw
        have wc : (w, h w) ∈ C := by
          rw [mC]
          refine ⟨hw, fun z' p' hz' => ?_⟩
          rw [Pu w z' z p' (Ps _ _ p)] at hz'
          exact absurd hz' hz
        rw [Apar R h2 z w hr p (h1 wc), Apar S subset_rfl z w hz p hw]
      · push Not at hw
        rw [Anon R h2 z hr fun w p h' => hw w p (h2 h'), Anon S subset_rfl z hz hw]
