import AFTD.Prelude
import AFTD.Kb.Tcs.MyhillNerodeIndex

/-!
# op_3013_progress_base_cover

Topic: automata   Node: 989439b385ee

Provenance: helper lemma. Helper for OP-3013. Adapt arXiv:2612.05989, Appendix D.1.2, first proof step through Lemma D.10, and the counter argument of binary_progress_language_composite to arbitrary advancing transitions.

For a counter on natural states starting at zero and advancing by at least one on each letter, with accepting states F bounded by n and containing n, there is a nonempty collection of at most n+1 regular supersets of index at most n+1. Every rejected word in all supersets has length greater than n and follows a unit step at each pairing of a letter position and an index it can occupy in a length-n subsequence.
-/

namespace GateWidth
variable {α : Type}
lemma small (g : ℕ → α → ℕ) (P : Set ℕ) (n : ℕ) (h : ∀ q a, q ≤ n → g q a ≤ n) :
    Language.IsRegular ({w : List α | w.foldl g 0 ∈ P} : Language α) ∧
    myhill_nerode_index ({w : List α | w.foldl g 0 ∈ P} : Language α) ≤ n+1 := by
  let L : Language α := {w : List α | w.foldl g 0 ∈ P}
  let R : Fin (n+1) → Language α := fun q => {w : List α | w.foldl g q.val ∈ P}
  have sub : Set.range L.leftQuotient ⊆ R '' Set.univ := by
    rintro _ ⟨w,rfl⟩
    have hb : w.foldl g 0 ≤ n := by
      induction w using List.reverseRecOn with
      | nil => exact Nat.zero_le n
      | append_singleton w a ih => simpa using h _ a ih
    refine ⟨⟨_,Nat.lt_succ_of_le hb⟩,Set.mem_univ _,Language.ext fun v => ?_⟩
    change v.foldl g (w.foldl g 0) ∈ P ↔ (w++v).foldl g 0 ∈ P
    rw [List.foldl_append]
  have fin := (Set.finite_univ (α := Fin (n+1))).image R
  refine ⟨Language.IsRegular.of_finite_range_leftQuotient (fin.subset sub),?_⟩
  unfold myhill_nerode_index
  rw [Nat.card_coe_set_eq]
  refine (Set.ncard_le_ncard sub fin).trans ((Set.ncard_image_le (f := R)
    (Set.finite_univ (α := Fin (n+1)))).trans ?_)
  simp

end GateWidth

namespace GateWidth

variable {α : Type}

/-- Collapse the two states i and i+1, then count the remaining letters.
Above i the compressed label is one less than the chain label. -/
private def baseStep (f : ℕ → α → ℕ) (n i q : ℕ) (a : α) : ℕ :=
  min n (if q < i then (if f q a ≤ i then f q a else f q a - 1)
    else if q = i ∧ f i a = i+1 then i else q+1)

private lemma base_tracks (f : ℕ → α → ℕ) (n i : ℕ)
    (hf : ∀ q a, q+1 ≤ f q a) (hi : i < n) (w : List α) :
    (w.foldl (baseStep f n i) 0 = w.foldl f 0 ∧ w.foldl f 0 ≤ i) ∨
    (i ≤ w.foldl (baseStep f n i) 0 ∧ w.foldl (baseStep f n i) 0 < w.foldl f 0) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hg := hf (w.foldl f 0) a
    rw [baseStep]
    rcases ih with ⟨h, hle⟩ | ⟨h, hlt⟩
    · rw [h]
      by_cases heq : w.foldl f 0 = i
      · rw [heq] at hg ⊢
        split_ifs <;> omega
      split_ifs <;> omega
    · rw [if_neg (not_lt.mpr h)]
      split_ifs <;> omega

/-- Before the compressed state the counter gains at least one per letter. -/
private lemma base_reach (f : ℕ → α → ℕ) (n i : ℕ)
    (hf : ∀ q a, q+1 ≤ f q a) (hi : i < n) (w : List α) :
    min i w.length ≤ w.foldl (baseStep f n i) 0 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.length_append, List.length_singleton]
    have hg := hf (w.foldl (baseStep f n i) 0) a
    rw [baseStep]
    split_ifs <;> omega

private lemma base_after (f : ℕ → α → ℕ) (n i q : ℕ)
    (hi : i < n) (hq : i < q) (w : List α) :
    min n (q + w.length) ≤ w.foldl (baseStep f n i) q := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih =>
    have e : baseStep f n i q a = min n (q+1) := by
      rw [baseStep, if_neg (by omega), if_neg (by omega)]
    rw [List.foldl_cons, List.length_cons, e]
    have ht := ih (min n (q+1)) (by omega)
    omega

private lemma base_window (f : ℕ → α → ℕ) (n i : ℕ) (hf : ∀ q a, q+1 ≤ f q a)
    (hi : i < n) (w : List α) (hw : w.foldl (baseStep f n i) 0 < n)
    (p : ℕ) (hp : p < w.length) (hip : i ≤ p)
    (hl : p+n ≤ w.length+i) : f i w[p] = i+1 := by
  by_contra hm
  have hr := base_reach f n i hf hi (w.take p)
  rw [List.length_take] at hr
  have hj : i < baseStep f n i ((w.take p).foldl (baseStep f n i) 0) w[p] := by
    rw [baseStep, if_neg (by omega), if_neg (by omega)]
    omega
  have h := base_after f n i _ hi hj (w.drop (p+1))
  rw [List.length_drop] at h
  rw [← List.take_append_drop p w, List.drop_eq_getElem_cons hp,
    List.foldl_append, List.foldl_cons] at hw
  omega

/-- After a jump, the factor at the last skipped state witnesses the progress
made by the original run, up to saturation at the rejecting sink. -/
private lemma base_jump (f : ℕ → α → ℕ) (n : ℕ) (hf : ∀ q a, q+1 ≤ f q a)
    (w : List α) :
    min (n+1) (w.foldl f 0) ≤ w.length ∨
      ∃ i < n, i < w.foldl (baseStep f n i) 0 ∧
        min (n+1) (w.foldl f 0) ≤ w.foldl (baseStep f n i) 0 + 1 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.length_append, List.length_singleton]
    by_cases hj : w.foldl f 0 < n ∧ w.foldl f 0 + 1 < f (w.foldl f 0) a
    · let i := w.foldl f 0
      -- If the jump crosses more than one state, choose the last one skipped.
      let k := min (n-1) (f i a - 2)
      have hi : i < n := hj.1
      have hg : i + 1 < f i a := hj.2
      have hk : k < n := by unfold k; omega
      have he : w.foldl (baseStep f n k) 0 = i := by
        have ht := base_tracks f n k hf hk w
        change (w.foldl (baseStep f n k) 0 = i ∧ i ≤ k) ∨
          (k ≤ w.foldl (baseStep f n k) 0 ∧ w.foldl (baseStep f n k) 0 < i) at ht
        have : i ≤ k := by unfold k; omega
        omega
      refine Or.inr ⟨k, hk, ?_⟩
      rw [he, baseStep]
      change k < _ ∧ min (n+1) (f i a) ≤ _
      by_cases hik : i < k
      · rw [if_pos hik, if_neg (show ¬f i a ≤ k by unfold k; omega)]
        unfold k
        omega
      · have hki : k = i := by
          have : i ≤ k := by unfold k; omega
          omega
        rw [hki, if_neg (lt_irrefl i), if_neg (by omega)]
        unfold k at hki
        omega
    · rcases ih with hl | ⟨i, hi, ht, hb⟩
      · left
        omega
      · refine Or.inr ⟨i, hi, ?_⟩
        rw [baseStep, if_neg (by omega), if_neg (by omega)]
        omega

end GateWidth

theorem op_3013_progress_base_cover {α : Type} (f : ℕ → α → ℕ) (n : ℕ) (F : Set ℕ)
    (hf : ∀ q a, q+1 ≤ f q a) (hn : n ∈ F) (hF : ∀ q ∈ F, q ≤ n) :
    ∃ S : Finset (Language α), S.Nonempty ∧ S.card ≤ n+1 ∧
      (∀ K ∈ S, K.IsRegular ∧ myhill_nerode_index K ≤ n+1 ∧
        ∀ w : List α, w.foldl f 0 ∈ F → w ∈ K) ∧
      ∀ w : List α, w.foldl f 0 ∉ F → (∀ K ∈ S, w ∈ K) →
        n < w.length ∧ ∀ (i p : ℕ) (hp : p < w.length), i < n → i ≤ p →
          p+n ≤ w.length+i → f i w[p] = i+1 := by
  classical
  let g : ℕ → α → ℕ := fun q a => min n (f q a)
  let H : Language α := {w : List α | w.foldl g 0 ∈ F}
  let D : ℕ → Language α := fun i => {w : List α | w.foldl (GateWidth.baseStep f n i) 0 < n}
  let T := (Finset.range n).image D
  have he : ∀ w : List α, w.foldl f 0 ≤ n → w.foldl g 0 = w.foldl f 0 := by
    intro w
    induction w using List.reverseRecOn with
    | nil => intro; rfl
    | append_singleton w a ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      intro hl
      have := hf (w.foldl f 0) a
      rw [ih (by omega)]
      exact min_eq_right hl
  refine ⟨insert H T, ⟨H, Finset.mem_insert_self _ _⟩, ?_, ?_, ?_⟩
  · have ht : T.card ≤ n := by
      simpa only [Finset.card_range] using (Finset.card_image_le
        (s := Finset.range n) (f := D))
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ht 1)
  · intro K hK
    rcases Finset.mem_insert.mp hK with rfl | hK
    · have hs := GateWidth.small g F n (fun _ _ _ => min_le_left _ _)
      refine ⟨hs.1, hs.2, ?_⟩
      intro w hw
      change w.foldl g 0 ∈ F
      rwa [he w (hF _ hw)]
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hK
      have hi' := Finset.mem_range.mp hi
      have hs := GateWidth.small (GateWidth.baseStep f n i) {q | q < n} n (fun _ _ _ => min_le_left _ _)
      refine ⟨hs.1, hs.2, ?_⟩
      intro w hw
      change w.foldl (GateWidth.baseStep f n i) 0 < n
      have := hF _ hw
      have ht := GateWidth.base_tracks f n i hf hi' w
      omega
  · intro w hw ha
    have hD (i : ℕ) (hi : i < n) : w.foldl (GateWidth.baseStep f n i) 0 < n :=
      ha (D i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem D (Finset.mem_range.mpr hi)))
    have hx : n < w.foldl f 0 := by
      by_contra! hl
      have h : w.foldl g 0 ∈ F := ha H (Finset.mem_insert_self _ _)
      rw [he w hl] at h
      exact hw h
    constructor
    · rcases GateWidth.base_jump f n hf w with h | ⟨i, hi, _, h⟩
      · omega
      · have := hD i hi
        omega
    · intro i p hp hi hip hl
      exact GateWidth.base_window f n i hf hi w (hD i hi) p hp hip hl
