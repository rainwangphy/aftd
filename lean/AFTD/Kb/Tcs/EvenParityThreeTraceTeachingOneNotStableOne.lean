import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.HasTraceNoClashTeaching
import AFTD.Kb.Tcs.EvenParityThree

/-!
# even_parity_three_trace_teaching_one_not_stable_one

Topic: learning   Node: 5bf81676057e

Provenance: original. Related work: AFTD open problem OP-3800 (a question raised here, building on arXiv:2612.23478, Lemma 39 and Theorem 2); the sharpness of the factor 2 at the class the entry names.

Let even_parity_three be the class of the four words 000, 011, 101, 110 on three points (functions h : Fin 3 → Bool with h 0 xor h 1 xor h 2 = false). Then has_trace_no_clash_teaching even_parity_three 1 holds and has_stable_sample_compression even_parity_three 1 fails. A sample is a finite set S of labelled examples (x,b) in X × Bool; it is realizable by H if some h in H has h(x) = b for every (x,b) in S. has_stable_sample_compression H k means: there is one map A from finite sets of labelled examples to functions X → Bool such that for every sample S realizable by H, A(S) agrees with every example of S, and some C ⊆ S with at most k examples satisfies A(R) = A(S) for every R with C ⊆ R ⊆ S. A(S) need not lie in H. has_trace_no_clash_teaching H p means: for every finite U ⊆ X separately, there is a map T from functions U → Bool to finite subsets of U such that, over the restrictions of members of H to U, every T(g) has at most p points and any two distinct restrictions g, h differ at some point of T(g) ∪ T(h).
-/

theorem even_parity_three_trace_teaching_one_not_stable_one : has_trace_no_clash_teaching even_parity_three 1 ∧
    ¬ has_stable_sample_compression even_parity_three 1 := by
  constructor
  · classical
    -- t U f = the taught coordinate
    let t : Finset (Fin 3) → (Fin 3 → Bool) → Fin 3 := fun U f =>
      if U = Finset.univ then
        (if f 0 = false then (if f 1 = false then 0 else 1) else (if f 1 = true then 2 else 0))
      else if 0 ∈ U then
        (if 1 ∈ U then (if f 0 = f 1 then 0 else 1)
         else if 2 ∈ U then (if f 0 = f 2 then 0 else 2) else 0)
      else if 1 ∈ U then (if 2 ∈ U then (if f 1 = f 2 then 1 else 2) else 1) else 2
    have main : ∀ U : Finset (Fin 3), ∀ a0 a1 b0 b1 : Bool,
        (∃ x ∈ U, ![a0, a1, xor a0 a1] x ≠ ![b0, b1, xor b0 b1] x) →
        (t U ![a0, a1, xor a0 a1] ∈ U ∧
          ![a0, a1, xor a0 a1] (t U ![a0, a1, xor a0 a1]) ≠ ![b0, b1, xor b0 b1] (t U ![a0, a1, xor a0 a1])) ∨
        (t U ![b0, b1, xor b0 b1] ∈ U ∧
          ![a0, a1, xor a0 a1] (t U ![b0, b1, xor b0 b1]) ≠ ![b0, b1, xor b0 b1] (t U ![b0, b1, xor b0 b1])) := by
      decide +kernel
    have loc : ∀ U : Finset (Fin 3), ∀ f f' : Fin 3 → Bool, (∀ x ∈ U, f x = f' x) → t U f = t U f' := by
      decide +kernel
    have form : ∀ f ∈ even_parity_three, f = ![f 0, f 1, xor (f 0) (f 1)] := by
      intro f hf
      have hf' : xor (xor (f 0) (f 1)) (f 2) = false := hf
      funext i
      fin_cases i
      · rfl
      · rfl
      · revert hf'; simp only [Fin.reduceFinMk]
        show _ → f 2 = xor (f 0) (f 1)
        cases f 0 <;> cases f 1 <;> cases f 2 <;> simp
    intro U
    let ext : (U → Bool) → Fin 3 → Bool := fun g x => if h : x ∈ U then g ⟨x, h⟩ else false
    have hext : ∀ f : Fin 3 → Bool, t U (ext (U.restrict f)) = t U f := by
      intro f; apply loc; intro x hx; simp [ext, hx]
    refine ⟨fun g => U.attach.filter (fun x => x.1 = t U (ext g)), ?_, ?_⟩
    · intro g _
      rw [Finset.card_le_one]
      intro a ha b hb
      exact Subtype.ext ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
    · rintro _ ⟨f, hf, rfl⟩ _ ⟨f', hf', rfl⟩ hne
      have hx : ∃ x ∈ U, f x ≠ f' x := by
        by_contra hc
        push Not at hc
        exact hne (funext fun x => hc x.1 x.2)
      have h := main U (f 0) (f 1) (f' 0) (f' 1)
      rw [← form f hf, ← form f' hf'] at h
      rcases h hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨⟨_, h1⟩, Or.inl (Finset.mem_filter.2 ⟨Finset.mem_attach _ _, (hext f).symm⟩), h2⟩
      · exact ⟨⟨_, h1⟩, Or.inr (Finset.mem_filter.2 ⟨Finset.mem_attach _ _, (hext f').symm⟩), h2⟩
  · classical
    rintro ⟨A, hA⟩
    let F : Fin 3 → Bool → Fin 3 → Bool := fun x a => A {(x, a)}
    have real2 : ∀ x y : Fin 3, x ≠ y → ∀ a b : Bool, ∃ h : Fin 3 → Bool,
        xor (xor (h 0) (h 1)) (h 2) = false ∧ h x = a ∧ h y = b := by decide +kernel
    -- one retained example can be taken to be a singleton
    have single : ∀ S : Finset (Fin 3 × Bool), S.Nonempty → is_realizable_sample even_parity_three S →
        ∃ e ∈ S, A {e} = A S := by
      intro S hS hr
      obtain ⟨_, C, h1, h2, h3⟩ := hA S hr
      rcases C.eq_empty_or_nonempty with rfl | ⟨e, he⟩
      · obtain ⟨e, he⟩ := hS
        exact ⟨e, he, h3 _ (Finset.empty_subset _) (Finset.singleton_subset_iff.2 he)⟩
      · have : C = {e} := Finset.eq_singleton_iff_unique_mem.2
          ⟨he, fun y hy => Finset.card_le_one.1 h2 y hy e he⟩
        subst this
        exact ⟨e, h1 he, h3 _ subset_rfl h1⟩
    have self : ∀ x a, F x a x = a := by
      intro x a
      obtain ⟨y, hy⟩ : ∃ y : Fin 3, x ≠ y := by revert x; decide
      obtain ⟨h, h1, h2, _⟩ := real2 x y hy a a
      exact (hA {(x, a)} ⟨h, h1, by simp [h2]⟩).1 (x, a) (by simp)
    have pair : ∀ x y, x ≠ y → ∀ a b, F x a y = b ∨ F y b x = a := by
      intro x y hxy a b
      obtain ⟨h, h1, h2, h3⟩ := real2 x y hxy a b
      have hr : is_realizable_sample even_parity_three {(x, a), (y, b)} :=
        ⟨h, h1, by simp [h2, h3]⟩
      obtain ⟨e, he, hAe⟩ := single _ ⟨(x, a), by simp⟩ hr
      have c := (hA _ hr).1
      rcases Finset.mem_insert.1 he with rfl | he
      · left; show A {(x, a)} y = b; rw [hAe]; exact c (y, b) (by simp)
      · rw [Finset.mem_singleton] at he; subst he
        right; show A {(y, b)} x = a; rw [hAe]; exact c (x, a) (by simp)
    have full : ∀ a b : Bool, ∃ x, ∀ y, F x (![a, b, xor a b] x) y = ![a, b, xor a b] y := by
      intro a b
      have hr : is_realizable_sample even_parity_three
          (Finset.univ.image fun x : Fin 3 => (x, ![a, b, xor a b] x)) := by
        refine ⟨![a, b, xor a b], ?_, ?_⟩
        · show xor (xor a b) (xor a b) = false
          simp
        · intro e he
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 he
          rfl
      obtain ⟨e, he, hAe⟩ := single _ (Finset.univ_nonempty.image _) hr
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 he
      refine ⟨x, fun y => ?_⟩
      show A {(x, _)} y = _
      rw [hAe]
      exact (hA _ hr).1 (y, _) (Finset.mem_image_of_mem _ (Finset.mem_univ y))
    have fin : ∀ p0 p1 p2 p3 q0 q1 q2 q3 r0 r1 r2 r3 : Bool,
        let F : Fin 3 → Bool → Fin 3 → Bool := ![fun a => bif a then ![true, p0, p1] else ![false, p2, p3],
          fun a => bif a then ![q0, true, q1] else ![q2, false, q3],
          fun a => bif a then ![r0, r1, true] else ![r2, r3, false]]
        ¬ ((∀ x y, x ≠ y → ∀ a b, F x a y = b ∨ F y b x = a) ∧
          ∀ a b : Bool, ∃ x, ∀ y, F x (![a, b, xor a b] x) y = ![a, b, xor a b] y) := by
      decide +kernel
    have eqF : F = ![fun a => bif a then ![true, F 0 true 1, F 0 true 2] else ![false, F 0 false 1, F 0 false 2],
          fun a => bif a then ![F 1 true 0, true, F 1 true 2] else ![F 1 false 0, false, F 1 false 2],
          fun a => bif a then ![F 2 true 0, F 2 true 1, true] else ![F 2 false 0, F 2 false 1, false]] := by
      funext x a y
      fin_cases x <;> cases a <;> fin_cases y <;> first | rfl | exact self _ _
    have h := fin (F 0 true 1) (F 0 true 2) (F 0 false 1) (F 0 false 2) (F 1 true 0) (F 1 true 2)
      (F 1 false 0) (F 1 false 2) (F 2 true 0) (F 2 true 1) (F 2 false 0) (F 2 false 1)
    rw [← eqF] at h
    exact h ⟨pair, full⟩
