import AFTD.Prelude
import AFTD.Kb.Tcs.NoClashTeachingCriticalDensityOmittedPerfectCode

/-!
# no_clash_teaching_critical_density_length_mersenne

Topic: learning   Node: 54425c3070a9

Provenance: original. Related work: Related work: arXiv:2612.23478 (stable sample compression, condition (23)) and arXiv:2205.02792 (no-clash teaching). Combines the perfect-code consequence of the no-clash packing bound with the sphere-packing count.

Let X be a finite type (any universe) with Fintype.card X = n, let p ≥ 1 be a natural number with n = 2p + 1, and let H be a set of functions X → Bool with n · 2^n ≤ (n + 1) · |H|, where |H| is H.ncard. Suppose there is a map T : (X → Bool) → Finset X such that (T h).card ≤ p for every h in H, and for all g, h in H with g ≠ h there is x in T g or in T h with g x ≠ h x. Then there is a natural number k with n + 1 = 2^k.
-/

theorem no_clash_teaching_critical_density_length_mersenne
    {X : Type*} [Fintype X] (p : ℕ) (hp : 1 ≤ p) (hn : Fintype.card X = 2 * p + 1)
    (H : Set (X → Bool))
    (hd : Fintype.card X * 2 ^ Fintype.card X ≤ (Fintype.card X + 1) * H.ncard)
    (ht : ∃ T : (X → Bool) → Finset X, (∀ h ∈ H, (T h).card ≤ p) ∧
        ∀ g ∈ H, ∀ h ∈ H, g ≠ h → ∃ x, (x ∈ T g ∨ x ∈ T h) ∧ g x ≠ h x) :
    ∃ k : ℕ, Fintype.card X + 1 = 2 ^ k := by
  classical
  obtain ⟨T, h1, h2⟩ := ht
  have hc := no_clash_teaching_critical_density_omitted_perfect_code p hp hn H hd T h1 h2
  let F : {c : X → Bool // c ∉ H} × Option X → (X → Bool) := fun q =>
    q.2.elim q.1.val (fun x => Function.update q.1.val x (!q.1.val x))
  have near : ∀ q, hammingDist q.1.val (F q) ≤ 1 := by
    rintro ⟨c, _ | x⟩
    · simp [F]
    · unfold hammingDist
      refine (Finset.card_le_card (t := {x}) ?_).trans (by simp)
      intro y hy
      by_contra hne
      simp only [Finset.mem_singleton] at hne
      exact (Finset.mem_filter.mp hy).2 (Function.update_of_ne hne _ _).symm
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨c, a⟩ ⟨d, b⟩ h
      have e : c = d := Subtype.ext ((hc (F (c, a))).unique ⟨c.2, near (c, a)⟩ ⟨d.2, h ▸ near (d, b)⟩)
      subst e
      refine Prod.ext rfl ?_
      rcases a with _ | x <;> rcases b with _ | y
      · rfl
      · have := congrFun h y; simp [F] at this
      · have := congrFun h x; simp [F] at this
      · by_cases hxy : x = y
        · rw [hxy]
        · have := congrFun h x; simp [F, hxy] at this
    · intro w
      obtain ⟨c, ⟨hcH, hcd⟩, -⟩ := hc w
      by_cases e : c = w
      · exact ⟨(⟨c, hcH⟩, none), e⟩
      obtain ⟨x, hx⟩ := Function.ne_iff.mp e
      refine ⟨(⟨c, hcH⟩, some x), funext fun y => ?_⟩
      by_cases hy : y = x
      · subst hy
        simp only [F, Option.elim, Function.update_self]
        revert hx; cases c y <;> cases w y <;> simp
      · simp only [F, Option.elim, Function.update_of_ne hy]
        by_contra ne
        unfold hammingDist at hcd
        exact hy (Finset.card_le_one.mp hcd y (by simpa using ne) x (by simpa using hx))
  have hcard := Fintype.card_of_bijective bij
  rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Fintype.card_bool] at hcard
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro_left _ hcard)
  exact ⟨k, hk⟩
