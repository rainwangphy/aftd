import AFTD.Prelude
import AFTD.Kb.Tcs.G

/-!
# matroid_hidden_coverage_certificate_without_rainbow

Topic: algorithms   Node: 59401cde98bb

Provenance: helper lemma. Hidden full-fiber route to OP-1998, based on https://arxiv.org/abs/2611.23624. The certificate model and harmonic counting argument are developed in state/campaigns/matroid-in1302/rainbow.md. For the different exact counting objective with ordinary pooled tests see https://arxiv.org/abs/2001.00441.

There exists a map A from Fin 3 to the finite subsets of Fin 6 with both properties below. For every assignment f from Fin 6 to Option (Fin 3), if each color c has one row labeled some c in A(c) and another row labeled some c outside A(c), every row has a label different from none. Also, for every nonempty finite subset S of Fin 6, there is no finite subset J of Fin 3 such that every total coloring f from Fin 6 to Fin 3 with each color c appearing both inside and outside A(c) is injective on S and has image f(S) equal to J.
-/

private theorem bin_count_covers (A : Fin 3 → Finset (Fin 6)) (f : Fin 6 → Option (Fin 3))
    (h : ∀ c, (∃ x ∈ A c, f x = some c) ∧ (∃ y ∉ A c, f y = some c)) :
    ∀ x, f x ≠ none := by
  classical
  choose a ha hfa using fun c => (h c).1
  choose b hb hfb using fun c => (h c).2
  let g (z : Fin 3 × Bool) := if z.2 then a z.1 else b z.1
  have hlabel (c : Fin 3) (i : Bool) : f (g (c,i)) = some c := by
    cases i <;> simp [g,hfa,hfb]
  have hinj : Function.Injective g := by
    rintro ⟨c,i⟩ ⟨d,j⟩ he
    have ce : c = d := Option.some.inj ((hlabel c i).symm.trans ((congrArg f he).trans (hlabel d j)))
    subst d
    have hab : a c ≠ b c := fun h' => hb c (h' ▸ ha c)
    cases i <;> cases j <;> simp_all [g]
  have hsur := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj,by simp⟩
  intro x hx
  obtain ⟨⟨c,i⟩,rfl⟩ := hsur.surjective x
  rw [hlabel] at hx
  contradiction

theorem matroid_hidden_coverage_certificate_without_rainbow :
    ∃ A : Fin 3 → Finset (Fin 6),
      (∀ f : Fin 6 → Option (Fin 3),
        (∀ c, (∃ x ∈ A c, f x = some c) ∧ (∃ y ∉ A c, f y = some c)) →
        ∀ x, f x ≠ none) ∧
      ∀ S : Finset (Fin 6), S.Nonempty → ¬ ∃ J : Finset (Fin 3),
        ∀ f : Fin 6 → Fin 3,
          (∀ c, (∃ x ∈ A c, f x = c) ∧ (∃ y ∉ A c, f y = c)) →
          Set.InjOn f (S : Set (Fin 6)) ∧ S.image f = J := by
  let A : Fin 3 → Finset (Fin 6) := ![{0,1,2},{0,1,3},{0,2,3}]
  let models : Fin 3 → Fin 6 → Fin 3 :=
    ![![0,1,1,2,0,2], ![0,1,2,0,2,1], ![1,2,0,2,1,0]]
  have good : ∀ i c, (∃ x ∈ A c, models i x = c) ∧ (∃ y ∉ A c, models i y = c) := by decide
  have obs : ∀ s : Finset (Fin 6), s.Nonempty →
      ¬ ((∀ x ∈ s, ∀ y ∈ s, models 0 x = models 0 y → x = y) ∧
        ∀ i, s.image (models i) = s.image (models 0)) := by decide
  refine ⟨A,bin_count_covers A,?_⟩
  rintro S hS ⟨J,hJ⟩
  have h (i : Fin 3) := hJ (models i) (good i)
  exact obs S hS ⟨fun _ hx _ hy he => (h 0).1 hx hy he,
    fun i => (h i).2.trans (h 0).2.symm⟩
