import AFTD.Prelude

/-!
# kneser_overlap_strip_projection

Topic: combinatorics   Node: f8665d51ecf3

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Joint changes of both colors at a shared endpoint. Experiments 94450, 94453 and 94459.

Let p+q+h=2k+s and give two natural cutoff tables a and b on subsets T of an h-set. Each table f with block size m satisfies f(T)+f(T complement) ≤ m+1 and f(T) ≤ f(U)+|U minus T|. Then there are new tables A,B satisfying both conditions and preserving all simultaneous opposite comparisons at equal sizes, including the reversed comparisons of complements. For k ≤ |T|+p+q we have k+B(T complement) ≤ |T|+q+A(T) and k+A(T complement) ≤ |T|+p+B(T). At ranks x+y+|T|=k and arbitrary mark flags, every point covered by either old table stays covered. Coverage by f at rank i means i ≥ f(T) and either its mark is present or i+f(T complement)>m.
-/

open Finset in
theorem kneser_overlap_strip_projection {p q h k s : ℕ} (n : p+q+h = 2*k+s)
    (a b : Finset (Fin h) → ℕ)
    (ha : ∀ T, a T + a Tᶜ ≤ p+1) (hb : ∀ T, b T + b Tᶜ ≤ q+1)
    (la : ∀ T U, a T ≤ a U + (U \ T).card)
    (lb : ∀ T U, b T ≤ b U + (U \ T).card) :
    ∃ A B : Finset (Fin h) → ℕ,
      (∀ T, A T + A Tᶜ ≤ p+1 ∧ B T + B Tᶜ ≤ q+1) ∧
      (∀ T U, A T ≤ A U + (U \ T).card ∧ B T ≤ B U + (U \ T).card) ∧
      (∀ T U, T.card = U.card → a T ≤ a U → a Uᶜ ≤ a Tᶜ →
        b U ≤ b T → b Tᶜ ≤ b Uᶜ → A T ≤ A U ∧ B U ≤ B T) ∧
      (∀ T, k ≤ T.card+p+q →
        k+B Tᶜ ≤ T.card+q+A T ∧ k+A Tᶜ ≤ T.card+p+B T) ∧
      (∀ T x y (r t : Prop), x+y+T.card = k →
        (a T ≤ x ∧ (r ∨ p < x+a Tᶜ) ∨ b T ≤ y ∧ (t ∨ q < y+b Tᶜ)) →
        (A T ≤ x ∧ (r ∨ p < x+A Tᶜ) ∨ B T ≤ y ∧ (t ∨ q < y+B Tᶜ))) := by
  classical
  let cut (m r : ℕ) (f g : Finset (Fin h) → ℕ) (T : Finset (Fin h)) :=
    min (m+1) (max (k+g Tᶜ-(T.card+r)) (min (f T) (k+s+1-(T.card+g T))))
  have card (T : Finset (Fin h)) : T.card + Tᶜ.card = h := by
    rw [card_compl, Fintype.card_fin]
    have := card_le_univ T
    rw [Fintype.card_fin] at this
    omega
  have one {m r : ℕ} (eq : m+r+h = 2*k+s)
      (f g : Finset (Fin h) → ℕ)
      (hf : ∀ T, f T + f Tᶜ ≤ m+1) (hg : ∀ T, g T + g Tᶜ ≤ r+1)
      (lf : ∀ T U, f T ≤ f U + (U \ T).card)
      (lg : ∀ T U, g T ≤ g U + (U \ T).card) :
      (∀ T, cut m r f g T + cut m r f g Tᶜ ≤ m+1) ∧
      (∀ T U, cut m r f g T ≤ cut m r f g U + (U \ T).card) ∧
      (∀ T U, T.card = U.card → f T ≤ f U → g U ≤ g T → g Tᶜ ≤ g Uᶜ →
        cut m r f g T ≤ cut m r f g U) ∧
      (∀ T, k + g Tᶜ ≤ T.card+r+cut m r f g T ∨ cut m r f g T = m+1) ∧
      (∀ T, f T < cut m r f g T → T.card+r+cut m r f g T ≤ k+g Tᶜ) ∧
      (∀ T x y (i j : Prop), x+y+T.card=k →
        f T ≤ x ∧ (i ∨ m < x + f Tᶜ) →
        (cut m r f g T ≤ x ∧ (i ∨ m < x+cut m r f g Tᶜ) ∨
          g T ≤ y ∧ (j ∨ r < y+g Tᶜ))) := by
    have lower (T) : k + g Tᶜ ≤ T.card+r+cut m r f g T ∨ cut m r f g T = m+1 := by
      unfold cut
      omega
    have loss (T) : cut m r f g T < f T → k+s+1 ≤ T.card+g T+cut m r f g T := by
      have := hf T
      unfold cut
      omega
    have gain (T) : f T < cut m r f g T → T.card+r+cut m r f g T ≤ k+g Tᶜ := by
      unfold cut
      omega
    refine ⟨?_,?_,?_,lower,gain,?_⟩
    · intro T
      have e := card T
      have a₁ := hf T
      have b₁ := hg T
      have a₂ : cut m r f g T ≤ m+1 := min_le_left _ _
      have b₂ : cut m r f g Tᶜ ≤ m+1 := min_le_left _ _
      have aux (U) (hU : 0 < cut m r f g U) : U.card+g U+cut m r f g U ≤ k+s+1 := by
        have := hg U
        unfold cut at hU ⊢
        omega
      have i₁ := gain T
      have i₂ := gain Tᶜ
      rw [compl_compl] at i₂
      have j₁ := aux T
      have j₂ := aux Tᶜ
      omega
    · intro T U
      have eq' := (card_sdiff_add_card T U).trans
        ((congrArg Finset.card (union_comm T U)).trans (card_sdiff_add_card U T).symm)
      have e := lg U T
      have e' := lg Tᶜ Uᶜ
      rw [show Uᶜ \ Tᶜ = T \ U by ext; simp [and_comm]] at e'
      have := lf T U
      unfold cut
      omega
    · intro T U size i j l
      unfold cut
      omega
    · intro T x y i j size hT
      by_cases hy : r < y + g Tᶜ
      · exact .inr ⟨by have := hg T; omega,.inr hy⟩
      left
      have e := gain T
      refine ⟨by omega, hT.2.imp_right fun ht => ?_⟩
      have z := loss Tᶜ
      have := card T
      omega
  let A := cut p q a b
  let B := cut q p b A
  obtain ⟨ha',la',ma,da,ea,ca⟩ := one n a b ha hb la lb
  obtain ⟨hb',lb',mb,db,eb,cb⟩ := one (m:=q) (r:=p) (by omega) b A hb ha' lb la'
  refine ⟨A,B,fun T => ⟨ha' T,hb' T⟩,fun T U => ⟨la' T U,lb' T U⟩,?_,?_,?_⟩
  · intro T U size i j l o
    have m₁ : A T ≤ A U := ma T U size i l o
    have m₂ : A Uᶜ ≤ A Tᶜ := ma Uᶜ Tᶜ (by rw [card_compl,card_compl,size]) j o
      (by simpa using l)
    exact ⟨m₁,mb U T size.symm l m₁ m₂⟩
  · intro T feas
    have e := card T
    have h₁ : A T + A Tᶜ ≤ p+1 := ha' T
    have h₂ : B T + B Tᶜ ≤ q+1 := hb' T
    have d₁ : k + b Tᶜ ≤ T.card+q+A T ∨ A T = p+1 := da T
    have d₂ : k + A Tᶜ ≤ T.card+p+B T ∨ B T = q+1 := db T
    have e₂ : b Tᶜ < B Tᶜ → Tᶜ.card+p+B Tᶜ ≤ k+A T := by simpa only [compl_compl] using eb Tᶜ
    omega
  · intro T x y i j size hc
    have keep := cb T y x j i (by omega)
    rcases hc with red | blue
    · rcases ca T x y i j size red with h | h
      · exact Or.inl h
      exact (keep h).symm
    exact (keep blue).symm
