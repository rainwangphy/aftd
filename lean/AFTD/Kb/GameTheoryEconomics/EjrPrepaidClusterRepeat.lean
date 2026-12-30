import AFTD.Prelude

/-!
# ejr_prepaid_cluster_repeat

Topic: social_choice   Node: 05a9fea64ca6

Provenance: helper lemma. IN-3549, OP-22, approval rankings arXiv:2007.01795 §7.1 Q2. Necessary arithmetic of the two-core example in experiment 94944. This rules out a multiplicity cap for zero prices, leaving prepaid existence open.

In a two-core purchase array with five seed columns, two ordinary rows and eleven variants per column, the payment and witness inequalities stated here force at least eleven copies of an individual special demand on one side.
-/

open Finset

theorem ejr_prepaid_cluster_repeat
    (L J h bonus x y : ℕ) (f : Fin 5 → ℕ) (A B : Fin 5 → Fin 11 → ℕ)
    (count : ∑ i, f i = L)
    (aux : (∑ c, ∑ i, A c i) + (∑ c, ∑ i, B c i) = J)
    (book : x + y + J = L)
    (cap : ∀ c, (∑ i, A c i) + (∑ i, B c i) ≤ f c)
    (pro : 10000*h ≤ bonus)
    (size : bonus + 10*(h-3) ≤ 10001*h)
    (pay : 10000*L ≤ 9*(2*10001+2*9451)+9*5*999+bonus+550*J)
    (rows : ∀ c, f c < 9 → 11 ≤ x ∧ 11 ≤ y)
    (left : ∀ c i, f c < 9 →
      11 ≤ (∑ j, ∑ k, A j k) ∨ ∃ d l, 11 ≤ A c i + B d l)
    (right : ∀ c i, f c < 9 →
      11 ≤ (∑ j, ∑ k, B j k) ∨ ∃ d l, 11 ≤ B c i + A d l) :
    (∃ c i, 11 ≤ A c i) ∨ ∃ c i, 11 ≤ B c i := by
  by_contra! bad
  have b : L ≤ 44 := by omega
  have pick : ∃ c, f c < 9 := by
    by_contra! large
    have s : ∑ _ : Fin 5, 9 ≤ ∑ c, f c := sum_le_sum (fun c _ => large c)
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,count] at s
    omega
  obtain ⟨c,small⟩ := pick
  obtain ⟨mx,my⟩ := rows c small
  have zero (g : Fin 11 → ℕ) (few : ∑ i, g i < 9) : ∃ i, g i = 0 := by
    by_contra! pos
    have s : ∑ _ : Fin 11, 1 ≤ ∑ i, g i := by
      apply sum_le_sum
      intro i _
      exact Nat.pos_of_ne_zero (pos i)
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at s
    omega
  have cc := cap c
  obtain ⟨i,ai⟩ := zero (A c) (by omega)
  obtain ⟨j,bj⟩ := zero (B c) (by omega)
  have u := (left c i small).resolve_right (by
    rintro ⟨d,l,z⟩
    have := bad.2 d l
    omega)
  have v := (right c j small).resolve_right (by
    rintro ⟨d,l,z⟩
    have := bad.1 d l
    omega)
  omega
