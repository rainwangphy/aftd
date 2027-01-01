import AFTD.Prelude

/-!
# dyadic_unique_sum_obstruction

Topic: graphs   Node: 23aecbd5ed13

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. The normalized model tests the cofactor demands of two prime groups at every scale.

Two predicates on natural numbers both hold at zero. For each predicate, if it holds at one then it fails at 2,3,4,5 and cannot hold at both 6 and 7. Neither predicate can hold simultaneously at 2,4,6. It is impossible for every natural number to be a unique sum of a member of the first predicate and a member of the second.
-/

theorem dyadic_unique_sum_obstruction (A B : ℕ → Prop) (a0 : A 0) (b0 : B 0)
    (forbidA : (A 1 → ¬A 2 ∧ ¬A 3 ∧ ¬A 4 ∧ ¬A 5 ∧ ¬(A 6 ∧ A 7)) ∧ ¬(A 2 ∧ A 4 ∧ A 6))
    (forbidB : (B 1 → ¬B 2 ∧ ¬B 3 ∧ ¬B 4 ∧ ¬B 5 ∧ ¬(B 6 ∧ B 7)) ∧ ¬(B 2 ∧ B 4 ∧ B 6))
    (rep : ∀ n : ℕ, ∃ r s, A r ∧ B s ∧ r+s = n)
    (uniq : ∀ r s u v, A r → B s → A u → B v → r+s = u+v → r = u) : False := by
  have step (P Q : ℕ → Prop) (p0 : P 0) (q0 : Q 0) (p1 : P 1)
      (fp : ¬P 2 ∧ ¬P 3 ∧ ¬P 4 ∧ ¬P 5 ∧ ¬(P 6 ∧ P 7)) (fq : ¬(Q 2 ∧ Q 4 ∧ Q 6))
      (ex : ∀ n : ℕ, ∃ r s, P r ∧ Q s ∧ r+s = n)
      (un : ∀ r s u v, P r → Q s → P u → Q v → r+s = u+v → r = u) : False := by
    obtain ⟨n2,n3,n4,n5,n67⟩ := fp
    have cut (k : ℕ) (h : Q k) : ¬ Q (k+1) := by
      intro hh
      have := un _ _ _ _ p1 h p0 hh (by omega)
      omega
    have q2 : Q 2 := by
      obtain ⟨r,s,hr,hs,he⟩ := ex 2
      have h1 := cut 0 q0
      have h : r = 0 := by
        by_contra hn
        rcases (show r=1 ∨ r=2 by omega) with rfl|rfl
        · exact h1 (by rw [show s = 1 by omega] at hs; exact hs)
        exact n2 hr
      rwa [show s = 2 by omega] at hs
    have q4 : Q 4 := by
      obtain ⟨r,s,hr,hs,he⟩ := ex 4
      have h1 := cut 2 q2
      have h : r = 0 := by
        by_contra hn
        rcases (show r=1 ∨ r=2 ∨ r=3 ∨ r=4 by omega) with rfl|rfl|rfl|rfl
        · exact h1 (by rw [show s = 3 by omega] at hs; exact hs)
        · exact n2 hr
        · exact n3 hr
        exact n4 hr
      rwa [show s = 4 by omega] at hs
    have p6 : P 6 := by
      obtain ⟨r,s,hr,hs,he⟩ := ex 6
      have h : r = 6 := by
        by_contra hn
        rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
        · exact fq ⟨q2,q4,(show s = 6 by omega) ▸ hs⟩
        · exact cut 4 q4 (by rw [show s = 5 by omega] at hs; exact hs)
        · exact n2 hr
        · exact n3 hr
        · exact n4 hr
        exact n5 hr
      rwa [h] at hr
    obtain ⟨r,s,hr,hs,he⟩ := ex 7
    rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have := un _ _ _ _ p1 hs p6 q2 (by omega)
      omega
    · exact fq ⟨q2,q4,(show s = 6 by omega) ▸ hs⟩
    · exact n2 hr
    · exact n3 hr
    · exact n4 hr
    · exact n5 hr
    · exact cut 0 q0 (by rw [show s = 1 by omega] at hs; exact hs)
    exact n67 ⟨p6,hr⟩
  obtain ⟨r,s,hr,hs,he⟩ := rep 1
  rcases (show r=1 ∨ s=1 by omega) with rfl|rfl
  · exact step A B a0 b0 hr (forbidA.1 hr) forbidB.2 rep uniq
  apply step B A b0 a0 hs (forbidB.1 hs) forbidA.2
  · intro n
    obtain ⟨u,v,h1,h2,h3⟩ := rep n
    exact ⟨v,u,h2,h1,by omega⟩
  intro u v w z h1 h2 h3 h4 h
  have := uniq _ _ _ _ h2 h1 h4 h3 (by omega)
  omega
