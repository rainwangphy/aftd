import AFTD.Prelude

/-!
# mms_pin_two_tests

Topic: fair_division   Node: 372abcef9346

Provenance: helper lemma. Finite counting step for the private extension bound, OP-4106 IN-2718. See state/campaigns/subadditive_half_mms/session8.md. The sets of size two record the two classes meeting a shared good.

Each of finitely many pairs has two distinct endpoints and each endpoint occurs in two pairs. There are as many pairs as endpoints. At each endpoint, for either order of its incident pairs, test false passes on the first or test true passes on the second. Then a designated pair has a passing incidence, or some other pair has a test that passes on both endpoints.
-/

open Finset

theorem mms_pin_two_tests {ι β : Type} [DecidableEq ι] [DecidableEq β]
    (F : β → Finset ι) (L : Finset β) (a : β) (ha : a ∈ L)
    (size : (L.biUnion F).card = L.card)
    (pair : ∀ e ∈ L, (F e).card = 2)
    (deg : ∀ x ∈ L.biUnion F, (L.filter fun e => x ∈ F e).card = 2)
    (P : ι → β → Bool → Prop)
    (step : ∀ x e f, e ∈ L → f ∈ L → e ≠ f → x ∈ F e → x ∈ F f →
      P x e false ∨ P x f true) :
    (∃ x ∈ F a, ∃ b, P x a b) ∨
      ∃ e ∈ L, e ≠ a ∧ ∃ b, ∀ x ∈ F e, P x e b := by
  classical
  by_contra h
  have no (x) (p : x ∈ F a) (b) : ¬ P x a b := fun q => h (.inl ⟨x,p,b,q⟩)
  let V := L.biUnion F
  let d (x e) : ℕ := (if P x e false then 1 else 0) + (if P x e true then 1 else 0)
  let w (x e) := if x ∈ F e then d x e else 0
  have low (x) (p : x ∈ V) : 2 ≤ ∑ e ∈ L, w x e := by
    obtain ⟨e,f,n,q⟩ := card_eq_two.mp (deg x p)
    have i : e ∈ L.filter (fun t => x ∈ F t) := by simp [q]
    have j : f ∈ L.filter (fun t => x ∈ F t) := by simp [q]
    obtain ⟨u,r⟩ := mem_filter.mp i
    obtain ⟨v,s⟩ := mem_filter.mp j
    have l := step x e f u v n r s
    have m := step x f e v u n.symm s r
    unfold w
    rw [← sum_filter,q,sum_pair n]
    unfold d
    split_ifs <;> simp_all only [or_false,false_or,not_false_eq_true] <;> omega
  have score (e) (u : e ∈ L) : (∑ x ∈ V, w x e) = ∑ x ∈ F e, d x e := by
    have sub : F e ⊆ V := fun _ m => mem_biUnion.mpr ⟨e,u,m⟩
    unfold w
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
  have high (e) (u : e ∈ L) : (∑ x ∈ V, w x e) ≤ 2 := by
    rw [score e u]
    obtain ⟨x,y,n,t⟩ := card_eq_two.mp (pair e u)
    have k (b) (r : P x e b) (s : P y e b) : False := by
      by_cases g : e = a
      · subst e
        exact no x (by simp [t]) b r
      exact h (.inr ⟨e,u,g,b,by simp [t,r,s]⟩)
    rw [t,sum_pair n]
    unfold d
    split_ifs <;> first | omega | exact (k false (by assumption) (by assumption)).elim |
      exact (k true (by assumption) (by assumption)).elim
  have strict : (∑ x ∈ V, w x a) < 2 := by
    rw [score a ha,sum_eq_zero (fun x t => by simp [d,no x t])]
    decide
  have o := sum_lt_sum high ⟨a,ha,strict⟩
  rw [sum_comm] at o
  have g := (sum_le_sum low).trans_lt o
  simp [V,size] at g
