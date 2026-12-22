import AFTD.Prelude

/-!
# op_4089_theta_palindromic_conjugates_of_palindrome

Topic: combinatorics   Node: 6f5d339aacb7

Provenance: formalization of a published result. Source: arXiv:2612.29551 Section 4 Lemma 4.1

For any alphabet, any antimorphic involution θ, and any word w that is a θ-palindrome, the set of θ-palindromes in the set of θ-conjugates of w is the singleton {w}.
-/

theorem op_4089_list_cross_eq_nat {α : Type*} (n : ℕ) :
    ∀ (A B v X : List α), A.length = n → A ++ v = X ++ B → B ++ v = X ++ A → A.length = B.length → A = B := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A B v X hn hA hB hlen
    have hlen_X : X.length = v.length := by
      have h := congr_arg List.length hA
      simp only [List.length_append] at h
      omega
    by_cases hv : v = []
    · rw [hv, List.append_nil] at hA
      have hX : X = [] := by
        rw [hv] at hlen_X
        exact List.length_eq_zero_iff.mp hlen_X
      rw [hX, List.nil_append] at hA
      exact hA
    have hv_pos : 0 < v.length := by
      have : v.length ≠ 0 := by
        intro hz
        exact hv (List.length_eq_zero_iff.mp hz)
      omega
    by_cases hle : A.length ≤ v.length
    · have h_splitA : ∃ as, X = A ++ as := by
        rw [List.append_eq_append_iff] at hA
        rcases hA with (⟨as, has, _⟩ | ⟨bs, hbs, _⟩)
        · exact ⟨as, has⟩
        · have : A.length = X.length + bs.length := by rw [hbs, List.length_append]
          have : bs.length = 0 := by omega
          have hbs0 : bs = [] := List.length_eq_zero_iff.mp this
          rw [hbs0, List.append_nil] at hbs
          exact ⟨[], by rw [hbs, List.append_nil]⟩
      have h_splitB : ∃ as, X = B ++ as := by
        rw [List.append_eq_append_iff] at hB
        rcases hB with (⟨as, has, _⟩ | ⟨bs, hbs, _⟩)
        · exact ⟨as, has⟩
        · have : B.length = X.length + bs.length := by rw [hbs, List.length_append]
          have : bs.length = 0 := by omega
          have hbs0 : bs = [] := List.length_eq_zero_iff.mp this
          rw [hbs0, List.append_nil] at hbs
          exact ⟨[], by rw [hbs, List.append_nil]⟩
      rcases h_splitA with ⟨asA, hasA⟩
      rcases h_splitB with ⟨asB, hasB⟩
      have h_eq : A ++ asA = B ++ asB := by rw [← hasA, hasB]
      exact (List.append_inj h_eq hlen).1
    · have hgt : v.length < A.length := by omega
      have h_splitA : ∃ A', A = A' ++ v := by
        rw [List.append_eq_append_iff] at hB
        rcases hB with (⟨as, has1, has2⟩ | ⟨bs, hbs1, hbs2⟩)
        · have : v.length = as.length + A.length := by rw [has2, List.length_append]
          omega
        · exact ⟨bs, hbs2⟩
      have h_splitB : ∃ B', B = B' ++ v := by
        rw [List.append_eq_append_iff] at hA
        rcases hA with (⟨as, has1, has2⟩ | ⟨bs, hbs1, hbs2⟩)
        · have : v.length = as.length + B.length := by rw [has2, List.length_append]
          omega
        · exact ⟨bs, hbs2⟩
      rcases h_splitA with ⟨A', rfl⟩
      rcases h_splitB with ⟨B', rfl⟩
      have hA' : A' ++ v = X ++ B' := by
        have hA1 := hA
        rw [← List.append_assoc] at hA1
        exact List.append_cancel_right hA1
      have hB' : B' ++ v = X ++ A' := by
        have hB1 := hB
        rw [← List.append_assoc] at hB1
        exact List.append_cancel_right hB1
      have hlen' : A'.length = B'.length := by
        have hlen_copy := hlen
        simp only [List.length_append] at hlen_copy
        omega
      have hlt : A'.length < n := by
        have : (A' ++ v).length = n := hn
        simp only [List.length_append] at this
        omega
      have h_rec := ih A'.length hlt A' B' v X rfl hA' hB' hlen'
      rw [h_rec]

theorem op_4089_list_cross_eq {α : Type*} (A B v X : List α)
    (hA : A ++ v = X ++ B) (hB : B ++ v = X ++ A) (hlen : A.length = B.length) : A = B :=
  op_4089_list_cross_eq_nat A.length A B v X rfl hA hB hlen

theorem op_4089_theta_nil {α : Type*} (θ : List α → List α)
    (h_anti : ∀ u v : List α, θ (u ++ v) = θ v ++ θ u) : θ [] = [] := by
  have h : θ [] = θ [] ++ θ [] := by
    have h1 := h_anti [] []
    rw [List.append_nil] at h1
    exact h1
  have hlen : (θ []).length = (θ []).length + (θ []).length := by
    have h2 := congr_arg List.length h
    rw [List.length_append] at h2
    exact h2
  have hzero : (θ []).length = 0 := by omega
  exact List.length_eq_zero_iff.mp hzero

theorem op_4089_length_theta_ge_one {α : Type*} (θ : List α → List α)
    (h_anti : ∀ u v : List α, θ (u ++ v) = θ v ++ θ u) (h_inv : Function.Involutive θ)
    (a : α) : 1 ≤ (θ [a]).length := by
  by_contra h
  have h0 : (θ [a]).length = 0 := by omega
  have hnil : θ [a] = [] := List.length_eq_zero_iff.mp h0
  have hinv_a := h_inv [a]
  rw [hnil, op_4089_theta_nil θ h_anti] at hinv_a
  contradiction

theorem op_4089_length_le_length_theta {α : Type*} (θ : List α → List α)
    (h_anti : ∀ u v : List α, θ (u ++ v) = θ v ++ θ u) (h_inv : Function.Involutive θ)
    (l : List α) : l.length ≤ (θ l).length := by
  induction l with
  | nil => rw [op_4089_theta_nil θ h_anti]
  | cons a as ih =>
    change (a :: as).length ≤ (θ ([a] ++ as)).length
    rw [h_anti, List.length_append]
    simp only [List.length_cons]
    have h1 := op_4089_length_theta_ge_one θ h_anti h_inv a
    omega

theorem op_4089_length_theta {α : Type*} (θ : List α → List α)
    (h_anti : ∀ u v : List α, θ (u ++ v) = θ v ++ θ u) (h_inv : Function.Involutive θ)
    (l : List α) : (θ l).length = l.length := by
  have h1 := op_4089_length_le_length_theta θ h_anti h_inv l
  have h2 := op_4089_length_le_length_theta θ h_anti h_inv (θ l)
  rw [h_inv l] at h2
  omega

/-- A theta-palindrome has exactly one theta-palindromic conjugate, itself (Lemma 4.1 of arXiv:2612.29551). -/
theorem op_4089_theta_palindromic_conjugates_of_palindrome
    {α : Type*} (θ : List α → List α)
    (h_anti : ∀ u v : List α, θ (u ++ v) = θ v ++ θ u) (h_inv : Function.Involutive θ)
    (w : List α) (hw : θ w = w) :
    { c | (∃ u v, w = u ++ v ∧ c = θ v ++ u) ∧ θ c = c } = ({w} : Set (List α)) := by
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨u, v, hw_split, rfl⟩, hc_pal⟩
    have h1 : u ++ v = θ v ++ θ u := by
      calc u ++ v = w := hw_split.symm
      _ = θ w := hw.symm
      _ = θ (u ++ v) := by rw [hw_split]
      _ = θ v ++ θ u := h_anti u v
    have h2 : θ u ++ v = θ v ++ u := by
      have h_inv_c : θ (θ v ++ u) = θ u ++ v := by
        rw [h_anti, h_inv v]
      rw [← h_inv_c]
      exact hc_pal
    have hlen : u.length = (θ u).length := (op_4089_length_theta θ h_anti h_inv u).symm
    have hu_pal : u = θ u := op_4089_list_cross_eq u (θ u) v (θ v) h1 h2 hlen
    rw [hu_pal]
    have : θ v ++ θ u = θ (u ++ v) := (h_anti u v).symm
    rw [this, ← hw_split, hw]
  · intro hc
    rw [hc]
    refine ⟨⟨w, [], by rw [List.append_nil], ?_⟩, hw⟩
    rw [op_4089_theta_nil θ h_anti, List.nil_append]
