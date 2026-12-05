import AFTD.Prelude

/-!
# finite_core_invariant_separation

Topic: graphs   Node: 0dfca004a5cf

Provenance: helper lemma. Finite extraction of the terminal mass flags in arXiv:2612.02091v1, Corollary 4.6.

Let H be a subgroup of the permutations of n positions. Two arrays of nonnegative integer signals whose evaluations agree on all rational H-invariant polynomials through total degree |H| are in the same H-orbit.
-/

open Finset MvPolynomial

noncomputable def corePositionPolynomial {n : ℕ} (b : ℕ) : List (Fin n) → MvPolynomial (Fin n) ℚ
  | [] => 0
  | i::is => X i + C (b:ℚ) * corePositionPolynomial b is

theorem corePositionPolynomial_degree {n : ℕ} (b : ℕ) (xs : List (Fin n)) :
    (corePositionPolynomial b xs).totalDegree ≤ 1 := by
  induction xs with
  | nil => simp [corePositionPolynomial]
  | cons x xs ih =>
    apply (totalDegree_add _ _).trans
    apply max_le
    · simp
    · exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C,zero_add] using ih)

theorem corePositionPolynomial_eval {n : ℕ} (b : ℕ) (x : Fin n → ℕ) (xs : List (Fin n)) :
    eval (fun i => (x i:ℚ)) (corePositionPolynomial b xs) = ((Nat.ofDigits b (xs.map x) : ℕ) : ℚ) := by
  induction xs with
  | nil => simp [corePositionPolynomial]
  | cons i xs ih => simp [corePositionPolynomial,Nat.ofDigits_cons,ih]

theorem corePositionPolynomial_rename {n : ℕ} (b : ℕ) (f : Fin n → Fin n) (xs : List (Fin n)) :
    rename f (corePositionPolynomial b xs) = corePositionPolynomial b (xs.map f) := by
  induction xs with
  | nil => simp [corePositionPolynomial]
  | cons i xs ih => simp [corePositionPolynomial,ih]

/- A finite permutation group separates bounded integral signals by its invariant polynomials
of degree at most the group order. A mixed-radix code makes one linear probe injective on the box. -/

open Finset SimpleGraph in
theorem finite_core_invariant_separation {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n)))
    (a d : Fin n → ℕ)
    (he : ∀ P : MvPolynomial (Fin n) ℚ, P.totalDegree ≤ Nat.card H →
      (∀ h : H, rename (h.val : Fin n → Fin n) P = P) →
        eval (fun i => (a i:ℚ)) P = eval (fun i => (d i:ℚ)) P) :
    ∃ h : H, ∀ i, d (h.val i)=a i := by
  classical
  let B := (∑ i, a i) + (∑ i, d i) + 2
  have hb : 1 < B := by dsimp [B]; omega
  have ha (i : Fin n) : a i < B := by
    have := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)
    dsimp [B]; omega
  have hd (i : Fin n) : d i < B := by
    have := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ i)
    dsimp [B]; omega
  let target := Nat.ofDigits B (List.ofFn a)
  let f (h : H) : MvPolynomial (Fin n) ℚ :=
    corePositionPolynomial B (List.ofFn (fun i => h.val i)) - C (target:ℚ)
  let F := ∏ h : H, f h
  have hdeg : F.totalDegree ≤ Nat.card H := by
    apply (totalDegree_finsetProd _ _).trans
    calc _ ≤ ∑ _h : H, (1:ℕ) := sum_le_sum fun h _ =>
              (totalDegree_sub_C_le _ _).trans (corePositionPolynomial_degree B _)
         _ = _ := by simp [Nat.card_eq_fintype_card]
  have hact (g h : H) : rename (g.val : Fin n → Fin n) (f h) = f (g*h) := by
    simp only [f,map_sub,rename_C,corePositionPolynomial_rename,List.map_ofFn]
    rfl
  have hinv (g : H) : rename (g.val : Fin n → Fin n) F = F := by
    unfold F
    rw [map_prod]
    simp_rw [hact]
    exact Equiv.prod_comp (Equiv.mulLeft g) f
  have zeroA : eval (fun i => (a i:ℚ)) F = 0 := by
    unfold F
    rw [map_prod]
    apply prod_eq_zero (i := (1 : H)) (mem_univ _) 
    simp [f,corePositionPolynomial_eval,List.map_ofFn,Function.comp_def,target]
  have zeroD := (he F hdeg hinv).symm.trans zeroA
  change eval (fun i => (d i:ℚ)) (∏ h : H, f h) = 0 at zeroD
  rw [map_prod,prod_eq_zero_iff] at zeroD
  obtain ⟨h,_,hh⟩ := zeroD
  have codes : Nat.ofDigits B (List.ofFn fun i : Fin n => d (h.val i)) =
      Nat.ofDigits B (List.ofFn a) := by
    change (eval (fun i => (d i : ℚ)) (corePositionPolynomial B (List.ofFn (fun i => h.val i)) - C (target:ℚ))) = 0 at hh
    rw [map_sub,corePositionPolynomial_eval,eval_C,sub_eq_zero,List.map_ofFn] at hh
    exact_mod_cast hh
  have w₁ : ∀ l ∈ List.ofFn (fun i : Fin n => d (h.val i)), l < B := by
    intro l hl; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl; exact hd _
  have w₂ : ∀ l ∈ List.ofFn a, l < B := by
    intro l hl; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl; exact ha _
  have eq := Nat.ofDigits_inj_of_len_eq hb (by simp) w₁ w₂ codes
  exact ⟨h,fun i => congrFun (List.ofFn_injective eq) i⟩
