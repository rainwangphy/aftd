import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteTransducerWordTm2Poly

/-!
# ks2_source_code_tm2

Topic: np_completeness   Node: 13b5e86489c4

Provenance: helper lemma. Helper for OP-2182, arXiv:2611.27740, Section 4. Direct finite tableau construction from the knowledge base definition of nondeterministic polynomial time.

For every finite alphabet the fixed-width Boolean word encoding ks2_source_code is computable by a polynomial-time TM2 machine, including for the empty alphabet.
-/

noncomputable def ks2_source_letter {Γ : Type} [Fintype Γ] (z : Γ) : List Bool :=
  List.ofFn (fun i : Fin (Fintype.card Γ + 1) => decide ((Fintype.equivFin Γ z).val = i.val))

noncomputable def ks2_source_code {Γ : Type} [Fintype Γ] : List Γ → List Bool :=
  finite_transducer_word (fun (_ : Unit) (_ : Γ) => ()) (fun _ => ks2_source_letter) ()

theorem ks2_source_letter_length {Γ : Type} [Fintype Γ] (z : Γ) :
    (ks2_source_letter z).length = Fintype.card Γ + 1 := by simp [ks2_source_letter]

theorem ks2_source_cons {Γ : Type} [Fintype Γ] (z : Γ) (x : List Γ) :
    ks2_source_code (z :: x) = ks2_source_letter z ++ ks2_source_code x := rfl

theorem ks2_source_length {Γ : Type} [Fintype Γ] (x : List Γ) :
    (ks2_source_code x).length = x.length * (Fintype.card Γ + 1) := by
  induction x with
  | nil => simp [ks2_source_code,finite_transducer_word]
  | cons a x ih =>
    rw [ks2_source_cons,List.length_append,ks2_source_letter_length,ih,List.length_cons,Nat.succ_mul,
      Nat.add_comm (Fintype.card Γ + 1)]

theorem ks2_source_read {Γ : Type} [Fintype Γ] (x : List Γ) (i : ℕ) (z : Γ) :
    x[i]? = some z ↔ (ks2_source_code x).getD
      (i * (Fintype.card Γ + 1) + (Fintype.equivFin Γ z).val) false = true := by
  induction x generalizing i with
  | nil => simp [ks2_source_code,finite_transducer_word]
  | cons a x ih =>
    rw [ks2_source_cons]
    cases i with
    | zero =>
      have hz : (Fintype.equivFin Γ z).val < (ks2_source_letter a).length := by
        rw [ks2_source_letter_length]
        exact Nat.lt_succ_of_lt (Fintype.equivFin Γ z).isLt
      rw [Nat.zero_mul,Nat.zero_add,List.getD_append _ _ _ _ hz,List.getD_eq_getElem _ _ hz]
      simp only [ks2_source_letter,List.getElem_ofFn]
      change some a = some z ↔ decide ((Fintype.equivFin Γ a).val = (Fintype.equivFin Γ z).val) = true
      rw [Option.some.injEq,decide_eq_true_eq]
      exact ⟨fun h => by rw [h],fun h => (Fintype.equivFin Γ).injective (Fin.ext h)⟩
    | succ i =>
      rw [Nat.succ_mul,List.getD_append_right _ _ _ _ (by rw [ks2_source_letter_length]; omega)]
      rw [ks2_source_letter_length]
      have hj : i * (Fintype.card Γ + 1) + (Fintype.card Γ + 1) + (Fintype.equivFin Γ z).val -
          (Fintype.card Γ + 1) = i * (Fintype.card Γ + 1) + (Fintype.equivFin Γ z).val := by omega
      rw [hj]
      exact ih i

def ks2_source_empty_machine (Γ : Type) [Fintype Γ] : Turing.FinTM2 where
  K := Option Bool
  k₀ := none
  k₁ := some true
  Γ := ft_stack_alphabet Γ
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  m := fun _ => .halt
  Γk₀Fin := inferInstanceAs (Fintype Γ)

theorem ks2_source_code_tm2 (Γ : Type) [Fintype Γ] :
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Γ → List Γ) id
      (ks2_source_code (Γ := Γ))) := by
  classical
  by_cases h : Nonempty Γ
  · letI : Inhabited Γ := ⟨Classical.choice h⟩
    exact finite_transducer_word_tm2_poly (fun (_ : Unit) (_ : Γ) => ()) (fun _ => ks2_source_letter) ()
  · refine ⟨{ tm := ks2_source_empty_machine Γ
              inputAlphabet := Equiv.refl Γ
              outputAlphabet := Equiv.refl Bool
              time := 1
              outputsFun := ?_ }⟩
    intro x
    refine { steps := 1, evals_in_steps := ?_, steps_le_m := by simp }
    cases x with
    | cons z _ => exact (h ⟨z⟩).elim
    | nil =>
      change some (Turing.TM2.Cfg.mk none () (Turing.initList (ks2_source_empty_machine Γ) []).stk :
        (ks2_source_empty_machine Γ).Cfg) = some (Turing.haltList (ks2_source_empty_machine Γ) [])
      apply congrArg some
      apply congrArg (fun S => Turing.TM2.Cfg.mk none () S)
      funext k
      rcases k with _ | b
      · rfl
      · cases b <;> rfl
