import AFTD.Prelude
import AFTD.Kb.Tcs.IsCompositeLanguage
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.MyhillNerodeIndexPosOfRegular
import AFTD.Kb.Tcs.IsLanguageDecomposition

/-!
# op_3013_finite_progress_model

Topic: automata   Node: 1a2c355ae066

Provenance: helper lemma. Helper for OP-3013. This reduction unifies the linear and branching cases in arXiv:2612.05989 Appendix D.1 by numbering all quotients.

Every finite composite language of index N has an advancing counter presentation on the natural numbers. The states accepting the empty suffix are bounded by N−2 and include N−2, and the language tests membership of the final state in that set after folding from zero.
-/

namespace GateWidth

private theorem decreasingEnumeration {Q : Type} [Fintype Q] {m : ℕ}
    (hm : Fintype.card Q = m) (height : Q → ℕ) :
    ∃ e : Q ≃ Fin m, ∀ q p, height p < height q → (e q).val < (e p).val := by
  classical
  let u := Fintype.equivFin Q
  let key : Q → ℕᵒᵈ ×ₗ Fin (Fintype.card Q) :=
    fun q => toLex (OrderDual.toDual (height q), u q)
  have inj : Function.Injective key := by
    intro q p h
    apply u.injective
    exact congrArg (fun z : ℕᵒᵈ ×ₗ Fin (Fintype.card Q) => (ofLex z).2) h
  letI : LinearOrder Q := LinearOrder.lift' key inj
  let e := (Fintype.orderIsoFinOfCardEq Q hm).symm
  refine ⟨e.toEquiv, ?_⟩
  intro q p h
  change e q < e p
  apply e.strictMono
  change key q < key p
  exact Prod.Lex.left (u q) (u p)
    (show OrderDual.toDual (height q) < OrderDual.toDual (height p) from h)

end GateWidth

theorem op_3013_finite_progress_model {α : Type} (L : Language α)
    (fin : (L : Set (List α)).Finite) (comp : is_composite_language L) :
    ∃ (n : ℕ) (f : ℕ → α → ℕ) (F : Set ℕ),
      myhill_nerode_index L = n+2 ∧
      (∀ q a, q+1 ≤ f q a) ∧ (∀ q ∈ F, q ≤ n) ∧ n ∈ F ∧
      (∀ w : List α, w ∈ L ↔ w.foldl f 0 ∈ F) := by
  classical
  obtain ⟨reg, S, hS⟩ := comp
  obtain ⟨A, hA⟩ := hS.1
  obtain ⟨regularA, smaller⟩ := hS.2.1 A hA
  have posA := myhill_nerode_index_pos_of_regular regularA
  let n := myhill_nerode_index L - 2
  have hsize : myhill_nerode_index L = n+2 := by dsimp [n]; omega
  let Q := ↥(Set.range L.leftQuotient)
  letI : Fintype Q := reg.finite_range_leftQuotient.fintype
  have card : Fintype.card Q = n+2 := by
    rw [← Nat.card_eq_fintype_card]
    exact hsize
  let state : List α → Q := fun w => ⟨L.leftQuotient w, w, rfl⟩
  let step : Q → α → Q := L.toDFA.step
  have append (w : List α) (a : α) : state (w ++ [a]) = step (state w) a := by
    apply Subtype.ext
    exact L.leftQuotient_append w [a]
  have finiteQ (q : Q) : (q.val : Set (List α)).Finite := by
    obtain ⟨w, hw⟩ := q.property
    rw [← hw]
    exact fin.preimage (f := fun v => w ++ v) (List.append_right_injective w).injOn
  let H : Q → ℕ := fun q => (finiteQ q).toFinset.sup (fun w => w.length+1)
  have bound (q : Q) (w : List α) (hw : w ∈ q.val) : w.length+1 ≤ H q := by
    exact Finset.le_sup (f := fun v : List α => v.length+1)
      ((finiteQ q).mem_toFinset.mpr hw)
  obtain ⟨e, he⟩ := GateWidth.decreasingEnumeration card H
  let R : Q → ℕ := fun q => (e q).val
  have inject : Function.Injective R := by
    intro q p h
    exact e.injective (Fin.ext h)
  have limit (q : Q) : R q < n+2 := (e q).isLt
  let live : Q → Prop := fun q => ∃ w : List α, w ∈ q.val
  have unique (q p : Q) (hq : ¬live q) (hp : ¬live p) : q = p := by
    exact Subtype.ext (Language.ext fun w =>
      ⟨fun hw => (hq ⟨w, hw⟩).elim, fun hw => (hp ⟨w, hw⟩).elim⟩)
  have stuck (q : Q) (a : α) (hq : ¬live q) : step q a = q := by
    refine unique _ _ ?_ hq
    rintro ⟨w, hw⟩
    exact hq ⟨a :: w, hw⟩
  have rise (q : Q) (a : α) (hq : live q) : R q < R (step q a) := by
    apply he
    obtain ⟨w, hw⟩ := hq
    have hw' := bound q w hw
    have drop : H (step q a) ≤ H q - 1 := by
      apply Finset.sup_le
      intro v hv
      have hmem : v ∈ (step q a).val := (finiteQ (step q a)).mem_toFinset.mp hv
      have b := bound q (a :: v) hmem
      rw [List.length_cons] at b
      change v.length + 1 ≤ H q - 1
      omega
    omega
  have nondec (q : Q) (a : α) : R q ≤ R (step q a) := by
    by_cases hq : live q
    · exact (rise q a hq).le
    rw [stuck q a hq]
  have initial_le (w : List α) : R (state []) ≤ R (state w) := by
    induction w using List.reverseRecOn with
    | nil => exact le_rfl
    | append_singleton w a ih =>
      rw [append]
      exact ih.trans (nondec _ _)
  have initial : R (state []) = 0 := by
    let z := e.symm ⟨0, by omega⟩
    have hz : R z = 0 := by simp [R, z]
    obtain ⟨w, hw⟩ := z.property
    have eq : state w = z := Subtype.ext hw
    have h := initial_le w
    rw [eq, hz] at h
    exact Nat.eq_zero_of_le_zero h
  let last := e.symm ⟨n+1, by omega⟩
  have lastR : R last = n+1 := by simp [R, last]
  have alphabet : Nonempty α := by
    obtain ⟨w, hw⟩ := last.property
    cases w with
    | nil =>
      have eq : state [] = last := Subtype.ext hw
      rw [← eq, initial] at lastR
      omega
    | cons a _ => exact ⟨a⟩
  have dead : ¬live last := by
    intro h
    obtain ⟨a⟩ := alphabet
    have h₁ := rise last a h
    have h₂ := limit (step last a)
    omega
  have iff_live (q : Q) : live q ↔ R q ≤ n := by
    constructor
    · intro hq
      have h := limit q
      by_contra hn
      have eq := inject (show R q = R last by omega)
      exact dead (eq ▸ hq)
    · intro hq
      by_contra h
      rw [unique q last h dead, lastR] at hq
      omega
  let f : ℕ → α → ℕ := fun i a =>
    if hi : i ≤ n then R (step (e.symm ⟨i, by omega⟩) a) else i+1
  let F : Set ℕ := {i | ∃ q : Q, R q = i ∧ [] ∈ q.val}
  have acc_le (i : ℕ) (hi : i ∈ F) : i ≤ n := by
    obtain ⟨q, hq, ha⟩ := hi
    rw [← hq]
    exact (iff_live q).mp ⟨[], ha⟩
  refine ⟨n, f, F, hsize, ?_, acc_le, ?_, ?_⟩
  · intro i a
    by_cases hi : i ≤ n
    · let q := e.symm ⟨i, by omega⟩
      have hq : R q = i := by simp [R, q]
      have h := rise q a ((iff_live q).mpr (hq.le.trans hi))
      rw [hq] at h
      dsimp only [f]
      rw [dif_pos hi]
      exact h
    · simp [f, hi]
  · let q := e.symm ⟨n, by omega⟩
    have hq : R q = n := by simp [R, q]
    refine ⟨q, hq, ?_⟩
    have h := (iff_live q).mpr hq.le
    obtain ⟨w, hw⟩ := h
    cases w with
    | nil => exact hw
    | cons a w =>
      have h₁ := rise q a ((iff_live q).mpr hq.le)
      have h₂ := (iff_live (step q a)).mp ⟨w, hw⟩
      omega
  · have simulation (w : List α) :
        min (w.foldl f 0) (n+1) = R (state w) := by
      induction w using List.reverseRecOn with
      | nil => simp [initial]
      | append_singleton w a ih =>
        rw [List.foldl_append, append]
        change min (f (w.foldl f 0) a) (n+1) = _
        by_cases hi : w.foldl f 0 ≤ n
        · let q := e.symm ⟨w.foldl f 0, by omega⟩
          have hq : R q = w.foldl f 0 := by simp [R, q]
          have eq : q = state w := inject (by omega)
          dsimp only [f]
          rw [dif_pos hi]
          change min (R (step q a)) (n+1) = _
          rw [eq]
          exact min_eq_left (Nat.le_of_lt_succ (limit _))
        · have bad : ¬live (state w) := by rw [iff_live]; omega
          rw [stuck _ _ bad]
          dsimp only [f]
          rw [dif_neg hi]
          change min (w.foldl f 0 + 1) (n+1) = R (state w)
          omega
    intro w
    have run := simulation w
    have accept : w ∈ L ↔ [] ∈ (state w).val := by
      change w ∈ L ↔ w ++ [] ∈ L
      rw [List.append_nil]
    rw [accept]
    constructor
    · intro hw
      have h := (iff_live (state w)).mp ⟨[], hw⟩
      exact ⟨state w, by omega, hw⟩
    · intro hi
      have h := acc_le _ hi
      obtain ⟨q, hq, ha⟩ := hi
      have eq : q = state w := inject (by omega)
      exact eq ▸ ha
