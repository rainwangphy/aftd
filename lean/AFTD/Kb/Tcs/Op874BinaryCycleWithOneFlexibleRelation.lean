import AFTD.Prelude
import AFTD.Kb.Tcs.Op874BinaryChain
import AFTD.Kb.Tcs.Op874BinaryChainContainsPermutation
import AFTD.Kb.Tcs.Op874BinaryPathCloseAlmostComplete
import AFTD.Kb.Tcs.C

/-!
# op874_binary_cycle_with_one_flexible_relation

Topic: graphs   Node: 8ca619714e12

Provenance: helper lemma. Finite phase reduction for OP-874, https://arxiv.org/abs/2610.41950, Section 2.

A cyclic collection of two-state constraints is satisfiable if every constraint contains a bijection and at least one excludes at most one pair.
-/

private theorem op874_binary_cycle_with_one_flexible_relation_chain_phase
    (rs : List (Bool → Bool → Prop)) (a b : Bool)
    (h : op874_binary_chain rs a b) :
    ∃ x : Fin (rs.length + 1) → Bool,
      x 0 = a ∧ x (Fin.last rs.length) = b ∧
      ∀ k : Fin rs.length, (rs.get k) (x k.castSucc) (x k.succ) := by
  induction rs generalizing a with
  | nil =>
      simp only [op874_binary_chain, List.length_nil] at h ⊢
      subst h
      exact ⟨fun _ => a, rfl, rfl, by intro k; exact k.elim0⟩
  | cons R rs ih =>
      simp only [op874_binary_chain, List.length_cons] at h ⊢
      obtain ⟨c, hR, hchain⟩ := h
      obtain ⟨x', hx'0, hx'last, hx'step⟩ := ih c hchain
      refine ⟨Fin.cons a x', by simp, ?_, ?_⟩
      · simp [hx'last]
      · intro k
        refine Fin.cases ?_ ?_ k
        · change R a (x' 0)
          rw [hx'0]
          exact hR
        · intro j
          change rs.get j (x' j.castSucc) (x' j.succ)
          exact hx'step j

private theorem op874_binary_cycle_with_one_flexible_relation_ofFn_phase {m : ℕ}
    (f : Fin m → Bool → Bool → Prop) (a b : Bool)
    (h : op874_binary_chain (List.ofFn f) a b) :
    ∃ x : Fin (m + 1) → Bool,
      x 0 = a ∧ x (Fin.last m) = b ∧
      ∀ j : Fin m, f j (x j.castSucc) (x j.succ) := by
  obtain ⟨x0, hx0, hxlast, hxstep⟩ :=
    op874_binary_cycle_with_one_flexible_relation_chain_phase (List.ofFn f) a b h
  let x : Fin (m + 1) → Bool := fun i => x0 (Fin.cast (by simp) i)
  refine ⟨x, ?_, ?_, ?_⟩
  · simpa [x] using hx0
  · simpa [x] using hxlast
  · intro j
    have hget := hxstep (Fin.cast (by simp) j)
    simpa [x, List.get_ofFn] using hget

theorem op874_binary_cycle_with_one_flexible_relation
    (n : ℕ) [NeZero n] (R : Fin n → Bool → Bool → Prop)
    (hperm : ∀ i, ∃ f : Bool → Bool, f false ≠ f true ∧ ∀ a, R i a (f a))
    (hflex : ∃ i, ∀ a b c d : Bool, (a,b) ≠ (c,d) → R i a b ∨ R i c d) :
    ∃ phase : Fin n → Bool, ∀ i, R i (phase i) (phase (i+1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  obtain ⟨i0, hflex0⟩ := hflex
  let edgeIndex : Fin m → Fin (m + 1) := fun j => i0 + j.succ
  let rs : List (Bool → Bool → Prop) := List.ofFn (fun j : Fin m => R (edgeIndex j))
  have hrs_perm : ∀ T ∈ rs, ∃ f : Bool → Bool, f false ≠ f true ∧ ∀ a, T a (f a) := by
    intro T hT
    simp only [rs, List.mem_ofFn] at hT
    obtain ⟨j, hj⟩ := hT
    rw [← hj]
    exact hperm (edgeIndex j)
  obtain ⟨a, b, hchain, hclose⟩ :=
    op874_binary_path_close_almost_complete rs (R i0) hrs_perm hflex0
  have hchain' : op874_binary_chain (List.ofFn (fun j : Fin m => R (edgeIndex j))) a b := by
    simpa [rs] using hchain
  obtain ⟨x, hx0, hxlast, hxstep⟩ :=
    op874_binary_cycle_with_one_flexible_relation_ofFn_phase
      (fun j : Fin m => R (edgeIndex j)) a b hchain'
  let y : Fin (m + 1) → Bool := Fin.cons b (fun j : Fin m => x j.castSucc)
  have hy_succ (j : Fin m) : y j.succ = x j.castSucc := by
    simp [y]
  have hy_add_one (k : Fin (m + 1)) : y (k + 1) = x k := by
    by_cases hk : k = Fin.last m
    · subst hk
      simp [y, Fin.cons_zero, hxlast]
    · let j : Fin m := ⟨k.val, Fin.val_lt_last hk⟩
      have hk_eq : k = j.castSucc := Fin.ext rfl
      have hkplus : k + 1 = j.succ := by
        ext
        rw [Fin.val_add_one]
        simp [hk_eq, Fin.val_succ, Fin.val_castSucc]
      rw [hkplus, hk_eq]
      simp [y]
  let phase : Fin (m + 1) → Bool := fun i => y ((finCycle i0).symm i)
  have hphase (k : Fin (m + 1)) : phase (i0 + k) = y k := by
    have hk : (finCycle i0) k = i0 + k := by
      simp [finCycle, add_comm]
    simp only [phase]
    rw [← hk]
    simp
  have hphase_succ (k : Fin (m + 1)) : phase (i0 + k + 1) = y (k + 1) := by
    have hk : (finCycle i0) (k + 1) = i0 + k + 1 := by
      simp [finCycle]
      abel
    simp only [phase]
    rw [← hk]
    simp
  refine ⟨phase, ?_⟩
  intro i
  let k : Fin (m + 1) := (finCycle i0).symm i
  have hi : i = i0 + k := by
    have hk : (finCycle i0) k = i0 + k := by simp [finCycle, add_comm]
    rw [← hk]
    simp [k]
  rcases Fin.eq_zero_or_eq_succ k with hk0 | ⟨j, hk⟩
  · have hi0 : i = i0 := by rw [hi, hk0]; simp
    rw [hi0]
    have hph0 : phase i0 = b := by simpa [y] using hphase 0
    have hph1 : phase (i0 + 1) = a := by
      simpa using (by rw [hphase_succ, hy_add_one, hx0] :
        phase (i0 + (0 : Fin (m + 1)) + 1) = a)
    rw [hph0, hph1]
    exact hclose
  · rw [hk] at hi
    have hi' : i = i0 + j.succ := hi
    rw [hi', hphase, hphase_succ, hy_succ]
    rw [hy_add_one]
    have hstep := hxstep j
    change R (edgeIndex j) (x j.castSucc) (x j.succ) at hstep
    exact hstep
