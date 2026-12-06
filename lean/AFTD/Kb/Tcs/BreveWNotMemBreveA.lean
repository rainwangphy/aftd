import AFTD.Prelude
import AFTD.Kb.Tcs.BreveA
import AFTD.Kb.Tcs.BreveW

/-!
# breve_w_not_mem_breve_A

Topic: automata   Node: 57c5fe770f88

Provenance: formalization of a published result. Source: arXiv:2612.05989 Lemma 58 (i)

For any natural number m and any i ≤ m, the word breve_w m i is not accepted by the DFA breve_A m.
-/

lemma breve_w_not_mem_breve_A_step_zero (m : ℕ) (s : Fin (4*m+7)) (h2 : 2 ≤ s.val) (hlt : s.val < 4*m+6) :
    ((breve_A m).step s 0).val = s.val + 1 := by
  simp only [breve_A]
  simp [hlt, show s.val ≠ 0 by omega, show s.val ≠ 1 by omega]

lemma breve_w_not_mem_breve_A_step_one (m : ℕ) (s : Fin (4*m+7)) (h2 : 2 ≤ s.val) (hlt : s.val < 4*m+6)
    (hmod : (s.val - 2) % 4 = 0) :
    ((breve_A m).step s 1).val = s.val + 4 := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at h2; simp at h2
  simp only [breve_A]
  simp [hlt, hs0, show s.val ≠ 1 by omega, hmod]

lemma breve_w_not_mem_breve_A_evalFrom_replicate_zero (m : ℕ) (s : Fin (4*m+7)) (n : ℕ)
    (h2 : 2 ≤ s.val) (hle : s.val + n ≤ 4*m+6) :
    ((breve_A m).evalFrom s (List.replicate n 0)).val = s.val + n := by
  induction n generalizing s with
  | zero => simp [DFA.evalFrom]
  | succ n ih =>
    rw [List.replicate_succ, DFA.evalFrom_cons]
    have hlt : s.val < 4*m+6 := by omega
    have hstepv : ((breve_A m).step s 0).val = s.val + 1 := breve_w_not_mem_breve_A_step_zero m s h2 hlt
    have hstep2 : 2 ≤ ((breve_A m).step s 0).val := by rw [hstepv]; omega
    have hle' : ((breve_A m).step s 0).val + n ≤ 4*m+6 := by rw [hstepv]; omega
    rw [ih ((breve_A m).step s 0) hstep2 hle', hstepv]
    omega

lemma breve_w_not_mem_breve_A_evalFrom_one_zero (m : ℕ) :
    ((breve_A m).evalFrom (breve_A m).start [1, 0]).val = 2 := by
  rw [DFA.evalFrom_cons, DFA.evalFrom_cons, DFA.evalFrom_nil]
  simp only [breve_A]
  simp

/-- Each special witness word breve_w m i is rejected by breve_A m (Lemma 58 (i)). -/
theorem breve_w_not_mem_breve_A (m : ℕ) (i : ℕ) (hi : i ≤ m) :
    breve_w m i ∉ (breve_A m).accepts := by
  have happ : ∀ (s : Fin (4*m+7)) (x y : List (Fin 2)),
      (breve_A m).evalFrom s (x ++ y) = (breve_A m).evalFrom ((breve_A m).evalFrom s x) y := by
    intro s x y
    simp [DFA.evalFrom, List.foldl_append]
  have hsingle : ∀ (s : Fin (4*m+7)) (a : Fin 2),
      (breve_A m).evalFrom s [a] = (breve_A m).step s a := by
    intro s a; simp [DFA.evalFrom]
  have hval : ((breve_A m).evalFrom (breve_A m).start (breve_w m i)).val = 4*m+6 := by
    rw [breve_w, happ, happ, happ]
    set s0 : Fin (4*m+7) := (breve_A m).evalFrom (breve_A m).start [1, 0] with hs0
    have h0v : s0.val = 2 := by rw [hs0]; exact breve_w_not_mem_breve_A_evalFrom_one_zero m
    set rep1 : List (Fin 2) := List.replicate (4*i) 0 with hrep1
    set s1 : Fin (4*m+7) := (breve_A m).evalFrom s0 rep1 with hs1
    have h1v : s1.val = 2 + 4*i := by
      rw [hs1, hrep1]
      rw [breve_w_not_mem_breve_A_evalFrom_replicate_zero m s0 (4*i) (by rw [h0v]) (by rw [h0v]; omega), h0v]
    set s2 : Fin (4*m+7) := (breve_A m).evalFrom s1 [1] with hs2
    have h2v : s2.val = 4*i + 6 := by
      rw [hs2, hsingle]
      rw [breve_w_not_mem_breve_A_step_one m s1 (by omega) (by omega) (by omega)]
      omega
    set rep2 : List (Fin 2) := List.replicate (4*(m-i)) 0 with hrep2
    set s3 : Fin (4*m+7) := (breve_A m).evalFrom s2 rep2 with hs3
    have h3v : s3.val = 4*m+6 := by
      rw [hs3, hrep2]
      rw [breve_w_not_mem_breve_A_evalFrom_replicate_zero m s2 (4*(m-i)) (by omega) (by omega), h2v]
      omega
    exact h3v
  intro hmem
  simp only [DFA.accepts, DFA.acceptsFrom, Set.mem_ofPred_eq, breve_A] at hmem
  exact hmem hval
