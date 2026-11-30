import AFTD.Prelude
import AFTD.Kb.Tcs.CslibURMStateExt

/-!
# broadcast_completion_time_lower_bound

Topic: distributed   Node: 361a2d2ca423

Provenance: formalization of a published result. Source: arXiv:2611.37489 Theorem 1

For every broadcast instance consisting of a connected undirected simple graph G on a finite vertex set V, a source node s, k packets of size B bits with 1 ≤ B and |V| ≤ 2^B, every correct deterministic broadcast scheme that outputs the k packets at all nodes at round T satisfies T ≥ τ(G, s, k), where τ is the minimum number of rounds T' such that every receiver v ≠ s has min-cut capacity from (s, 0) to (v, T') in the time-expanded network at least k.
-/

open Classical in
/-- Lower bound on broadcast completion time: every correct broadcast scheme requires at least tau rounds (Theorem 1, arXiv:2611.37489). -/
theorem broadcast_completion_time_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (s : V) (k : ℕ) (B : ℕ)
    (hB : 1 ≤ B) (hB_card : Fintype.card V ≤ 2 ^ B) (T : ℕ)
    (State : V → ℕ → Type*)
    (init : (u : V) → (if u = s then (Fin k → (Fin B → Bool)) else Unit) → State u 0)
    (send : (u w : V) → G.Adj u w → (t : ℕ) → State u t → (Fin B → Bool))
    (step : (u : V) → (t : ℕ) → State u t → ((w : V) → G.Adj w u → (Fin B → Bool)) → State u (t + 1))
    (output : (v : V) → State v T → (Fin k → (Fin B → Bool)))
    (exec : (Fin k → (Fin B → Bool)) → (u : V) → (t : ℕ) → State u t)
    (hexec_zero : ∀ X u, exec X u 0 = init u (if h : u = s then cast (by rw [if_pos h]) X else cast (by rw [if_neg h]) ()))
    (hexec_succ : ∀ X u t, exec X u (t + 1) = step u t (exec X u t) (fun w hw => send w u hw t (exec X w t)))
    (hcorrect : ∀ (X : Fin k → (Fin B → Bool)) (v : V), output v (exec X v T) = X) :
    sInf { T' : ℕ | ∀ v : V, v ≠ s → k ≤ sInf { c : ℕ | ∃ (U : Set (V × Fin (T' + 1))),
      (s, 0) ∈ U ∧ (v, Fin.last T') ∉ U ∧
      (∀ (u : V) (t : Fin T'), (u, t.castSucc) ∈ U → (u, t.succ) ∈ U) ∧
      c = (Finset.filter (fun p : (V × V) × Fin T' => G.Adj p.1.1 p.1.2 ∧ (p.1.1, p.2.castSucc) ∈ U ∧ (p.1.2, p.2.succ) ∉ U) Finset.univ).card } } ≤ T := by
  classical
  apply Nat.sInf_le
  intro v hv
  apply le_csInf
  · refine ⟨_, {p : V × Fin (T+1) | p.1 = s}, by simp, by simpa using hv, ?_, rfl⟩
    intro u t h
    exact h
  · intro c hc
    obtain ⟨U, hsrc, hsnk, hstor, hcap⟩ := hc
    rw [hcap]
    by_contra hle
    have hck : (Finset.filter (fun p : (V × V) × Fin T => G.Adj p.1.1 p.1.2 ∧ (p.1.1, p.2.castSucc) ∈ U ∧ (p.1.2, p.2.succ) ∉ U) Finset.univ).card < k := Nat.lt_of_not_le hle
    let Cut := { p : (V × V) × Fin T // G.Adj p.1.1 p.1.2 ∧ (p.1.1, p.2.castSucc) ∈ U ∧ (p.1.2, p.2.succ) ∉ U }
    let tr : (Fin k → (Fin B → Bool)) → (Cut → (Fin B → Bool)) :=
      fun X p => send p.val.1.1 p.val.1.2 p.property.1 p.val.2.val (exec X p.val.1.1 p.val.2.val)
    have determ : ∀ (t : ℕ) (ht : t ≤ T) (u : V),
        (u, ⟨t, Nat.lt_succ_of_le ht⟩) ∉ U →
        ∀ X Y, (∀ p : Cut, p.val.2.val < t → tr X p = tr Y p) → exec X u t = exec Y u t := by
      intro t
      induction t with
      | zero =>
        intro ht u hu X Y hXY
        have hu_ne : u ≠ s := by
          intro h; apply hu; subst h; simpa using hsrc
        rw [hexec_zero X u, hexec_zero Y u]
        congr 1
        simp only [dif_neg hu_ne]
      | succ t ih =>
        intro ht u hu X Y hXY
        have ht' : t < T := Nat.lt_of_succ_le ht
        have hu_prev : (u, ⟨t, Nat.lt_succ_of_le (Nat.le_of_lt ht')⟩) ∉ U := by
          intro hmem
          apply hu
          have := hstor u ⟨t, ht'⟩ ?_
          · simpa using this
          · simpa using hmem
        have hstate : exec X u t = exec Y u t :=
          ih (Nat.le_of_lt ht') u hu_prev X Y (fun p hp => hXY p (Nat.lt_trans hp (Nat.lt_succ_self t)))
        rw [hexec_succ X u t, hexec_succ Y u t, hstate]
        congr 1
        funext w hw
        by_cases hwU : (w, ⟨t, Nat.lt_succ_of_le (Nat.le_of_lt ht')⟩) ∈ U
        · have hthis := hXY ⟨((w, u), ⟨t, ht'⟩), hw, by simpa using hwU, by simpa using hu⟩ (by simp)
          simpa only [tr] using hthis
        · have := ih (Nat.le_of_lt ht') w hwU X Y (fun p hp => hXY p (Nat.lt_trans hp (Nat.lt_succ_self t)))
          rw [this]
    have hlast : (Fin.last T : Fin (T+1)) = ⟨T, Nat.lt_succ_of_le (le_refl T)⟩ := by
      apply Fin.ext
      rfl
    have hsnk' : (v, ⟨T, Nat.lt_succ_of_le (le_refl T)⟩) ∉ U := by
      rw [← hlast]
      exact hsnk
    have hinj : Function.Injective tr := by
      intro X Y hXY
      have hstate : exec X v T = exec Y v T :=
        determ T le_rfl v hsnk' X Y (fun p hp => congr_fun hXY p)
      calc X = output v (exec X v T) := (hcorrect X v).symm
        _ = output v (exec Y v T) := by rw [hstate]
        _ = Y := hcorrect Y v
    have hcard := Fintype.card_le_of_injective tr hinj
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hcard
    have hcutcard : Fintype.card Cut = (Finset.filter (fun p : (V × V) × Fin T => G.Adj p.1.1 p.1.2 ∧ (p.1.1, p.2.castSucc) ∈ U ∧ (p.1.2, p.2.succ) ∉ U) Finset.univ).card := by
      rw [Fintype.card_subtype]
    rw [hcutcard] at hcard
    have h1 : 1 < 2 ^ B := Nat.one_lt_pow (by omega) (by norm_num)
    have hlt : (2 ^ B) ^ (Finset.filter (fun p : (V × V) × Fin T => G.Adj p.1.1 p.1.2 ∧ (p.1.1, p.2.castSucc) ∈ U ∧ (p.1.2, p.2.succ) ∉ U) Finset.univ).card < (2 ^ B) ^ k :=
      pow_lt_pow_right₀ h1 hck
    exact absurd hcard (not_le.mpr hlt)
