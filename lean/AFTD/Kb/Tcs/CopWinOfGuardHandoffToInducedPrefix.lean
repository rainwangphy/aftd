import AFTD.Prelude
import AFTD.Kb.Tcs.CopWinFromGuardedRegionWithInducedPrefix
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard

/-!
# cop_win_of_guard_handoff_to_induced_prefix

Topic: graphs   Node: 8a549266959d

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1.

In a connected graph without an induced k-vertex path, a mobile team can assemble at the tip of a suitable induced prefix outside the robber region. The other cops can guard the boundary throughout, or one member can retain its original guard site while the others assemble and then step directly to the tip. In both cases the guards together with the tip must cover every exit after the handoff.
-/

namespace Op606Transfer

theorem redeploy {V : Type*} {G : SimpleGraph V} (hc : G.Connected) {c : ℕ}
    (C A : Fin c → V) (fixed : Set (Fin c)) (D : Set V)
    (same : ∀ i∈fixed, A i=C i)
    (border : ∀ x∈D, ∀ y, G.Adj x y → y∉D → ∃ i∈fixed, C i=y ∨ G.Adj (C i) y)
    (win : ∀ r∈D, CopsCanWinFrom G c A r) : ∀ r∈D, CopsCanWinFrom G c C r := by
  classical
  let w (i : Fin c) := (hc (C i) (A i)).some
  let T := ∑ i, (w i).length
  let P (t : ℕ) (i : Fin c) := if i∈fixed then C i else (w i).getVert t
  have start : P 0=C := by funext i; simp [P]
  have finish : P T=A := by
    funext i
    by_cases h : i∈fixed
    · simpa [P,h] using (same i h).symm
    · have le : (w i).length≤T := Finset.single_le_sum (f := fun j => (w j).length)
          (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      exact (if_neg h).trans ((w i).getVert_of_length_le le)
  have move (t : ℕ) (i : Fin c) : P (t+1) i=P t i ∨ G.Adj (P t i) (P (t+1) i) := by
    by_cases h : i∈fixed
    · exact .inl (by simp [P,h])
    simp only [P,if_neg h]
    by_cases h : t<(w i).length
    · exact .inr ((w i).adj_getVert_succ h)
    · exact .inl (((w i).getVert_of_length_le (by omega)).trans ((w i).getVert_of_length_le (by omega)).symm)
  have back (s : ℕ) : ∀ t, t+s=T → ∀ r∈D, CopsCanWinFrom G c (P t) r := by
    induction s with
    | zero => intro t e; rw [show t=T by omega,finish]; exact win
    | succ s ih =>
      intro t e r hr
      apply CopsCanWinFrom.step _ _ (P (t+1)) (move t)
      intro z hz
      by_cases h : z∈D
      · exact ih _ (by omega) _ h
      obtain ⟨i,hi,covered⟩ := border r hr z (hz.resolve_left (fun e => h (e ▸ hr))) h
      exact Op606Rotation.covered_win ⟨i,by simpa [P,hi] using covered⟩
  simpa only [start] using back T 0 (by omega)

end Op606Transfer

theorem cop_win_of_guard_handoff_to_induced_prefix {V : Type*} (G : SimpleGraph V) (hc : G.Connected)
    {k c d : ℕ} (hp : IsPkFree G k) (f : SimpleGraph.pathGraph (d+1) ↪g G)
    (D : Set V) (conn : (G.induce D).Preconnected) (C : Fin c → V) (M : Finset (Fin c))
    (hm : M.Nonempty) (total : d+M.card+2=k) (apart : ∀ x∈D, ∀ i, x≠f i)
    (past : ∀ x∈D, ∀ i, i≠0 → ¬G.Adj x (f i)) (meet : ∃ x∈D, G.Adj (f 0) x)
    (afterMove : ∀ x∈D, ∀ z, G.Adj x z → z∉D →
      (∃ i∉M, C i=z ∨ G.Adj (C i) z) ∨ f 0=z ∨ G.Adj (f 0) z)
    (beforeMove :
      (∀ x∈D, ∀ z, G.Adj x z → z∉D → ∃ i∉M, C i=z ∨ G.Adj (C i) z) ∨
      ∃ b∈M, (f 0=C b ∨ G.Adj (C b) (f 0)) ∧
        ∀ x∈D, ∀ z, G.Adj x z → z∉D → ∃ i, (i∉M ∨ i=b) ∧ (C i=z ∨ G.Adj (C i) z)) :
    ∀ r∈D, CopsCanWinFrom G c C r := by
  classical
  let A (i : Fin c) := if i∈M then f 0 else C i
  have fixed (i) (hi : i∉M) : A i=C i := if_neg hi
  have stack (i) (hi : i∈M) : A i=f 0 := if_pos hi
  have border (x) (hx : x∈D) (z) (e : G.Adj x z) (nz : z∉D) : Op606Train.covered G A z := by
    rcases afterMove x hx z e nz with ⟨i,hi,ha⟩|hf
    · exact ⟨i,(fixed i hi) ▸ ha⟩
    · obtain ⟨i,hi⟩ := hm; exact ⟨i,(stack i hi) ▸ hf⟩
  have win := cop_win_from_guarded_region_with_induced_prefix G hp f D conn A M hm total stack apart past meet border
  rcases beforeMove with direct|⟨b,bm,bmove,old⟩
  · exact Op606Transfer.redeploy hc C A {i | i∉M} D fixed direct win
  · let B := Function.update A b (C b)
    let K : Set (Fin c) := {i | i∉M ∨ i=b}
    have same (i) (hi : i∈K) : B i=C i := by
      rcases hi with hn|rfl
      · have h : i≠b := fun e => hn (e ▸ bm)
        exact (Function.update_of_ne h _ _).trans (fixed _ hn)
      · exact Function.update_self ..
    apply Op606Transfer.redeploy hc C B K D same old
    intro r hr
    apply CopsCanWinFrom.step _ _ A
    · intro i
      by_cases h : i=b
      · subst i
        simpa only [B,Function.update_self,stack b bm] using bmove
      · exact .inl (Function.update_of_ne h _ _).symm
    · intro z hz
      by_cases h : z∈D
      · exact win z h
      · exact Op606Rotation.covered_win (border r hr z (hz.resolve_left (fun e => h (e ▸ hr))) h)
