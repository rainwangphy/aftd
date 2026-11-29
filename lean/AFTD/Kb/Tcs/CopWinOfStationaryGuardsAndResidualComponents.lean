import AFTD.Prelude
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# cop_win_of_stationary_guards_and_residual_components

Topic: graphs   Node: 0936890ee1c9

Provenance: helper lemma. Guard removal and redeployment, https://www.math.cmu.edu/~af1p/Texfiles/cops.pdf and https://drops.dagstuhl.de/opus/volltexte/2023/18583/pdf/LIPIcs-MFCS-2023-49.pdf. Game kernel for OP-606.

Fix t guard vertices in a connected graph. For each starting robber vertex r outside all of their closed neighborhoods, suppose c cops can win on the connected component containing r after removing those closed neighborhoods. Then t+c cops can win on the whole graph. The mobile cops may start at one common vertex before the robber chooses a component.
-/

namespace Op606Deploy

def covered {V : Type*} (G : SimpleGraph V) {t : ℕ} (A : Fin t → V) (r : V) : Prop :=
  ∃ i, A i = r ∨ G.Adj (A i) r

def region {V : Type*} (G : SimpleGraph V) {t : ℕ} (A : Fin t → V) (r : V) : Set V :=
  {z | ∃ (hr : ¬ covered G A r) (hz : ¬ covered G A z),
    (G.induce {x | ¬ covered G A x}).Reachable ⟨r,hr⟩ ⟨z,hz⟩}

private theorem moves {V : Type*} (G : SimpleGraph V) {t c : ℕ} (A : Fin t → V) (C D : Fin c → V)
    (h : ∀ i, D i=C i ∨ G.Adj (C i) (D i)) :
    ∀ i, Fin.append A D i = Fin.append A C i ∨ G.Adj (Fin.append A C i) (Fin.append A D i) := by
  apply Fin.addCases
  · intro i; exact Or.inl (by simp)
  · intro i; simpa using h i

private theorem cover_win {V : Type*} (G : SimpleGraph V) {t c : ℕ} (A : Fin t → V) (C : Fin c → V)
    (r : V) (h : covered G A r) : CopsCanWinFrom G (t+c) (Fin.append A C) r := by
  classical
  obtain ⟨i,hi⟩ := h
  let D := Function.update (Fin.append A C) (i.castAdd c) r
  apply CopsCanWinFrom.step_capture _ _ D
  · intro j
    by_cases hj : j=i.castAdd c
    · subst j
      simpa [D,eq_comm] using hi
    · exact Or.inl (Function.update_of_ne hj _ _)
  · exact ⟨i.castAdd c, by simp [D]⟩

private theorem lift_win {V : Type*} (G : SimpleGraph V) {t c : ℕ} (A : Fin t → V) (S : Set V)
    (closed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S ∨ covered G A y)
    {C : Fin c → S} {r : S} (h : CopsCanWinFrom (G.induce S) c C r) :
    CopsCanWinFrom G (t+c) (Fin.append A (fun i => (C i).val)) r.val := by
  induction h with
  | capture C r cap =>
    obtain ⟨i,hi⟩ := cap
    exact .capture _ _ ⟨Fin.natAdd t i,by simpa using congrArg Subtype.val hi⟩
  | step_capture C r D hm cap =>
    apply CopsCanWinFrom.step_capture _ _ (Fin.append A (fun i => (D i).val))
    · exact moves G _ _ _ (fun i => (hm i).imp (congrArg Subtype.val) id)
    · obtain ⟨i,hi⟩ := cap
      exact ⟨Fin.natAdd t i,by simpa using congrArg Subtype.val hi⟩
  | step C r D hm _ ih =>
    apply CopsCanWinFrom.step _ _ (Fin.append A (fun i => (D i).val))
    · exact moves G _ _ _ (fun i => (hm i).imp (congrArg Subtype.val) id)
    · intro z hz
      rcases hz with rfl|hadj
      · exact ih r (.inl rfl)
      · rcases closed _ r.property z hadj with hs|hc
        · exact ih ⟨z,hs⟩ (.inr hadj)
        · exact cover_win G A _ _ hc

private theorem deploy {V : Type*} (G : SimpleGraph V) (conn : G.Connected) {t c : ℕ} (A : Fin t → V)
    (C D : Fin c → V) (S : Set V) (closed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S ∨ covered G A y)
    (hD : ∀ r ∈ S, CopsCanWinFrom G (t+c) (Fin.append A D) r) :
    ∀ r ∈ S, CopsCanWinFrom G (t+c) (Fin.append A C) r := by
  classical
  let w (i : Fin c) := (conn (C i) (D i)).some
  let T := ∑ i, (w i).length
  let P (s : ℕ) (i : Fin c) := (w i).getVert s
  have endp : P T = D := by
    funext i
    exact (w i).getVert_of_length_le (Finset.single_le_sum (f := fun j => (w j).length)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i))
  have beginp : P 0 = C := by funext i; exact (w i).getVert_zero
  have step (s : ℕ) : ∀ i, P (s+1) i=P s i ∨ G.Adj (P s i) (P (s+1) i) := by
    intro i
    by_cases h : s < (w i).length
    · exact .inr ((w i).adj_getVert_succ h)
    · exact .inl (((w i).getVert_of_length_le (by omega)).trans ((w i).getVert_of_length_le (by omega)).symm)
  have back (n : ℕ) : ∀ s, s+n=T → ∀ r ∈ S, CopsCanWinFrom G (t+c) (Fin.append A (P s)) r := by
    induction n with
    | zero => intro s hs; rw [show s=T by omega,endp]; exact hD
    | succ n ih =>
      intro s hs r hr
      apply CopsCanWinFrom.step _ _ (Fin.append A (P (s+1))) (moves G _ _ _ (step s))
      intro z hz
      rcases hz with rfl|hadj
      · exact ih _ (by omega) _ hr
      · rcases closed r hr z hadj with h|h
        · exact ih _ (by omega) _ h
        · exact cover_win G A _ _ h
  simpa only [beginp] using back T 0 (Nat.zero_add _)

end Op606Deploy

theorem cop_win_of_stationary_guards_and_residual_components {V : Type*} (G : SimpleGraph V)
    (conn : G.Connected) (t c : ℕ) (A : Fin t → V)
    (h : ∀ r, ¬Op606Deploy.covered G A r → HasCopWinStrategy (G.induce (Op606Deploy.region G A r)) c) :
    HasCopWinStrategy G (t+c) := by
  classical
  let base : V := conn.nonempty.some
  let C : Fin c → V := fun _ => base
  refine ⟨Fin.append A C,fun r => ?_⟩
  by_cases hr : Op606Deploy.covered G A r
  · exact Op606Deploy.cover_win G A C r hr
  let S := Op606Deploy.region G A r
  have hroot : r ∈ S := ⟨hr,hr,SimpleGraph.Reachable.rfl⟩
  have closed (x : V) (hx : x∈S) (y : V) (ha : G.Adj x y) : y ∈ S ∨ Op606Deploy.covered G A y := by
    by_cases hy : Op606Deploy.covered G A y
    · exact .inr hy
    obtain ⟨hroot,hx,hpath⟩ := hx
    have edge : (G.induce {x | ¬Op606Deploy.covered G A x}).Adj ⟨x,hx⟩ ⟨y,hy⟩ := ha
    exact .inl ⟨hroot,hy,hpath.trans edge.reachable⟩
  obtain ⟨D,hw⟩ := h r hr
  apply Op606Deploy.deploy G conn A C (fun i => (D i).val) S closed _ r hroot
  exact fun x hx => Op606Deploy.lift_win G A S closed (hw ⟨x,hx⟩)
