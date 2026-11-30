import AFTD.Prelude
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.PkFreeHoleTailAttachmentOutsideShortArc
import AFTD.Kb.Tcs.G

/-!
# pk_free_hole_rotation_releases_guard

Topic: graphs   Node: b6d36f415d8e

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1. Experiments 45510 and 45517.

In a connected graph with no induced k-vertex path, let a far region have all its exits adjacent to an induced k-cycle. Suppose an ambient vertex dominates the region. If, after any specified number of rotations of the consecutive block of k minus three cops, deleting one specified cop still covers every exit, the cops win from the original block against any robber in the region.
-/

namespace Op606Rotation

def phase (k : ℕ) [NeZero k] : ℕ → Fin k
  | 0 => 0
  | n+1 => phase k n + 1

def turn {V : Type*} {G : SimpleGraph V} {k : ℕ} [NeZero k]
    (f : SimpleGraph.cycleGraph k ↪g G) (s : Fin k) : SimpleGraph.cycleGraph k ↪g G where
  toFun j := f (j+s)
  inj' := fun _ _ h => add_right_cancel (f.injective h)
  map_rel_iff' := by
    intro i j
    change G.Adj (f (i+s)) (f (j+s)) ↔ _
    rw [f.map_rel_iff]
    simp only [SimpleGraph.cycleGraph_adj',add_sub_add_right_eq_sub]

def block {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (f : SimpleGraph.cycleGraph k ↪g G) (i : Fin (k-3)) : V :=
  f ⟨i.val+3,by have := i.isLt; omega⟩

theorem covered_win {V : Type*} {G : SimpleGraph V} {c : ℕ} {C : Fin c → V} {r : V}
    (h : ∃ i, C i = r ∨ G.Adj (C i) r) : CopsCanWinFrom G c C r := by
  classical
  obtain ⟨i,he|ha⟩ := h
  · exact .capture _ _ ⟨i,he⟩
  · apply CopsCanWinFrom.step_capture _ _ (Function.update C i r)
    · intro j
      by_cases h : j=i
      · subst j; exact .inr (by simpa using ha)
      · exact .inl (Function.update_of_ne h _ _)
    · exact ⟨i, Function.update_self ..⟩

theorem walk_spare {V : Type*} {G : SimpleGraph V} (hc : G.Connected) {c : ℕ}
    (C : Fin c → V) (i : Fin c) (D : Set V) (a : V)
    (hboundary : ∀ r ∈ D, ∀ z, G.Adj r z → z ∉ D → ∃ j, j ≠ i ∧ (C j = z ∨ G.Adj (C j) z))
    (dom : ∀ r ∈ D, a = r ∨ G.Adj a r) :
    ∀ r ∈ D, CopsCanWinFrom G c C r := by
  classical
  have go (u : V) (p : G.Walk u a) : ∀ r ∈ D, CopsCanWinFrom G c (Function.update C i u) r := by
    induction p with
    | nil =>
      intro r hr
      exact covered_win ⟨i,by simpa using dom r hr⟩
    | @cons u v _ huv rest ih =>
      intro r hr
      apply CopsCanWinFrom.step _ _ (Function.update C i v)
      · intro j
        by_cases h : j=i
        · subst j; exact .inr (by simpa using huv)
        · exact .inl (by simp [Function.update_of_ne h])
      · intro z hz
        by_cases h : z ∈ D
        · exact ih dom z h
        · obtain ⟨j,hj,hcov⟩ := hboundary r hr z (hz.resolve_left (fun e => h (e ▸ hr))) h
          exact covered_win ⟨j,by simpa [Function.update_of_ne hj] using hcov⟩
  simpa using go (C i) (hc (C i) a).some

theorem boundary_cover {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 6 ≤ k) (hp : IsPkFree G k)
    (f : SimpleGraph.cycleGraph k ↪g G) {r z : V}
    (far : ∀ j, r ≠ f j ∧ ¬ G.Adj r (f j)) (edge : G.Adj r z) (touch : ∃ j, G.Adj z (f j)) :
    ∃ i, G.Adj (block f i) z := by
  let p : SimpleGraph.pathGraph 2 ↪g G := {
    toFun := ![r,z]
    inj' := by
      have hn := edge.ne
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all
    map_rel_iff' := by
      have hs := edge.symm
      intro i j
      change G.Adj (![r,z] i) (![r,z] j) ↔ (SimpleGraph.pathGraph 2).Adj i j
      fin_cases i <;> fin_cases j <;> simp_all [SimpleGraph.pathGraph_adj] }
  obtain ⟨j,hj,ha⟩ := pk_free_hole_tail_attachment_outside_short_arc G (by decide : 0<2) (by omega)
      hp f p (by
        intro i j
        fin_cases i
        · exact (far j).1
        · exact fun he => (far j).2 (he ▸ edge))
      1 (by decide) (by
        intro i j ha
        fin_cases i
        · exact ((far j).2 ha).elim
        · rfl) touch
  let i : Fin (k-3) := ⟨j.val-3,by have := j.isLt; omega⟩
  have he : (⟨i.val+3,by have := i.isLt; omega⟩ : Fin k) = j :=
    Fin.ext (by change j.val-3+3=j.val; omega)
  change G.Adj z (f j) at ha
  exact ⟨i,by simpa only [block,he] using ha.symm⟩

end Op606Rotation

theorem pk_free_hole_rotation_releases_guard {V : Type*} (G : SimpleGraph V) (hc : G.Connected)
    {k : ℕ} [NeZero k] (hk : 6 ≤ k) (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G)
    (D : Set V) (far : ∀ r ∈ D, ∀ j, r ≠ f j ∧ ¬ G.Adj r (f j))
    (boundary : ∀ r ∈ D, ∀ z, G.Adj r z → z ∉ D → ∃ j, G.Adj z (f j))
    (s : ℕ) (i : Fin (k-3)) (a : V)
    (hboundary : ∀ r ∈ D, ∀ z, G.Adj r z → z ∉ D → ∃ j, j ≠ i ∧
      (Op606Rotation.block (Op606Rotation.turn f (Op606Rotation.phase k s)) j = z ∨
        G.Adj (Op606Rotation.block (Op606Rotation.turn f (Op606Rotation.phase k s)) j) z))
    (dom : ∀ r ∈ D, a = r ∨ G.Adj a r) :
    ∀ r ∈ D, CopsCanWinFrom G (k-3) (Op606Rotation.block f) r := by
  let C (n : ℕ) := Op606Rotation.block (Op606Rotation.turn f (Op606Rotation.phase k n))
  have step (n : ℕ) (j : Fin (k-3)) : G.Adj (C n j) (C (n+1) j) := by
    let u : Fin k := ⟨j.val+3,by have := j.isLt; omega⟩
    change G.Adj (f (u+Op606Rotation.phase k n)) (f (u+(Op606Rotation.phase k n+1)))
    rw [f.map_rel_iff, SimpleGraph.cycleGraph_adj',←add_assoc]
    right
    rw [add_sub_cancel_left,Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  have back (m : ℕ) : ∀ n, n+m=s → ∀ r ∈ D, CopsCanWinFrom G (k-3) (C n) r := by
    induction m with
    | zero =>
      intro n hn
      have h : n=s := by omega
      subst n
      exact Op606Rotation.walk_spare hc (C s) i D a hboundary dom
    | succ m ih =>
      intro n hn r hr
      apply CopsCanWinFrom.step _ _ (C (n+1)) (fun j => .inr (step n j))
      intro z hz
      by_cases h : z ∈ D
      · exact ih (n+1) (by omega) z h
      · have e := hz.resolve_left (fun he => h (he ▸ hr))
        obtain ⟨j,hj⟩ := boundary r hr z e h
        let t : Fin k := Op606Rotation.phase k (n+1)
        have cov := Op606Rotation.boundary_cover hk hp (Op606Rotation.turn f t)
          (fun j => far r hr (j+t)) e ⟨j-t,by change G.Adj z (f (j-t+t)); simpa using hj⟩
        exact Op606Rotation.covered_win (cov.imp (fun _ h => Or.inr h))
  have c0 : C 0 = Op606Rotation.block f := by
    funext j
    change f (_+(0:Fin k)) = _
    simp [Op606Rotation.block]
  simpa only [c0] using back s 0 (by omega)
