import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleTwoConsecutiveLosses
import AFTD.Kb.Tcs.HasHoleOfLengthAtLeast
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# cop_failure_off_shortest_path

Topic: graphs   Node: 02cc8ed785ff

Provenance: helper lemma. Classical shortest path guarding argument in the losing-position formulation, for OP-4150 (arXiv:2001.00477).

In a finite connected simple graph where k+1 cops have no winning strategy, for any shortest path there is a connected induced subgraph avoiding every vertex of the path where k cops have no winning strategy.
-/

namespace HolePacking
open LongHoleTrace
variable {V : Type*} {G : SimpleGraph V} {a b : V} {k : ℕ}
set_option maxHeartbeats 1800000

theorem geo (hc : G.Connected) (p : G.Walk a b) (hp : p.length = G.dist a b)
    (i : ℕ) (hi : i ≤ p.length) :
    G.dist a (p.getVert i) = i ∧ G.dist (p.getVert i) b = p.length-i := by
  have h := SimpleGraph.dist_le (p.take i)
  have h' := SimpleGraph.dist_le (p.drop i)
  rw [SimpleGraph.Walk.take_length] at h
  rw [SimpleGraph.Walk.drop_length] at h'
  have g : G.dist a b ≤ G.dist a (p.getVert i) + G.dist (p.getVert i) b := hc.dist_triangle
  change G.dist a _ ≤ min i p.length at h
  omega

theorem stride (p : G.Walk a b) (i : ℕ) : near G (p.getVert i) (p.getVert (i+1)) := by
  by_cases h : i < p.length
  · exact .inr (p.adj_getVert_succ h)
  · exact .inl ((p.getVert_of_length_le (by omega)).trans
      (p.getVert_of_length_le (by omega)).symm)

theorem mild {r z : V} (e : near G r z) (a : V) :
    G.dist a z ≤ G.dist a r+1 ∧ G.dist a r ≤ G.dist a z+1 := by
  rcases e with rfl|e
  · omega
  · have := e.diff_dist_adj (u:=a)
    omega

noncomputable def post (p : G.Walk a b) (r : V) := p.getVert (G.dist a r)

theorem follows (p : G.Walk a b) {r z : V} (e : near G r z) :
    near G (post p r) (post p z) := by
  have d := mild e a
  unfold post
  rcases lt_trichotomy (G.dist a r) (G.dist a z) with h|h|h
  · rw [show G.dist a z = G.dist a r+1 by omega]
    exact stride _ _
  · exact .inl (congrArg _ h)
  · rw [show G.dist a r = G.dist a z+1 by omega]
    exact flip (stride _ _)

def team (x : V) (C : Fin k → V) : Fin (k+1) → V := Fin.cons x C

theorem respond {x y r : V} {C B : Fin k → V}
    (l : ¬CopsCanWinFrom G (k+1) (team x C) r)
    (move : near G x y) (walk : ∀ i, near G (C i) (B i)) :
    ∃ z, near G r z ∧ ¬CopsCanWinFrom G (k+1) (team y B) z := by
  by_contra! h
  apply l
  refine .step _ _ (team y B) ?_ (fun z hz => h z (hz.imp_left Eq.symm))
  intro i
  cases i using Fin.cases with
  | zero => simpa [team] using move.imp_left Eq.symm
  | succ i => simpa [team] using (walk i).imp_left Eq.symm

def bad (p : G.Walk a b) (C : Fin k → V) (r : V) : Prop :=
  ∃ i, near G (p.getVert i) (post p r) ∧
    ¬CopsCanWinFrom G (k+1) (team (p.getVert i) C) r

theorem safe {p : G.Walk a b} {C : Fin k → V} {r : V} (h : bad p C r) :
    (∃ i, near G (p.getVert i) (post p r) ∧ ¬near G (p.getVert i) r) ∧
    ∀ i, ¬near G (C i) r := by
  obtain ⟨i,h,l⟩ := h
  refine ⟨⟨i,h,fun e => l (Op606Rotation.covered_win ⟨0,?_⟩)⟩,
    fun j e => l (Op606Rotation.covered_win ⟨j.succ,?_⟩)⟩ <;> simpa [team,near] using e

theorem shift {p : G.Walk a b} {C B : Fin k → V} {r : V}
    (h : bad p C r) (mv : ∀ i, near G (C i) (B i)) :
    ∃ z, near G r z ∧ bad p B z := by
  obtain ⟨i,h,l⟩ := h
  obtain ⟨z,e,loss⟩ := respond l h mv
  exact ⟨z,e,G.dist a r,follows p e,loss⟩

theorem align (p : G.Walk a b) (hl : ¬HasCopWinStrategy G (k+1)) (C : Fin k → V) :
    ∃ r, bad p C r := by
  obtain ⟨r,l⟩ : ∃ r, ¬CopsCanWinFrom G (k+1) (team (p.getVert 0) C) r := by
    by_contra! w
    exact hl ⟨_,w⟩
  suffices aux : ∀ d i : ℕ, i+d=p.length → ∀ x : V, i ≤ G.dist a x →
      (¬CopsCanWinFrom G (k+1) (team (p.getVert i) C) x) → ∃ z, bad p C z from
    aux p.length 0 (by omega) r (by omega) l
  intro d
  induction d with
  | zero =>
    intro i eq x le loss
    refine ⟨x,i,.inl ?_,loss⟩
    exact (p.getVert_of_length_le (by omega)).trans (p.getVert_of_length_le (by omega)).symm
  | succ d ih =>
    intro i eq x le loss
    by_cases h : G.dist a x ≤ i+1
    · refine ⟨x,i,?_,loss⟩
      unfold post
      rcases le_iff_eq_or_lt.mp le with h|h
      · exact .inl (congrArg _ h)
      rw [show G.dist a x=i+1 by omega]
      exact stride _ _
    obtain ⟨y,e,ly⟩ := respond (B:=C) loss (stride p i) (fun _ => .inl rfl)
    have := mild e a
    exact ih (i+1) (by omega) y (by omega) ly

def sealed (G : SimpleGraph V) (D S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ D, G.Adj x y → y ∈ S

theorem region [Fintype V] {D : Set V} {v : V} (hv : v ∈ D) (G : SimpleGraph V) :
    ∃ S : Set V, v ∈ S ∧ S ⊆ D ∧ sealed G D S ∧ (G.induce S).Connected := by
  classical
  let P := fun (n : ℕ) => ∃ S : Set V, v ∈ S ∧ S ⊆ D ∧ sealed G D S ∧ S.ncard = n
  have ex : ∃ n, P n := ⟨_,D,hv,Set.Subset.rfl,fun _ _ _ h _ => h,rfl⟩
  obtain ⟨S,hs,sub,cl,size⟩ := Nat.find_spec ex
  refine ⟨S,hs,sub,cl,?_⟩
  have reach (x : S) : (G.induce S).Reachable ⟨v,hs⟩ x := by
    let T := {y : V | ∃ hy : y ∈ S, (G.induce S).Reachable ⟨v,hs⟩ ⟨y,hy⟩}
    have inT : v ∈ T := ⟨hs,.rfl⟩
    have st : T ⊆ S := fun _ h => h.choose
    have sealedT : sealed G D T := by
      rintro a ⟨ha,r⟩ b hb e
      have s := cl _ ha _ hb e
      have edge : (G.induce S).Adj ⟨a,ha⟩ ⟨b,s⟩ := e
      exact ⟨s,r.trans edge.reachable⟩
    have lb : Nat.find ex ≤ T.ncard :=
      Nat.find_min' ex ⟨T,inT,st.trans sub,sealedT,rfl⟩
    have eq : T = S := Set.eq_of_subset_of_ncard_le st (by omega)
    have member : x.val ∈ T := eq.symm ▸ x.property
    exact member.choose_spec
  exact (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨v,hs⟩,reach⟩

theorem restrictBad (hc : G.Connected) (p : G.Walk a b) (D S : Set V)
    (inside : ∀ r i, near G (p.getVert i) (post p r) → ¬near G (p.getVert i) r → r ∈ D)
    (cl : sealed G D S) (C : Fin k → V) (r : V) (hr : r ∈ S) (l : bad p C r) :
    ¬HasCopWinStrategy (G.induce S) k := by
  classical
  have closed {B : Fin k → V} {z : V} (bz : bad p B z) : z ∈ D := by
    obtain ⟨i,hi,no⟩ := (safe bz).1
    exact inside _ _ hi no
  have step {A B : Fin k → V} {x : V} (xs : x ∈ S) (ba : bad p A x)
      (mv : ∀ i, near G (A i) (B i)) : ∃ z, z ∈ S ∧ near G x z ∧ bad p B z := by
    obtain ⟨z,e,bz⟩ := shift ba mv
    exact ⟨z,e.elim (fun eq => eq ▸ xs) (cl x xs z (closed bz)),e,bz⟩
  have blocks {A : Fin k → S} {x : S} (w : CopsCanWinFrom (G.induce S) k A x) :
      ¬bad p (fun i => (A i).val) x.val := by
    induction w with
    | capture A x cap =>
      obtain ⟨i,hi⟩ := cap
      exact fun b => (safe b).2 i (.inl (congrArg Subtype.val hi))
    | step_capture A x B m cap =>
      obtain ⟨i,hi⟩ := cap
      intro badA
      apply (safe badA).2 i
      rw [← hi]
      exact (m i).elim (fun e => .inl (congrArg Subtype.val e.symm)) (fun h => .inr h)
    | step A x B m _ ih =>
      intro badA
      obtain ⟨z,hz,e,bz⟩ := step (B:=fun i => (B i).val) x.property badA
        (fun i => (m i).elim (fun e => .inl (congrArg Subtype.val e.symm)) (fun h => .inr h))
      exact ih ⟨z,hz⟩ (e.elim (fun eq => .inl (Subtype.ext eq.symm)) (fun h => .inr h)) bz
  rintro ⟨A,win⟩
  let w (i : Fin k) := (hc (C i) (A i).val).some
  let P (t : ℕ) (i : Fin k) := (w i).getVert t
  have run (t : ℕ) : ∃ z ∈ S, bad p (P t) z := by
    induction t with
    | zero =>
      have eq : P 0 = C := by funext i; simp [P]
      exact ⟨r,hr,eq.symm ▸ l⟩
    | succ t ih =>
      obtain ⟨x,hx,bx⟩ := ih
      obtain ⟨z,hz,_,bz⟩ := step (B:=P (t+1)) hx bx (fun i => stride (w i) t)
      exact ⟨z,hz,bz⟩
  let T := ∑ i, (w i).length
  obtain ⟨z,hz,bz⟩ := run T
  have finish : P T = fun i => (A i).val := by
    funext i
    exact (w i).getVert_of_length_le (Finset.single_le_sum
      (f := fun j => (w j).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  rw [finish] at bz
  exact blocks (win ⟨z,hz⟩) bz

theorem takeGuard [Fintype V] (hc : G.Connected) (p : G.Walk a b) (D : Set V)
    (inside : ∀ r i, near G (p.getVert i) (post p r) → ¬near G (p.getVert i) r → r ∈ D)
    (hl : ¬HasCopWinStrategy G (k+1)) :
    ∃ S : Set V, S ⊆ D ∧ sealed G D S ∧ (G.induce S).Connected ∧
      ¬HasCopWinStrategy (G.induce S) k := by
  obtain ⟨r,l⟩ := align p hl (fun _ => a)
  obtain ⟨i,e,no⟩ := (safe l).1
  obtain ⟨S,rs,sub,cl,conn⟩ := region (inside r i e no) G
  exact ⟨S,sub,cl,conn,restrictBad hc p D S inside cl _ _ rs l⟩

end HolePacking

theorem cop_failure_off_shortest_path {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) (k : ℕ) (hl : ¬HasCopWinStrategy G (k+1))
    {a b : V} (p : G.Walk a b) (hp : p.length = G.dist a b) :
    ∃ S : Set V, (∀ i : ℕ, i ≤ p.length → p.getVert i ∉ S) ∧
      (G.induce S).Connected ∧ ¬HasCopWinStrategy (G.induce S) k := by
  let D := {z : V | ∀ i ≤ p.length, p.getVert i ≠ z}
  have inside (r : V) (i : ℕ) (e : LongHoleTrace.near G (p.getVert i) (HolePacking.post p r))
      (no : ¬LongHoleTrace.near G (p.getVert i) r) : r ∈ D := by
    intro j hj eq
    subst r
    unfold HolePacking.post at e
    rw [(HolePacking.geo hc p hp j hj).1] at e
    exact no e
  obtain ⟨S,sub,_,conn,l⟩ := HolePacking.takeGuard hc p D inside hl
  exact ⟨S,fun j hj inS => sub inS j hj rfl,conn,l⟩
