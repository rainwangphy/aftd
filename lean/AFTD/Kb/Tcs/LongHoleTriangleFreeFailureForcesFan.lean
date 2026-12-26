import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleCopFailureForcesOverlappingCycles
import AFTD.Kb.Tcs.LongHoleTwoConsecutiveLosses
import AFTD.Kb.Tcs.HasHoleOfLengthAtLeast
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard

/-!
# long_hole_triangle_free_failure_forces_fan

Topic: graphs   Node: 09971fb7f54a

Provenance: original. Related work: Partial answer to OP-4150. Theorem 0.1 of arXiv:2001.00477 gives t−3 cops, and Conjecture 0.1 asks for t−4. Theorem 1 of https://hexagonmath.org/pdf/2612.03129v1 gives the bound when any length from 4 through t−1 is absent. This argument uses the AFTD OP-606 pursuit method.

Let c be at least 2. If a finite connected triangle-free simple graph G has no induced cycle of length at least c+4 and c cops have no winning strategy, there is an induced path f with c+2 vertices numbered from 0 through c+1. For every j from 2 through c+1 some vertex outside this path is adjacent on the path to exactly f(0) and f(j).
-/

namespace LongHoleFan
open LongHoleTrace LongHolePair
variable {V : Type*} {G : SimpleGraph V} {m c : ℕ} {p : ℕ → V}
set_option maxHeartbeats 1000000

def wide (G : SimpleGraph V) (c : ℕ) (p : ℕ → V) : Prop :=
  ∃ C : Fin c → V, (¬CopsCanWinFrom G c C (p 0)) ∧
    ∀ i, near G (C i) (p (i.val+2))

theorem setup (pc : 2 ≤ c) (h : Path G p m) (size : c+1 ≤ m)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (tf : ∀ x y z : V, G.Adj x y → G.Adj y z → ¬G.Adj z x)
    (r : wide G c p) (mx : ∀ u, Path G u (m+1) → ¬wide G c u) :
    ¬CopsCanWinFrom G c (fun i => p (i.val+2)) (p 0) := by
  obtain ⟨C,l,mv⟩ := r
  intro won
  let B := fun i : Fin c => p (i.val+2)
  obtain ⟨x,hx,lose⟩ : ∃ x, (x=p 0 ∨ G.Adj (p 0) x) ∧ ¬CopsCanWinFrom G c B x := by
    by_contra! win
    exact l (.step _ _ B (fun i => (mv i).imp_left Eq.symm) win)
  have adj : G.Adj x (p 0) := (hx.resolve_left (fun e => lose (e.symm ▸ won))).symm
  have clear (i : ℕ) (pi : 1 ≤ i) (bi : i ≤ c+1) : ¬ near G x (p i) := by
    by_cases a : i=1
    · subst i
      rintro (e|e)
      · apply lose
        apply Op606Rotation.covered_win
        refine ⟨⟨0,by omega⟩,.inr ?_⟩
        rw [e]
        exact (h.edge 1 (by omega)).symm
      exact tf _ _ _ adj (h.edge 0 (by omega)) e.symm
    intro edge
    apply lose
    apply Op606Rotation.covered_win
    refine ⟨⟨i-2,by omega⟩,?_⟩
    change near G (p (i-2+2)) x
    rw [Nat.sub_add_cancel (by omega : 2 ≤ i)]
    exact flip edge
  rcases h.push adj (by omega : 0 < c+1) clear with good|⟨i,ii,_,f,_⟩
  · apply mx _ good
    exact ⟨B,lose,fun i => flip (h.walk (i.val+1))⟩
  · exact hh ⟨i+2,by omega,by omega,⟨f⟩⟩

theorem meet (h : Path G p m) (size : c+1 ≤ m)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (l : ¬CopsCanWinFrom G c (fun i => p (i.val+2)) (p 0))
    (mx : ∀ u, Path G u (m+1) → ¬wide G c u)
    (j : ℕ) (lo : 2 ≤ j) (hi : j ≤ c+1) :
    ∃ x, G.Adj x (p 0) ∧ x ≠ p 1 ∧ ∀ i, 1 ≤ i → i ≤ c+1 → (G.Adj x (p i) ↔ i=j) := by
  have stop (x : V) (path : Path G (front x p) (m+1))
      (lose : ¬CopsCanWinFrom G c (aim c j p) x) : False := by
    apply mx _ path
    refine ⟨aim c j p,lose,fun i => ?_⟩
    unfold aim
    split
    · exact .inl rfl
    · exact flip (h.walk (i.val+1))
  obtain ⟨x,e,ej,_,clear⟩ := openGap h lo hi size hh (readyA j h.walk l) stop
  refine ⟨x,e,fun eq => clear 1 le_rfl (by omega) (by omega) (.inl eq),fun i pi bi => ⟨fun a => ?_,fun eq => eq.symm ▸ ej⟩⟩
  exact Classical.byContradiction fun ne => clear i pi bi ne (.inr a)

end LongHoleFan

theorem long_hole_triangle_free_failure_forces_fan {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hc : G.Connected) (c : ℕ) (pc : 2 ≤ c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (tf : ∀ x y z : V, G.Adj x y → G.Adj y z → ¬G.Adj z x)
    (hl : ¬HasCopWinStrategy G c) :
    ∃ f : SimpleGraph.pathGraph (c+2) ↪g G,
      ∀ j : Fin (c+2), 2 ≤ j.val → ∃ x, (∀ i, x≠f i) ∧
        ∀ i : Fin (c+2), G.Adj x (f i) ↔ i.val=0 ∨ i=j := by
  classical
  let S := (Finset.range (Fintype.card V)).filter fun m => c+1 ≤ m ∧
    ∃ p, LongHolePair.Path G p m ∧ LongHoleFan.wide G c p
  obtain ⟨q,hq,C,l,mv⟩ := LongHolePair.seed hc (by omega) hh hl 0
  have ne : S.Nonempty := by
    refine ⟨c+1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq.bound,le_rfl,q,hq,C,l,?_⟩⟩
    intro i
    simpa [LongHolePair.aim] using mv i
  let m := S.max' ne
  obtain ⟨_,size,p,h,r⟩ := Finset.mem_filter.mp (show m ∈ S from S.max'_mem ne)
  have mx (u) (hu : LongHolePair.Path G u (m+1)) : ¬LongHoleFan.wide G c u := by
    intro ru
    have mem : m+1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu.bound,by omega,u,hu,ru⟩
    exact (Nat.not_succ_le_self m) (Finset.le_max' S _ mem)
  have loss := LongHoleFan.setup pc h size hh tf r mx
  let f : Fin (c+2) → V := fun i => p i.val
  have up (i l : Fin (c+2)) (lt : i.val < l.val) :
      f i ≠ f l ∧ (G.Adj (f i) (f l) ↔ i.val+1=l.val) := by
    by_cases e : i.val+1=l.val
    · have a : G.Adj (f i) (f l) := by
        unfold f
        rw [← e]
        exact h.edge _ (by omega)
      exact ⟨a.ne,iff_of_true a e⟩
    have no := h.far i.val l.val (by omega) (by omega)
    exact ⟨fun e => no (.inl e),iff_of_false (fun a => no (.inr a)) e⟩
  have inj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i.val j.val with lt|eq|gt
    · exact ((up _ _ lt).1 e).elim
    · exact Fin.ext eq
    · exact ((up _ _ gt).1 e.symm).elim
  have rel (i j) : G.Adj (f i) (f j) ↔ (SimpleGraph.pathGraph (c+2)).Adj i j := by
    rw [SimpleGraph.pathGraph_adj]
    rcases lt_trichotomy i.val j.val with lt|eq|gt
    · exact (up _ _ lt).2.trans (by omega)
    · rw [Fin.ext eq]
      exact iff_of_false (G.loopless.irrefl _) (by omega)
    · rw [G.adj_comm]
      exact (up _ _ gt).2.trans (by omega)
  refine ⟨{ toFun := f, inj' := inj, map_rel_iff' := by intros; apply rel },?_⟩
  intro j hj
  obtain ⟨x,adj,miss,meet⟩ := LongHoleFan.meet h size hh loss mx j.val hj (by omega)
  refine ⟨x,?_,?_⟩
  · intro i e
    change x=p i.val at e
    rw [e] at adj
    rcases (by omega : i.val=0 ∨ i.val=1 ∨ 2 ≤ i.val) with z|z|z
    · rw [z] at adj
      exact adj.ne rfl
    · rw [z] at e
      exact miss e
    exact h.far 0 i.val z (by omega) (.inr adj.symm)
  · intro i
    change G.Adj x (p i.val) ↔ _
    by_cases z : i.val=0
    · rw [z]
      exact iff_of_true adj (.inl rfl)
    rw [meet i.val (by omega) (by omega),Fin.ext_iff]
    tauto
