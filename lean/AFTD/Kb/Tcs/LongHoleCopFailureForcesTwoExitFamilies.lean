import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleTriangleFreeFailureForcesFan
import AFTD.Kb.Tcs.LongHoleCopFailureForcesOverlappingCycles
import AFTD.Kb.Tcs.LongHoleTwoConsecutiveLosses
import AFTD.Kb.Tcs.HasHoleOfLengthAtLeast
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard

/-!
# long_hole_cop_failure_forces_two_exit_families

Topic: graphs   Node: 635a420f596e

Provenance: original. Related work: Partial answer to OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477. Theorem 0.1 gives t−3 cops. Theorem 1 at https://hexagonmath.org/pdf/2612.03129v1 gives t−4 when one of the lengths 4 through t−1 is absent. Uses the pursuit and permutation methods of AFTD OP-606.

Let c be a natural number at least two. Suppose a finite connected simple graph G has no induced cycle of length at least c+4 and c cops have no winning strategy. There is an induced cycle of length c+3 in G with vertices numbered 0 through c+2 in cyclic order. For each r in {0,1} and each pair of natural numbers a,b with r+2 ≤ a < b ≤ r+c+1, some vertex x outside this cycle is adjacent to its vertex numbered r and has no neighbors on this cycle except possibly the vertices numbered r, a and b. The choice of x can depend on r, a and b.
-/

namespace LongHolePin
open LongHoleTrace LongHolePair
variable {V : Type*} {G : SimpleGraph V} {c : ℕ}
set_option maxHeartbeats 1600000

def site (c k : ℕ) : Fin (c+3) := ⟨if k<c+3 then k else 0, by split <;> omega⟩

def gap (r a b i : ℕ) :=
  if r+2+i ≤ a then r+1+i else if r+2+i < b then r+2+i else r+3+i

theorem single (pc : 2 ≤ c) (f : SimpleGraph.cycleGraph (c+3) ↪g G)
    (r : Fin (c+3)) (hr : r.val ≤ 1)
    (loss : ¬CopsCanWinFrom G c (fun i => f ⟨r.val+2+i.val,by omega⟩) (f r))
    (a b : ℕ) (la : r.val+2 ≤ a) (ab : a < b) (ub : b ≤ r.val+c+1) :
    ∃ x, (∀ i, x≠f i) ∧ G.Adj x (f r) ∧
      ∀ i, G.Adj x (f i) → i=r ∨ i.val=a ∨ i.val=b := by
  let B (i : Fin c) := f (site c (gap r.val a b i.val))
  have mv (i : Fin c) : near G (f ⟨r.val+2+i.val,by omega⟩) (B i) := by
    unfold near B
    rw [f.injective.eq_iff,f.map_rel_iff,Op606Canonical.cycle_nat]
    simp only [Ne, Fin.ext_iff,site,gap]
    split_ifs <;> omega
  have first : G.Adj (B ⟨0,by omega⟩) (f r) := by
    unfold B
    rw [f.map_rel_iff,Op606Canonical.cycle_nat]
    simp only [site,gap,Nat.add_zero,if_pos la,if_pos (by omega : r.val+1<c+3)]
    exact .inr (.inl trivial)
  obtain ⟨x,e,_,safe⟩ := answer (by omega) loss mv first
  have covered (k : ℕ) (lk : r.val+1 ≤ k) (uk : k ≤ r.val+c+2)
      (na : k≠a) (nb : k≠b) : ¬near G x (f (site c k)) := by
    have ex : ∃ i : Fin c, gap r.val a b i.val = k := by
      rcases (by omega : k < a ∨ (a < k ∧ k < b) ∨ b < k) with q|q|q
      · refine ⟨⟨k-(r.val+1),by omega⟩,?_⟩
        simp only [gap]; split_ifs <;> omega
      · refine ⟨⟨k-(r.val+2),by omega⟩,?_⟩
        simp only [gap]; split_ifs <;> omega
      · refine ⟨⟨k-(r.val+3),by omega⟩,?_⟩
        simp only [gap]; split_ifs <;> omega
    obtain ⟨i,d⟩ := ex
    have t := safe i
    unfold B at t
    rwa [d] at t
  have clean (i : Fin (c+3)) (hit : near G x (f i)) : i=r ∨ i.val=a ∨ i.val=b := by
    by_contra! bad
    obtain ⟨bad1,bad2,bad3⟩ := bad
    have ne : i.val≠r.val := fun eq => bad1 (Fin.ext eq)
    by_cases lt : r.val < i.val
    · apply covered i.val (by omega) (by omega) bad2 bad3
      have s : site c i.val = i := Fin.ext (if_pos i.isLt)
      rwa [s]
    apply covered (c+3) (by omega) (by omega) (by omega) (by omega)
    have s : site c (c+3) = i := by apply Fin.ext; simp only [site]; split <;> omega
    rwa [s]
  refine ⟨x,?_,e,fun i a => clean i (.inr a)⟩
  · intro i eq
    have orig := clean i (.inl eq)
    rw [eq,f.map_rel_iff,Op606Canonical.cycle_nat] at e
    simp only [Ne,Fin.ext_iff] at e orig
    omega

end LongHolePin

theorem long_hole_cop_failure_forces_two_exit_families {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hc : G.Connected) (c : ℕ) (pc : 2 ≤ c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (loss : ¬HasCopWinStrategy G c) :
    ∃ f : SimpleGraph.cycleGraph (c+3) ↪g G,
      ∀ r : Fin (c+3), r.val ≤ 1 →
      ∀ a b : ℕ, r.val+2 ≤ a → a < b → b ≤ r.val+c+1 →
      ∃ x, (∀ i, x≠f i) ∧ G.Adj x (f r) ∧
        ∀ i, G.Adj x (f i) → i=r ∨ i.val=a ∨ i.val=b := by
  obtain ⟨f,u,v⟩ := long_hole_two_consecutive_losses G hc c (by omega) hh loss
  refine ⟨f,?_⟩
  rintro ⟨k,bd⟩ hr
  change k ≤ 1 at hr
  rcases (by omega : k=0 ∨ k=1) with eq|eq
  · subst k; exact LongHolePin.single pc f ⟨0,bd⟩ hr u
  · subst k; exact LongHolePin.single pc f ⟨1,bd⟩ hr v
