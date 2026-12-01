import AFTD.Prelude
import AFTD.Kb.Tcs.OddCycleFarthestVerticesAndAdjacency

/-!
# supertoken_cycle_two_full_sites_geometry

Topic: graphs   Node: e0e3bc303005

Provenance: helper lemma. Independent routing argument for Conjecture 4.5 of arXiv:2611.06275 (OP-1169).

On any odd cycle of length at least seven, distances are at most m=(n−1)/2. A neighbor of any site lies less than m from any given target. For adjacent u,v their outward neighbors have far sets which cannot both meet the same edge.
-/

open SimpleGraph Finset
open Fin.CommRing
namespace TokenFarArcs
private theorem farBound (m : ℕ) (hm : 1 ≤ m) (u v : Fin (2*m+1)) :
    (cycleGraph (2*m+1)).dist u v ≤ m ∧
    (m ≤ (cycleGraph (2*m+1)).dist u v → v = u+(m:Fin (2*m+1)) ∨ v = u+(m:Fin (2*m+1))+1) := by
  obtain ⟨_,bd,iff⟩ := odd_cycle_farthest_vertices_and_adjacency m hm u v
  refine ⟨bd,fun h => ?_⟩
  have hc : (⟨m,by omega⟩ : Fin (2*m+1)) = (m:Fin (2*m+1)) :=
    Fin.ext (by rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)])
  simpa only [hc] using iff.mp (le_antisymm bd h)
private theorem farAt (m : ℕ) (hm : 1 ≤ m) {a v : Fin (2*m+1)}
    (h : m ≤ (cycleGraph (2*m+1)).dist a v) :
    ∃ j : ℕ, j ≤ 1 ∧ v = (a + (m:Fin (2*m+1))) + (j:Fin (2*m+1)) := by
  rcases (farBound m hm a v).2 h with e|e
  · exact ⟨0,by decide,by simpa using e⟩
  · exact ⟨1,by decide,by simpa using e⟩

private theorem smallCancel {n : ℕ} [NeZero n] (z : Fin n) {a b : ℕ}
    (ha : a < n) (hb : b < n) (e : z+(a:Fin n) = z+(b:Fin n)) : a=b := by
  have ec := add_left_cancel e
  have ev := congrArg Fin.val ec
  simpa only [Fin.val_natCast,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using ev

private theorem gap (m d : ℕ) (hm : 2 ≤ m) (hd : d+3 ≤ 2*m+1)
    {a v w : Fin (2*m+1)} (h : m ≤ (cycleGraph (2*m+1)).dist a v)
    (g : m ≤ (cycleGraph (2*m+1)).dist (a+d) w) :
    (2 ≤ d → w ≠ v) ∧ (3 ≤ d → ¬(cycleGraph (2*m+1)).Adj w v) := by
  obtain ⟨i,hi,vi⟩ := farAt m (by omega) h
  obtain ⟨j,hj,wj⟩ := farAt m (by omega) g
  let z := a+(m:Fin (2*m+1))
  have vi' : v = z+(i:Fin (2*m+1)) := vi
  have wj' : w = z+((d+j:ℕ):Fin (2*m+1)) := by rw [wj]; dsimp [z]; push_cast; abel
  constructor
  · intro dd e
    have eq := wj'.symm.trans (e.trans vi')
    have := smallCancel z (by omega) (by omega) eq
    omega
  · intro dd e
    rw [(odd_cycle_farthest_vertices_and_adjacency m (by omega) _ _).1,vi',wj'] at e
    rcases e with e|e
    · have eq : z+((d+j:ℕ):Fin (2*m+1)) = z+((i+1:ℕ):Fin (2*m+1)) := by simpa [add_assoc] using e
      have := smallCancel z (by omega) (by omega) eq
      omega
    · have eq : z+(i:Fin (2*m+1)) = z+((d+j+1:ℕ):Fin (2*m+1)) := by simpa [add_assoc] using e
      have := smallCancel z (by omega) (by omega) eq
      omega

private theorem advanceGood (m : ℕ) (hm : 2 ≤ m) (u v : Fin (2*m+1)) :
    ∃ w, (cycleGraph (2*m+1)).Adj u w ∧ (cycleGraph (2*m+1)).dist w v < m := by
  let G := cycleGraph (2*m+1)
  have left : G.Adj u (u-1) := (odd_cycle_farthest_vertices_and_adjacency m (by omega) _ _).1.2 (.inl (by abel))
  have right : G.Adj u (u+1) := (odd_cycle_farthest_vertices_and_adjacency m (by omega) _ _).1.2 (.inr rfl)
  by_cases h : G.dist (u-1) v < m
  · exact ⟨_,left,h⟩
  refine ⟨_,right,?_⟩
  by_contra! bad
  have g : m ≤ G.dist ((u-1)+(2:ℕ)) v := by
    rw [show ((u-1)+(2:ℕ) : Fin (2*m+1)) = u+1 by push_cast; ring]; exact bad
  exact (gap m 2 hm (by omega) (by omega : m ≤ G.dist (u-1) v) g).1 (by decide) rfl

private theorem splitFar (m : ℕ) (hm : 3 ≤ m) (u : Fin (2*m+1)) :
    ∀ p q, (cycleGraph (2*m+1)).Adj p q →
      ((cycleGraph (2*m+1)).dist (u-1) p < m ∧ (cycleGraph (2*m+1)).dist (u-1) q < m) ∨
      ((cycleGraph (2*m+1)).dist (u+2) p < m ∧ (cycleGraph (2*m+1)).dist (u+2) q < m) := by
  intro p q hpq
  let G := cycleGraph (2*m+1)
  have diff {v w : Fin (2*m+1)} (h : m ≤ G.dist (u-1) v) (g : m ≤ G.dist (u+2) w) :
      w ≠ v ∧ ¬G.Adj w v := by
    have g' : m ≤ G.dist ((u-1)+(3:ℕ)) w := by convert g using 2 <;> push_cast <;> ring
    have ans := gap m 3 (by omega) (by omega) h g'
    exact ⟨ans.1 (by decide),ans.2 (by decide)⟩
  by_cases l : G.dist (u-1) p < m ∧ G.dist (u-1) q < m
  · exact Or.inl l
  right
  constructor <;> by_contra! hh
  · by_cases t : G.dist (u-1) p < m
    · have nq : m ≤ G.dist (u-1) q := by by_contra! h; exact l ⟨t,h⟩
      exact (diff nq hh).2 hpq
    · exact (diff (by omega : m ≤ G.dist (u-1) p) hh).1 rfl
  · by_cases t : G.dist (u-1) p < m
    · have nq : m ≤ G.dist (u-1) q := by by_contra! h; exact l ⟨t,h⟩
      exact (diff nq hh).1 rfl
    · exact (diff (by omega : m ≤ G.dist (u-1) p) hh).2 hpq.symm
end TokenFarArcs

theorem supertoken_cycle_two_full_sites_geometry (m : ℕ) (hm : 3 ≤ m) :
    (∀ u v, (SimpleGraph.cycleGraph (2*m+1)).dist u v ≤ m) ∧
    (∀ u v : Fin (2*m+1), ∃ w, (SimpleGraph.cycleGraph (2*m+1)).Adj u w ∧
      (SimpleGraph.cycleGraph (2*m+1)).dist w v < m) ∧
    (∀ u v, (SimpleGraph.cycleGraph (2*m+1)).Adj u v → ∃ a b,
      (SimpleGraph.cycleGraph (2*m+1)).Adj u a ∧ a ≠ v ∧
      (SimpleGraph.cycleGraph (2*m+1)).Adj v b ∧ b ≠ u ∧
      ∀ p q, (SimpleGraph.cycleGraph (2*m+1)).Adj p q →
        ((SimpleGraph.cycleGraph (2*m+1)).dist a p < m ∧ (SimpleGraph.cycleGraph (2*m+1)).dist a q < m) ∨
        ((SimpleGraph.cycleGraph (2*m+1)).dist b p < m ∧ (SimpleGraph.cycleGraph (2*m+1)).dist b q < m)) := by
  let G := SimpleGraph.cycleGraph (2*m+1)
  refine ⟨fun u v => (TokenFarArcs.farBound m (by omega) u v).1,
    TokenFarArcs.advanceGood m (by omega),?_⟩
  have forward (u : Fin (2*m+1)) : ∃ a b, G.Adj u a ∧ a ≠ u+1 ∧
      G.Adj (u+1) b ∧ b ≠ u ∧ ∀ p q, G.Adj p q →
        (G.dist a p < m ∧ G.dist a q < m) ∨ (G.dist b p < m ∧ G.dist b q < m) := by
    have nz : (2:Fin (2*m+1)) ≠ 0 := by
      intro he
      have hv := congrArg Fin.val he
      norm_num [Fin.val_ofNat,Nat.mod_eq_of_lt (by omega : 2<2*m+1)] at hv
    refine ⟨u-1,u+2,(odd_cycle_farthest_vertices_and_adjacency m (by omega) _ _).1.2 (.inl (by abel)),?_,
      (odd_cycle_farthest_vertices_and_adjacency m (by omega) _ _).1.2 (.inr (by ring)),?_,
      TokenFarArcs.splitFar m hm u⟩
    · intro eq
      apply nz
      linear_combination -eq
    · intro eq
      apply nz
      linear_combination eq
  intro u v e
  rcases (odd_cycle_farthest_vertices_and_adjacency m (by omega) _ _).1.1 e with a|a
  · subst u
    obtain ⟨c,d,hc,cn,hd,dn,hgeo⟩ := forward v
    exact ⟨d,c,hd,dn,hc,cn,fun p q h => (hgeo p q h).symm⟩
  · subst v
    exact forward u
