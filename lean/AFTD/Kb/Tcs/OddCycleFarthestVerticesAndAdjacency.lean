import AFTD.Prelude

/-!
# odd_cycle_farthest_vertices_and_adjacency

Topic: graphs   Node: 5ef4ccfa69e5

Provenance: helper lemma. Independent routing argument for Conjecture 4.5 of arXiv:2611.06275 (OP-1169).

On the cycle of length 2m+1 with m positive, neighbors differ by one step, distances are at most m, and the two farthest sites from u are u+m and u+m+1.
-/

open SimpleGraph Finset
open Fin.CommRing
namespace TokenCycleMetric
private theorem adj {n : ℕ} [NeZero n] (hn : 2 ≤ n) (u v : Fin n) :
    (cycleGraph n).Adj u v ↔ u = v+1 ∨ v = u+1 := by
  have one : (1 : Fin n).val = 1 := by simpa [Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<n)]
  rw [cycleGraph_adj']
  constructor
  · rintro (h|h)
    · exact Or.inl (sub_eq_iff_eq_add'.mp (Fin.ext (h.trans one.symm)))
    · exact Or.inr (sub_eq_iff_eq_add'.mp (Fin.ext (h.trans one.symm)))
  · rintro (rfl|rfl)
    · exact Or.inl (by simpa only [add_sub_cancel_left] using one)
    · exact Or.inr (by simpa only [add_sub_cancel_left] using one)

private theorem forward {n : ℕ} [NeZero n] (hn : 2 ≤ n) (u : Fin n) (t : ℕ) :
    ∃ w : (cycleGraph n).Walk u (u+(t:Fin n)), w.length = t := by
  induction t with
  | zero => exact ⟨Walk.nil.copy rfl (by simp),by simp⟩
  | succ t ih =>
    obtain ⟨p,hp⟩ := ih
    have h : (cycleGraph n).Adj (u+(t:Fin n)) (u+(↑(t+1):Fin n)) :=
      (adj hn _ _).2 (.inr (by push_cast; abel))
    exact ⟨p.append (.cons h .nil),by simp [hp]⟩

private theorem upper {n : ℕ} [NeZero n] (hn : 2 ≤ n) (u v : Fin n) :
    (cycleGraph n).dist u v ≤ (v-u).val := by
  obtain ⟨p,hp⟩ := forward hn u (v-u).val
  have he : u + ((v-u).val : Fin n) = v := by simp
  simpa [he,hp] using (dist_le p)

private theorem distBound (m : ℕ) (hm : 1 ≤ m) (u v : Fin (2*m+1)) :
    (cycleGraph (2*m+1)).dist u v ≤ m ∧
    (m ≤ (cycleGraph (2*m+1)).dist u v → v = u+(m:Fin (2*m+1)) ∨ v = u+(m:Fin (2*m+1))+1) := by
  have H := upper (n := 2*m+1) (by omega) u v
  have J := upper (n := 2*m+1) (by omega) v u
  rw [dist_comm (u := v),show u-v = -(v-u) by abel, Fin.val_neg] at J
  have lt := (v-u).isLt
  have z : ((m:ℕ):Fin (2*m+1)).val = m := by rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have z' : ((m:Fin (2*m+1))+1).val = m+1 := by
    rw [← Nat.cast_one (R := Fin (2*m+1)), ← Nat.cast_add,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  split at J
  · constructor
    · omega
    · intro h; omega
  · constructor
    · omega
    · intro h
      have dis : (v-u).val = m ∨ (v-u).val = m+1 := by omega
      rcases dis with a|a
      · exact Or.inl (sub_eq_iff_eq_add'.mp (Fin.ext (a.trans z.symm)))
      · simpa only [add_assoc] using Or.inr (a := v = u + (m : Fin (2*m+1)))
          (sub_eq_iff_eq_add'.mp (Fin.ext (a.trans z'.symm)))
end TokenCycleMetric

namespace TokenCycleMetric
private def folded {n : ℕ} (w : Fin n) := min w.val (n-w.val)
private theorem foldStep {t : ℕ} (w : Fin (t+1)) :
    folded w ≤ folded (w+1)+1 ∧ folded (w+1) ≤ folded w+1 := by
  unfold folded
  rw [Fin.val_add_one]
  split
  · rename_i h
    subst w
    simp [Fin.val_last]
  · rename_i h
    have lt := w.isLt
    have ne : w.val ≠ t := fun eq => h (Fin.ext (by simpa using eq))
    omega
private theorem metricLower {t : ℕ} (hn : 2 ≤ t+1) (u v : Fin (t+1)) :
    folded (v-u) ≤ (cycleGraph (t+1)).dist u v := by
  have step {a b : Fin (t+1)} (edge : (cycleGraph (t+1)).Adj a b) :
      folded (b-u) ≤ folded (a-u)+1 := by
    rcases (adj hn a b).1 edge with eq|eq
    · subst a
      simpa only [show b+1-u = b-u+1 by abel] using (foldStep (b-u)).1
    · subst b
      simpa only [show a+1-u = a-u+1 by abel] using (foldStep (a-u)).2
  have bound {a b : Fin (t+1)} (p : (cycleGraph (t+1)).Walk a b) :
      folded (b-u) ≤ folded (a-u) + p.length := by
    induction p with
    | nil => simp
    | cons edge _ ih =>
      have he := step edge
      rw [Walk.length_cons]
      omega
  obtain ⟨p,hp⟩ := (cycleGraph_connected (n := t)).exists_walk_length_eq_dist u v
  simpa [hp,folded] using bound p

private theorem farPlus (m : ℕ) (hm : 1 ≤ m) (u : Fin (2*m+1)) {j : ℕ} (hj : j ≤ 1) :
    (cycleGraph (2*m+1)).dist u (u+((m+j:ℕ):Fin (2*m+1))) = m := by
  apply le_antisymm (distBound m hm _ _).1
  have h := metricLower (t := 2*m) (by omega) u (u+((m+j:ℕ):Fin (2*m+1)))
  rw [add_sub_cancel_left,folded,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)] at h
  omega
end TokenCycleMetric

theorem odd_cycle_farthest_vertices_and_adjacency (m : ℕ) (hm : 1 ≤ m) (u v : Fin (2*m+1)) :
    ((SimpleGraph.cycleGraph (2*m+1)).Adj u v ↔ u = v+1 ∨ v = u+1) ∧
    (SimpleGraph.cycleGraph (2*m+1)).dist u v ≤ m ∧
    ((SimpleGraph.cycleGraph (2*m+1)).dist u v = m ↔
      v = u + ⟨m,by omega⟩ ∨ v = u + ⟨m,by omega⟩ + 1) := by
  have hc : (⟨m,by omega⟩ : Fin (2*m+1)) = (m:Fin (2*m+1)) :=
    Fin.ext (by rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)])
  rw [hc]
  refine ⟨TokenCycleMetric.adj (by omega) _ _,(TokenCycleMetric.distBound m hm _ _).1,?_,?_⟩
  · intro h
    exact (TokenCycleMetric.distBound m hm u v).2 h.ge
  · rintro (rfl|rfl)
    · simpa using TokenCycleMetric.farPlus m hm u (j := 0) (by decide)
    · simpa [add_assoc] using TokenCycleMetric.farPlus m hm u (j := 1) (by decide)
