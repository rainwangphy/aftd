import AFTD.Prelude
import AFTD.Kb.Tcs.OddCycleFarthestVerticesAndAdjacency
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting

/-!
# supertoken_cycle_one_short_direction_choice

Topic: graphs   Node: 42837c864cdb

Provenance: helper lemma. Structural steps for Conjecture 4.5 of arXiv:2611.06275 (OP-1169).

On an odd cycle of order 2m+1 with m at least two, if one label has distance m−1 and all other labels have distance m, each label can be assigned one of the two cyclic directions so that it reaches its target by its prescribed shortest displacement.
-/

open SimpleGraph Finset Fin.CommRing
namespace In1404OneShort

private theorem forward (m : ℕ) (hm : 1 ≤ m) (u : Fin (2*m+1)) (t : ℕ) :
    ∃ w : (cycleGraph (2*m+1)).Walk u (u+(t:Fin (2*m+1))), w.length=t := by
  induction t with
  | zero => exact ⟨Walk.nil.copy rfl (by simp), by simp⟩
  | succ t ih =>
    obtain ⟨p,hp⟩ := ih
    have edge : (cycleGraph (2*m+1)).Adj (u+(t:Fin (2*m+1))) (u+((t+1:ℕ):Fin (2*m+1))) := by
      apply (odd_cycle_farthest_vertices_and_adjacency m hm _ _).1.mpr
      right
      push_cast
      abel
    exact ⟨p.append (.cons edge .nil),by simp [hp]⟩

private theorem upper (m : ℕ) (hm : 1 ≤ m) (u v : Fin (2*m+1)) :
    (cycleGraph (2*m+1)).dist u v ≤ (v-u).val := by
  obtain ⟨p,hp⟩ := forward m hm u (v-u).val
  have he : u+((v-u).val : Fin (2*m+1))=v := by simp
  simpa [he,hp] using dist_le p

theorem odd_cycle_one_short_displacements (m : ℕ) (hm : 2 ≤ m) (u v : Fin (2*m+1))
    (short : (cycleGraph (2*m+1)).dist u v+1=m) :
    v=u+((m-1:ℕ):Fin (2*m+1)) ∨ v=u-((m-1:ℕ):Fin (2*m+1)) := by
  have fwd := upper m (by omega) u v
  have rev := upper m (by omega) v u
  rw [dist_comm (u := v),show u-v = -(v-u) by abel,Fin.val_neg] at rev
  have lt := (v-u).isLt
  have nfar : ¬ ((cycleGraph (2*m+1)).dist u v=m) := by omega
  have far := (odd_cycle_farthest_vertices_and_adjacency m (by omega) u v).2.2
  have hc : (⟨m,by omega⟩ : Fin (2*m+1))=(m:Fin (2*m+1)) :=
    Fin.ext (by rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)])
  rw [hc] at far
  have valm : ((m:ℕ):Fin (2*m+1)).val=m := by rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have valm1 : (((m+1:ℕ):Fin (2*m+1))).val=m+1 := by rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have notm : (v-u).val ≠ m := by
    intro h
    have h' : v=u+(m:Fin (2*m+1)) := sub_eq_iff_eq_add'.mp (Fin.ext (h.trans valm.symm))
    apply nfar
    apply far.mpr
    left
    simpa using h'
  have notm1 : (v-u).val ≠ m+1 := by
    intro h
    have h' : v=u+((m+1:ℕ):Fin (2*m+1)) := sub_eq_iff_eq_add'.mp (Fin.ext (h.trans valm1.symm))
    apply nfar
    apply far.mpr
    right
    simpa [Nat.cast_add,add_assoc] using h'
  have cases : (v-u).val=m-1 ∨ (v-u).val=m+2 := by
    split at rev <;> omega
  rcases cases with h|h
  · left
    have vl : (((m-1:ℕ):Fin (2*m+1))).val=m-1 := by rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
    exact sub_eq_iff_eq_add'.mp (Fin.ext (h.trans vl.symm))
  · right
    have nval : (-((m-1:ℕ):Fin (2*m+1))).val=m+2 := by
      rw [Fin.val_neg]
      have vl : (((m-1:ℕ):Fin (2*m+1))).val=m-1 := by rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
      by_cases zero : ((m-1:ℕ):Fin (2*m+1))=0
      · have z := congrArg Fin.val zero
        simp only [vl, Fin.val_zero] at z
        omega
      · rw [if_neg zero,vl]
        omega
    have eq : v-u = -((m-1:ℕ):Fin (2*m+1)) := Fin.ext (h.trans nval.symm)
    exact by simpa [sub_eq_add_neg] using sub_eq_iff_eq_add'.mp eq

end In1404OneShort
open In1404OneShort

theorem supertoken_cycle_one_short_direction_choice (m k : ℕ) (hm : 2 ≤ m)
    (x y : Fin k → Fin (2*m+1)) (e : Fin k)
    (short : (cycleGraph (2*m+1)).dist (x e) (y e)+1=m)
    (far : ∀ i, i≠e → (cycleGraph (2*m+1)).dist (x i) (y i)=m) :
    ∃ d : Fin k→Bool, ∀ i,
      let t : Fin (2*m+1) := ((if i=e then m-1 else m : ℕ) : Fin (2*m+1))
      y i=if d i then x i+t else x i-t := by
  classical
  let t : Fin k → Fin (2*m+1) := fun i => ((if i=e then m-1 else m : ℕ) : Fin (2*m+1))
  have dirs (i : Fin k) : y i=x i+t i ∨ y i=x i-t i := by
    by_cases same : i=e
    · subst i
      simpa [t] using odd_cycle_one_short_displacements m hm (x e) (y e) short
    · have h := (odd_cycle_farthest_vertices_and_adjacency m (by omega) (x i) (y i)).2.2.mp (far i same)
      have c : (⟨m,by omega⟩ : Fin (2*m+1))=(m:Fin (2*m+1)) :=
        Fin.ext (by rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)])
      rw [c] at h
      rcases h with a|a
      · exact Or.inl (by simpa [t,same] using a)
      · exact Or.inr (by simpa [t,same,sub_eq_add_neg,TokenCycleBalanced.oddshift,add_assoc] using a)
  let d : Fin k→Bool := fun i => decide (y i=x i+t i)
  refine ⟨d,?_⟩
  intro i
  change y i = if d i then x i+t i else x i-t i
  by_cases yes : y i=x i+t i
  · simp [d,yes]
  · have neg := (dirs i).resolve_left yes
    simp [d,yes,neg]
