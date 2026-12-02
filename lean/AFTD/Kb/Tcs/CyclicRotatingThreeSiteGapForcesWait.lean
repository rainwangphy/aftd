import AFTD.Prelude

/-!
# cyclic_rotating_three_site_gap_forces_wait

Topic: graphs   Node: a278dea0cca8

Provenance: helper lemma. Routing step in the one-vacancy branch of Conjecture 4.5, arXiv:2611.06275 (OP-1169).

On a cycle of order 2m+1 with m positive, consider m rounds. A token advancing in a round moves one step clockwise and cannot start the move on any of three consecutive forbidden sites translating one step counterclockwise per round. It must skip at least one round.
-/

open Finset Fin.CommRing
namespace RotatingCycleGap
private theorem three (m : ℕ) (hm : 1 ≤ m) (x a : Fin (2*m+1)) :
    ∃ t < m,x+((2*t:ℕ):Fin (2*m+1))=a ∨ x+((2*t:ℕ):Fin (2*m+1))=a+1 ∨
      x+((2*t:ℕ):Fin (2*m+1))=a+2 := by
  let d := (a-x).val
  have bound : d<2*m+1 := (a-x).isLt
  have place : x+(d:Fin (2*m+1))=a := by simp [d]
  have last (j : ℕ) (sum : d+j=2*m+1) : x=a+(j:Fin (2*m+1)) := by
    have z : (d:Fin (2*m+1))+(j:Fin (2*m+1))=0 := by
      rw [←Nat.cast_add]
      calc ((d+j:ℕ):Fin (2*m+1))=((2*m+1:ℕ):Fin (2*m+1)) := congrArg (fun u : ℕ => (u:Fin (2*m+1))) sum
           _=0 := by simp
    calc x=x+((d:Fin (2*m+1))+(j:Fin (2*m+1))) := by rw [z,add_zero]
         _=a+(j:Fin (2*m+1)) := by rw [←add_assoc,place]
  by_cases end1 : d=2*m
  · exact ⟨0,by omega,Or.inr (Or.inl (by simpa using last 1 (by omega)))⟩
  by_cases end2 : d+1=2*m
  · exact ⟨0,by omega,Or.inr (Or.inr (by simpa using last 2 (by omega)))⟩
  by_cases even : d%2=0
  · refine ⟨d/2,by omega,Or.inl ?_⟩
    rw [show 2*(d/2)=d by omega,place]
  · refine ⟨(d+1)/2,by omega,Or.inr (Or.inl ?_)⟩
    rw [show 2*((d+1)/2)=d+1 by omega,Nat.cast_add,Nat.cast_one,←add_assoc,place]
end RotatingCycleGap

theorem cyclic_rotating_three_site_gap_forces_wait (m : ℕ) (hm : 1 ≤ m) (a : Fin (2*m+1))
    (x : ℕ→Fin (2*m+1)) (advance : ℕ→Bool)
    (move : ∀ t,t < m→advance t=true→x (t+1)=x t+1)
    (gap : ∀ t,t < m→advance t=true→
      x t+(t:Fin (2*m+1))≠a ∧ x t+(t:Fin (2*m+1))≠a+1 ∧ x t+(t:Fin (2*m+1))≠a+2) :
    ∃ t < m,advance t=false := by
  by_contra! no
  have full (t : ℕ) (ht : t < m) : advance t=true := by cases e : advance t <;> simp_all
  have orbit (t : ℕ) (ht : t ≤ m) : x t=x 0+(t:Fin (2*m+1)) := by
    induction t with
    | zero => simp
    | succ t ih => rw [move t (by omega) (full t (by omega)),ih (by omega),Nat.cast_succ,add_assoc]
  obtain ⟨t,ht,membership⟩ := RotatingCycleGap.three m hm (x 0) a
  have z := gap t ht (full t ht)
  rw [orbit t (by omega)] at z
  have eq : x 0+(t:Fin (2*m+1))+(t:Fin (2*m+1))=x 0+((2*t:ℕ):Fin (2*m+1)) := by
    simp [two_mul,add_assoc]
  rw [eq] at z
  rcases membership with e|e|e <;> tauto
