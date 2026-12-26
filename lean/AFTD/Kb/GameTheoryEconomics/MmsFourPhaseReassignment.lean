import AFTD.Prelude

/-!
# mms_four_phase_reassignment

Topic: fair_division   Node: a7517bebd6a2

Provenance: helper lemma. OP-4106, IN-2838, session 1 of subadditive_half_mms_five. Related results in arXiv:2502.05141 and arXiv:2612.31277 §4. The exchange in state/campaigns/subadditive_half_mms_five/lifetimes.md. See experiment 80615.

On a finite type take a pool G, four phases with cyclic increment, and a per-phase assignment L of a number 0,1 or 2 to each good. A state is a phase and a wait in {0,1,2} for each good. Consider a predicate P on states closed under both normal and perturbed steps. Both advance the phase and decrease each positive wait by one. New waits for goods with zero wait are the current L normally, or L with 1 and 2 interchanged in a perturbed step. Suppose a good in G has L always 1 and starts at wait zero in a state satisfying P. Then two P states at the same phase have strictly nested sets of goods in G with zero wait and L equal to 1.
-/

namespace MmsAge
open Finset
variable {α : Type}

abbrev State (α : Type) := Fin 4 × (α → Fin 3)

def reset (a w : Fin 3) : Fin 3 := if w = 0 then a else w - 1
def flip (x : Fin 3) : Fin 3 := if x = 1 then 2 else if x = 2 then 1 else 0

def step (L : Fin 4 → α → Fin 3) (s : State α) : State α :=
  (s.1 + 1,fun p => reset (L s.1 p) (s.2 p))

def slot (G : Finset α) (L : Fin 4 → α → Fin 3) (s : State α) :=
  G.filter fun p => s.2 p = 0 ∧ L s.1 p = 1

theorem loop [Finite α] (F : State α → State α) (s : State α) :
    ∃ m n : ℕ, F^[n+1] (F^[m] s) = F^[m] s := by
  obtain ⟨a,b,d,h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => F^[n] s)
  have aux (i j : ℕ) (e : i < j) (v : F^[i] s = F^[j] s) :
      ∃ m n : ℕ, F^[n+1] (F^[m] s) = F^[m] s := by
    refine ⟨i,j-i-1,?_⟩
    rw [← Function.iterate_add_apply, show j-i-1+1+i = j by omega]
    exact v.symm
  rcases lt_or_gt_of_ne d with u|u
  · exact aux _ _ u h
  exact aux _ _ u h.symm

end MmsAge

open Finset MmsAge

theorem mms_four_phase_reassignment {α : Type} [Finite α] (G : Finset α)
    (L : Fin 4 → α → Fin 3) (P : State α → Prop)
    (z : α) (zg : z ∈ G) (one : ∀ i, L i z = 1)
    (s : State α) (p : P s) (zero : s.2 z = 0)
    (run : ∀ t, P t → P (step L t))
    (swap : ∀ t, P t → P (step (fun i a => flip (L i a)) t)) :
    ∃ u v, P u ∧ P v ∧ u.1 = v.1 ∧ slot G L v ⊆ slot G L u ∧
      ¬ slot G L u ⊆ slot G L v := by
  let F := step L ∘ step L
  have iterate {t : State α} (h : P t) (m : ℕ) : P (F^[m] t) := by
    induction m with
    | zero => exact h
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact run _ (run _ ih)
  have even (t : State α) (m : ℕ) (e : t.2 z = 0 ∨ t.2 z = 1) :
      (F^[m] t).2 z = t.2 z := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      simp only [F,Function.comp_apply,step,one] at ih ⊢
      rw [ih]
      rcases e with h|h <;> rw [h] <;> decide
  have agree (x y : State α) (m : ℕ) (e : x.1 = y.1) :
      (F^[m] x).1 = (F^[m] y).1 ∧
        ∀ t, x.2 t = y.2 t → (F^[m] x).2 t = (F^[m] y).2 t := by
    induction m with
    | zero => exact ⟨e,fun _ h => h⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      have phase := ih.1
      constructor
      · change (F^[m] x).1 + 1 + 1 = (F^[m] y).1 + 1 + 1
        rw [phase]
      intro a h
      let r := F^[m] x
      let q := F^[m] y
      change reset (L (r.1+1) a) (reset (L r.1 a) (r.2 a)) =
        reset (L (q.1+1) a) (reset (L q.1 a) (q.2 a))
      have eq : r.1 = q.1 := phase
      have eq' : r.2 a = q.2 a := ih.2 a h
      rw [eq,eq']
  obtain ⟨m,n,h⟩ := loop F s
  let u := F^[m] s
  let y := step L (step (fun i a => flip (L i a)) u)
  let v := F^[n] y
  have w : P u := iterate p m
  have z0 : u.2 z = 0 := (even s m (.inl zero)).trans zero
  have r : y.2 z = 1 := by
    change reset (L (u.1+1) z) (reset (flip (L u.1 z)) (u.2 z)) = 1
    rw [one,one,z0]
    decide
  have nv : v.2 z = 1 := (even y n (.inr r)).trans r
  have back : F^[n] (F u) = u := by
    rw [← Function.iterate_succ_apply]
    exact h
  have cmp := agree (F u) y n rfl
  rw [back] at cmp
  refine ⟨u,v,w,iterate (run _ (swap _ w)) n,cmp.1,?_,?_⟩
  · intro a ha
    obtain ⟨ag,b,c⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨ag,?_,by rw [cmp.1]; exact c⟩
    by_contra e
    have eq : (F u).2 a = y.2 a := by
      change reset (L (u.1+1) a) (reset (L u.1 a) (u.2 a)) =
        reset (L (u.1+1) a) (reset (flip (L u.1 a)) (u.2 a))
      simp [reset,e]
    exact e ((cmp.2 a eq).trans b)
  intro sub
  have zz : z ∈ slot G L u := mem_filter.mpr ⟨zg,z0,one _⟩
  have hv := (mem_filter.mp (sub zz)).2.1
  exact (by decide : (1 : Fin 3) ≠ 0) (nv.symm.trans hv)
