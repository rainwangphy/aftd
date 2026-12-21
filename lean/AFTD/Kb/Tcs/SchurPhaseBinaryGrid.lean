import AFTD.Prelude

/-!
# schur_phase_binary_grid

Topic: quantum   Node: d87d68191db0

Provenance: helper lemma. Helper for OP-4043 on unique finite phase decompositions under tensor powers. Compare arXiv:2003.14405, Section 5.

Let U be nonvanishing complex words normalized to one at an anchor o. Distinct labels never give coordinatewise ratios all in {1,z} for one z. At control c the letters have at most two values, and after fixing the control letter the same holds at every coordinate. If a nowhere zero array on a finite product of the coordinate set has every axis slice proportional to one of the words, it is the product of one word per axis times its all-anchor entry.
-/

open Function Finset
namespace SchurGrid
variable {I N L : Type}

lemma fixed [Fintype I] [DecidableEq I] {T : Type} (f : (I → N) → T)
    (h : ∀ x i d, f (update x i d) = f x) (x y : I → N) : f x = f y := by
  suffices w : ∀ s : Finset I, ∀ x : I → N, (∀ i, i ∉ s → x i = y i) → f x = f y from
    w univ x (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro z hz
    exact congrArg f (funext fun i => hz i (by simp))
  | @insert i s hi ih =>
    intro z hz
    rw [← h z i (y i)]
    apply ih
    intro j hj
    by_cases e : j = i
    · subst j; simp
    · rw [update_of_ne e]
      exact hz j (by simp [e, hj])

lemma rect (o c : N) (U : L → N → ℂ) (hu : ∀ a j, U a j ≠ 0)
    (sep : ∀ a b z, (∀ j, U a j = U b j ∨ U a j = z * U b j) → a = b)
    (two : ∀ i a, ∃ d, ∀ b, (i = c ∨ U b c = U a c) → U b i = U a i ∨ U b i = d)
    (p q : N → L) (eq : ∀ i j, U (q o) i * U (p i) j = U (q j) i * U (p o) j) :
    ∀ i, p i = p o := by
  have step (i) (h : ∀ j, i = c ∨ U (q j) c = U (q o) c) : p i = p o := by
    obtain ⟨d,hd⟩ := two i (q o)
    refine sep _ _ (d / U (q o) i) fun j => ?_
    have e := eq i j
    rcases hd (q j) (h j) with a|a
    · rw [a] at e
      exact Or.inl (mul_left_cancel₀ (hu _ _) e)
    · rw [a] at e
      right
      rw [div_mul_eq_mul_div,eq_div_iff (hu _ _),mul_comm]
      exact e
  have hc := step c (fun _ => Or.inl rfl)
  apply fun i => step i ?_
  intro j
  have e := eq c j
  rw [hc] at e
  exact Or.inr (mul_right_cancel₀ (hu _ _) e.symm)
end SchurGrid

theorem schur_phase_binary_grid {I N L : Type} [Fintype I] [DecidableEq I]
    (o c : N) (U : L → N → ℂ) (hu : ∀ a j, U a j ≠ 0) (ho : ∀ a, U a o = 1)
    (sep : ∀ a b z, (∀ j, U a j = U b j ∨ U a j = z * U b j) → a = b)
    (two : ∀ i a, ∃ d, ∀ b, (i = c ∨ U b c = U a c) → U b i = U a i ∨ U b i = d)
    (v : (I → N) → ℂ) (hv : ∀ x, v x ≠ 0)
    (slice : ∀ (x : I → N) i, ∃ a, ∀ j,
      v (Function.update x i j) = v (Function.update x i o) * U a j) :
    ∃ a : I → L, ∀ x, v x = v (fun _ => o) * ∏ i, U (a i) (x i) := by
  choose a ha using slice
  let base : I → N := fun _ => o
  have inv (x : I → N) (j : I) (d : N) (i : I) :
      a (update x j d) i = a x i := by
    by_cases e : j = i
    · subst j
      refine sep _ _ 1 (fun y => Or.inl ?_)
      have e := ha (update x i d) i y
      rw [update_idem,update_idem,ha x i y] at e
      exact mul_left_cancel₀ (hv _) e.symm
    have s := SchurGrid.rect o c U hu sep two
      (fun b => a (update x j b) i) (fun y => a (update x i y) j)
    have eq : ∀ b y, U (a (update x i o) j) b * U (a (update x j b) i) y =
        U (a (update x i y) j) b * U (a (update x j o) i) y := by
      intro b y
      have t := congrArg v (update_comm e b y x)
      rw [ha (update x j b) i y,ha (update x i y) j b,
          update_comm e b o x,ha (update x i o) j b,update_comm (Ne.symm e) y o x,
          ha (update x j o) i y,update_comm e o o x] at t
      rw [mul_assoc,mul_assoc,mul_comm (U (a (update x j o) i) y)] at t
      exact mul_left_cancel₀ (hv _) t
    have g := (s eq d).trans (s eq (x j)).symm
    simpa only [update_eq_self] using g
  have const (x : I → N) : a x = a base :=
    SchurGrid.fixed a (fun y j d => funext (inv y j d)) x base
  let g (x : I → N) := ∏ i, U (a base i) (x i)
  have gn (x) : g x ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => hu _ _
  have step (x : I → N) (i : I) (d : N) :
      v (update x i d) / g (update x i d) = v x / g x := by
    apply (div_eq_div_iff (gn _) (gn _)).mpr
    have vx := ha x i (x i)
    rw [update_eq_self,const x] at vx
    rw [ha x i d,const x,vx]
    unfold g
    rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase (univ : Finset I)
      (fun j => U (a base j) (update x i d j)) (mem_univ i), update_self]
    have eq : (∏ j ∈ univ.erase i, U (a base j) (update x i d j)) =
        ∏ j ∈ univ.erase i, U (a base j) (x j) :=
      prod_congr rfl (fun j hj => by rw [update_of_ne (mem_erase.mp hj).1])
    rw [eq]
    ring
  refine ⟨a base, fun x => ?_⟩
  have w := SchurGrid.fixed (fun y => v y / g y) step x base
  have gb : g base = 1 := by simp [g,base,ho]
  rw [gb,div_one] at w
  exact (div_eq_iff (gn x)).mp w
