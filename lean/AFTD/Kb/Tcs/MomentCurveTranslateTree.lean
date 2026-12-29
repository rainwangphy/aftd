import AFTD.Prelude

/-!
# moment_curve_translate_tree

Topic: graphs   Node: 92825bec2b5f

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1. Construction using translated moment curves and the matching in (7).

If the characteristic of a finite field exceeds n, a family of translates of the negative moment curve in n coordinates connects the entire space by propagation inside translates and has exactly the number of members required by the tree count.
-/

open Finset Function

theorem finite_difference_translate_tree {F : Type*} [Field F] [Fintype F]
    (n : ℕ) (c : F → Fin n → F)
    (hc : ∀ i : Fin n, ∃ a b : F, a ≠ 0 ∧ ∀ x : F,
      (fwdDiff (1 : F))^[i.val] (fun t => c t i) x = a*x+b) :
    ∃ B : Finset (Fin n → F), B.card * (Fintype.card F - 1) + 1 = Fintype.card F ^ n ∧
      ∀ P : (Fin n → F) → Prop,
        (∀ b ∈ B, ∀ s t : F, P (b - c s) → P (b - c t)) →
        ∀ x y, P x → P y := by
  classical
  induction n with
  | zero =>
    refine ⟨∅, by simp, fun P _ x y hx => ?_⟩
    rwa [← Subsingleton.elim x y]
  | succ n ih =>
    obtain ⟨a,b,ha,h0⟩ := hc 0
    change ∀ x, c x 0 = a*x+b at h0
    let d : F → Fin n → F := fun x i => c (x+1) i.succ - c x i.succ
    have hd (i : Fin n) : ∃ u v : F, u ≠ 0 ∧ ∀ x : F,
        (fwdDiff (1 : F))^[i.val] (fun t => d t i) x = u*x+v := by
      obtain ⟨u,v,hu,h⟩ := hc i.succ
      refine ⟨u,v,hu,fun x => ?_⟩
      specialize h x
      rw [Fin.val_succ, iterate_succ_apply] at h
      exact h
    obtain ⟨B,hB,hconn⟩ := ih d hd
    let L (r : F) (z : Fin n → F) : Fin (n+1) → F :=
      Fin.cons (α := fun _ => F) r z
    have inj (r : F) : Injective (L r) := by
      intro x y h
      funext i
      simpa [L] using congrFun h i.succ
    let A := univ.image (L 0)
    let D := B.image (fun z => L (-a) (-z))
    have hdis : Disjoint A D := by
      rw [disjoint_left]
      intro w hw hw'
      obtain ⟨z,_,rfl⟩ := mem_image.mp hw
      obtain ⟨z',_,e⟩ := mem_image.mp hw'
      exact ha (by simpa [L] using congrFun e 0)
    refine ⟨A ∪ D, ?_, ?_⟩
    · have hA : A.card = Fintype.card F ^ n := by
        unfold A
        rw [card_image_of_injective _ (inj 0),card_univ]
        simp
      have hD : D.card = B.card :=
        card_image_of_injective _ (fun _ _ h => neg_injective ((inj (-a)) h))
      have hq : 1 ≤ Fintype.card F := Fintype.card_pos
      rw [card_union_of_disjoint hdis,hA,hD,add_mul,add_assoc,hB,pow_succ]
      conv_rhs => rhs; rw [← Nat.sub_add_cancel hq]
      rw [mul_add,mul_one]
    intro P hP
    have base (z : Fin n → F) (s t : F) : P (L 0 z - c s) → P (L 0 z - c t) :=
      hP _ (mem_union_left _ (mem_image_of_mem _ (mem_univ z))) s t
    have lift (z : Fin n → F) (s : F) :
        L (-a) (-z) - c s = L 0 (-(z - d s)) - c (s+1) := by
      funext i
      cases i using Fin.cases with
      | zero => simp [L,h0]; ring
      | succ i => simp [L,d]; ring
    let Q : (Fin n → F) → Prop := fun z => P (L 0 (-z) - c 0)
    have step : ∀ z ∈ B, ∀ s t, Q (z - d s) → Q (z - d t) := by
      intro z hz s t h
      have hh := hP _ (mem_union_right A (mem_image_of_mem (fun u => L (-a) (-u)) hz)) s t
      rw [lift,lift] at hh
      exact base _ (t+1) 0 (hh (base _ 0 (s+1) h))
    have rep (x : Fin (n+1) → F) : ∃ z s, x = L 0 (-z) - c s := by
      let s := (-x 0 - b) / a
      refine ⟨fun i => -(x i.succ + c s i.succ), s, ?_⟩
      funext i
      cases i using Fin.cases with
      | zero => simp [L,h0,s]; field_simp; ring
      | succ i => simp [L]
    intro x y
    obtain ⟨u,s,rfl⟩ := rep x
    obtain ⟨v,t,rfl⟩ := rep y
    exact fun hx => base _ 0 t (hconn Q step u v (base _ s 0 hx))

open Nat

theorem moment_curve_translate_tree {F : Type*} [Field F] [Fintype F]
    (n : ℕ) (hn : n < ringChar F) :
    ∃ B : Finset (Fin n → F), B.card * (Fintype.card F - 1) + 1 = Fintype.card F ^ n ∧
      ∀ P : (Fin n → F) → Prop,
        (∀ b ∈ B, ∀ s t : F, P (b - fun i => s ^ (i.val+1)) → P (b - fun i => t ^ (i.val+1))) →
        ∀ x y, P x → P y := by
  have affine (m : ℕ) (hm : m < n) : ∃ a b : F, a ≠ 0 ∧ ∀ x : F,
      (fwdDiff (1 : F))^[m] (fun t => t^(m+1)) x = a*x+b := by
    induction m with
    | zero => exact ⟨1,0,one_ne_zero,fun x => by simp⟩
    | succ m ih =>
      obtain ⟨a,b,ha,h⟩ := ih (by omega)
      have hnz : ((m+2 : ℕ) : F) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff F (ringChar F)]
        intro he
        have := Nat.le_of_dvd (show 0 < m+2 by omega) he
        omega
      have e : (fwdDiff (1 : F) fun r => r^(m+2)) =
          ∑ i ∈ range (m+2), (m+2).choose i • (fun r : F => r ^ i) := by
        ext x
        simp [nsmul_eq_mul, fwdDiff, add_pow, sum_range_succ, mul_comm]
      have z : (∑ i ∈ range m, (m+2).choose i •
          (fwdDiff (1 : F))^[m] (fun r => r ^ i)) = 0 := by
        apply sum_eq_zero
        intro i hi
        rw [fwdDiff_iter_pow_eq_zero_of_lt (mem_range.mp hi), smul_zero]
      refine ⟨((m+2 : ℕ) : F)*a, ((m+2).choose m : F)*(m.factorial : F)+((m+2 : ℕ) : F)*b,
        mul_ne_zero hnz ha, fun x => ?_⟩
      rw [iterate_succ_apply, e, fwdDiff_iter_finsetSum]
      simp only [fwdDiff_iter_const_smul,sum_range_succ,z,zero_add]
      simp only [Pi.add_apply,
        Pi.smul_apply, fwdDiff_iter_eq_factorial, Pi.natCast_apply, h,
        Nat.choose_succ_self_right]
      simp only [nsmul_eq_mul]
      ring
  exact finite_difference_translate_tree n (fun s i => s^(i.val+1)) fun i => affine i.val i.isLt
