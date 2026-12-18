import AFTD.Prelude
import AFTD.Kb.Tcs.MdsArcPairPencil
import AFTD.Kb.Tcs.MdsCodeTwoCoordinateSeparation
import AFTD.Kb.Tcs.IsMdsCode

/-!
# mds_arc_column_completion

Topic: information   Node: bf53bb52ed42

Provenance: helper lemma. arXiv:2611.30048 Conjecture 2 (OP-2246)

Let q = 2d+3 be the order of a finite field F, d at least 2. Suppose an MDS code of length q+1 and dimension d+1 is spanned by the rows w(0),...,w(d). Label the coordinates by Option F via a bijection. Suppose the row entries at all nonzero x in F equal v(x) x^i in row i, with v(x) nonzero there. Then after relabeling, the same rows give weighted monomial evaluations at every x in F with a nowhere zero choice of weights.
-/

open Finset

namespace TwoArc

variable {F : Type*} [Field F]

def onCurve (n : ℕ) (a : ℕ → F) : Prop :=
  (∀ i < n, a i = 0) ∨ ∃ t : F, ∀ i < n, a (i+1) = t * a i

theorem start (a : ℕ → F) (ha : a 0 * a 2 = a 1 * a 1) : onCurve 2 a := by
  by_cases hz : a 0 = 0
  · left
    rw [hz, zero_mul] at ha
    intro i hi
    interval_cases i
    · exact hz
    · exact mul_self_eq_zero.mp ha.symm
  right
  refine ⟨a 1 / a 0, ?_⟩
  intro i hi
  interval_cases i
  · exact (div_mul_cancel₀ _ hz).symm
  · rw [div_mul_eq_mul_div, eq_div_iff hz, mul_comm]
    exact ha

theorem lift_step [DecidableEq F] (n : ℕ) (a : ℕ → F) (T : Finset F)
    (hT : 2 < T.card)
    (h : ∀ t ∈ T, onCurve (n+2) (fun i => a (i+1) - t * a i)) :
    onCurve (n+3) a := by
  have minors (t : F) (ht : t ∈ T) :
      (a 1-t*a 0)*(a 3-t*a 2) = (a 2-t*a 1)*(a 2-t*a 1) := by
    rcases h t ht with hz | ⟨r,hr⟩
    · have u := hz 0 (by omega)
      have v := hz 1 (by omega)
      dsimp at u v
      rw [u,v,zero_mul,zero_mul]
    · have u := hr 0 (by omega)
      have v := hr 1 (by omega)
      dsimp at u v
      rw [v,u]
      ring
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := two_lt_card_iff.mp hT
  have h02 : a 0 * a 2 = a 1 * a 1 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxy)
      (sub_ne_zero.mpr hxz)) (sub_ne_zero.mpr hyz))
    linear_combination (y-z) * minors x hx - (x-z) * minors y hy + (x-y) * minors z hz
  by_cases ha : a 0 = 0
  · left
    rw [ha,zero_mul] at h02
    have ha1 := mul_self_eq_zero.mp h02.symm
    have hi : ∀ i < n+2, a (i+1) - x * a i = 0 := by
      rcases h x hx with h0 | ⟨r,hr⟩
      · exact h0
      intro i hi
      induction i with
      | zero => simp [ha1,ha]
      | succ i ih =>
        exact (hr i (by omega)).trans (by dsimp only; rw [ih (by omega),mul_zero])
    intro i hlt
    induction i with
    | zero => exact ha
    | succ i ih =>
      rw [sub_eq_zero.mp (hi i (by omega)), ih (by omega), mul_zero]
  right
  let r := a 1 / a 0
  have hr : a 1 = r * a 0 := (div_mul_cancel₀ _ ha).symm
  have hr2 : a 2 = r * a 1 := by
    unfold r
    rw [div_mul_eq_mul_div, eq_div_iff ha, mul_comm]
    exact h02
  obtain ⟨t,ht,htr⟩ := exists_mem_ne (show 1 < T.card by omega) r
  have hne : a 1 - t * a 0 ≠ 0 := by
    rw [hr, ← sub_mul]
    exact mul_ne_zero (sub_ne_zero.mpr htr.symm) ha
  rcases h t ht with h0 | ⟨s,hs⟩
  · exact False.elim (hne (h0 0 (by omega)))
  have hsr : s = r := by
    apply mul_right_cancel₀ hne
    have hu := hs 0 (by omega)
    dsimp at hu
    linear_combination -hu + hr2 - t * hr
  subst s
  refine ⟨r, ?_⟩
  intro i hi
  induction i with
  | zero => exact hr
  | succ i ih =>
    have hu := hs i (by omega)
    dsimp at hu
    linear_combination hu + t * ih (by omega)

end TwoArc

namespace TwoArc
open Finset

theorem shorten {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m k : ℕ} {C : Subspace F (Fin m → F)} (hm : is_mds_code m k C)
    (h2 : (2 : F) ≠ 0) (e : F ↪ Fin m) (j : Fin m)
    (n : ℕ) (T : Finset F) (S : Finset (Fin m))
    (hj : j ∉ S) (he : ∀ x ∈ T, e x ∉ S ∧ e x ≠ j)
    (hs : S.card + (n+3) = k) (hT : Fintype.card F + 4 + 2*n ≤ 2*T.card)
    (v : F → F) (hv : ∀ x ∈ T, v x ≠ 0)
    (w : ℕ → Fin m → F)
    (hw : ∀ i ≤ n+2, w i ∈ C)
    (hz : ∀ i ≤ n+2, ∀ t ∈ S, w i t = 0)
    (hx : ∀ i ≤ n+2, ∀ x ∈ T, w i (e x) = v x * x^i) :
    onCurve (n+2) (fun i => w i j) := by
  induction n generalizing T S v w with
  | zero =>
    apply start
    apply mds_arc_pair_pencil h2 T (by omega)
    intro x xt y yt hxy hbad
    let u := w 2 - (x+y) • w 1 + (x*y) • w 0
    have hu : u ∈ C :=
      C.add_mem (C.sub_mem (hw 2 le_rfl) (C.smul_mem _ (hw 1 (by decide))))
        (C.smul_mem _ (hw 0 (by decide)))
    have huj : u j = 0 := hbad
    have hval (t : F) (ht : t ∈ T) : u (e t) = v t * (t-x) * (t-y) := by
      simp only [u, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hx 2 le_rfl _ ht,hx 1 (by decide) _ ht,hx 0 (by decide) _ ht]
      ring
    obtain ⟨z, hzT, hzx, hzy⟩ : ∃ z ∈ T, z ≠ x ∧ z ≠ y := by
      by_contra! h
      have hsub : T ⊆ {x,y} := by
        intro z zt
        by_cases hh : z = x
        · simp [hh]
        · simp [h z zt hh]
      have hc := card_le_card hsub
      rw [card_pair hxy] at hc
      have := Fintype.card_pos_iff.mpr (show Nonempty F from ⟨0⟩)
      omega
    have hne : u ≠ 0 := by
      intro hh
      have hit := hval z hzT
      rw [hh, Pi.zero_apply] at hit
      exact (mul_ne_zero (mul_ne_zero (hv z hzT) (sub_ne_zero.mpr hzx))
        (sub_ne_zero.mpr hzy)) hit.symm
    let Z := insert (e x) (insert (e y) (insert j S))
    have hZ : Z.card = k := by
      have h1 := he x xt
      have h2' := he y yt
      unfold Z
      rw [card_insert_of_notMem (by simp [h1.1,h1.2,hxy]),
          card_insert_of_notMem (by simp [h2'.1,h2'.2]), card_insert_of_notMem hj]
      omega
    have hzero (t : Fin m) (ht : t ∈ Z) : u t = 0 := by
      simp only [Z,mem_insert] at ht
      rcases ht with rfl | rfl | rfl | ht
      · simp [hval x xt]
      · simp [hval y yt]
      · exact huj
      · simp [u,hz 2 le_rfl _ ht,hz 1 (by decide) _ ht,hz 0 (by decide) _ ht]
    have hsub : (univ.filter fun t => u t ≠ 0) ⊆ Zᶜ :=
      fun t ht => mem_compl.mpr (fun hmem => (mem_filter.mp ht).2 (hzero t hmem))
    have hc := card_le_card hsub
    rw [card_compl,Fintype.card_fin,hZ] at hc
    exact Nat.not_succ_le_self _ ((hm.2 u hu hne).trans hc)
  | succ n ih =>
    apply lift_step n _ T (by omega)
    intro t ht
    let w' := fun i => w (i+1) - t • w i
    let v' := fun x => v x * (x-t)
    change onCurve (n+2) (fun i => w' i j)
    apply ih (T.erase t) (insert (e t) S) _ _ _ _ v' _ w'
    · intro i hi
      exact C.sub_mem (hw _ (by omega)) (C.smul_mem _ (hw _ (by omega)))
    · intro i hi s hmem
      rcases mem_insert.mp hmem with rfl | hm'
      · simp only [w',Pi.sub_apply, Pi.smul_apply,smul_eq_mul]
        rw [hx _ (by omega) _ ht,hx i (by omega) _ ht,pow_succ]
        ring
      · simp [w',hz (i+1) (by omega) _ hm',hz i (by omega) _ hm']
    · intro i hi x hxt
      have hxt' := (mem_erase.mp hxt).2
      simp only [w',v',Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      rw [hx _ (by omega) _ hxt',hx i (by omega) _ hxt',pow_succ]
      ring
    · simp [hj,(he _ ht).2.symm]
    · intro x hx'
      obtain ⟨hxt,hxT⟩ := mem_erase.mp hx'
      simp [hxt,(he _ hxT).1,(he _ hxT).2]
    · rw [card_insert_of_notMem (he _ ht).1]
      omega
    · rw [card_erase_of_mem ht]
      omega
    · intro x hx'
      exact mul_ne_zero (hv x (mem_erase.mp hx').2) (sub_ne_zero.mpr (mem_erase.mp hx').1)

end TwoArc

theorem mds_arc_column_completion
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd : 2 ≤ d) (hq : Fintype.card F = 2*d+3)
    (C : Subspace F (Fin (Fintype.card F + 1) → F))
    (e : Option F ≃ Fin (Fintype.card F + 1))
    (v : F → F) (hv : ∀ x, x ≠ 0 → v x ≠ 0)
    (w : ℕ → Fin (Fintype.card F + 1) → F)
    (hw : ∀ i ≤ d, ∀ x : F, x ≠ 0 → w i (e (some x)) = v x * x^i)
    (hspan : Submodule.span F (w '' Set.Iic d) = C)
    (hm : is_mds_code (Fintype.card F + 1) (d+1) C) :
    ∃ (e' : Option F ≃ Fin (Fintype.card F + 1)) (v' : F → F),
      (∀ x, v' x ≠ 0) ∧ (∀ i ≤ d, ∀ x : F, w i (e' (some x)) = v' x * x^i) := by
  have h2 : (2 : F) ≠ 0 := by
    intro hh
    have hc := FiniteField.cast_card_eq_zero F
    rw [hq] at hc
    push_cast at hc
    apply one_ne_zero (α := F)
    linear_combination hc - ((d:F)+1)*hh
  have hmem (i : ℕ) (hi : i ≤ d) : w i ∈ C := by
    rw [← hspan]
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  have sep (j k : Fin (Fintype.card F + 1)) (hjk : j ≠ k) (b c : F)
      (heq : ∀ i ≤ d, w i j * b = w i k * c) : b = 0 := by
    obtain ⟨u,hu,hu1,hu0⟩ := mds_code_two_coordinate_separation hm (by omega)
      (by omega) j k hjk
    have hh : u j * b = u k * c := by
      clear hu1 hu0
      rw [← hspan] at hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, hi, rfl⟩ := hx
        exact heq i hi
      | zero => simp
      | add x y _ _ hx hy => simp only [Pi.add_apply, add_mul, hx, hy]
      | smul a x _ hx =>
        simp only [Pi.smul_apply, smul_eq_mul]
        linear_combination a * hx
    simpa [hu1,hu0] using hh
  let R := fun j => ∀ x : F, x ≠ 0 → e (some x) ≠ j
  have curve (j : Fin (Fintype.card F + 1)) (hj : R j) :
      (∀ i < d, w i j = 0) ∨ (w 0 j ≠ 0 ∧ ∀ i ≤ d, w i j = w 0 j * (0:F)^i) := by
    let emb : F ↪ Fin (Fintype.card F + 1) :=
      ⟨fun x => e (some x),fun _ _ h => Option.some.inj (e.injective h)⟩
    let T : Finset F := univ.erase 0
    have hc : TwoArc.onCurve d (fun i => w i j) := by
      have hh : d-2+2 = d := by omega
      have key := TwoArc.shorten hm h2 emb j (d-2) T ∅ (by simp)
        (by
          intro x hx
          exact ⟨by simp,hj x (mem_erase.mp hx).1⟩)
        (by simp only [card_empty]; omega)
        (by unfold T; rw [card_erase_of_mem (mem_univ _),card_univ]; omega)
        v (fun x hx => hv _ (mem_erase.mp hx).1)
        w (fun i hi => hmem i (by omega)) (by simp)
        (fun i hi x hx => hw i (by omega) x (mem_erase.mp hx).1)
      rwa [hh] at key
    rcases hc with h | ⟨r,hr⟩
    · exact Or.inl h
    have hh (i : ℕ) (hi : i ≤ d) : w i j = w 0 j * r^i := by
      induction i with
      | zero => simp
      | succ i ih =>
        have eq := hr i (by omega)
        dsimp only at eq
        rw [eq,ih (by omega),pow_succ]
        ring
    by_cases hz : w 0 j = 0
    · left
      intro i hi
      rw [hh i hi.le,hz,zero_mul]
    right
    refine ⟨hz,?_⟩
    suffices h : r = 0 by simpa [h] using hh
    by_contra hne
    apply hv r hne
    apply sep j (e (some r)) (hj _ hne).symm _ (w 0 j)
    intro i hi
    rw [hh i hi,hw i hi r hne]
    ring
  have h0 : R (e (some 0)) := by
    intro x hx
    exact e.injective.ne (by simp [hx])
  have h1 : R (e none) := by
    intro x _
    exact e.injective.ne (by simp)
  obtain ⟨j,hj,hj0,hjv⟩ : ∃ j, R j ∧ w 0 j ≠ 0 ∧
      ∀ i ≤ d, w i j = w 0 j * (0:F)^i := by
    rcases curve _ h0 with u | h
    · rcases curve _ h1 with t | h
      · have hne : e (some 0) ≠ e none := e.injective.ne (by simp)
        have ha := sep _ _ hne (w d (e none)) (w d (e (some 0))) (by
          intro i hi
          rcases hi.eq_or_lt with rfl | hlt
          · exact mul_comm _ _
          · rw [u _ hlt,t _ hlt,zero_mul,zero_mul])
        have hb := sep _ _ hne.symm 1 0 (by
          intro i hi
          rcases hi.eq_or_lt with rfl | hlt
          · rw [ha,zero_mul,mul_zero]
          · rw [t _ hlt,zero_mul,mul_zero])
        exact False.elim (one_ne_zero hb)
      · exact ⟨_,h1,h⟩
    · exact ⟨_,h0,h⟩
  refine ⟨e.trans (Equiv.swap (e (some 0)) j), fun x => if x = 0 then w 0 j else v x, ?_, ?_⟩
  · intro x
    dsimp only
    split
    · exact hj0
    · exact hv x (by assumption)
  · intro i hi x
    by_cases hx : x = 0
    · subst x
      simpa using hjv i hi
    · dsimp only
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (e.injective.ne (by simp [hx]))
        (hj _ hx), if_neg hx]
      exact hw i hi x hx
