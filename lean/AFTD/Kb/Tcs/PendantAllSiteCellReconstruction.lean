import AFTD.Prelude
import AFTD.Kb.Tcs.PendantTailPermutationExtraction
import AFTD.Kb.Tcs.PendantFinalIncrementInversion

/-!
# pendant_all_site_cell_reconstruction

Topic: graphs   Node: 61b15705c9dd

Provenance: helper lemma. Finite extraction of the terminal mass flags in arXiv:2612.02091v1, Corollary 4.6.

Assume the disjoint-limb last-two deletion model for interior sites, the displayed terminal duplicate last-increment tests at each length, and their joint signed final and first-duplicate moments. Then a signed total-zero weighting vanishes on each joint length-and-depth cell, including terminal sites and the residual central cell.
-/

open Finset

theorem pendant_terminal_probe_separation {I V : Type*} [Fintype I] [Fintype V]
    (hq : 1<Fintype.card I) (L : I → ℕ) (f : V → ℕ) (terminal : V → Prop) [DecidablePred terminal]
    (w : V → ℚ) (dup : ∀ T : ℕ → ℚ,
      (∑ x, if terminal x then w x*(pendantProbe L T - T (f x)) else 0)=0) :
    ∀ T : ℕ → ℚ, (∑ x, if terminal x then w x*T (f x) else 0)=0 := by
  classical
  have expand (T : ℕ → ℚ) : (∑ x, if terminal x then w x*(pendantProbe L T-T (f x)) else 0) =
      pendantProbe L T*(∑ x, if terminal x then w x else 0) -
        ∑ x, if terminal x then w x*T (f x) else 0 := by
    rw [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl; intro x _
    by_cases ht : terminal x <;> simp [ht] <;> ring
  have h := dup (fun _ => 1)
  rw [expand] at h
  simp only [pendantProbe,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  have hq' : (Fintype.card I : ℚ)-1 ≠ 0 := by exact_mod_cast (show (Fintype.card I : ℤ)-1 ≠ 0 by omega)
  have hz : (∑ x, if terminal x then w x else 0)=0 :=
    (mul_eq_zero.mp (show ((Fintype.card I : ℚ)-1)*(∑ x,if terminal x then w x else 0)=0 by linarith)).resolve_left hq'
  intro T
  have h := dup T
  rw [expand,hz,mul_zero,zero_sub,neg_eq_zero] at h
  exact h

open Finset SimpleGraph in
theorem pendant_all_site_cell_reconstruction {I V : Type*} [Fintype I] [Fintype V]
    (hq : 1<Fintype.card I) (L : I → ℕ) (hL : ∀ i, 0<L i)
    (f r : V → ℕ) (B : ℕ) (hb : ∀ x, f x ≤ B)
    (hs : ∀ x, f x=0 ∧ r x=0 ∨ r x<f x)
    (w : V → ℚ) (htot : ∑ x,w x=0)
    (dup : ∀ T : ℕ → ℚ, (∑ x, if r x=0 ∧ 0<f x then w x*(pendantProbe L T-T (f x)) else 0)=0)
    (obs : ∀ e, 0<e → ∀ T, (∑ x, w x*pendantFinalColumn L f r e T x)=0) :
    ∀ l e, (∑ x, if f x=l ∧ r x=e then w x else 0)=0 := by
  classical
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let term (x : V) := r x=0 ∧ 0<f x
  let F (x : V) := if term x then 0 else f x
  have ht := pendant_terminal_probe_separation hq L f term w dup
  have split_ (A Z : V → ℚ) (H : ℕ → ℚ)
      (h : ∀ x, A x-Z x=if term x then H (f x) else 0) :
      (∑ x,w x*A x)=(∑ x,w x*Z x) := by
    apply sub_eq_zero.mp
    rw [←sum_sub_distrib]
    calc _ = ∑ x, if term x then w x*H (f x) else 0 := by
                apply sum_congr rfl; intro x _; rw [←mul_sub,h]; split <;> simp
         _ = _ := ht H
  have obsF (e) (hp : 0<e) (T) : pendantWeightedSum w (pendantFinalColumn L F r e T)=0 := by
    let eval_ (d : ℕ) := pendantFinalColumn L (fun _ : Unit => d) (fun _ => 0) e T ()
    have hh := split_ (pendantFinalColumn L F r e T) (pendantFinalColumn L f r e T)
      (fun d => eval_ 0 - eval_ d) (by
        intro x
        by_cases hx : term x
        · have hr := hx.1
          simp only [F,if_pos hx,pendantFinalColumn,hr,eval_]
        · simp [F,hx,pendantFinalColumn])
    exact hh.trans (obs e hp T)
  have hbF (x) : F x ≤ B := by dsimp [F]; split <;> simp [hb]
  have hsF (x) : F x=0 ∧ r x=0 ∨ 0<r x ∧ r x<F x := by
    by_cases hx : term x
    · left; exact ⟨if_pos hx,hx.1⟩
    · have hh := hs x
      dsimp [F]; rw [if_neg hx]
      change ¬ (r x=0 ∧ 0<f x) at hx
      omega
  have totalF : pendantWeightedSum w 1=0 := by simpa [pendantWeightedSum] using htot
  obtain ⟨hLength,hCell⟩ := pendant_final_increment_inversion L hL F r B hbF hsF (pendantWeightedSum w) totalF obsF
  have posCell (l e) (hp : 0<e) (hl : e<l) : (∑ x, if f x=l ∧ r x=e then w x else 0)=0 := by
    have hh := hCell l e hp hl
    change (∑ x,w x*(pendantDelta l (F x)*pendantDelta e (r x)))=0 at hh
    refine Eq.trans ?_ hh
    apply sum_congr rfl; intro x _
    by_cases he : r x=e
    · have hn't : ¬ term x := fun h => by have := h.1; omega
      by_cases hf : f x=l <;> simp [F,hn't,pendantDelta,he,hf]
    · simp [he,pendantDelta]
  have terminalCell (l) (hl : 0<l) : (∑ x, if f x=l ∧ r x=0 then w x else 0)=0 := by
    refine Eq.trans ?_ (ht (pendantDelta l))
    apply sum_congr rfl; intro x _
    by_cases hf : f x=l <;> by_cases hr : r x=0 <;> simp [term,hf,hr,pendantDelta,hl]
  have nonzeroLength (l) (hl : 0<l) : (∑ x,if f x=l then w x else 0)=0 := by
    have h := hLength l hl
    change (∑ x,w x*pendantDelta l (F x))=0 at h
    have he := split_ (fun x => pendantDelta l (F x)) (fun x => pendantDelta l (f x))
      (fun d => pendantDelta l 0-pendantDelta l d) (by
        intro x; by_cases hx : term x <;> simp [F,hx])
    rw [he] at h
    refine Eq.trans ?_ h
    apply sum_congr rfl; intro x _; by_cases hi : f x=l <;> simp [pendantDelta,hi]
  have hub : (∑ x, if f x=0 then w x else 0)=0 := by
    let len (x : V) : Fin (B+1) := ⟨f x,Nat.lt_succ_of_le (hb x)⟩
    have partition : (∑ x,w x)=∑ i : Fin (B+1),∑ x,if f x=i.val then w x else 0 := by
      rw [sum_comm]; apply sum_congr rfl; intro x _
      have hv (i : Fin (B+1)) : f x=i.val ↔ i=len x := by
        change (len x).val=i.val ↔ i=len x
        exact ⟨fun h => Fin.ext h.symm,fun h => congrArg Fin.val h.symm⟩
      simp_rw [hv]; simp
    rw [partition,Fin.sum_univ_succ] at htot
    have tails : (∑ i : Fin B, ∑ x,if f x=i.succ.val then w x else 0)=0 :=
      sum_eq_zero fun i _ => nonzeroLength _ (by simp)
    rw [tails,add_zero] at htot
    exact htot
  intro l e
  by_cases he : e=0
  · subst e
    by_cases hl : l=0
    · subst l; refine Eq.trans ?_ hub
      apply sum_congr rfl; intro x _
      by_cases h : f x=0
      · have := hs x
        have hr : r x=0 := by omega
        simp [h,hr]
      · simp [h]
    · exact terminalCell l (by omega)
  · by_cases hl : e<l
    · exact posCell l e (by omega) hl
    · apply sum_eq_zero; intro x _
      have := hs x
      exact if_neg (by omega)
