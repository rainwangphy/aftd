import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreHullRecordCoupling
import AFTD.Kb.Tcs.FixedCoreDwellKernelInvertible
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# finite_word_prefix_order

Topic: graphs   Node: 76c44fb2eb13

Provenance: helper lemma. Finite extraction of the terminal mass flags in arXiv:2612.02091v1, Corollary 4.6.

For any finite word on m labels there is a permutation of all m labels whose initial segments realize every set of letters seen in a prefix of the word, with a time change bounded by m.
-/

open Finset

open Finset SimpleGraph in
theorem finite_word_prefix_order {m r : ℕ} (word : Fin r → Fin m) :
    ∃ (e : Equiv.Perm (Fin m)) (N : ℕ → ℕ), (∀ j, N j ≤ m) ∧
      ∀ j, j ≤ r → coreDrawPrefix word j = coreDrawPrefix e (N j) := by
  classical
  let times (x : Fin m) := univ.filter (fun i : Fin r => word i=x)
  let first (x : Fin m) : Fin (r+m+1) := if h : (times x).Nonempty then
    ⟨((times x).min' h).val,by have := ((times x).min' h).isLt; omega⟩
    else ⟨r+x.val,by have := x.isLt; omega⟩
  have present (x : Fin m) (h : (times x).Nonempty) : word ((times x).min' h) = x :=
    (mem_filter.mp (show (times x).min' h ∈ times x from min'_mem _ _)).2
  have hfirst (x : Fin m) (j : ℕ) (hj : j ≤ r) : (first x).val < j ↔ x ∈ coreDrawPrefix word j := by
    rw [coreDrawPrefix_mem]
    by_cases h : (times x).Nonempty
    · simp only [first,dif_pos h]
      constructor
      · exact fun hi => ⟨_,hi,present x h⟩
      · rintro ⟨i,hi,hx⟩
        exact lt_of_le_of_lt (show ((times x).min' h).val ≤ i.val from
          min'_le (times x) i (mem_filter.mpr ⟨mem_univ _,hx⟩)) hi
    · simp only [first,dif_neg h]
      constructor
      · omega
      · rintro ⟨i,_,hx⟩
        exact False.elim (h ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩⟩)
  have hinj : Function.Injective first := by
    intro x y hh
    have hv := congrArg Fin.val hh
    by_cases hx : (times x).Nonempty <;> by_cases hy : (times y).Nonempty
    · simp only [first,dif_pos hx,dif_pos hy] at hv
      exact (present x hx).symm.trans ((congrArg word (Fin.ext hv)).trans (present y hy))
    · simp only [first,dif_pos hx,dif_neg hy] at hv
      have := ((times x).min' hx).isLt
      omega
    · simp only [first,dif_neg hx,dif_pos hy] at hv
      have := ((times y).min' hy).isLt
      omega
    · simp only [first,dif_neg hx,dif_neg hy,Nat.add_right_inj] at hv
      exact Fin.ext hv
  let S := (univ : Finset (Fin m)).image first
  have hs : S.card = m := by simp [S,card_image_of_injective _ hinj]
  let B : Fin m ≃ S := Equiv.ofBijective (fun x => ⟨first x,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩)
    ⟨fun _ _ h => hinj (congrArg Subtype.val h),by
      rintro ⟨y,hy⟩; obtain ⟨x,_,hx⟩ := mem_image.mp hy; exact ⟨x,Subtype.ext hx⟩⟩
  let order := S.orderIsoOfFin hs
  let e := order.toEquiv.trans B.symm
  let K := fun i => first (e i)
  have hsort : StrictMono K := by
    have H (i : Fin m) : K i = (order i).val := congrArg Subtype.val (B.apply_symm_apply (order i))
    intro i j hij; rw [H,H]; exact order.strictMono hij
  let N := dwellPhase K
  refine ⟨e,N,fun j => dwellPhase_le _ _,?_⟩
  intro j hj
  ext x
  rw [←hfirst x j hj,coreDrawPrefix_mem]
  constructor
  · intro hx
    refine ⟨e.symm x,(dwellPhase_mem hsort _ j).mp ?_,e.apply_symm_apply _⟩
    simpa [K] using hx
  · rintro ⟨i,hi,rfl⟩
    exact (dwellPhase_mem hsort i j).mpr hi
