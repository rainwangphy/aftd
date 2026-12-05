import AFTD.Prelude

/-!
# uniform_permutation_ordered_pair_sum

Topic: graphs   Node: 5d45225b2947

Provenance: helper lemma. Last-increment analysis of the general one-extra rank route for OP-2803.

Given two distinct input positions of a uniform permutation of a finite set, the sum of an arbitrary rational test of their two ordered images equals a fixed positive integer times the unweighted sum over all ordered pairs of distinct elements.
-/

open Finset

theorem ordered_distinct_pair_relabel {I : Type*} [DecidableEq I] (i j u v : I)
    (hij : i ≠ j) (huv : u ≠ v) : ∃ p : Equiv.Perm I, p i=u ∧ p j=v := by
  let e := Equiv.swap i u
  have hi : e i=u := Equiv.swap_apply_left _ _
  have hj : e j ≠ u := fun h => hij (e.injective (hi.trans h.symm))
  let f := Equiv.swap (e j) v
  refine ⟨e.trans f,?_,Equiv.swap_apply_left _ _⟩
  change f (e i)=u
  rw [hi,Equiv.swap_apply_of_ne_of_ne hj.symm huv]

open Finset SimpleGraph in
theorem uniform_permutation_ordered_pair_sum {I : Type*} [Fintype I] [DecidableEq I]
    (i j : I) (hij : i ≠ j) :
    ∃ c : ℕ, 0<c ∧ ∀ F : I → I → ℚ, (∑ p : Equiv.Perm I, F (p i) (p j)) =
      (c:ℚ) * ∑ u, ∑ v ∈ univ.erase u, F u v := by
  classical
  let Z := {s : I × I // s.1≠s.2}
  let g (p : Equiv.Perm I) : Z := ⟨(p i,p j),fun h => hij (p.injective h)⟩
  let z : Z := ⟨(i,j),hij⟩
  let c := Fintype.card {p // g p=z}
  have pos : 0<c := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨⟨Equiv.refl _,rfl⟩⟩
  have same (w : Z) : Fintype.card {p // g p=w} = c := by
    obtain ⟨e,hi,hj⟩ := ordered_distinct_pair_relabel _ _ _ _ hij w.prop
    let E : {p // g p=z} ≃ {p // g p=w} := {
      toFun := fun p => ⟨p.val.trans e,by
        have hp := congrArg Subtype.val p.prop
        change (p.val i,p.val j)=(i,j) at hp
        apply Subtype.ext
        exact Prod.ext ((congrArg e (congrArg Prod.fst hp)).trans hi)
          ((congrArg e (congrArg Prod.snd hp)).trans hj)⟩
      invFun := fun p => ⟨p.val.trans e.symm,by
        have hp := congrArg Subtype.val p.prop
        change (p.val i,p.val j)=w.val at hp
        apply Subtype.ext
        apply Prod.ext
        · exact e.symm_apply_eq.mpr ((congrArg Prod.fst hp).trans hi.symm)
        · exact e.symm_apply_eq.mpr ((congrArg Prod.snd hp).trans hj.symm)⟩
      left_inv := fun p => Subtype.ext (Equiv.ext fun x => e.symm_apply_apply _)
      right_inv := fun p => Subtype.ext (Equiv.ext fun x => e.apply_symm_apply _) }
    exact Fintype.card_congr E.symm
  refine ⟨c,pos,fun F => ?_⟩
  have sums : (∑ z : Z, F z.val.1 z.val.2) = ∑ u, ∑ v ∈ univ.erase u, F u v := by
    have hsub : (univ : Finset (I × I)).subtype (fun z => z.1 ≠ z.2) = (univ : Finset Z) := by ext; simp
    rw [←hsub,Finset.sum_subtype_eq_sum_filter (fun z : I × I => F z.1 z.2),sum_filter]
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro u _
    rw [←sum_filter]
    have e : (univ.filter (fun v : I => u≠v))=univ.erase u := by ext; simp [ne_comm]
    rw [e]
  calc _ = ∑ z : Z, ∑ p : {p // g p=z}, F z.val.1 z.val.2 := by
                rw [Fintype.sum_fiberwise' g (fun z => F z.val.1 z.val.2)]
       _ = (c:ℚ) * ∑ z : Z, F z.val.1 z.val.2 := by simp [same,mul_sum]
       _ = _ := by rw [sums]
