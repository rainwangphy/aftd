import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreNearestSuffixCutKernel

/-!
# nearest_suffix_pooled_extra_landmark_observable

Topic: graphs   Node: 547b5630b20f

Provenance: helper lemma. Fixed-core tree reconstruction, arXiv:2612.02091v1, Conjecture 4.4. Structural step for the two-time nearest-layer approach.

A null nearest-suffix weighting annihilates the single forced landmark rows pooled over all other terminals, even when the landmark remains in the optional population.
-/

open Finset SimpleGraph TerminalCutDeck
namespace OptionalLandmark
variable {I : Type*} [DecidableEq I]
noncomputable def fresh (U : Finset I) (H : Finset I → ℕ) (i : I) (n w : ℕ) :=
  (((U.erase i).powersetCard n).filter (fun S => H (insert i S)=w)).card

theorem single (U : Finset I) (H : Finset I → ℕ) (n u w : ℕ) :
    nestedCount U H 1 (1+n) u w=∑ i∈U,if H {i}=u then fresh U H i n w else 0 := by
  rw [nested_eq_extension,extensionCount,powersetCard_one]
  simp only [sum_filter,sum_map,Function.Embedding.coeFn_mk,fresh,sdiff_singleton_eq_erase,singleton_union]

noncomputable def pinned (U : Finset I) (H : Finset I → ℕ) (i : I) (l w : ℕ) :=
  ((U.powersetCard l).filter (fun S => H (insert i S)=w)).card

theorem split (U : Finset I) (H : Finset I → ℕ) (i : I) (hi : i∈U) (n w : ℕ) :
    pinned U H i (n+1) w = fresh U H i (n+1) w+fresh U H i n w := by
  classical
  unfold pinned fresh
  conv_lhs => rw [←insert_erase hi,powersetCard_succ_insert (notMem_erase i U)]
  rw [filter_union]
  have eq : (((U.erase i).powersetCard n).image (insert i)).filter (fun S => H (insert i S)=w)=
      ((((U.erase i).powersetCard n).filter (fun S => H (insert i S)=w)).image (insert i)) := by
    ext S
    simp only [mem_filter,mem_image]
    constructor
    · rintro ⟨⟨A,hA,rfl⟩,val⟩
      exact ⟨A,⟨hA,by simpa using val⟩,rfl⟩
    · rintro ⟨A,⟨hA,val⟩,rfl⟩
      exact ⟨⟨A,hA,rfl⟩,by simpa using val⟩
  rw [eq,card_union_of_disjoint]
  · congr 1
    apply card_image_of_injOn
    intro S hS T hT eq
    have no (A : Finset I) (hA : A∈((U.erase i).powersetCard n).filter (fun S => H (insert i S)=w)) :
        i∉A := fun hh => notMem_erase i U ((mem_powersetCard.mp (mem_filter.mp hA).1).1 hh)
    simpa [no S hS,no T hT] using congrArg (fun W : Finset I => W.erase i) eq
  · apply Finset.disjoint_left.mpr
    intro S hS hT
    obtain ⟨T,_,rfl⟩:=mem_image.mp hT
    exact notMem_erase i U ((mem_powersetCard.mp (mem_filter.mp hS).1).1 (mem_insert_self ..))

theorem external (U : Finset I) (H : Finset I → ℕ) (n u w : ℕ) :
    (∑ i∈U,if H {i}=u then pinned U H i (n+1) w else 0)=
      nestedCount U H 1 (1+(n+1)) u w+nestedCount U H 1 (1+n) u w := by
  rw [single,single,←sum_add_distrib]
  apply sum_congr rfl; intro i hi
  by_cases h:H {i}=u <;> simp [h,split U H i hi]
end OptionalLandmark

open OptionalLandmark Finset SimpleGraph TerminalCutDeck in
theorem nearest_suffix_pooled_extra_landmark_observable {v q : ℕ}
    (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (a : Fin v → ℚ) (d : ℕ)
    (null : ∀ k l u w,∑ x,a x*(count G t x d k l u w : ℚ)=0) (n u w : ℕ) :
    (∑ x,a x*∑ i : Fin q,if G.dist x (t i)=d then
      ((∑ j∈univ.erase i,if anchoredHull G t x i {j}=u then
        pinned (univ.erase i) (anchoredHull G t x i) j (n+1) w else 0 : ℕ) : ℚ) else 0)=0 := by
  classical
  have sumrows (l : ℕ) : (∑ x,a x*∑ i : Fin q,if G.dist x (t i)=d then
        (nestedCount (univ.erase i) (anchoredHull G t x i) 1 l u w : ℚ) else 0)=0 := by
    have h:=null 1 l u w
    simpa only [count,nestedCount,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero] using h
  calc
    _ = (∑ x,a x*∑ i : Fin q,if G.dist x (t i)=d then
        (nestedCount (univ.erase i) (anchoredHull G t x i) 1 (1+(n+1)) u w : ℚ) else 0)+
        (∑ x,a x*∑ i : Fin q,if G.dist x (t i)=d then
        (nestedCount (univ.erase i) (anchoredHull G t x i) 1 (1+n) u w : ℚ) else 0) := by
          rw [←sum_add_distrib]; apply sum_congr rfl; intro x _
          rw [←mul_add,←sum_add_distrib]; congr 1
          apply sum_congr rfl; intro i _
          by_cases e : G.dist x (t i)=d <;> simp [e,external]
    _ = 0 := by rw [sumrows,sumrows,zero_add]
