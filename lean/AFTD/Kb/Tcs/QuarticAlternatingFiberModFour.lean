import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount

/-!
# quartic_alternating_fiber_mod_four

Topic: graphs   Node: bfb9c545674f

Provenance: helper lemma. OP-3798, AFTD question from op3440_pinned_tour_parity, with the tree count from arXiv:2304.05299, Theorem 5.17. Use the dual of the quotient by the line through t as parameter space for quartic_alternating_zero_count. Vanishing in the quotient is the disjoint union of the fibers at zero and t. The zero fiber is even by translating the second variable by the first.

Suppose V and W are finite binary vector spaces with dim V≥3 and dim W≤dim V. For every alternating bilinear map V×V→W the numbers of ordered pairs in the fibers over any nonzero t and zero are congruent modulo four.
-/

open Finset
set_option maxHeartbeats 3200000

open scoped Classical in
theorem quartic_alternating_fiber_mod_four {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]
    (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] W)
    (sym : ∀ x y, B x y=B y x) (diag : ∀ x, B x x=0)
    (pos : 3 ≤ Module.finrank (ZMod 2) V)
    (size : Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) V)
    (t : W) (nt : t≠0) :
    (∑ x : V, ∑ y : V, if B x y=t then 1 else (0:ℕ)) % 4 =
      (∑ x : V, ∑ y : V, if B x y=0 then 1 else (0:ℕ)) % 4 := by
  classical
  let U := Submodule.span (ZMod 2) ({t} : Set W)
  let L := Module.Dual (ZMod 2) (W ⧸ U)
  letI : Fintype L := Fintype.ofInjective (fun l : L => fun w : W => l (U.mkQ w)) (by
    intro l k h
    apply LinearMap.ext
    intro a
    obtain ⟨w,rfl⟩ := U.mkQ_surjective a
    exact congrFun h w)
  have lt : Module.finrank (ZMod 2) L < Module.finrank (ZMod 2) V := by
    unfold L
    rw [Subspace.dual_finrank_eq]
    have d := U.finrank_quotient_add_finrank
    have e : Module.finrank (ZMod 2) U=1 := finrank_span_singleton nt
    omega
  let A := fun l : L => LinearMap.mk₂ (ZMod 2) (fun x y => l (U.mkQ (B x y)))
    (by intros;simp) (by intros;simp) (by intros;simp) (by intros;simp)
  have eq (x y) : (∀ l : L, A l x y=0) ↔ B x y=t ∨ B x y=0 := by
    change (∀ l : L, l (U.mkQ (B x y))=0) ↔ _
    have sep : (∀ l : L, l (U.mkQ (B x y))=0) ↔ U.mkQ (B x y)=0 := by
      refine ⟨fun h => Classical.byContradiction ?_,fun h l => by rw [h,map_zero]⟩
      intro z
      obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) z
      exact zero_ne_one ((h l).symm.trans hl)
    rw [sep,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    unfold U
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c,e⟩
      rcases (by decide : ∀ c : ZMod 2, c=0 ∨ c=1) c with rfl|rfl
      · right;simpa using e.symm
      left;simpa using e.symm
    rintro (h|h)
    · exact ⟨1,by simp [h]⟩
    exact ⟨0,by simp [h]⟩
  have z := quartic_alternating_zero_count A
    (fun l k x y => rfl)
    (fun l x y => by change l (U.mkQ (B x y))=l (U.mkQ (B y x)); rw [sym])
    (fun l x => by change l (U.mkQ (B x x))=0; simp [diag]) pos lt
  let N (r : W) := ∑ x, ∑ y, if B x y=r then 1 else (0:ℕ)
  have div : 4 ∣ N t + N 0 := by
    have e (x y) : (if ∀ l, A l x y=0 then 1 else (0:ℕ)) =
        (if B x y=t then 1 else 0)+(if B x y=0 then 1 else 0) := by
      simp only [eq]
      split_ifs <;> norm_num <;> grind
    simp only [e,sum_add_distrib] at z
    exact z
  have even : 2 ∣ N 0 := by
    rw [←ZMod.natCast_eq_zero_iff]
    unfold N
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    apply sum_eq_zero
    intro x _
    by_cases h : x=0
    · subst x
      simp only [map_zero,LinearMap.zero_apply,if_true,sum_const,card_univ,nsmul_eq_mul,mul_one]
      rw [Q3798Fourier.count V,Nat.cast_pow,Nat.cast_ofNat,show (2:ZMod 2)=0 by decide,zero_pow (by omega : Module.finrank (ZMod 2) V ≠ 0)]
    apply Q3798Fourier.pair_off _ h
    intro y
    simp only [map_add,diag,add_zero]
  change N t%4=N 0%4
  omega
