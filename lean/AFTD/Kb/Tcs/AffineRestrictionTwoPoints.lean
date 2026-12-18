import AFTD.Prelude
import AFTD.Kb.Tcs.HasMultiplicativeComplexityLe
import AFTD.Kb.Tcs.AffineAndGateRestrictionTwoPoints

/-!
# affine_restriction_two_points

Topic: circuits   Node: 3654a772867b

Provenance: helper lemma. step towards multiplicative_complexity_lower_bound_directional_affine_disperser

If $T \colon \mathbb{F}_2^n \to \mathbb{F}_2^d$ has multiplicative complexity at most $m$ with $k + m \le n$, then for any two points $a, b \in \mathbb{F}_2^n$, there exists an affine subspace $V$ of dimension at least $k$ containing $a$ and $b$ such that $T$ restricted to $V$ is affine.
-/

set_option maxHeartbeats 2200000
namespace TwoPointGates
variable {n m : ℕ}
local notation "K" => ZMod 2
local notation "E" => Fin n → ZMod 2

lemma combine (a : E) (W : Submodule K (E)) (g : Fin m → (E) → K)
    (c : Fin m → K)
    (ok : ∀ i, c i ≠ 0 → ∃ L : (E) →ᵃ[K] K, ∀ x, x-a ∈ W → g i x = L x)
    (s : Finset (Fin m)) :
    ∃ L : (E) →ᵃ[K] K, ∀ x, x-a ∈ W → ∑ i ∈ s, c i * g i x = L x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨L,hL⟩ := ih
    by_cases z : c i = 0
    · exact ⟨L, fun x hx => by rw [Finset.sum_insert hi,z,zero_mul,zero_add,hL _ hx]⟩
    obtain ⟨A,hA⟩ := ok i z
    refine ⟨c i • A + L, fun x hx => ?_⟩
    rw [Finset.sum_insert hi,hA _ hx,hL _ hx]
    rfl

lemma cut (W : Submodule K (E)) (l : (E) →ᵃ[K] K) :
    Module.finrank K W ≤ Module.finrank K ↥(W ⊓ l.linear.ker) + 1 := by
  have s := W.finrank_sup_add_finrank_inf_eq l.linear.ker
  have m := (W ⊔ l.linear.ker).finrank_le
  have k := l.linear.finrank_range_add_finrank_ker
  have r := l.linear.range.finrank_le
  rw [Module.finrank_self] at r
  omega

end TwoPointGates

/-- Lemma 3.4 of arXiv:2612.22834: If T has multiplicative complexity at most m with k + m ≤ n, then for any two points a, b, there exists an affine subspace V of dimension at least k containing a and b on which T is affine. -/
theorem affine_restriction_two_points {n d k m : ℕ} (hkm : k + m ≤ n)
    (T : (Fin n → ZMod 2) → Fin d → ZMod 2) (hT : has_multiplicative_complexity_le T m)
    (a b : Fin n → ZMod 2) :
    ∃ (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) (A : (Fin n → ZMod 2) →ᵃ[ZMod 2] Fin d → ZMod 2),
      a ∈ V ∧ b ∈ V ∧ k ≤ Module.finrank (ZMod 2) ↥V.direction ∧ ∀ x ∈ V, T x = A x := by
  classical
  obtain ⟨g,gates,out⟩ := hT
  have stage (t : ℕ) (ht : t ≤ m) :
      ∃ W : Submodule (ZMod 2) (Fin n → ZMod 2), b-a ∈ W ∧
        n ≤ Module.finrank (ZMod 2) W + t ∧
        ∀ i : Fin m, i.val < t → ∃ L : (Fin n → ZMod 2) →ᵃ[ZMod 2] ZMod 2,
          ∀ x, x-a ∈ W → g i x = L x := by
    induction t with
    | zero => exact ⟨⊤,Submodule.mem_top,by simp,fun i hi => by omega⟩
    | succ t ih =>
      obtain ⟨W,wb,dim,old⟩ := ih (by omega)
      let i : Fin m := ⟨t,ht⟩
      obtain ⟨A,B,c,e,hc,he,eq⟩ := gates i
      obtain ⟨C,hC⟩ := TwoPointGates.combine a W g c
        (fun j hj => old j (by by_contra h; exact hj (hc j h))) Finset.univ
      obtain ⟨D,hD⟩ := TwoPointGates.combine a W g e
        (fun j hj => old j (by by_contra h; exact hj (he j h))) Finset.univ
      obtain ⟨l,L,v,ha,hb,p⟩ := affine_and_gate_restriction_two_points (A+C) (B+D) a b
      have sub (x : Fin n → ZMod 2) : l.linear (x-a) = l x - l a := l.linearMap_vsub x a
      refine ⟨W ⊓ l.linear.ker, ⟨wb,LinearMap.mem_ker.mpr (by rw [sub,hb,ha,sub_self])⟩,
        by have := TwoPointGates.cut W l; omega, ?_⟩
      intro j hj
      by_cases u : j.val < t
      · obtain ⟨G,hG⟩ := old j u
        exact ⟨G,fun x hx => hG x hx.1⟩
      have ji : j = i := Fin.ext (show j.val = t by omega)
      subst j
      refine ⟨L,fun x hx => ?_⟩
      have lx : l x = v := by
        have hx' := LinearMap.mem_ker.mp hx.2
        rw [sub,ha] at hx'
        exact sub_eq_zero.mp hx'
      rw [eq,hC _ hx.1,hD _ hx.1]
      exact p x lx
  obtain ⟨W,wb,dim,old⟩ := stage m le_rfl
  have output (i : Fin d) : ∃ L : (Fin n → ZMod 2) →ᵃ[ZMod 2] ZMod 2,
      ∀ x, x-a ∈ W → T x i = L x := by
    obtain ⟨A,c,eq⟩ := out i
    obtain ⟨C,hC⟩ := TwoPointGates.combine a W g c (fun j _ => old j j.isLt) Finset.univ
    exact ⟨A+C,fun x hx => by rw [eq,hC _ hx];rfl⟩
  choose L hL using output
  refine ⟨AffineSubspace.mk' a W, AffineMap.pi L, AffineSubspace.self_mem_mk' _ _,
    AffineSubspace.mem_mk'.mpr wb, by rw [AffineSubspace.direction_mk']; omega, ?_⟩
  exact fun x hx => funext fun i => hL i x (AffineSubspace.mem_mk'.mp hx)
