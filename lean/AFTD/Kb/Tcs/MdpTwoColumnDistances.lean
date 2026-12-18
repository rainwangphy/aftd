import AFTD.Prelude
import AFTD.Kb.Tcs.MdpTwoDistinctLinearZeros
import AFTD.Kb.Tcs.MdpThreeDistinctCubicZeros
import AFTD.Kb.Tcs.MdpFourDistinctCubicZeros

/-!
# mdp_two_column_distances

Topic: information   Node: 4af4746692a9

Provenance: helper lemma. arXiv:2612.26570, Theorem V.3. Supporting step in the two-row maximum distance profile construction.

In a field K over ZMod 2 with decidable equality take n ≥ 5 distinct points x i of trace zero and a scalar c of trace one. Over inputs a,b not both zero the least evaluation weight of a+bX is n−1. Allowing arbitrary d,e, the least sum of this weight and the evaluation weight of aX²+b(X³+cX²)+d+eX is 2n−3.
-/

theorem mdp_two_column_distances {K : Type*} [Field K] [DecidableEq K] [Algebra (ZMod 2) K]
    {n : ℕ} (hn : 5 ≤ n) (x : Fin n → K) (inj : Function.Injective x)
    (hx : ∀ i, Algebra.trace (ZMod 2) K (x i) = 0)
    (c : K) (hc : Algebra.trace (ZMod 2) K c = 1) :
    let w₀ (a b : K) := hammingNorm (fun i => a + b * x i)
    let w₁ (a b d e : K) := hammingNorm
      (fun i => a * x i ^ 2 + b * (x i ^ 3 + c * x i ^ 2) + (d + e * x i))
    IsLeast {w | ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ w = w₀ a b} (n-1) ∧
    IsLeast {w | ∃ a b d e : K, (a ≠ 0 ∨ b ≠ 0) ∧ w = w₀ a b + w₁ a b d e} (2*n-3) := by
  intro w₀ w₁
  let Z (f : Fin n → K) := Finset.univ.filter fun i => f i = 0
  have cnt (f : Fin n → K) : (Z f).card + hammingNorm f = n := by
    have e := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i => f i = 0)
    rw [Finset.card_univ,Fintype.card_fin] at e
    unfold hammingNorm Z
    refine Eq.trans ?_ e
    congr 2
  have low (a b d e : K) (nz : a ≠ 0 ∨ b ≠ 0) :
      n-1 ≤ w₀ a b ∧ 2*n-3 ≤ w₀ a b + w₁ a b d e := by
    let f := fun i => a + b * x i
    let g := fun i => a*x i^2 + b*(x i^3+c*x i^2) + (d+e*x i)
    have small : (Z f).card ≤ 1 := by
      by_contra! big
      obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp big
      obtain ⟨ha,hb⟩ := mdp_two_distinct_linear_zeros (a:=a) (b:=b) (inj.ne ne)
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      exact nz.elim (· ha) (· hb)
    have cub : (Z g).card ≤ 3 := by
      by_contra! big
      obtain ⟨i,hi,j,hj,k,hk,l,hl,ij,ik,il,jk,jl,kl⟩ := Finset.three_lt_card.mp big
      obtain ⟨ha,hb,_⟩ := mdp_four_distinct_cubic_zeros (a:=a) (b:=b) (c:=c) (d:=d) (e:=e)
        (inj.ne ij) (inj.ne ik) (inj.ne il) (inj.ne jk) (inj.ne jl) (inj.ne kl)
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
        (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hl).2
      exact nz.elim (· ha) (· hb)
    have both : (Z f).card + (Z g).card ≤ 3 := by
      by_contra! big
      obtain ⟨l,hl⟩ := Finset.card_pos.mp (show 0 < (Z f).card by omega)
      obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := Finset.two_lt_card.mp (show 2 < (Z g).card by omega)
      have ne : x l ≠ c+x i+x j+x k := by
        intro eq
        have u := congrArg (Algebra.trace (ZMod 2) K) eq
        simp [map_add,hx,hc] at u
      obtain ⟨ha,hb⟩ := mdp_two_distinct_linear_zeros (a:=a) (b:=b) ne (Finset.mem_filter.mp hl).2
        (mdp_three_distinct_cubic_zeros (c:=c) (d:=d) (e:=e) (inj.ne ij) (inj.ne ik) (inj.ne jk)
          (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2)
      exact nz.elim (· ha) (· hb)
    have c₀ : (Z f).card + w₀ a b = n := cnt f
    have c₁ : (Z g).card + w₁ a b d e = n := cnt g
    omega
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have ij : i ≠ j := by simp [i,j]
  let a := -x i
  let f := fun k => a + 1 * x k
  let r := fun k => a*x k^2 + 1*(x k^3+c*x k^2)
  let e := (r i-r j)/(x j-x i)
  let d := -r i-e*x i
  let g := fun k => r k + (d+e*x k)
  have fi : i ∈ Z f := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [f,a]⟩
  have gi : i ∈ Z g := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by unfold g d; ring⟩
  have gj : j ∈ Z g := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have eq : e*(x j-x i) = r i-r j := div_mul_cancel₀ _ (sub_ne_zero.mpr (inj.ne ij.symm))
    unfold g d
    linear_combination eq
  have l₀ := Finset.card_pos.mpr ⟨i,fi⟩
  have l₁ := Finset.one_lt_card.mpr ⟨i,gi,j,gj,ij⟩
  have c₀ : (Z f).card + w₀ a 1 = n := cnt f
  have c₁ : (Z g).card + w₁ a 1 d e = n := cnt g
  have nz : a ≠ 0 ∨ (1:K) ≠ 0 := Or.inr one_ne_zero
  have ⟨p,q⟩ := low a 1 d e nz
  constructor
  · refine ⟨⟨a,1,nz,by omega⟩,?_⟩
    rintro _ ⟨a',b',nz',rfl⟩
    exact (low a' b' 0 0 nz').1
  · refine ⟨⟨a,1,d,e,nz,by omega⟩,?_⟩
    rintro _ ⟨a',b',d',e',nz',rfl⟩
    exact (low a' b' d' e' nz').2
