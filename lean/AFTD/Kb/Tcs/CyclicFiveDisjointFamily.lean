import AFTD.Prelude
import AFTD.Kb.Tcs.CyclicFiveRootDifferenceSet
import AFTD.Kb.Tcs.CyclicFiveDoublingSeparation
import AFTD.Kb.Tcs.IsDifferenceSet

/-!
# cyclic_five_disjoint_family

Topic: combinatorics   Node: 927c07d56730

Provenance: helper lemma. Quantitative construction for OP-3750, arXiv:2612.23273, Question 3. Experiment #72103 tests overlap polynomials in characteristic five.

For q = 5^(3^n) and every natural number r with 2^(r−1) < 3^(n+1), the cyclic group of order q²+q+1 contains r pairwise disjoint (q²+q+1,q+1,1) difference sets.
-/

theorem cyclic_five_disjoint_family {n q r : ℕ} (hq : q = 5^(3^n))
    (hsize : 2^(r-1) < 3^(n+1)) :
    ∃ D : Fin r → Finset (ZMod (q^2+q+1)),
      (∀ i, is_difference_set (D i) (q^2+q+1) (q+1) 1) ∧
      Pairwise (fun i j => Disjoint (D i) (D j)) := by
  classical
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let K := AlgebraicClosure (ZMod 5)
  have hc : (q : K) = 0 := by
    rw [hq,Nat.cast_pow,CharP.cast_eq_zero K 5,zero_pow (by positivity : 3^n≠0)]
  let _ : NeZero ((↑(q^2+q+1 : ℕ)) : K) := by
    constructor
    push_cast
    rw [hc]
    norm_num
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (q^2+q+1)
  have ho : Odd q := hq.symm ▸ (show Odd (5:ℕ) by decide).pow
  have cop : Nat.Coprime 2 (q^2+q+1) :=
    Nat.coprime_two_left.mpr ((ho.pow).add_odd ho).add_one
  have prim (i : Fin r) := hζ.pow_of_coprime (2^i.val) (cop.pow_left _)
  choose D good mem using fun i : Fin r =>
    cyclic_five_root_difference_set (q:=q) ⟨3^n,by positivity,hq⟩ (prim i)
  refine ⟨D,good,?_⟩
  have sep (i j : Fin r) (hij : i<j) : Disjoint (D i) (D j) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    let d := 2^(j.val-i.val)
    have he : Even d := (show Even (2:ℕ) by decide).pow_of_ne_zero (by omega)
    have hd : d < 3^(n+1) :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0<2) (by omega : j.val-i.val ≤ r-1)) hsize
    have eq : ((ζ^(2^i.val))^x.val)^d = (ζ^(2^j.val))^x.val := by
      rw [← pow_mul,mul_comm x.val,pow_mul,← pow_mul ζ]
      unfold d
      rw [← pow_add,Nat.add_sub_of_le (by omega : i.val ≤ j.val)]
    apply cyclic_five_doubling_separation hq (by unfold d; positivity : 0 < d) he hd ((mem i x).mp hx)
    rw [eq]
    exact (mem j x).mp hy
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact sep i j h
  · exact (sep j i h).symm
