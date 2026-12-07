import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056FourPrefixFiveModularChecks
import AFTD.Kb.Tcs.Op1056SystematicBlockedFibre
import AFTD.Kb.Tcs.SimpleGraphHasWellCoveredPowers
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.F

/-!
# op1056_five_factor_recursive_bound

Topic: combinatorics   Node: e0595d252f53

Provenance: original. Related work: OP-1056, well-covered powers of Cartesian products, https://arxiv.org/html/2611.03956 §5.2.

Let a be a nondecreasing function from Fin 5 to the natural numbers, with a(i)≥2 at every index. Let H be the Cartesian product of the five complete graphs of orders a(i). Suppose every graph power H^d for natural d≥1 is well-covered. For every j in Fin 5 with zero-based value j≥2, the inequality 1+Σ_{i<j}(a(i)−1)≤a(j) holds.
-/

namespace WCPFiveCases
private theorem raw {t : ℕ} (a : Fin t → ℕ) (j : Fin t) (ha : ∀ i,2 ≤ a i) (mono : Monotone a)
    (fail : a j ≤ ∑ i∈Finset.Iio j,(a i-1)) (enc : (Fin t → ℕ) → (Fin t → ℕ))
    (bound : ∀ x,(∀ i,x i < a i) → ∀ i,enc x i < a i)
    (proj : ∀ x,∀ i,i < j → enc x i=x i)
    (sep : ∀ x y,(∀ i,x i < a i) → (∀ i,y i < a i) → (∃ i,i < j ∧ x i≠y i) →
        t-j.val < hammingDist (enc x) (enc y)) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) (t-j.val)) := by
  classical
  let I := Finset.Iio j
  let P := (i : I) → Fin (a i.val)
  let e (x : P) (i : Fin t) := if hi : i∈I then (x ⟨i,hi⟩).val else 0
  have he (x : P) (i : Fin t) : e x i < a i := by dsimp [e]; split_ifs; exact Fin.isLt _; have := ha i; omega
  let F (x : P) (i : Fin t) : Fin (a i) := ⟨enc (e x) i,bound _ (he x) i⟩
  have hf (x : P) (i : I) : F x i.val=x i := by
    apply Fin.ext; change enc _ _=_; rw [proj _ _ (Finset.mem_Iio.mp i.property)]; simp [e,i.property]
  have hs (x y : P) (ne : x≠y) : t-I.card < hammingDist (F x) (F y) := by
    have diff : ∃ i,i < j ∧ e x i≠e y i := by
      by_contra! h; apply ne; funext i; apply Fin.ext
      simpa [e,i.property] using h i.val (Finset.mem_Iio.mp i.property)
    simpa [I,hammingDist,F,Fin.ext_iff] using sep _ _ (he x) (he y) diff
  have h := op1056_systematic_blocked_fibre t a ha I j (by simp [I]) (fun i h => mono (le_of_not_gt (by simpa [I] using h))) fail F hf hs
  simpa [I] using h

private theorem short (c A B : ℕ) (hc : 0 < c) (h : A%c=B%c)
    (hl : -(c:ℤ) < (A:ℤ)-B) (hu : (A:ℤ)-B < c) : A=B := by
  have hd := Nat.modEq_iff_dvd.mp (show B ≡ A [MOD c] from h.symm)
  obtain ⟨k,hk⟩ := hd
  have cp : (0:ℤ) < c := by exact_mod_cast hc
  have h₁ : -1 < k := (mul_lt_mul_iff_right₀ cp).mp (by linarith)
  have h₂ : k < 1 := (mul_lt_mul_iff_right₀ cp).mp (by linarith)
  have eq : k=0 := by omega
  rw [eq,mul_zero] at hk; omega

private theorem slopes (a b c x y x' y' : ℕ) (hab : a ≤ b) (hbc : b ≤ c)
    (hx : x < a) (hx' : x'<a) (hy : y < b) (hy' : y'<b) (ne : x≠x' ∨ y≠y') :
    3 < hammingDist (![x,y,(x+y)%c,x+2*y,2*x+y] : Fin 5 → ℕ)
      (![x',y',(x'+y')%c,x'+2*y',2*x'+y'] : Fin 5 → ℕ) := by
  have H (h : (x+y)%c=(x'+y')%c) (ho : x=x' ∨ y=y' ∨ x+2*y=x'+2*y' ∨ 2*x+y=2*x'+y') : False := by
    have hh := short c (x+y) (x'+y') (by omega) h (by push_cast; omega) (by push_cast; omega)
    omega
  by_cases h0 : x=x' <;> by_cases h1 : y=y' <;> by_cases h2 : (x+y)%c=(x'+y')%c <;>
    by_cases h3 : x+2*y=x'+2*y' <;> by_cases h4 : 2*x+y=2*x'+y' <;>
    simp_all [hammingDist,Finset.card_filter,Fin.sum_univ_succ] <;> omega

private theorem last_dist (e x y z w x' y' z' w' : ℕ)
    (hx : x < e) (hy : y < e) (hz : z < e) (hw : w < e) (hx' : x'<e) (hy' : y'<e) (hz' : z'<e) (hw' : w'<e)
    (ne : x≠x' ∨ y≠y' ∨ z≠z' ∨ w≠w') :
    1 < hammingDist (![x,y,z,w,(x+y+z+w)%e] : Fin 5 → ℕ) (![x',y',z',w',(x'+y'+z'+w')%e] : Fin 5 → ℕ) := by
  have H (h : (x+y+z+w)%e=(x'+y'+z'+w')%e)
      (ho : (x=x' ∧ y=y' ∧ z=z') ∨ (x=x' ∧ y=y' ∧ w=w') ∨ (x=x' ∧ z=z' ∧ w=w') ∨ (y=y' ∧ z=z' ∧ w=w')) : False := by
    have hh := short e _ _ (by omega) h (by push_cast; omega) (by push_cast; omega)
    omega
  by_cases h0 : x=x' <;> by_cases h1 : y=y' <;> by_cases h2 : z=z' <;> by_cases h3 : w=w' <;>
    by_cases h4 : (x+y+z+w)%e=(x'+y'+z'+w')%e <;>
    simp_all [hammingDist,Finset.card_filter,Fin.sum_univ_succ] <;> omega

private theorem bin_sep (x y z x' y' z' : Fin 2) (h : (x,y,z)≠(x',y',z')) :
    2 < hammingDist (![x.val,y.val,z.val,(x.val+y.val+z.val)%2,2*((x.val+z.val)%2)+(y.val+z.val)%2] : Fin 5 → ℕ)
      (![x'.val,y'.val,z'.val,(x'.val+y'.val+z'.val)%2,2*((x'.val+z'.val)%2)+(y'.val+z'.val)%2] : Fin 5 → ℕ) := by
  revert x y z x' y' z'; decide


private theorem diff4 (x y : Fin 5 → ℕ) (h : ∃ i,i < (4:Fin 5) ∧ x i ≠ y i) :
    x 0≠y 0 ∨ x 1≠y 1 ∨ x 2≠y 2 ∨ x 3≠y 3 := by
  obtain ⟨i,hi,ne⟩ := h
  fin_cases i
  · exact Or.inl ne
  · exact Or.inr (Or.inl ne)
  · exact Or.inr (Or.inr (Or.inl ne))
  · exact Or.inr (Or.inr (Or.inr ne))
  · exact False.elim ((by decide : ¬(4:Fin 5) < 4) hi)
private theorem diff3 (x y : Fin 5 → ℕ) (h : ∃ i,i < (3:Fin 5) ∧ x i ≠ y i) :
    (x 0,x 1,x 2) ≠ (y 0,y 1,y 2) := by
  intro e; simp only [Prod.mk.injEq] at e
  obtain ⟨i,hi,ne⟩ := h
  fin_cases i
  · exact ne e.1
  · exact ne e.2.1
  · exact ne e.2.2
  · exact (by decide : ¬(3:Fin 5) < 3) hi
  · exact (by decide : ¬(4:Fin 5) < 3) hi
private theorem diff2 (x y : Fin 5 → ℕ) (h : ∃ i,i < (2:Fin 5) ∧ x i ≠ y i) :
    x 0≠y 0 ∨ x 1≠y 1 := by
  obtain ⟨i,hi,ne⟩ := h
  fin_cases i
  · exact Or.inl ne
  · exact Or.inr ne
  · exact False.elim ((by decide : ¬(2:Fin 5) < 2) hi)
  · exact False.elim ((by decide : ¬(3:Fin 5) < 2) hi)
  · exact False.elim ((by decide : ¬(4:Fin 5) < 2) hi)

end WCPFiveCases

set_option maxHeartbeats 900000 in

theorem op1056_five_factor_recursive_bound (a : Fin 5 → ℕ) (ha : ∀ i,2 ≤ a i) (mono : Monotone a)
    (hw : simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a))
    (j : Fin 5) (hj : 2 ≤ j.val) : 1+∑ i∈Finset.Iio j,(a i-1) ≤ a j := by
  classical
  have h₀ := ha 0
  have h₁ := mono (show (0:Fin 5) ≤ 1 by decide)
  have h₂ := mono (show (1:Fin 5) ≤ 2 by decide)
  have h₃ := mono (show (2:Fin 5) ≤ 3 by decide)
  have h₄ := mono (show (3:Fin 5) ≤ 4 by decide)
  have s2 : (∑ i∈Finset.Iio (2:Fin 5),(a i-1))=(a 0-1)+(a 1-1) := by
    rw [show Finset.Iio (2:Fin 5)={0,1} by decide]; simp <;> omega
  have s3 : (∑ i∈Finset.Iio (3:Fin 5),(a i-1))=(a 0-1)+(a 1-1)+(a 2-1) := by
    rw [show Finset.Iio (3:Fin 5)={0,1,2} by decide]; simp <;> omega
  have s4 : (∑ i∈Finset.Iio (4:Fin 5),(a i-1))=(a 0-1)+(a 1-1)+(a 2-1)+(a 3-1) := by
    rw [show Finset.Iio (4:Fin 5)={0,1,2,3} by decide]; simp <;> omega
  let P := (Fin 5 → ℕ)
  have last : 1+∑ i∈Finset.Iio (4:Fin 5),(a i-1) ≤ a 4 := by
    by_contra! fail
    let enc (x : P) : P := ![x 0,x 1,x 2,x 3,(x 0+x 1+x 2+x 3)%(a 4)]
    apply WCPFiveCases.raw a 4 ha mono (by omega) enc _ _ _ (hw 1 (by decide))
    · intro x hx i; fin_cases i <;> first | exact hx _ | exact Nat.mod_lt _ (by omega)
    · intro x i hi; fin_cases i <;> first | rfl | contradiction | exact (False.elim ((by decide : ¬(4:Fin 5) < 4) hi))
    · intro x y hx hy hd
      exact WCPFiveCases.last_dist (a 4) _ _ _ _ _ _ _ _ ((hx 0).trans_le (mono (by decide : (0:Fin 5) ≤ 4))) ((hx 1).trans_le (mono (by decide : (1:Fin 5) ≤ 4))) ((hx 2).trans_le (mono (by decide : (2:Fin 5) ≤ 4))) ((hx 3).trans_le (mono (by decide : (3:Fin 5) ≤ 4))) ((hy 0).trans_le (mono (by decide : (0:Fin 5) ≤ 4))) ((hy 1).trans_le (mono (by decide : (1:Fin 5) ≤ 4))) ((hy 2).trans_le (mono (by decide : (2:Fin 5) ≤ 4))) ((hy 3).trans_le (mono (by decide : (3:Fin 5) ≤ 4))) (WCPFiveCases.diff4 x y hd)
  have fourth : 1+∑ i∈Finset.Iio (3:Fin 5),(a i-1) ≤ a 3 := by
    by_contra! fail
    have ff : a 3 < a 0+a 1+a 2-2 := by omega
    by_cases bin : (a 0,a 1,a 2,a 3)=(2,2,2,2)
    · have vals : a 0=2 ∧ a 1=2 ∧ a 2=2 ∧ a 3=2 := by simpa only [Prod.mk.injEq] using bin
      let enc (x : P) : P := ![x 0,x 1,x 2,(x 0+x 1+x 2)%2,2*((x 0+x 2)%2)+(x 1+x 2)%2]
      apply WCPFiveCases.raw a 3 ha mono (by omega) enc _ _ _ (hw 2 (by decide))
      · intro x hx i; fin_cases i <;> first | exact hx _ | (dsimp [enc]; omega)
      · intro x i hi; fin_cases i <;> first | rfl | simp at hi
      · intro x y hx hy hd
        have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2; have hy0 := hy 0; have hy1 := hy 1; have hy2 := hy 2
        apply WCPFiveCases.bin_sep (⟨x 0,by omega⟩ : Fin 2) ⟨x 1,by omega⟩ ⟨x 2,by omega⟩ ⟨y 0,by omega⟩ ⟨y 1,by omega⟩ ⟨y 2,by omega⟩
        simpa only [ne_eq,Prod.mk.injEq,Fin.ext_iff] using WCPFiveCases.diff3 x y hd
    · obtain ⟨m,k,hm,hmk,hk,good⟩ := op1056_four_prefix_five_modular_checks _ _ _ _ h₀ h₁ h₂ h₃ ff bin
      let enc (x : P) : P := ![x 0,x 1,x 2,(x 0+x 1+x 2)%(a 3),(x 0+2*x 1+k*x 2)%m]
      apply WCPFiveCases.raw a 3 ha mono (by omega) enc _ _ _ (hw 2 (by decide))
      · intro x hx i; fin_cases i <;> first | exact hx _ | (dsimp [enc]; apply Nat.mod_lt; omega) | (dsimp [enc]; apply lt_of_lt_of_le (Nat.mod_lt _ (by omega)); omega)
      · intro x i hi; fin_cases i <;> first | rfl | simp at hi
      · intro x y hx hy hd
        apply good _ _ _ _ _ _ (hx _) (hx _) (hx _) (hy _) (hy _) (hy _)
        exact WCPFiveCases.diff3 x y hd
  have third : 1+∑ i∈Finset.Iio (2:Fin 5),(a i-1) ≤ a 2 := by
    by_contra! fail
    let enc (x : P) : P := ![x 0,x 1,(x 0+x 1)%(a 2),x 0+2*x 1,2*x 0+x 1]
    apply WCPFiveCases.raw a 2 ha mono (by omega) enc _ _ _ (hw 3 (by decide))
    · intro x hx i; have h0 := hx 0; have h1 := hx 1; fin_cases i <;> first | exact hx _ | (dsimp [enc]; apply Nat.mod_lt; omega) | (dsimp [enc]; omega)
    · intro x i hi; fin_cases i <;> first | rfl | simp at hi
    · intro x y hx hy hd
      apply WCPFiveCases.slopes (a 0) (a 1) (a 2) _ _ _ _ h₁ h₂ (hx _) (hy _) (hx _) (hy _)
      exact WCPFiveCases.diff2 x y hd
  fin_cases j <;> first | exact third | exact fourth | exact last | norm_num at hj
