import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicScaleVertexRules
import AFTD.Kb.Tcs.CyclePowerDyadicCornerCollisionDescends

/-!
# cycle_power_dyadic_corner_collision_small

Topic: combinatorics   Node: 9a99ea888098

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper toward cycle_power_dyadic_full_class_right_no_inner_offset in the count-free integer model.

In a tight integer Boolean class model with exact dyadic ownership and ordinary pair coverage, let E = 2^k ≤ 4 and E < D = 2^m. If the class at p contains offsets E−1 and D−E, no class rooted at p+i with 0 < i < E contains both p+E and p+D−1.
-/

theorem cycle_power_dyadic_corner_collision_small (m : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight m (x p) =
      (Finset.range (2^m)).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < m, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^m-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^m → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^m-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (k E : ℕ) (hk : k < m) (he : E = 2^k) (hsmall : E ≤ 4)
    (h0 : x p (E-1) = true) (h1 : x p (2^m-E) = true)
    (i : ℕ) (hi : 0 < i) (hi' : i < E)
    (hu : x (p+(i:ℤ)) (E-i) = true)
    (hv : x (p+(i:ℤ)) (2^m-1-i) = true) : False := by
  obtain ⟨h,_,hb,hc⟩ := cycle_power_dyadic_corner_collision_descends m x htight hexact hcover p
    k E hk he h0 i hi hi' hu hv
  have ek : 2 ≤ k := by
    by_contra! h'
    interval_cases k <;> norm_num at he <;> omega
  have bd := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 3 ≤ m by omega)
  norm_num at bd
  obtain ⟨D,hd⟩ : ∃ D : ℕ, D = 2^m := ⟨_,rfl⟩
  rw [← hd] at bd h1 hb hc hv
  have he4 : E = 4 := by omega
  have hi1 : i = 1 := by omega
  clear he4
  subst E
  subst i
  let X := fun r v : ℕ => x (p-2+(r:ℤ)) (v-r) = true
  obtain ⟨cov,last,sc⟩ := cycle_power_dyadic_scale_vertex_rules m x htight hexact hcover (p-2) D hd (by omega)
  obtain ⟨l2,u2,o2⟩ := sc 1 2 (by decide) (by omega) rfl
  obtain ⟨l4,u4,o4⟩ := sc 2 4 (by decide) (by omega) rfl
  have s5 : X 2 5 := by
    unfold X
    rw [show p-2+((2:ℕ):ℤ)=p by omega, show 5-2=2^k-1 by omega]
    exact h0
  have sL : X 2 (D+1) := by rw [show D+1=2+D-1 by omega]; exact last 2
  have sH : X 2 (D-2) := by
    unfold X
    rw [show p-2+((2:ℕ):ℤ)=p by omega, show D-2-2=D-2^k by omega]
    exact h1
  have iR : X 3 (D+1) := by
    unfold X
    rw [show p-2+((3:ℕ):ℤ)=p+((1:ℕ):ℤ) by omega,show D+1-3=D-1-1 by omega]
    exact hv
  have iD : X 3 (D+2) := by
    unfold X
    rw [show p-2+((3:ℕ):ℤ)=p+((1:ℕ):ℤ) by omega,show D+2-3=D-1 by omega]
    exact hc
  have fD : X 4 (D+2) := by
    unfold X
    rw [show p-2+((4:ℕ):ℤ)=p+((2^k/2:ℕ):ℤ) by omega,show D+2-4=D-2^k/2 by omega]
    exact hb
  have left : X 2 4 := by
    obtain ⟨r,hr,hs,a,b⟩ := cov 4 (D+1) (by omega) (by omega) (by omega)
    rcases (show r=2 ∨ r=3 ∨ r=4 by omega) with e | e | e
    · rwa [e] at a
    · have f4 := l2 4 4 (D+2) (by omega) (by omega) (by omega) (by omega) fD
      subst r
      have := o2 3 4 4 (D+2) (by omega) (by omega) (by omega) (by omega) (by omega) a iD f4 fD
      omega
    · have a5 := l4 r 5 (D+1) (by omega) (by omega) (by omega) (by omega) b
      have := o4 r 2 5 (D+1) (by omega) (by omega) (by omega) (by omega) (by omega) a5 b s5 sL
      omega
  have sD := u4 2 4 D (by omega) (by omega) (by omega) (by omega) left
  obtain ⟨r,hr,hs,a,b⟩ := cov 2 (D-1) (by omega) (by omega) (by omega)
  rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with e | e | e
  · have rH := u4 r 2 (D-2) (by omega) (by omega) (by omega) (by omega) a
    have s2 := l4 2 2 (D-2) (by omega) (by omega) (by omega) (by omega) sH
    have := o4 r 2 2 (D-2) (by omega) (by omega) (by omega) (by omega) (by omega) a rH s2 sH
    omega
  · have rD := u2 r 2 D (by omega) (by omega) (by omega) (by omega) a
    have s2 := l2 2 2 D (by omega) (by omega) (by omega) (by omega) sD
    have := o2 r 2 2 D (by omega) (by omega) (by omega) (by omega) (by omega) a rD s2 sD
    omega
  · have r3 := l4 r 3 (D-1) (by omega) (by omega) (by omega) (by omega) b
    have i3 := l2 3 3 (D+1) (by omega) (by omega) (by omega) (by omega) iR
    subst r
    have := o2 2 3 3 (D+1) (by omega) (by omega) (by omega) (by omega) (by omega) r3 sL i3 iR
    omega
