import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicScaleVertexRules

/-!
# cycle_power_dyadic_corner_collision_descends

Topic: combinatorics   Node: 101d1fee2936

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper toward cycle_power_dyadic_full_class_right_no_inner_offset in the count-free integer model.

In a tight integer Boolean class model with exact dyadic ownership and ordinary pair coverage, let E = 2^k < D = 2^m. Suppose the class at p contains offset E−1 and the class at p+i, 0 < i < E, contains vertices p+E and p+D−1. Then 4i ≤ E, the class at p+E/2 contains p+E−1 and p+D, and the class at p+i contains p+D.
-/

theorem cycle_power_dyadic_corner_collision_descends (m : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight m (x p) =
      (Finset.range (2^m)).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < m, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^m-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^m → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^m-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (k E : ℕ) (hk : k < m) (he : E = 2^k)
    (h0 : x p (E-1) = true)
    (i : ℕ) (hi : 0 < i) (hi' : i < E)
    (hu : x (p+(i:ℤ)) (E-i) = true)
    (hv : x (p+(i:ℤ)) (2^m-1-i) = true) :
    4*i ≤ E ∧ x (p+((E/2:ℕ):ℤ)) (E/2-1) = true ∧
      x (p+((E/2:ℕ):ℤ)) (2^m-E/2) = true ∧ x (p+(i:ℤ)) (2^m-i) = true := by
  have hk1 : 1 ≤ k := by
    by_contra! a
    rw [show k=0 by omega] at he
    norm_num at he
    omega
  have bd := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show k+1 ≤ m by omega)
  rw [pow_succ',← he] at bd
  obtain ⟨D,hd⟩ : ∃ D : ℕ, D = 2^m := ⟨_,rfl⟩
  rw [← hd] at bd hv ⊢
  let X := fun r v : ℕ => x (p+(r:ℤ)) (v-r) = true
  obtain ⟨cov,last,sc⟩ := cycle_power_dyadic_scale_vertex_rules m x htight hexact hcover p D hd (by omega)
  obtain ⟨lo,up,own⟩ := sc k E hk1 hk he
  have S : X 0 (E-1) := by simpa [X] using h0
  have L : X 0 (D-1) := by simpa [X] using last 0
  have small : 2*i < E := by
    by_contra! h
    have h1 := lo i (E-1) (D-1) (by omega) (by omega) (by omega) (by omega) hv
    have := own i 0 (E-1) (D-1) (by omega) (by omega) (by omega) (by omega)
      (by omega) h1 hv S L
    omega
  have wi := up i E D (by omega) (by omega) (by omega) (by omega) hu
  obtain ⟨r,hr,hr',a,b⟩ := cov (E-1) D (by omega) (by omega) (by omega)
  have er : 2*r = E := by
    rcases lt_trichotomy (2*r) E with h|h|h
    · have eq : E = 2*2^(k-1) := by rw [he,← pow_succ',Nat.sub_add_cancel hk1]
      have c := up r (E-1) (D-1) (by omega) (by omega) (by omega) (by omega) a
      have := own r 0 (E-1) (D-1) (by omega) (by omega) (by omega) (by omega)
        (by omega) a c S L
      omega
    · exact h
    · have c := lo r E D (by omega) (by omega) (by omega) (by omega) b
      have := own r i E D (by omega) (by omega) (by omega) (by omega) (by omega) c b hu wi
      omega
  have kr : r = 2^(k-1) := by
    have eq : E = 2*2^(k-1) := by rw [he,← pow_succ',Nat.sub_add_cancel hk1]
    omega
  have hk2 : 1 ≤ k-1 := by
    by_contra! h
    rw [show k-1=0 by omega] at kr
    norm_num at kr
    omega
  obtain ⟨lo',_,own'⟩ := sc (k-1) r hk2 (by omega) kr
  have s : 4*i ≤ E := by
    by_contra! h
    have z := lo' i r D (by omega) (by omega) (by omega) (by omega) wi
    have z' := lo' r r D (by omega) (by omega) (by omega) (by omega) b
    have := own' r i r D (by omega) (by omega) (by omega) (by omega) (by omega) z' b z wi
    omega
  refine ⟨s, ?_, ?_, wi⟩
  · rw [show E/2 = r by omega, show r-1=E-1-r by omega]
    exact a
  · rw [show E/2 = r by omega]
    exact b
