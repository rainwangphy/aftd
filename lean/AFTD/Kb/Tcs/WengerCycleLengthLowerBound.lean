import AFTD.Prelude
import AFTD.Kb.Tcs.WengerGraph
import AFTD.Kb.Tcs.WengerCycleOfDistinctOwners
import AFTD.Kb.Tcs.HammingGridLinePaths
import AFTD.Kb.Tcs.HammingGridPlanePath

/-!
# wenger_cycle_length_lower_bound

Topic: graphs   Node: f3c79af2b5fc

Provenance: helper lemma. step towards wenger_cycle_length_conjecture

For every finite field F of order q ≥ 3, any dimension 1 ≤ n ≤ q - 1, and any half-length 4 ≤ k ≤ (2q + 1)q^(n-1) with k ≠ 5, the Wenger graph W_n(F) contains a simple cycle of length 2k.
-/

set_option maxHeartbeats 2200000
open Finset
namespace WGS
variable {F : Type*} [Fintype F] [Nontrivial F] {d M : ℕ}

lemma loop (hq : 3 ≤ Fintype.card F) (hM : 6 ≤ M) (hd : 0 < d)
    (rich : Rich F d M) (k : ℕ) (lo : 4 ≤ k) (hi : k ≤ Fintype.card F*(M+1))
    (ne : k ≠ 5) : Loop F (d+1) k := by
  obtain ⟨s,m,hs,sq,ok,total⟩ := pieces hq hM lo hi ne
  obtain ⟨u,v,diff⟩ := (exists_pair_ne F)
  obtain ⟨z,_,_,iz⟩ := planeEnum u v diff 1 (by omega) (by omega)
  let j : Fin d := ⟨0,hd⟩
  let A (i : ℕ) : Word d F := fun r => if r = j then z (i%s) else u
  have wrap : A s = A 0 := by simp [A]
  have ia (i : ℕ) (a : i < s) (l : ℕ) (b : l < s) (e : A i = A l) : i = l := by
    apply iz i (by omega) l (by omega)
    simpa [A,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] using congrFun e j
  have p (i : ℕ) (a : i < s) : Path (A i) (A (i+1)) (m i) := by
    refine rich _ _ j ?_ ?_ _ (ok i a)
    · intro e
      by_cases endi : i+1 = s
      · rw [endi,wrap] at e
        have := ia _ a 0 (by omega) e
        omega
      exact (Nat.ne_of_lt (Nat.lt_succ_self i)) (ia i a (i+1) (by omega) e)
    intro l h
    simp [A,h]
  have tour := tower (show 0 < s by omega) z A m (fun i a l b => iz i (by omega) l (by omega))
    (fun i _ a l _ b => ia i a l b) p
  rw [total] at tour
  refine tour.close (by simp [wrap]) ?_
  rintro ⟨i,ip,il,e⟩
  rw [restLift,wrap] at e
  exact ip.ne (ia 0 (by omega) i il e)
end WGS

namespace WGS

open Matrix

private lemma powerMap {F : Type*} [Field F] {n : ℕ} (e : Fin (n+1) ↪ F) :
    ∃ T : Word (n+1) F ≃ Word (n+1) F,
      ∀ x y : Word (n+1) F, ∀ r : Fin (n+1),
        same x y r ↔ ∀ j : Fin (n+1),
          T y j = T x j + (T y 0 - T x 0) * e r ^ j.val := by
  classical
  let A := vandermonde (fun r => e r)
  have unit : IsUnit A.det := isUnit_iff_ne_zero.mpr
    (det_vandermonde_ne_zero_iff.mpr e.injective)
  let T : Word (n+1) F ≃ Word (n+1) F :=
    { toFun := fun u => u ᵥ* A
      invFun := fun v => v ᵥ* A⁻¹
      left_inv := by
        intro u
        change u ᵥ* A ᵥ* A⁻¹ = u
        rw [vecMul_vecMul, mul_nonsing_inv A unit, vecMul_one]
      right_inv := by
        intro v
        change v ᵥ* A⁻¹ ᵥ* A = v
        rw [vecMul_vecMul, nonsing_inv_mul A unit, vecMul_one] }
  refine ⟨T, fun x y r => ?_⟩
  have row (a : F) (j : Fin (n+1)) : (Pi.single r a ᵥ* A) j = a * e r ^ j.val := by
    rw [single_vecMul, Pi.smul_apply, smul_eq_mul, row_apply]
    simp [A, vandermonde_apply]
  constructor
  · intro h
    have diff : y - x = Pi.single r (y r - x r) := by
      funext s
      by_cases hs : s = r
      · subst s
        simp
      rw [Pi.sub_apply, Pi.single_eq_of_ne hs, h s hs, sub_self]
    have d (j : Fin (n+1)) : T y j - T x j = (y r - x r) * e r ^ j.val := by
      change (y ᵥ* A) j - (x ᵥ* A) j = _
      rw [← Pi.sub_apply, ← sub_vecMul, diff, row]
    have d0 := d 0
    simp only [Fin.val_zero, pow_zero, mul_one] at d0
    intro j
    rw [d0]
    linear_combination d j
  · intro h s hs
    have diff : T y - T x = Pi.single r (T y 0 - T x 0) ᵥ* A := by
      funext j
      rw [Pi.sub_apply, row]
      linear_combination h j
    have eq := congrArg (fun u => u ᵥ* A⁻¹) diff
    change ((y ᵥ* A) - (x ᵥ* A)) ᵥ* A⁻¹ =
      (Pi.single r (T y 0 - T x 0) ᵥ* A) ᵥ* A⁻¹ at eq
    rw [← sub_vecMul, vecMul_vecMul, vecMul_vecMul, mul_nonsing_inv A unit,
      vecMul_one, vecMul_one] at eq
    have es := congrFun eq s
    rw [Pi.sub_apply, Pi.single_eq_of_ne hs] at es
    exact (sub_eq_zero.mp es).symm

private lemma ownerUnique {F : Type*} [Field F] {n m : ℕ} (e : Fin (n+1) ↪ F)
    (T : Word (n+1) F ≃ Word (n+1) F)
    (hT : ∀ x y : Word (n+1) F, ∀ r : Fin (n+1),
      same x y r ↔ ∀ j : Fin (n+1), T y j = T x j + (T y 0 - T x 0) * e r ^ j.val)
    {x : ℕ → Word (n+1) F} {t : ℕ → Fin (n+1)} (hr : Route x t m)
    {i j : ℕ} (hi : i < m) (hj : j < m)
    (eq : ∀ l : Fin (n+1),
      T (x i) l + (e (t i) - T (x i) 0) * e (t i) ^ l.val =
      T (x j) l + (e (t j) - T (x j) 0) * e (t j) ^ l.val) : i = j := by
  have dir : t i = t j := by
    apply e.injective
    simpa using eq 0
  apply hr.lines i hi j hj dir
  apply (hT (x i) (x j) (t i)).mpr
  intro l
  have el := eq l
  rw [← dir] at el
  linear_combination -el

lemma mapLoop {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    (sz : n+1 ≤ Fintype.card F) (hk : 2 ≤ k) (h : Loop F (n+1) k) :
    ∃ (x : (Fin (n + 1) → F) ⊕ (Fin (n + 1) → F)) (p : (wengerGraph n F).Walk x x),
      p.IsCycle ∧ p.length = 2 * k := by
  obtain ⟨e⟩ : Nonempty (Fin (n+1) ↪ F) :=
    Function.Embedding.nonempty_of_card_le (by simpa using sz)
  obtain ⟨T, hT⟩ := powerMap e
  obtain ⟨x, t, close, hx, hr⟩ := h
  refine wenger_cycle_of_distinct_owners (n := n) hk (fun i => T (x i))
    (fun i => e (t i)) (congrArg T close) ?_ ?_ ?_
  · intro i hi j hj eq
    exact hx hi hj (T.injective eq)
  · intro i hi j hj eq
    exact ownerUnique e T hT hr (Set.mem_Iio.mp hi) (Set.mem_Iio.mp hj)
      (fun l => congrFun eq l)
  · intro i hi
    exact (hT (x i) (x (i+1)) (t i)).mp (hr.step i hi)

lemma mapPlane {F : Type*} [Field F] [Fintype F] (hq : 3 ≤ Fintype.card F)
    {m : ℕ} (hm : 3 ≤ m) (h : ∀ a b : Word 2 F, a ≠ b → Path a b m) :
    ∃ (x : (Fin 2 → F) ⊕ (Fin 2 → F)) (p : (wengerGraph 1 F).Walk x x),
      p.IsCycle ∧ p.length = 2 * (m+1) := by
  obtain ⟨u⟩ : Nonempty (Fin 3 ↪ F) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hq)
  let e : Fin 2 ↪ F :=
    ⟨fun i => u i.castSucc, fun _ _ eq => Fin.castSucc_injective 2 (u.injective eq)⟩
  let z := u (Fin.last 2)
  have fresh (r : Fin 2) : e r ≠ z := by
    intro eq
    have bad : r.castSucc = Fin.last 2 := u.injective eq
    have val := congrArg Fin.val bad
    simp only [Fin.val_castSucc, Fin.val_last] at val
    omega
  obtain ⟨T, hT⟩ := powerMap (n := 1) e
  let v : Word 2 F := fun j => z ^ j.val
  have ne : T.symm 0 ≠ T.symm v := by
    intro eq
    have h0 := congrFun (T.symm.injective eq) 0
    simp [v] at h0
  obtain ⟨x, t, ha, hb, hx, hr⟩ := h _ _ ne
  let L (i : ℕ) : Word 2 F := if i ≤ m then T (x i) else T (x 0)
  let s (i : ℕ) := if i < m then e (t i) else z
  refine wenger_cycle_of_distinct_owners (n := 1) (k := m+1) (by omega)
    L s (by simp [L]) ?_ ?_ ?_
  · intro i hi j hj eq
    have hi' : i ≤ m := Nat.le_of_lt_succ (Set.mem_Iio.mp hi)
    have hj' : j ≤ m := Nat.le_of_lt_succ (Set.mem_Iio.mp hj)
    simp only [L, if_pos hi', if_pos hj'] at eq
    exact hx (Set.mem_Iic.mpr hi') (Set.mem_Iic.mpr hj') (T.injective eq)
  · intro i hi j hj eq
    change i < m+1 at hi
    change j < m+1 at hj
    have dir : s i = s j := by simpa using congrFun eq 0
    by_cases ai : i < m
    · by_cases aj : j < m
      · refine ownerUnique e T hT hr ai aj ?_
        intro l
        simpa only [L, s, if_pos ai, if_pos aj, if_pos ai.le, if_pos aj.le] using congrFun eq l
      · simp only [s, if_pos ai, if_neg aj] at dir
        exact (fresh _ dir).elim
    · by_cases aj : j < m
      · simp only [s, if_neg ai, if_pos aj] at dir
        exact (fresh _ dir.symm).elim
      · omega
  · intro i hi j
    by_cases ai : i < m
    · simp only [L, s, if_pos ai, if_pos ai.le, if_pos (show i+1 ≤ m by omega)]
      exact (hT (x i) (x (i+1)) (t i)).mp (hr.step i ai) j
    · have ei : i = m := by omega
      subst i
      simp [L, s, ha, hb, v]

end WGS

/-- The Wenger graph W_n(F) has a simple cycle of length 2k for all 4 ≤ k ≤ (2q+1)q^(n-1) with k ≠ 5 (Yang et al. 2026, Theorem 1.1). -/
theorem wenger_cycle_length_lower_bound (F : Type*) [Field F] [Fintype F]
    (hq : 3 ≤ Fintype.card F) (n : ℕ) (hn : 1 ≤ n) (hnq : n ≤ Fintype.card F - 1)
    (k : ℕ) (hk : 4 ≤ k) (hkq : k ≤ (2 * Fintype.card F + 1) * Fintype.card F ^ (n - 1)) (hk5 : k ≠ 5) :
    ∃ (x : (Fin (n + 1) → F) ⊕ (Fin (n + 1) → F)) (p : (wengerGraph n F).Walk x x),
      p.IsCycle ∧ p.length = 2 * k := by
  by_cases one : n = 1
  · subst n
    rw [Nat.sub_self,pow_zero,mul_one] at hkq
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    exact WGS.mapPlane hq (by omega : 3 ≤ m)
      (fun u v h => hamming_grid_plane_path hq u v h m (by omega) (by omega))
  obtain ⟨l,rfl⟩ : ∃ l, n = l+2 := ⟨n-2,by omega⟩
  have lb := Nat.mul_le_mul_left (2*Fintype.card F+1) (Nat.one_le_pow l (Fintype.card F) (by omega))
  rw [mul_one] at lb
  apply WGS.mapLoop (by omega) (by omega)
  refine WGS.loop hq (by omega) (by omega) (hamming_grid_line_paths hq l) k hk ?_ hk5
  rw [Nat.sub_add_cancel (by omega),mul_comm (Fintype.card F),mul_assoc,← pow_succ]
  exact hkq
