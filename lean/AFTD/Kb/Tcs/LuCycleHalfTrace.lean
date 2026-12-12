import AFTD.Prelude
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuCycleLengthBound
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.LuTransferAppend
import AFTD.Kb.Tcs.LuTransferDet
import AFTD.Kb.Tcs.LuTransferFixedBound
import AFTD.Kb.Tcs.V

/-!
# lu_cycle_half_trace

Topic: graphs   Node: 63ec7fd11fb4

Provenance: helper lemma. For OP-3475. Compare arXiv:2611.16470 and https://mathdiscoveries.org/results/lazebnik-ustimenko (v5, Theorem 12 and Proposition 13) on half-word symmetry.

For k ≥ 2 with k+4=2n, suppose the graph over F has girth 2n. There is a list u of n nonzero increments in F and a nonzero d such that the first diagonal entry of its transfer plus d times the second equals X^n times the product of the increments.
-/

namespace LUFrac
open Polynomial LUWalk
variable {F : Type} [Field F] {k n : ℕ}

theorem cancel_matrix (A M : Matrix (Fin 2) (Fin 2) F[X])
    (hM : M.det.coeff 0 ≠ 0)
    (h : ∀ i j, X^n ∣ (A * M - M) i j) :
    ∀ i j, X^n ∣ (A - 1) i j := by
  intro i j
  have he : X^n ∣ ((A*M-M)*M.adjugate) i j := by
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_left (h _ _) _) (dvd_mul_of_dvd_left (h _ _) _)
  rw [show A*M-M=(A-1)*M by simp [sub_mul],Matrix.mul_assoc,Matrix.mul_adjugate,
    Matrix.mul_smul,Matrix.mul_one,Matrix.smul_apply,smul_eq_mul,mul_comm] at he
  exact (prime_X (R:=F)).pow_dvd_of_dvd_mul_right _ (mt X_dvd_iff.mp hM) he

theorem closed_identity (hk : 2 ≤ k) (hkn : k+4 = 2*n) (m : ℕ) (p : ℕ → V F k)
    (ha : ∀ i ≤ m, (lazebnik_ustimenko_lambda_graph F k).Adj (p i) (p (i+1)))
    (hn : ∀ i < m, p i ≠ p (i+2)) (he : p m = p 0) (he' : p (m+1) = p 1) :
    ∃ l : List F, l.length = m ∧ (∀ a ∈ l, a ≠ 0) ∧
      ∀ i j, X^n ∣ (lu_transfer l - 1) i j := by
  let M := base (p 0) (p 1)
  have h0 : Fits (p 1) (M 0) := fits_row _
  have h1 : Fits (p 0) (M 1) := fits_row _
  obtain ⟨l,hl,hz,hv,hu⟩ := path_matrix hk m p ha hn M h0 h1
  rw [he'] at hv
  rw [he] at hu
  have ew (s : Bool) : width s k = n := by unfold width; split <;> omega
  refine ⟨l,hl,hz,cancel_matrix _ M (base_unit (ha 0 (by omega))) ?_⟩
  intro i j
  fin_cases i
  · exact ew _ ▸ fits_dvd hv h0 j
  · exact ew _ ▸ fits_dvd hu h1 j

theorem identity_of_cycle (hk : 2 ≤ k) (hkn : k+4 = 2*n) {v : V F k}
    (p : (lazebnik_ustimenko_lambda_graph F k).Walk v v) (hp : p.IsCycle) :
    ∃ l : List F, l.length = p.length ∧ (∀ a ∈ l, a ≠ 0) ∧
      ∀ i j, X^n ∣ (lu_transfer l - 1) i j := by
  have ht := hp.three_le_length
  let f := fun i => if i ≤ p.length then p.getVert i else p.snd
  have fe : f p.length = f 0 := by simp [f]
  have fe' : f (p.length+1) = f 1 := by
    simp [f,SimpleGraph.Walk.snd]
  apply closed_identity hk hkn p.length f _ _ fe fe'
  · intro i hi
    by_cases he : i = p.length
    · subst i
      rw [fe',fe]
      simpa [f,show 1 ≤ p.length by omega] using p.adj_getVert_succ (show 0 < p.length by omega)
    · simpa only [f,if_pos hi, if_pos (show i+1 ≤ p.length by omega)] using
        p.adj_getVert_succ (show i < p.length by omega)
  · intro i hi
    by_cases he : i+2 ≤ p.length
    · simp only [f,if_pos he,if_pos (show i ≤ p.length by omega)]
      simpa using hp.getVert_sub_one_ne_getVert_add_one (show i+1 ≤ p.length by omega)
    · have e : i = p.length-1 := by omega
      simp only [f,if_neg he,if_pos (show i ≤ p.length by omega)]
      rw [e]
      exact hp.snd_ne_penultimate.symm
end LUFrac

namespace LUFrac
open Polynomial
variable {F : Type} [Field F] {n : ℕ}

theorem small11 (w : List F) (hw : w ≠ []) (j : ℕ) (hj : w.length ≤ j+1) :
    (lu_transfer w 1 1).coeff j = 0 := by
  cases w with
  | nil => contradiction
  | cons a w =>
    simp only [List.length_cons] at hj
    simpa [lu_transfer,Matrix.mul_apply,Fin.sum_univ_two] using
      (LUWalk.top w).2.2.2.1 j (by omega)

theorem exact_high (p : F[X]) (h : X^n ∣ p) (ht : ∀ j, n < j → p.coeff j = 0) :
    p = C (p.coeff n) * X^n := by
  ext j
  rw [coeff_C_mul,coeff_X_pow]
  split
  · subst j; ring
  · rcases lt_trichotomy j n with e|e|e
    · rw [X_pow_dvd_iff.mp h j e,mul_zero]
    · contradiction
    · rw [ht _ e,mul_zero]

theorem half_trace (u v : List F) (hl : u.length = n) (hl' : v.length = n)
    (hn : 0 < n) (hu : ∀ a ∈ u, a ≠ 0) (hv : ∀ a ∈ v, a ≠ 0)
    (hc : ∀ i j, X^n ∣ (lu_transfer v * lu_transfer u - 1) i j) :
    ∃ d : F, d ≠ 0 ∧ lu_transfer u 0 0 + C d * lu_transfer u 1 1 = C u.prod * X^n := by
  let U := lu_transfer u
  let V := lu_transfer v
  let a := u.prod
  let t := (-1:F)^n
  let b := t*v.prod
  let W := C t • V
  have ha : a ≠ 0 := List.prod_ne_zero (fun h => hu 0 h rfl)
  have hb : b ≠ 0 := mul_ne_zero (pow_ne_zero _ (by simp)) (List.prod_ne_zero (fun h => hv 0 h rfl))
  have hd : U.det = C t := by simp [U,lu_transfer_det,hl,t]
  have hd' : W.det = U.det := by
    have ht : C t ^ 2 = (1:F[X]) := by
      unfold t
      rw [← map_pow,← pow_mul,mul_comm,pow_mul,neg_sq,one_pow,one_pow,map_one]
    rw [hd,Matrix.det_smul,Fintype.card_fin,ht,one_mul]
    simp [V,lu_transfer_det,hl',t]
  have h : ∀ i j, X^n ∣ (W - U.adjugate) i j := by
    intro i j
    have he : X^n ∣ ((V*U-1)*U.adjugate) i j := by
      rw [Matrix.mul_apply,Fin.sum_univ_two]
      exact dvd_add (dvd_mul_of_dvd_left (hc _ _) _) (dvd_mul_of_dvd_left (hc _ _) _)
    rwa [sub_mul,one_mul,Matrix.mul_assoc,Matrix.mul_adjugate,hd,Matrix.mul_smul,Matrix.mul_one] at he
  have hu' : u ≠ [] := by intro e; simp [e] at hl; omega
  have hv' : v ≠ [] := by intro e; simp [e] at hl'; omega
  obtain ⟨ua,uu,ub,uc,_⟩ := LUWalk.top u
  obtain ⟨va,vv,vb,vc,_⟩ := LUWalk.top v
  rw [hl] at ua uu ub uc
  rw [hl'] at va vv vb vc
  have h0 : W 0 0 = U 1 1 + C b * X^n := by
    have he := exact_high _ (h 0 0) (by
      intro j hj
      simp [W,V,U,Matrix.adjugate_fin_two,coeff_C_mul,vv j hj,small11 u hu' j (by omega)])
    simp [Matrix.adjugate_fin_two,W,V,U,coeff_C_mul,va,small11 u hu' n (by omega)] at he
    rw [add_comm,show C b = C t * C v.prod from map_mul _ _ _]
    exact sub_eq_iff_eq_add.mp he
  have h1 : W 0 1 = -U 0 1 := by
    have he := exact_high _ (h 0 1) (by
      intro j hj
      simp [W,V,U,Matrix.adjugate_fin_two,coeff_C_mul,vb j hj.le,ub j hj.le])
    simpa [Matrix.adjugate_fin_two,W,V,U,coeff_C_mul,vb n le_rfl,ub n le_rfl,
      ← sub_eq_zero] using he
  have h2 : W 1 0 = -U 1 0 := by
    have he := exact_high _ (h 1 0) (by
      intro j hj
      simp [W,V,U,Matrix.adjugate_fin_two,coeff_C_mul,vc j hj.le,uc j hj.le])
    simpa [Matrix.adjugate_fin_two,W,V,U,coeff_C_mul,vc n le_rfl,uc n le_rfl,
      ← sub_eq_zero] using he
  have h3 : W 1 1 = U 0 0 - C a * X^n := by
    have he := exact_high _ (h 1 1) (by
      intro j hj
      simp [W,V,U,Matrix.adjugate_fin_two,coeff_C_mul,uu j hj,small11 v hv' j (by omega)])
    simp [W,V,U,Matrix.adjugate_fin_two,coeff_C_mul,ua,small11 v hv' n (by omega)] at he
    unfold W V U a
    rw [Matrix.smul_apply,smul_eq_mul]
    linear_combination he
  rw [Matrix.det_fin_two,Matrix.det_fin_two,h0,h1,h2,h3] at hd'
  refine ⟨-a/b,div_ne_zero (neg_ne_zero.mpr ha) hb,?_⟩
  have he : C (-a/b)*C b = -C a := by rw [← map_mul,div_mul_cancel₀ _ hb,map_neg]
  apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr hb) (pow_ne_zero n X_ne_zero))
  change C b * X^n * (U 0 0 + C (-a/b) * U 1 1) = C b * X^n * (C a * X^n)
  linear_combination hd' + X^n * U 1 1 * he

end LUFrac

open Polynomial in
theorem lu_cycle_half_trace {F : Type} [Field F] {k n : ℕ} (hk : 2 ≤ k) (hkn : k+4 = 2*n)
    (hg : (lazebnik_ustimenko_lambda_graph F k).girth = 2*n) :
    ∃ (u : List F) (d : F), u.length = n ∧ (∀ a ∈ u, a ≠ 0) ∧ d ≠ 0 ∧
      lu_transfer u 0 0 + C d * lu_transfer u 1 1 = C u.prod * X^n := by
  have hna : ¬ (lazebnik_ustimenko_lambda_graph F k).IsAcyclic := by
    rw [← SimpleGraph.girth_eq_zero,hg];omega
  obtain ⟨v,p,hp,h⟩ := SimpleGraph.exists_girth_eq_length.mpr hna
  obtain ⟨l,hl,hz,he⟩ := LUFrac.identity_of_cycle hk hkn p hp
  let a := l.take n
  let b := l.drop n
  have ha : a.length = n := by simp only [a,List.length_take];omega
  have hb : b.length = n := by simp only [b,List.length_drop];omega
  have h1 : l = a++b := (List.take_append_drop n l).symm
  rw [h1] at he hz
  simp only [lu_transfer_append] at he
  have ha' : ∀ x ∈ a, x ≠ 0 := fun x hx => hz x (List.mem_append_left _ hx)
  have hb' : ∀ x ∈ b, x ≠ 0 := fun x hx => hz x (List.mem_append_right _ hx)
  obtain ⟨d,hd,ht⟩ := LUFrac.half_trace a b ha hb (by omega) ha' hb' he
  exact ⟨a,d,ha,ha',hd,ht⟩
