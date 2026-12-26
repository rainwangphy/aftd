import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalDesignFisherNumber
import AFTD.Kb.Tcs.Op4040OddOrderLift
import AFTD.Kb.Tcs.Op4040OptimizerLowBand
import AFTD.Kb.Tcs.Op4252CompactQuadrature
import AFTD.Kb.Tcs.Op4040EndpointPositive

/-!
# op4040_endpoint_rule

Topic: combinatorics   Node: 643391b5eef1

Provenance: helper lemma. OP-4040, IN-2573. Classical endpoint quadrature for the spherical design bound at even strength. See https://pure.tue.nl/ws/portalfiles/portal/2152866/200210490.pdf sections 2.5 and 3.2. Use the finite tridiagonal multiplication matrix with last upward transition replaced by a loop, conjugated to a symmetric matrix via detailed balance.

For integers d≥2, n≥1, there is a probability quadrature on n+1 indexed nodes in [−1,1] with nonnegative weights. Some index has node one and weight equal to the reciprocal of spherical_design_fisher_number d (2n). At each node the normalized spherical zonal terms of degrees n and n+1 in dimension d coincide, and each term of degree 1 through 2n has weighted mean zero.
-/

open Finset ZonalShift
namespace EndpointHarvest

lemma masses (d : ℕ) (hd : 2 ≤ d) :
    ∃ D : ℕ → ℝ, D 0 = 1 ∧ (∀ i, 0 < D i) ∧
      (∀ i, D i * up d i = D (i+1) * (1 - up d (i+1))) ∧
      ∀ n : ℕ, 1 ≤ n → (∑ i ∈ range (n+1), D i) =
        (spherical_design_fisher_number d (2*n) : ℝ) := by
  obtain ⟨r,rfl⟩ : ∃ r : ℕ, d = r+2 := ⟨d-2,by omega⟩
  let B (i : ℕ) := ((r+i).choose i : ℝ)
  let D (i : ℕ) := if i = 0 then (1 : ℝ) else B i + B (i-1)
  have zero : D 0 = 1 := by simp [D]
  have step (i : ℕ) : D (i+1) = B (i+1) + B i := by simp [D]
  have pos (i : ℕ) : 0 < B i := by
    unfold B
    exact_mod_cast Nat.choose_pos (show i ≤ r+i by omega)
  have flux (i : ℕ) : D i * up (r+2) i = B i := by
    cases i with
    | zero => simp [zero,up,B]
    | succ i =>
      have h : ((r:ℝ) + i + 1) * B i = B (i+1) * (i+1) := by
        unfold B
        exact_mod_cast Nat.add_one_mul_choose_eq (r+i) i
      have den : 0 < 2*((i:ℝ)+1)+(r+2)-2 := by
        linarith [show (0 : ℝ) ≤ i by positivity, show (0 : ℝ) ≤ r by positivity]
      rw [step,up,if_neg (Nat.succ_ne_zero i)]
      push_cast
      rw [← mul_div_assoc,div_eq_iff den.ne']
      linear_combination h
  refine ⟨D,zero,?_,?_,?_⟩
  · intro i
    cases i with
    | zero => simp [zero]
    | succ i => rw [step]; exact add_pos (pos _) (pos _)
  · intro i
    rw [flux,mul_sub,mul_one,flux,step]
    ring1
  intro n hn
  unfold spherical_design_fisher_number
  dsimp only
  rw [if_pos (even_two_mul n),Nat.mul_div_cancel_left n (by decide : 0 < 2),
    show r+2+n-1 = r+n+1 by omega,show r+2+n-2 = r+n by omega,Nat.cast_add]
  induction n, hn using Nat.le_induction with
  | base =>
    rw [sum_range_succ,sum_range_one,zero,step]
    simp [B]
    ring1
  | succ n hn ih =>
    rw [sum_range_succ,ih,step,Nat.add_sub_cancel,
      show r+(n+1) = r+n+1 by omega,Nat.choose_succ_succ' (r+n+1) n,Nat.cast_add]
    have h := Nat.choose_succ_succ' (r+n) (n-1)
    rw [show n-1+1 = n by omega] at h
    unfold B
    rw [h,← Nat.add_assoc r n 1]
    push_cast
    ring1

end EndpointHarvest

open Finset ZonalShift
namespace EndpointHarvest
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

def matrixGram (D : ℕ → ℝ) (i j : ℕ) : ℝ := if i = j then 1 / D i else 0

def matrixMoment (d n : ℕ) (D : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (if i+1 = j then up d i * (1 / D j) else 0) +
  (if j+1 = i then up d j * (1 / D i) else 0) +
  (if i = n ∧ j = n then up d n * (1 / D n) else 0)

lemma matrixRec {d n : ℕ} {D : ℕ → ℝ} (pos : ∀ i, 0 < D i)
    (bal : ∀ i, D i * up d i = D (i+1) * (1 - up d (i+1)))
    (i j : ℕ) (hi : i ≤ n) :
    matrixMoment d n D i j =
      up d j * matrixGram D i (if j = n then n else j+1) +
      (1 - up d j) * matrixGram D i (j-1) := by
  have lower : (if i+1 = j then up d i * (1 / D j) else 0) =
      (1 - up d j) * matrixGram D i (j-1) := by
    unfold matrixGram
    by_cases e : i+1 = j
    · subst j
      rw [if_pos rfl,Nat.add_sub_cancel,if_pos rfl]
      have pi := pos i
      have pj := pos (i+1)
      field_simp
      linear_combination bal i
    rw [if_neg e]
    by_cases hj : j = 0
    · simp [hj,up]
    rw [if_neg (by omega : i ≠ j-1),mul_zero]
  unfold matrixMoment
  rw [lower]
  by_cases en : j = n
  · subst j
    rw [if_neg (by omega : n+1 ≠ i),if_pos rfl]
    by_cases ei : i = n
    · subst i
      simp only [matrixGram,if_true,and_self]
      ring
    simp [ei,matrixGram]
  rw [if_neg en,if_neg (by simp [en] : ¬(i = n ∧ j = n))]
  by_cases e : j+1 = i
  · subst i
    simp only [matrixGram,if_true]
    ring
  simp [matrixGram,e,Ne.symm e]

open Matrix in
lemma matrixColumns (d n : ℕ) (D : ℕ → ℝ) (pos : ∀ i, 0 < D i) :
    ∃ (U : ℕ → Fin (n+1) → ℝ) (x : Fin (n+1) → ℝ),
      (∀ i ≤ n, ∀ j ≤ n, ∑ a, U i a * U j a = matrixGram D i j) ∧
      (∀ i ≤ n, ∀ j ≤ n, ∑ a, U i a * (x a * U j a) = matrixMoment d n D i j) ∧
      ∀ y : Fin (n+1) → ℝ, (∀ i ≤ n, ∑ a, U i a * y a = 0) → ∀ a, y a = 0 := by
  let G : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of fun i j => matrixGram D i j
  let H : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of fun i j => matrixMoment d n D i j
  have gp : G.PosDef := by
    have p := CompactRule.positive (fun i : Fin (n+1) => 1 / D i) (fun _ => 0) 0
      (fun i => one_div_pos.mpr (pos i)) le_rfl (by simp)
    convert p using 1
    ext i j
    simp [G,matrixGram,Fin.ext_iff]
  have hh : H.IsHermitian := by
    ext i j
    simp only [H,conjTranspose_apply,of_apply,matrixMoment,star_trivial,and_comm]
    ring
  obtain ⟨B,x,gB,hB,inj⟩ := CompactRule.simultaneous G H gp hh
  let U (i : ℕ) (a : Fin (n+1)) := if h : i ≤ n then B a ⟨i,by omega⟩ else 0
  have eq (i) (hi : i ≤ n) (a) : U i a = B a ⟨i,by omega⟩ := dif_pos hi
  refine ⟨U,x,?_,?_,?_⟩
  · intro i hi j hj
    simpa only [eq i hi,eq j hj,Matrix.mul_apply,conjTranspose_apply,star_trivial,G,of_apply]
      using congrFun (congrFun gB ⟨i,by omega⟩) ⟨j,by omega⟩
  · intro i hi j hj
    rw [mul_assoc] at hB
    simpa only [eq i hi,eq j hj,diagonal_apply,ite_mul,zero_mul,sum_ite_eq,mem_univ,
      if_true,mul_apply,conjTranspose_apply,star_trivial,H,of_apply]
      using congrFun (congrFun hB ⟨i,by omega⟩) ⟨j,by omega⟩
  · intro y hy
    refine inj y (fun i => ?_)
    simpa only [eq i.val (by omega)] using hy i (by omega)

lemma spectral (d n : ℕ) (hd : 2 ≤ d) (hn : 1 ≤ n) (D : ℕ → ℝ)
    (h0 : D 0 = 1) (pos : ∀ i, 0 < D i)
    (bal : ∀ i, D i * up d i = D (i+1) * (1 - up d (i+1))) :
    ∃ w z : Fin (n+1) → ℝ, (∀ a, 0 ≤ w a) ∧
      (∀ a, spherical_zonal_term d (n+1) (z a) = spherical_zonal_term d n (z a)) ∧
      ∀ i j : ℕ, i ≤ n → j ≤ n → (∑ a, w a *
        (spherical_zonal_term d i (z a) * spherical_zonal_term d j (z a))) =
        if i=j then 1 / D i else 0 := by
  obtain ⟨U,x,g,h,inj⟩ := matrixColumns d n D pos
  have step (j : ℕ) (hj : j ≤ n) (a : Fin (n+1)) :
      x a * U j a = up d j * U (if j = n then n else j+1) a +
        (1 - up d j) * U (j-1) a := by
    let y (b : Fin (n+1)) := x b * U j b - up d j * U (if j = n then n else j+1) b -
      (1 - up d j) * U (j-1) b
    have eq (i : ℕ) (hi : i ≤ n) : ∑ b, U i b * y b = 0 := by
      simp only [y,mul_sub,sum_sub_distrib,mul_left_comm (U i _) (up d j),
        mul_left_comm (U i _) (1-up d j),← mul_sum]
      rw [h i hi j hj,g i hi _ (by split <;> omega),g i hi (j-1) (by omega),
        matrixRec pos bal i j hi]
      ring
    have z := inj y eq a
    unfold y at z
    linear_combination z
  have repr (j : ℕ) : j ≤ n → ∀ a, U j a = U 0 a * spherical_zonal_term d j (x a) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj a
      cases j with
      | zero => simp [(spherical_zonal_term_one d 0 hd).2]
      | succ j =>
        have t := step j (by omega) a
        rw [if_neg (by omega : j ≠ n),ih j (by omega) (by omega),
          ih (j-1) (by omega) (by omega)] at t
        apply mul_left_cancel₀ (ups d j hd).1.ne'
        linear_combination U 0 a * mulZ d j hd (x a) - t
  have nz (a : Fin (n+1)) : U 0 a ≠ 0 := by
    intro ua
    let y (b : Fin (n+1)) : ℝ := if a = b then 1 else 0
    have eq (i : ℕ) (hi : i ≤ n) : ∑ b, U i b * y b = 0 := by
      simp [y,mul_ite,repr i hi,ua]
    have t := inj y eq a
    simp [y] at t
  refine ⟨fun a => (U 0 a)^2,x,fun a => sq_nonneg _,?_,?_⟩
  · intro a
    have t := step n le_rfl a
    rw [if_pos rfl,repr n le_rfl,repr (n-1) (by omega)] at t
    apply mul_left_cancel₀ (mul_ne_zero (ups d n hd).1.ne' (nz a))
    linear_combination t - U 0 a * mulZ d n hd (x a)
  intro i j hi hj
  change _ = matrixGram D i j
  rw [← g i hi j hj]
  apply sum_congr rfl
  intro a _
  rw [repr i hi,repr j hj]
  ring

end
end EndpointHarvest

open Finset ZonalShift DesignEndpoint
namespace EndpointHarvest
set_option maxHeartbeats 1300000

lemma nodeBound (d n : ℕ) (hd : 2 ≤ d) (z : ℝ)
    (hz : spherical_zonal_term d (n+1) z = spherical_zonal_term d n z) :
    |z| ≤ 1 := by
  let f := fun i => |spherical_zonal_term d i z|
  obtain ⟨i,hi,mx⟩ := exists_max_image (range (n+1)) f ⟨0,by simp⟩
  have ii : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have pos : 0 < f i := lt_of_lt_of_le (by simp [f,(spherical_zonal_term_one d 0 hd).2])
    (mx 0 (by simp))
  have l : f (i-1) ≤ f i := mx _ (mem_range.mpr (by omega))
  have r : f (i+1) ≤ f i := by
    rcases ii.eq_or_lt with h|h
    · subst i; simp [f,hz]
    · exact mx _ (mem_range.mpr (by omega))
  have u := ups d i hd
  apply le_of_mul_le_mul_right _ pos
  calc
    _ = |z*spherical_zonal_term d i z| := (abs_mul _ _).symm
    _ ≤ up d i * f (i+1) + (1-up d i)*f (i-1) := by
      rw [mulZ d i hd]
      exact (abs_add_le _ _).trans (by
        rw [abs_mul,abs_mul,abs_of_nonneg u.1.le,abs_of_nonneg (sub_nonneg.mpr u.2)])
    _ ≤ up d i * f i + (1-up d i)*f i := add_le_add (mul_le_mul_of_nonneg_left r u.1.le)
        (mul_le_mul_of_nonneg_left l (sub_nonneg.mpr u.2))
    _ = _ := by ring

lemma telescope (d : ℕ) (hd : 2 ≤ d) (D : ℕ → ℝ)
    (bal : ∀ i, D i * up d i = D (i+1) * (1 - up d (i+1))) (z : ℝ) (n : ℕ) :
    (z-1) * (∑ i ∈ range (n+1), D i * spherical_zonal_term d i z) =
      D n * up d n * (spherical_zonal_term d (n+1) z - spherical_zonal_term d n z) := by
  induction n with
  | zero =>
    rw [sum_range_one]
    have h := mulZ d 0 hd z
    simp only [up,if_pos,sub_self,zero_mul,add_zero,one_mul] at h ⊢
    linear_combination D 0 * h
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, bal n]
    have h := mulZ d (n+1) hd z
    rw [Nat.add_sub_cancel] at h
    linear_combination D (n+1) * h

lemma assemble (d n : ℕ) (hd : 2 ≤ d) (hn : 1 ≤ n) (D : ℕ → ℝ)
    (h0 : D 0 = 1) (bal : ∀ i, D i * up d i = D (i+1) * (1 - up d (i+1)))
    (mass : (∑ i ∈ range (n+1),D i) = (spherical_design_fisher_number d (2*n) : ℝ))
    (w z : Fin (n+1) → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hz : ∀ a, spherical_zonal_term d (n+1) (z a) = spherical_zonal_term d n (z a))
    (orth : ∀ i j : ℕ, i ≤ n → j ≤ n → (∑ a, w a * (spherical_zonal_term d i (z a) *
      spherical_zonal_term d j (z a))) = if i=j then 1 / D i else 0) :
    ∃ (u v : Fin (n+1) → ℝ) (b : Fin (n+1)),
      (∑ a, u a) = 1 ∧
      (∀ a, 0 ≤ u a ∧ |v a| ≤ 1) ∧
      v b = 1 ∧ u b * spherical_design_fisher_number d (2*n) = 1 ∧
      (∀ a, spherical_zonal_term d (n+1) (v a) = spherical_zonal_term d n (v a)) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 2*n → (∑ a, u a*spherical_zonal_term d k (v a)) = 0 := by
  classical
  have z0 := (spherical_zonal_term_one d 0 hd).2
  have one : ∑ a, w a = 1 := by simpa [z0,h0] using orth 0 0 (by omega) (by omega)
  have van : ∀ k i : ℕ, i < k → k+i ≤ 2*n → pair d univ w z k i = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i ik ki
      by_cases kn : k ≤ n
      · exact (orth k i kn (by omega)).trans (if_neg (by omega))
      by_cases eq : k=n+1
      · subst k
        exact
          (show pair d univ w z (n+1) i=0 by
            unfold pair; simp_rw [hz]; rw [orth n i le_rfl (by omega), if_neg (by omega)])
      have e := exchange d hd univ w z (k-1) i
      rw [Nat.sub_add_cancel (by omega),ih (k-1-1) (by omega) i (by omega) (by omega),
        ih (k-1) (by omega) (i+1) (by omega) (by omega),
        ih (k-1) (by omega) (i-1) (by omega) (by omega)] at e
      simp only [mul_zero,add_zero] at e
      exact (mul_eq_zero.mp e).resolve_left (ups d (k-1) hd).1.ne'
  have mom (k : ℕ) (kl : 1 ≤ k) (ku : k ≤ 2*n) :
      (∑ a, w a * spherical_zonal_term d k (z a)) = 0 := by
    simpa [pair,z0] using van k 0 kl (by omega)
  let K (x : ℝ) := ∑ i ∈ range (n+1), D i * spherical_zonal_term d i x
  have avg : ∑ a, w a * K (z a) = 1 := by
    simp only [K,mul_sum]
    rw [sum_comm, sum_range_succ']
    have t (i : ℕ) (hi : i ∈ range n) :
        ∑ a, w a * (D (i+1)*spherical_zonal_term d (i+1) (z a))=0 := by
      rw [← mul_zero (D (i+1)),← mom (i+1) (by omega) (by have := mem_range.mp hi; omega),mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [sum_eq_zero t]
    simp [one,z0,h0]
  let T := univ.filter (fun a => z a=1)
  have edge : (∑ a ∈ T, w a) * spherical_design_fisher_number d (2*n) = 1 := by
    rw [sum_mul]
    refine Eq.trans ?_ avg
    unfold T
    rw [sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases e : z a = 1
    · have k : K 1 = (spherical_design_fisher_number d (2*n):ℝ) := by
        simpa [K, fun i => (spherical_zonal_term_one d i hd).1] using mass
      rw [if_pos e,e,k]
    · have key := telescope d hd D bal (z a) n
      rw [hz a,sub_self,mul_zero] at key
      have kz : K (z a) = 0 := (mul_eq_zero.mp key).resolve_left (sub_ne_zero.mpr e)
      rw [if_neg e,kz,mul_zero]
  obtain ⟨b,hb⟩ : T.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty,zero_mul] at edge
    exact zero_ne_one edge
  have zb := (mem_filter.mp hb).2
  let u (a : Fin (n+1)) := (if a = b then ∑ j ∈ T, w j else 0) +
    (if z a = 1 then 0 else w a)
  have push (F : ℝ → ℝ) : ∑ a, u a * F (z a) = ∑ a, w a * F (z a) := by
    simp only [u, add_mul, sum_add_distrib,ite_mul,zero_mul]
    rw [sum_ite_eq' univ b, if_pos (mem_univ b),zb,sum_mul]
    unfold T
    rw [sum_filter,← sum_add_distrib]
    exact sum_congr rfl fun a _ => by by_cases h : z a = 1 <;> simp [h]
  refine ⟨u,z,b,?_,?_,zb,?_,hz,fun k kl ku => (push (spherical_zonal_term d k)).trans (mom k kl ku)⟩
  · simpa [one] using push (fun _ => 1)
  · intro a
    refine ⟨?_,nodeBound d n hd (z a) (hz a)⟩
    unfold u
    split_ifs <;> exact add_nonneg (by first | exact le_rfl | exact sum_nonneg fun j _ => hw j)
      (by first | exact le_rfl | exact hw a)
  · simpa [u,zb] using edge

end EndpointHarvest

open Finset in
theorem op4040_endpoint_rule (d n : ℕ) (hd : 2 ≤ d) (hn : 1 ≤ n) :
    ∃ (w z : Fin (n+1) → ℝ) (b : Fin (n+1)),
      (∑ a, w a) = 1 ∧
      (∀ a, 0 ≤ w a ∧ |z a| ≤ 1) ∧
      z b = 1 ∧ w b * spherical_design_fisher_number d (2*n) = 1 ∧
      (∀ a, spherical_zonal_term d (n+1) (z a) = spherical_zonal_term d n (z a)) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 2*n → (∑ a, w a*spherical_zonal_term d k (z a)) = 0 := by
  obtain ⟨D,h0,pos,bal,mass⟩ := EndpointHarvest.masses d hd
  obtain ⟨w,z,hw,hz,orth⟩ := EndpointHarvest.spectral d n hd hn D h0 pos bal
  exact EndpointHarvest.assemble d n hd hn D h0 bal (mass n hn) w z hw hz orth
