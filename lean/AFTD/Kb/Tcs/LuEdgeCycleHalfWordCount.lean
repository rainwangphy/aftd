import AFTD.Prelude
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuCycleLengthBound
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.SimpleGraphCyclesStartingWithEdge
import AFTD.Kb.Tcs.LuEdgeCycleTransferCount
import AFTD.Kb.Tcs.LuCycleHalfTrace
import AFTD.Kb.Tcs.LuTraceGirth
import AFTD.Kb.Tcs.LuTransferDet
import AFTD.Kb.Tcs.LuTransferAppend
import AFTD.Kb.Tcs.LuTransferFixedBound
import AFTD.Kb.Tcs.LuSignedTraceGirth
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.G

/-!
# lu_edge_cycle_half_word_count

Topic: graphs   Node: 9fffcaf9968e

Provenance: helper lemma. OP-3535. Transfer method as in lu_cycle_half_trace and lu_trace_girth for OP-3475, applied to counting at a specified edge.

For any field F in Type 0, k at least two and 2n equal to k+4 or k+5, with k+4=2n or n odd, the fixed-edge 2n-cycle count equals the cardinality of lists u of n nonzero field elements admitting a nonzero d such that the first diagonal entry of the transfer plus d times the second is the product of u times X^n.
-/

set_option maxHeartbeats 1600000

namespace LUEdge
open Polynomial LUWalk SimpleGraph SimpleGraph.Walk
variable {F : Type} [Field F] {k n : ℕ}

def Full (n : ℕ) (l : List F) : Prop := l.length = 2*n ∧ (∀ a ∈ l, a ≠ 0) ∧
  ∀ i j, X^n ∣ (lu_transfer l - 1) i j

theorem parity (l : List F) (j : ℕ) :
    (j%2 ≠ l.length%2 → (lu_transfer l 0 0).coeff j = 0 ∧ (lu_transfer l 1 1).coeff j = 0) ∧
    (j%2 = l.length%2 → (lu_transfer l 0 1).coeff j = 0 ∧ (lu_transfer l 1 0).coeff j = 0) := by
  induction l generalizing j with
  | nil => simp [lu_transfer,coeff_one]; omega
  | cons a l ih =>
    simp only [lu_transfer, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero,
      List.length_cons, coeff_add, ← mul_assoc]
    constructor
    · intro h
      have H := (ih j).2 (by omega)
      rw [H.1,H.2]
      cases j with
      | zero => simp
      | succ j =>
        rw [coeff_mul_X,coeff_mul_C,((ih j).1 (by omega)).1]
        simp
    · intro h
      have H := (ih j).1 (by omega)
      rw [H.1,H.2]
      cases j with
      | zero => simp
      | succ j =>
        rw [coeff_mul_X,coeff_mul_C,((ih j).2 (by omega)).2]
        simp

theorem return_full (hk : 2 ≤ k) (hkn : k+4=2*n ∨ k+5=2*n)
    (hb : k+4=2*n ∨ Odd n) {x y : V F k}
    (a : (lazebnik_ustimenko_lambda_graph F k).Adj x y) (l : List F) :
    Return x y n l ↔ Full n l := by
  have hw (i) : n-1 ≤ wlen x y i ∧ wlen x y i ≤ n ∧ (wlen x y i < n → Odd n) := by
    rw [wlen]
    split <;> unfold width <;> split <;> rw [Nat.odd_iff] <;>
      rw [Nat.odd_iff] at hb <;> omega
  have ws : wlen x y 0 + wlen x y 1 = k+4 := width_sum (flip a.symm) k
  constructor
  · rintro ⟨hl,hz,h⟩
    let M := lu_transfer l
    have off (i j : Fin 2) (hij : i ≠ j) : X^n ∣ (M-1) i j := by
      rw [X_pow_dvd_iff]
      intro r hr
      by_cases he : r < wlen x y i
      · exact X_pow_dvd_iff.mp (h i j) r he
      have ho := (hw i).2.2 (by omega)
      rw [Nat.odd_iff] at ho
      have hp := (parity l r).2 (by have := (hw i).1;omega)
      rw [Matrix.sub_apply,Matrix.one_apply_ne hij,sub_zero]
      fin_cases i <;> fin_cases j <;> first | exact hp.1 | exact hp.2 | contradiction
    have dt : M.det = 1 := by
      rw [show M=lu_transfer l from rfl,lu_transfer_det,hl,pow_mul,neg_sq]; simp
    have dd : X^n ∣ (M-1).det := by
      rw [Matrix.det_fin_two]
      have h2 : n ≤ wlen x y 0 + wlen x y 1 := by omega
      refine dvd_sub (dvd_trans (pow_dvd_pow X h2) ?_) (dvd_mul_of_dvd_left (off 0 1 (by decide)) _)
      rw [pow_add]
      exact mul_dvd_mul (h 0 0) (h 1 1)
    have tr : X^n ∣ ((M-1) 0 0 + (M-1) 1 1) := by
      rw [show (M-1) 0 0 + (M-1) 1 1 = -(M-1).det by
            rw [Matrix.det_fin_two] at dt ⊢
            simp [Matrix.sub_apply];linear_combination dt]
      exact dvd_neg.mpr dd
    have diag : X^n ∣ (M-1) 0 0 ∧ X^n ∣ (M-1) 1 1 := by
      by_cases g : n ≤ wlen x y 0
      · have D : X^n ∣ (M-1) 0 0 := dvd_trans (pow_dvd_pow _ g) (h 0 0)
        exact ⟨D,(dvd_add_right D).mp tr⟩
      · have D : X^n ∣ (M-1) 1 1 := dvd_trans (pow_dvd_pow _ (by omega : n ≤ wlen x y 1)) (h 1 1)
        exact ⟨(dvd_add_left D).mp tr,D⟩
    refine ⟨hl,hz,?_⟩
    intro i j
    fin_cases i <;> fin_cases j
    · exact diag.1
    · exact off 0 1 (by decide)
    · exact off 1 0 (by decide)
    · exact diag.2
  · rintro ⟨hl,hz,h⟩
    exact ⟨hl,hz,fun i j => dvd_trans (pow_dvd_pow X (hw i).2.1) (h i j)⟩


theorem transfer_inj (u v : List F) (len : u.length = v.length)
    (hz : ∀ a ∈ u, a ≠ 0) (hm : lu_transfer u = lu_transfer v) : u=v := by
  induction u generalizing v with
  | nil => exact (List.length_eq_zero_iff.mp len.symm).symm
  | cons a u ih =>
    cases v with
    | nil => simp at len
    | cons b v =>
      have n := len
      simp only [List.length_cons,Nat.succ.injEq] at len
      have H : (a::u).prod = (b::v).prod := by
        rw [← (top (a::u)).1,← (top (b::v)).1,n,hm]
      have E : lu_transfer u 0 0 = lu_transfer v 0 0 := by
        have k := congrArg (fun M : Matrix (Fin 2) (Fin 2) F[X] => M 0 1) hm
        simpa [lu_transfer,Matrix.mul_apply,Fin.sum_univ_two] using k
      have P : u.prod = v.prod := by rw [← (top u).1,← (top v).1,E,len]
      simp only [List.prod_cons,←P] at H
      have h : ∀ a ∈ u, a ≠ 0 := (List.forall_mem_cons.mp hz).2
      have ab := mul_right_cancel₀ (List.prod_ne_zero (fun e => h _ e rfl)) H
      subst b
      suffices lu_transfer u = lu_transfer v from congrArg (List.cons a) (ih v len h this)
      let A : Matrix (Fin 2) (Fin 2) F[X] := !![C a*X,1;1,0]
      have hu : IsUnit A := by
        rw [Matrix.isUnit_iff_isUnit_det]
        simp [A,Matrix.det_fin_two]
      exact hu.mul_right_cancel hm

theorem nz11 (w : List F) (hn : 2 ≤ w.length) (hz : ∀ a ∈ w, a ≠ 0) :
    lu_transfer w 1 1 ≠ 0 := by
  cases w with
  | nil => simp at hn
  | cons a l =>
    have h : l ≠ [] := by rintro rfl; simp at hn
    obtain ⟨w,b,e⟩ : ∃ w : List F, ∃ b : F, l = w++[b] :=
      ⟨l.dropLast,l.getLast h,(List.dropLast_append_getLast h).symm⟩
    subst l
    have P : w.prod ≠ 0 := List.prod_ne_zero fun e => hz _ (by simp [e]) rfl
    have T : lu_transfer w 0 0 ≠ 0 := by
      intro h
      apply P
      rw [←(top w).1,h,coeff_zero]
    rw [lu_transfer,lu_transfer_append]
    simpa [lu_transfer,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] using T

theorem half_unique (u v w : List F) (hn : 2 ≤ n) (hv : v.length = n) (hw : w.length = n)
    (hz : ∀ a ∈ v, a ≠ 0) (h1 : Full n (u++v)) (h2 : Full n (u++w)) : v=w := by
  have H1 := h1.2.2
  have H2 := h2.2.2
  simp only [lu_transfer_append] at H1 H2
  let A := lu_transfer v - lu_transfer w
  let U := lu_transfer u
  have dvd (i j) : X^n ∣ A i j := by
    have H (i j) : X^n ∣ (A*U) i j := by
      dsimp [A,U]
      rw [sub_mul,← sub_sub_sub_cancel_right (lu_transfer v * lu_transfer u)
        (lu_transfer w * lu_transfer u) 1,Matrix.sub_apply]
      exact dvd_sub (H1 i j) (H2 i j)
    have he : X^n ∣ (A*U*U.adjugate) i j := by
      rw [Matrix.mul_apply,Fin.sum_univ_two]
      exact dvd_add (dvd_mul_of_dvd_left (H _ _) _) (dvd_mul_of_dvd_left (H _ _) _)
    rw [Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one,
      Matrix.smul_apply,smul_eq_mul] at he
    have hunit : IsUnit U.det := by rw [show U=lu_transfer u from rfl,lu_transfer_det]; exact (isUnit_one.neg).pow _
    exact hunit.dvd_mul_left.mp he
  have small (i j) (h : ∀ l : List F, l.length = n → ∀ r, n ≤ r → (lu_transfer l i j).coeff r = 0) :
      lu_transfer v i j = lu_transfer w i j := by
    ext r
    by_cases hr : r < n
    · have E := X_pow_dvd_iff.mp (dvd i j) r hr
      rwa [show A = lu_transfer v - lu_transfer w from rfl, Matrix.sub_apply,coeff_sub,sub_eq_zero] at E
    · rw [h v hv r (by omega), h w hw r (by omega)]
  have e1 := small 0 1 (fun l hl r hr => (top l).2.2.1 r (by omega))
  have e2 := small 1 0 (fun l hl r hr => (top l).2.2.2.1 r (by omega))
  have e3 := small 1 1 (fun l hl r hr => LUFrac.small11 l (by rintro rfl;simp at hl;omega) r (by omega))
  have ed : (lu_transfer v).det = (lu_transfer w).det := by rw [lu_transfer_det,lu_transfer_det,hv,hw]
  rw [Matrix.det_fin_two,Matrix.det_fin_two,←e1,←e2,←e3,sub_left_inj] at ed
  have e0 := mul_right_cancel₀ (nz11 v (by omega) hz) ed
  apply transfer_inj _ _ (hv.trans hw.symm) hz
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j
  · exact e0
  · exact e1
  · exact e2
  · exact e3


def Pure (n : ℕ) (u : List F) : Prop := u.length = n ∧ (∀ a ∈ u, a ≠ 0) ∧
  ∃ d : F, d ≠ 0 ∧ lu_transfer u 0 0 + C d * lu_transfer u 1 1 = C u.prod * X^n

theorem pure_of_full (u v : List F) (hn : 0 < n) (len : u.length = n) (h : Full n (u++v)) :
    Pure n u := by
  obtain ⟨hl,hz,hc⟩ := h
  rw [List.length_append] at hl
  rw [List.forall_mem_append] at hz
  simp only [lu_transfer_append] at hc
  exact ⟨len,hz.1,LUFrac.half_trace u v len (by omega) hn hz.1 hz.2 hc⟩

theorem full_of_pure (u : List F) (hn : 0 < n) (h : Pure n u) :
    ∃ v : List F, Full n (u++v) := by
  obtain ⟨hl,hz,d,hd,ht⟩ := h
  have ht' : X ^ u.length ∣ lu_transfer u 0 0 + C d * lu_transfer u 1 1 :=
    hl.symm ▸ (show X ^ n ∣ lu_transfer u 0 0 + C d * lu_transfer u 1 1 by
      rw [ht]; exact dvd_mul_left _ _)
  suffices ∃ v : List F, v.length = u.length ∧ (∀ a ∈ v, a ≠ 0) ∧
      ∀ i j, X^u.length ∣ (lu_transfer (v++u) - 1) i j by
    obtain ⟨v,hv,hv0,he⟩ := this
    refine ⟨v,⟨by simp [hv,hl,two_mul],List.forall_mem_append.mpr ⟨hz,hv0⟩,?_⟩⟩
    rw [← hl]
    simp only [lu_transfer_append] at he ⊢
    apply cancel_row _ (lu_transfer v) (fun _ => u.length)
    · rw [lu_transfer_det,coeff_zero_eq_eval_zero,eval_pow];simp
    intro i j
    rw [Matrix.mul_assoc,show lu_transfer v * (lu_transfer u * lu_transfer v)-lu_transfer v =
         lu_transfer v * (lu_transfer u * lu_transfer v - 1) by rw [mul_sub,mul_one]]
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_right (he _ _) _) (dvd_mul_of_dvd_right (he _ _) _)
  rcases Nat.even_or_odd u.length with he|ho
  · obtain ⟨h0,h1⟩ := LUJac.zero_diag u he
    have e := X_pow_dvd_iff.mp ht' 0 (by omega)
    rw [coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_C,h0,h1,mul_one] at e
    have hd' : d = -1 := by linear_combination e
    rw [hd',map_neg,map_one,neg_one_mul,← sub_eq_add_neg] at ht'
    refine ⟨u.map Neg.neg,by simp,?_,?_⟩
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact neg_ne_zero.mpr (hz b hb)
    intro i j
    rw [signed_square,Matrix.smul_apply,Matrix.smul_apply]
    apply dvd_mul_of_dvd_right
    apply dvd_mul_of_dvd_left
    simpa [Matrix.trace_fin_two,twist,Matrix.mul_apply,Fin.sum_univ_two,sub_eq_add_neg] using ht'
  · obtain ⟨v,hv,hv0,eq⟩ := LUCurve.odd_twist u d hd hz ho
    let M := lu_transfer u * LUCurve.D d
    have he : M.det = -C d := by
      rw [show M = _ from rfl,Matrix.det_mul,lu_transfer_det,ho.neg_one_pow]
      simp [LUCurve.D,Matrix.det_fin_two]
    have htr : X ^ u.length ∣ M.trace := by
      simpa [M,LUCurve.D,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,mul_comm] using ht'
    have hm : C d • (lu_transfer (v++u) - 1) = M.trace • M := by
      rw [lu_transfer_append,smul_sub,← Matrix.mul_smul,eq,← Matrix.mul_assoc,
        ← Matrix.mul_assoc,Matrix.mul_assoc (lu_transfer u * _)]
      change M * M - _ = _
      rw [cayley,he,neg_smul,sub_neg_eq_add,add_sub_cancel_right]
    refine ⟨v,hv,hv0,?_⟩
    intro i j
    rw [← ((isUnit_iff_ne_zero.mpr hd).map (C : F →+* F[X])).dvd_mul_left]
    change X^u.length ∣ (C d • (lu_transfer (v++u)-1)) i j
    rw [hm,Matrix.smul_apply,smul_eq_mul]
    exact dvd_mul_of_dvd_left htr _


theorem count_pure (hn : 2 ≤ n) :
    Nat.card {l : List F // Full n l} = Nat.card {u : List F // Pure n u} := by
  let T : {l : List F // Full n l} → {u : List F // Pure n u} :=
    fun l => ⟨l.val.take n,pure_of_full _ (l.val.drop n) (by omega) (by
      rw [List.length_take,l.property.1];omega) (by rw [List.take_append_drop];exact l.property)⟩
  suffices Function.Bijective T from Nat.card_congr (Equiv.ofBijective _ this)
  constructor
  · intro l m e
    have take : l.val.take n = m.val.take n := congrArg Subtype.val e
    have drop : l.val.drop n = m.val.drop n := by
      apply half_unique (l.val.take n) _ _ hn (by rw [List.length_drop,l.property.1];omega)
        (by rw [List.length_drop,m.property.1];omega)
      · exact fun a h => l.property.2.1 a (List.mem_of_mem_drop h)
      · rw [List.take_append_drop]; exact l.property
      · rw [take,List.take_append_drop];exact m.property
    apply Subtype.ext
    exact (List.take_append_drop n l.val).symm.trans
      ((congrArg₂ List.append take drop).trans (List.take_append_drop n m.val))
  · intro u
    obtain ⟨v,hv⟩ := full_of_pure u.val (by omega) u.property
    refine ⟨⟨u.val++v,hv⟩,Subtype.ext ?_⟩
    change (u.val++v).take n = u.val
    generalize hu : u.val = l
    have hl : l.length=n := hu ▸ u.property.1
    rw [←hl,List.take_left]

end LUEdge

theorem lu_edge_cycle_half_word_count {F : Type} [Field F] {k n : ℕ} (hk : 2 ≤ k)
    (hkn : k+4=2*n ∨ k+5=2*n) (hb : k+4=2*n ∨ Odd n)
    {x y : LUWalk.V F k} (a : (lazebnik_ustimenko_lambda_graph F k).Adj x y) :
    simple_graph_cycles_starting_with_edge (lazebnik_ustimenko_lambda_graph F k) x y (2*n) =
      Nat.card {u : List F // u.length = n ∧ (∀ b ∈ u, b ≠ 0) ∧
        ∃ d : F, d ≠ 0 ∧ lu_transfer u 0 0 + Polynomial.C d * lu_transfer u 1 1 =
          Polynomial.C u.prod * Polynomial.X^n} := by
  rw [LUEdge.count_return hk hkn a]
  exact Eq.trans (congrArg Nat.card (congrArg Subtype (funext fun l =>
    propext (LUEdge.return_full hk hkn hb a l)))) (LUEdge.count_pure (F:=F) (by omega : 2 ≤ n))
