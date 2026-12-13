import AFTD.Prelude
import AFTD.Kb.Tcs.LuEdgeLiftSpaceBounds
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuCycleLengthBound
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.SimpleGraphCyclesStartingWithEdge
import AFTD.Kb.Tcs.LuEdgeCycleTransferCount
import AFTD.Kb.Tcs.LuEdgeCycleHalfWordCount
import AFTD.Kb.Tcs.LuTransferFixedBound
import AFTD.Kb.Tcs.LuTransferDet
import AFTD.Kb.Tcs.LuTransferAppend
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.LuCycleHalfTrace
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.V

/-!
# lu_edge_cycle_matching_halves

Topic: graphs   Node: 4f0ca9ae0836

Provenance: helper lemma. OP-3535. Counting extension of the transfer, polynomial divisor, character variance and shift methods used for OP-3475 in lu_girth_linear_coprime and its dependencies.

When n is even and k+5=2n for k at least two, the cycle count at any given first edge equals the cardinality of ordered pairs of nonzero-increment half words satisfying the fixed unequal-width return condition.
-/

set_option maxHeartbeats 2800000

namespace LUWide
open Polynomial Finset LUWalk LUEdge LURed Classical
variable {F : Type} [Field F] {k n m : ℕ} {u v : List F}
noncomputable section


def widthAt (n : ℕ) (t i : Fin 2) := if i=t then n-1 else n

def side (n : ℕ) (t : Fin 2) (w : List F) : Prop :=
  w.length=2*n ∧ (∀ x ∈ w, x ≠ 0) ∧
    ∀ i j, X^widthAt n t i ∣ (lu_transfer w-1) i j

theorem rev_matrix (w : List F) : lu_transfer w.reverse = (lu_transfer w).transpose := by
  induction w with
  | nil => simp [lu_transfer]
  | cons a w ih =>
    rw [List.reverse_cons,lu_transfer_append,ih]
    simp only [lu_transfer,Matrix.one_mul,Matrix.transpose_mul]
    congr 1
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [lu_transfer]

theorem diag (hn : 2 ∣ n) {w : List F} {t : Fin 2} (h : side n t w) (i : Fin 2) :
    X^n ∣ (lu_transfer w-1) i i := by
  rw [X_pow_dvd_iff]
  intro j hj
  by_cases h1 : j < widthAt n t i
  · exact X_pow_dvd_iff.mp (h.2.2 i i) j h1
  have hw := h.1
  have h2 : n-1 ≤ widthAt n t i := by unfold widthAt;split <;> omega
  have g := (parity w j).1 (by omega)
  rw [Matrix.sub_apply,Matrix.one_apply_eq,coeff_sub,coeff_one,if_neg (by omega),sub_zero]
  fin_cases i
  · exact g.1
  · exact g.2

theorem side_rev (hn : 2 ∣ n) {s t : Fin 2} (hst : s ≠ t) {w : List F}
    (h : side n s w) : side n t w.reverse := by
  refine ⟨by simp [h.1],fun x hx => h.2.1 x (List.mem_reverse.mp hx),?_⟩
  intro i j
  rw [rev_matrix,show (lu_transfer w).transpose-1=(lu_transfer w-1).transpose by simp,
    Matrix.transpose_apply]
  by_cases he : j=i
  · subst j
    exact (pow_dvd_pow X (by unfold widthAt;split <;> omega : widthAt n t i ≤ n)).trans (diag hn h i)
  have eq : widthAt n t i = widthAt n s j := by
    fin_cases i <;> fin_cases j <;> fin_cases t <;> fin_cases s <;> simp_all [widthAt]
  rw [eq]
  exact h.2.2 _ _

theorem orient (hn : 2 ∣ n) (i : Fin 2) :
    Nat.card {w : List F // side n i w} = Nat.card {w : List F // side n 0 w} := by
  by_cases h : i=0
  · rw [h]
  exact Nat.card_congr {
    toFun := fun w => ⟨w.val.reverse,side_rev hn h w.property⟩
    invFun := fun w => ⟨w.val.reverse,side_rev hn (Ne.symm h) w.property⟩
    left_inv := fun _ => Subtype.ext (List.reverse_reverse _)
    right_inv := fun _ => Subtype.ext (List.reverse_reverse _) }

theorem cycle_side (hk : 2 ≤ k) (hkn : k+5=2*n) (hn : 2 ∣ n)
    {x y : V F k} (a : (lazebnik_ustimenko_lambda_graph F k).Adj x y) :
    simple_graph_cycles_starting_with_edge (lazebnik_ustimenko_lambda_graph F k) x y (2*n) =
      Nat.card {w : List F // side n 0 w} := by
  have ws : wlen x y 0 + wlen x y 1 = k+4 := width_sum (flip a.symm) k
  have hw (i) : n-1 ≤ wlen x y i ∧ wlen x y i ≤ n := by
    unfold wlen
    split <;> unfold width <;> split <;> omega
  let t : Fin 2 := if wlen x y 0=n then 1 else 0
  have he : wlen x y=widthAt n t := by
    have h0 := hw 0
    have h1 := hw 1
    funext i
    fin_cases i <;> unfold widthAt t <;> split <;> simp <;> omega
  rw [lu_edge_cycle_transfer_count hk (Or.inr hkn) a,←orient hn t]
  change Nat.card {w : List F // Return x y n w} = _
  unfold Return side
  rw [he]

def Twin (n : ℕ) (w : List F × List F) :=
  w.1.length=n ∧ w.2.length=n ∧ side n 0 (w.1++w.2)

theorem split_word (F : Type) [Field F] (n : ℕ) :
    Nat.card {w : List F // side n 0 w} = Nat.card {w : List F × List F // Twin n w} := by
  exact Nat.card_congr {
    toFun := fun w => ⟨(w.val.take n,w.val.drop n),
      by rw [List.length_take,w.property.1];omega,by rw [List.length_drop,w.property.1];omega,
      by rw [List.take_append_drop];exact w.property⟩
    invFun := fun w => ⟨w.val.1++w.val.2,w.property.2.2⟩
    left_inv := fun w => Subtype.ext (List.take_append_drop n w.val)
    right_inv := by
      rintro ⟨⟨u,v⟩,hl,hv,_⟩
      apply Subtype.ext
      change ((u++v).take n,(u++v).drop n) = (u,v)
      rw [←hl,List.take_left,List.drop_left] }


def Match (n : ℕ) (u v : List F) :=
  lu_transfer v 0 0 - lu_transfer u 1 1 = C v.prod*X^n ∧
  lu_transfer u 0 0 - lu_transfer v 1 1 = C u.prod*X^n ∧
  lu_transfer v 1 0 = -lu_transfer u 1 0 ∧
  X^(n-1) ∣ lu_transfer v 0 1 + lu_transfer u 0 1

theorem even_det (hn : 2 ∣ n) (hu : u.length=n) : (lu_transfer u).det=1 := by
  rw [lu_transfer_det,hu,(even_iff_two_dvd.mpr hn).neg_one_pow]

theorem edge_match (hn : 2 ∣ n) (hn' : 0 < n) (h : Twin n (u,v)) : Match n u v := by
  obtain ⟨(hu : u.length=n),(hv : v.length=n),ht⟩ := h
  have hu' : u ≠ [] := by intro e; simp [e] at hu; omega
  have hv' : v ≠ [] := by intro e; simp [e] at hv; omega
  let U := lu_transfer u
  let V := lu_transfer v
  have hh (i j) : X^(if i=j then n else widthAt n 0 i) ∣ (V-U.adjugate) i j := by
    let r := if i=j then n else widthAt n 0 i
    have he : X^r ∣ (V*U-1) i j := by
      change X^r ∣ (lu_transfer v*lu_transfer u-1) i j
      rw [←lu_transfer_append]
      unfold r
      split
      next e => subst j;exact diag hn ht i
      next => exact ht.2.2 i j
    have hr : X^r ∣ ((V*U-1)*U.adjugate) i j := by
      rw [Matrix.mul_apply,Fin.sum_univ_two]
      have h0 (k : Fin 2) : X^widthAt n 0 i ∣ (V*U-1) i k := by
        dsimp [V,U]
        rw [←lu_transfer_append]
        exact ht.2.2 _ _
      have coeff (k : Fin 2) : X^r ∣ (V*U-1) i k * U.adjugate k j := by
        by_cases ek : k=j
        · subst k;exact dvd_mul_of_dvd_left he _
        by_cases ei : i=j
        · subst i
          have hx : X ∣ U.adjugate k j := by
            have hp := (parity u 0).2 (by omega)
            fin_cases k <;> fin_cases j <;> simp_all [U,Matrix.adjugate_fin_two,X_dvd_iff]
          have hle : r ≤ widthAt n 0 j + 1 := by dsimp [r,widthAt];split_ifs <;> omega
          apply (pow_dvd_pow X hle).trans
          rw [pow_succ]
          exact mul_dvd_mul (h0 k) hx
        · dsimp [r];rw [if_neg ei];exact dvd_mul_of_dvd_left (h0 k) _
      exact dvd_add (coeff 0) (coeff 1)
    have hd : U.det=1 := even_det hn hu
    rwa [sub_mul,one_mul,Matrix.mul_assoc,Matrix.mul_adjugate,hd,one_smul,Matrix.mul_one] at hr
  obtain ⟨ua,uu,ub,uc,_⟩ := LUWalk.top u
  obtain ⟨va,vv,vb,vc,_⟩ := LUWalk.top v
  rw [hu] at ua uu ub uc
  rw [hv] at va vv vb vc
  have h0 : X^n ∣ lu_transfer v 0 0 - lu_transfer u 1 1 := by
    simpa [V,U,Matrix.adjugate_fin_two] using hh 0 0
  have h1 : X^n ∣ lu_transfer u 0 0 - lu_transfer v 1 1 := by
    apply dvd_sub_comm.mp
    simpa [V,U,Matrix.adjugate_fin_two] using hh 1 1
  have h2 : X^n ∣ lu_transfer v 1 0 + lu_transfer u 1 0 := by
    simpa [V,U,Matrix.adjugate_fin_two,widthAt] using hh 1 0
  refine ⟨?_,?_,?_,?_⟩
  · simpa [va,LUFrac.small11 u hu' n (by omega)] using
      LUFrac.exact_high _ h0 (by intro j hj;simp [vv j hj,LUFrac.small11 u hu' j (by omega)])
  · simpa [ua,LUFrac.small11 v hv' n (by omega)] using
      LUFrac.exact_high _ h1 (by intro j hj;simp [uu j hj,LUFrac.small11 v hv' j (by omega)])
  · apply eq_neg_of_add_eq_zero_left
    simpa [vc n le_rfl,uc n le_rfl] using
      LUFrac.exact_high _ h2 (by intro j hj;simp [vc j hj.le,uc j hj.le])
  · simpa [V,U,Matrix.adjugate_fin_two,widthAt] using hh 0 1

theorem match_twin (hn : 2 ∣ n) (hu : u.length=n) (hv : v.length=n)
    (hu' : ∀ x ∈ u, x ≠ 0) (hv' : ∀ x ∈ v, x ≠ 0) (h : Match n u v) : Twin n (u,v) := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  let U := lu_transfer u
  let V := lu_transfer v
  have hh (i j) : X^widthAt n 0 i ∣ (V-U.adjugate) i j := by
    fin_cases i <;> fin_cases j <;> simp [V,U,Matrix.adjugate_fin_two,widthAt]
    · rw [h1]
      exact (pow_dvd_pow X (Nat.sub_le n 1)).trans (dvd_mul_left _ _)
    · exact h4
    · simp [h3]
    · apply dvd_sub_comm.mp
      rw [h2];exact dvd_mul_left _ _
  refine ⟨hu,hv,by simp [hu,hv,two_mul],List.forall_mem_append.mpr ⟨hu',hv'⟩,?_⟩
  intro i j
  have he : X^widthAt n 0 i ∣ ((V-U.adjugate)*U) i j := by
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_left (hh _ _) _) (dvd_mul_of_dvd_left (hh _ _) _)
  have hd : U.det=1 := even_det hn hu
  rw [sub_mul,Matrix.adjugate_mul,hd,one_smul] at he
  rw [lu_transfer_append]
  exact he


end
end LUWide

theorem lu_edge_cycle_matching_halves {F : Type} [Field F] {k n : ℕ}
    (hk : 2 ≤ k) (hkn : k+5=2*n) (hn : 2 ∣ n)
    {x y : LUWalk.V F k} (a : (lazebnik_ustimenko_lambda_graph F k).Adj x y) :
    simple_graph_cycles_starting_with_edge (lazebnik_ustimenko_lambda_graph F k) x y (2*n) =
      Nat.card {w : List F × List F // LUWide.Twin n w} := by
  rw [LUWide.cycle_side hk hkn hn a,LUWide.split_word]
