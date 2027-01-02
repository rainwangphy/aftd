import AFTD.Prelude
import AFTD.Kb.Tcs.F3LineCountCompress
import AFTD.Kb.Tcs.F3FourHoleBenchmark
import AFTD.Kb.Tcs.F3InnerArithmetic
import AFTD.Kb.Tcs.F3ForcedSublevels
import AFTD.Kb.Tcs.F3MixedHoles
import AFTD.Kb.Tcs.F3MaximalChart
import AFTD.Kb.Tcs.F3Defect
import AFTD.Kb.Tcs.F3HyperplaneMomentBound
import AFTD.Kb.Tcs.F3LineCount
import AFTD.Kb.Tcs.F3DefectSum

/-!
# f3_inner_full

Topic: combinatorics   Node: 074de1e0593f

Provenance: helper lemma. OP-4931, first campaign. Follow-up to arXiv:2612.49715, Section 6 and the full dimension result for OP-4857. See the technique note 2027-01-01-op-4857-2 and experiment 102595.

Whenever 2y≤3^d, every set of 3^d+y points of maximum ordered zero-sum weight in ternary dimension d+1 contains a full hyperplane.
-/

set_option maxHeartbeats 1200000
open TriF Finset
namespace TriSmall

theorem diag (d y : ℕ) (hy : 2*y ≤ 3^d) :
    ∃ S : Finset (V (d+1)), S.card = 3^d+y ∧
      (3^d)^2+y+6*(y/2)*(y-y/2) ≤ wt S := by
  obtain ⟨B,b⟩ := take_size d (y/2) (by omega)
  obtain ⟨C,c⟩ := take_size d (y-y/2) (by omega)
  obtain ⟨S,s,w⟩ := stack B C
  refine ⟨S,by omega,?_⟩
  rw [w,wt_lines,wt_lines,b,c]
  omega

set_option maxHeartbeats 1000000 in
theorem tiny (q y a T : ℕ) (hq : q = 1 ∨ q = 3 ∨ q = 9)
    (hy : 2*y ≤ q) (ha : a < q)
    (low : q^2+y+6*(y/2)*(y-y/2) ≤ T)
    (mom : 2*(3*q)*T + 3*q*(q+y)^2 ≤ 3*a*(q+y)*(3*q-(q+y)) + 3*(q+y)^3)
    (hi : T + 3*a*(q-a) ≤ q^2+2*(q+y-a)^2) : False := by
  have yy : y ≤ 4 := by omega
  rcases hq with rfl|rfl|rfl <;> interval_cases y <;> norm_num at low mom hi <;>
    (try omega)
  all_goals interval_cases a <;> norm_num at mom hi <;> omega

theorem pay {d : ℕ} {S : Finset (V (d+1))} (A B C : Finset (V d))
    (sz : S.card = A.card + B.card + C.card)
    (eq : wt S = wt A + wt B + wt C + 6 * tr A B C)
    (ht : 3^d ≤ S.card) (ha : A.card < 3^d)
    (opt : ∀ R : Finset (V (d+1)), R.card = S.card → wt R ≤ wt S) :
    3*A.card ≤ 5*(B.card+C.card) := by
  obtain ⟨D,E,ds,dw⟩ := shrink B C (3^d-A.card) (by omega)
  obtain ⟨R,rs,rw'⟩ := stack D E
  have top := opt R (by omega)
  have tc := tr_le B C A
  rw [← tr_rot A B C] at tc
  have sq := by_compl A
  rw [mul_assoc 6] at dw
  by_contra! h
  have := Nat.mul_lt_mul_of_pos_right h (show 0 < 3^d-A.card by omega)
  omega

theorem coset {n q : ℕ} (S : Finset (V n)) (sq : S.card = q) (hq : 0 < q)
    (hw : wt S = q^2) :
    ∃ H : AddSubgroup (V n), ∃ a : V n, Nat.card H = q ∧ ∀ z ∈ H, z + a ∈ S := by
  subst q
  obtain ⟨a,ha⟩ := card_pos.mp hq
  have s := f3_defect_sum S
  rw [wt_lines,pow_two] at hw
  have hz : ∑ x ∈ S, f3_defect S x = 0 := by
    rw [add_assoc,add_comm (6 * f3_line_count S),hw] at s
    exact Nat.add_right_cancel (s.trans (Nat.zero_add _).symm)
  have close (x : V n) (hx : x ∈ S) (y : V n) (hy : y ∈ S) : -(x+y) ∈ S := by
    have h : f3_defect S x = 0 := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz x hx
    by_contra hh
    exact (ne_of_gt (card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hh⟩⟩)) h
  have tri : a+a+a = 0 := by funext i; exact zz3 _
  have c (x y : V n) (hx : x+a ∈ S) (hy : y+a ∈ S) : -(x+y)+a ∈ S := by
    rw [show -(x+y)+a = -(x+a+(y+a)) by rw [← sub_eq_zero]; convert tri using 1; abel]
    exact close _ hx _ hy
  have z : (0 : V n) + a ∈ S := by simpa using ha
  have neg (x : V n) (hx : x+a ∈ S) : -x+a ∈ S := by simpa using c x 0 hx z
  let H : AddSubgroup (V n) :=
    { carrier := {x | x+a ∈ S}
      zero_mem' := z
      neg_mem' := fun {x} hx => neg x hx
      add_mem' := fun {x y} hx hy => by simpa using neg (-(x+y)) (c x y hx hy) }
  let e : H ≃ ↥S :=
    { toFun := fun x => ⟨x.val + a,x.property⟩
      invFun := fun x => ⟨x.val - a,show x.val - a + a ∈ S by simp⟩
      left_inv := fun x => Subtype.ext (add_sub_cancel_right _ _)
      right_inv := fun x => Subtype.ext (sub_add_cancel _ _) }
  exact ⟨H,a,(Nat.card_congr e).trans (by simp),fun _ hx => hx⟩

end TriSmall

open TriF Finset

theorem f3_inner_full {d y : ℕ} (hy : 2*y ≤ 3^d) (S : Finset (V (d+1)))
    (hs : S.card = 3^d+y) (opt : ∀ R : Finset (V (d+1)), R.card = S.card → wt R ≤ wt S) :
    ∃ (v : V (d+1)) (i : ZMod 3), v ≠ 0 ∧ (fiber S v i).card = 3^d := by
  obtain ⟨v,i,A,B,C,hv,ha,sz,eq,mom,mx⟩ := f3_maximal_chart S
  refine ⟨v,i,hv,?_⟩
  rw [← ha]
  apply le_antisymm (card_cap A)
  by_contra! h
  have cost := TriSmall.pay A B C sz eq (by omega) h opt
  have side : B.card+C.card = 3^d+y-A.card := by omega
  rw [side] at cost
  rw [pow_succ,mul_comm (3^d) 3,hs] at mom
  let w := B.card*C.card - tr A B C
  let D := (B.card+C.card)^2*2 - (wt B + wt C + 6*B.card*C.card) + 6*w
  have slack : wt S + 3*A.card*(3^d-A.card) + D ≤ (3^d)^2 + 2*(3^d+y-A.card)^2 := by
    rw [← side]
    have hb := by_compl A
    have hw := wt_upper B C
    have ht := tr_le B C A
    rw [← tr_rot A B C] at ht
    dsimp [D,w]
    rw [mul_assoc 6] at hw
    rw [mul_assoc 6,mul_comm _ 2]
    omega
  by_cases hd : d < 3
  · have small : 3^d = 1 ∨ 3^d = 3 ∨ 3^d = 9 := by
      have aux : ∀ k : ℕ, k < 3 → 3^k = 1 ∨ 3^k = 3 ∨ 3^k = 9 := by
        intro k hk
        interval_cases k <;> decide
      exact aux d hd
    obtain ⟨R,rs,r⟩ := TriSmall.diag d y hy
    exact TriSmall.tiny _ _ _ _ small hy h (r.trans (opt R (rs.trans hs.symm))) mom (by omega)
  have hq : 27 ≤ 3^d := Nat.pow_le_pow_right (n:=3) (by decide) (show 3 ≤ d by omega)
  obtain ⟨R,rs,rb⟩ := balanced d S.card (by omega) (by rw [pow_succ]; omega)
  have bound := opt R rs
  rw [hs,Nat.add_sub_cancel_left] at rb
  have strong (lo : 3^d ≤ 4*y) : 40*(3^d)^2 + 99*y^2 ≤ 36*wt S + 24*3^d*y + 36 := by
    obtain ⟨E,es,e⟩ := f3_four_hole_benchmark (by omega) lo hy
    have := opt E (es.trans hs.symm)
    omega
  obtain ⟨holes,cut,rem⟩ := f3_inner_arithmetic _ _ _ _ hq hy h cost mom (by omega) strong D slack
  rw [← side] at cut rem
  obtain ⟨u,z,j,k,hu,hz,gt⟩ := f3_forced_sublevels (by omega) B C w cut rem
  exact gt.not_ge (f3_mixed_holes A B C mx u z hu hz j k holes)
