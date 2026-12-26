import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchSharpLower
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchRotationTests
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchSymmetry
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchRule
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchNeighbors
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.AllocationDist
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1PairLottery

/-!
# ordinal_ef1_diagonal_tradeoff

Topic: fair_division   Node: 3bb6d477280d

Provenance: helper lemma. OP-4471, IN-2772. Helper for op_4471_simultaneous_recourse_tradeoff. Uses the switch counts and simultaneous endpoint tests from OP-4259, following the technique note of 2026-12-24.

For m at least four and any fixed common-ranking rule, there is one natural L between one and m such that every feasible cost r at any positive edit budget h satisfies min(m,m/L+hL) ≤ 500r.
-/

open Finset
set_option maxHeartbeats 1200000

namespace OrdinalEF1Diagonal
open OrdinalEF1CutPath
variable {m k L h : ℕ} {p : Law m} {r : ℝ}

lemma restrict (u : Rule p h r) (kh : k ≤ h) : Rule p k r := by
  refine ⟨u.1, ?_⟩
  rintro π σ ⟨D, sz, inc⟩
  exact u.2 π σ ⟨D, sz.trans kh, inc⟩

lemma unit_cost (hm : 4 ≤ m) (hh : 1 ≤ h) (u : Rule p h r) : 1 ≤ 2*r := by
  let x : Fin m := ⟨0,by omega⟩
  let y : Fin m := ⟨1,by omega⟩
  have z : same p 0 1 = 0 := split_zero u 0 (by omega)
  have charge (t : ℕ) (lo : 1 ≤ t) (hi : t < m) : same p 0 t ≤ r := by
    let w : Fin m := ⟨t,hi⟩
    obtain ⟨σ, near, move, _, fix⟩ := ordinal_ef1_batch_forward_rotations
      (h:=h) {y} (fun _ => w) (by simpa) (by simp [y,w,lo]) (by simp)
    have cy := move y (mem_singleton_self y)
    have cx := fix x (by simp [x,y])
    have b := BatchComparisons.charge p u σ near (fun _ : Unit => x) (fun _ => y)
      (fun _ _ ne => (ne (Subsingleton.elim _ _)).elim)
    have form (i j : Fin m) : (∑ a, p a * BatchComparisons.test i j a) =
        same p i.val j.val := by simp [same,readBit,BatchComparisons.test]
    simp only [Fintype.sum_unique,cx,cy,form,x,y,w,z,zero_sub,abs_neg] at b
    exact (le_abs_self _).trans b
  have c : same p 2 3 = 0 := split_zero u 1 (by omega)
  have e := (abs_le.mp (triangle u 0 2 3)).1
  linarith [charge 2 (by omega) (by omega),charge 3 (by omega) (by omega)]

lemma strip_pay (hl : 1 ≤ L) {a : ℝ} (ha : a ≤ 1) :
    (L:ℝ) ≤ localPay (10*L) a L := by
  have l : (1:ℝ) ≤ L := by exact_mod_cast hl
  have den : 0 < 10*(L:ℝ) - (2*L+1) := by linarith
  have b : ((2*(L:ℝ)+1)*a)/(10*L-(2*L+1)) ≤ 1/2 := by
    rw [div_le_iff₀ den]
    nlinarith
  unfold localPay
  push_cast
  nlinarith

lemma strips (hm : 4 ≤ m) (hl : 1 ≤ L) (hk : h ≤ k) (u : Rule p h r)
    (v : Rule p 1 (k:ℝ)) (room : 2*(4*k*(10*L)) ≤ m) :
    2*(h:ℝ)*L ≤ r := by
  classical
  let a := fun i : Fin (4*k) => mass p (10*L) (i.val*(10*L))
  have pos (i) : 0 ≤ a i := sub_nonneg.mpr (monoF v (Nat.le_add_right _ _))
  have tot : (∑ i, a i) ≤ k := total_mass v (by decide) room (by omega)
  let S := univ.filter (fun i => a i ≤ 1)
  let T := univ.filter (fun i => ¬ a i ≤ 1)
  have num : T.card ≤ k := by
    have high : (T.card:ℝ) ≤ ∑ i ∈ T, a i := by
      simpa using (sum_le_sum (s:=T) (f:=fun _ => (1:ℝ)) (g:=a)
        (fun i hi => le_of_not_ge (mem_filter.mp hi).2))
    have tot' := high.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ T)
      (fun i _ _ => pos i)).trans tot)
    exact_mod_cast tot'
  have eq : S.card + T.card = 4*k := by
    simp only [S,T,card_filter_add_card_filter_not,card_univ,Fintype.card_fin]
  obtain ⟨E,sub,size⟩ := exists_subset_card_eq (show 2*h ≤ S.card by omega)
  have b := batch u room (fun _ => L) (fun _ => by omega) E size
  refine le_trans ?_ ((le_add_of_nonneg_right (sum_nonneg fun i _ => pos i)).trans b)
  have paid := sum_le_sum (s:=E) (f:=fun _ => (L:ℝ)) (g:=fun i => localPay (10*L) (a i) L)
    (fun i hi => strip_pay hl (mem_filter.mp (sub hi)).2)
  simpa only [sum_const,nsmul_eq_mul,size,Nat.cast_mul,Nat.cast_ofNat,a] using paid

lemma ceil_rule (hh : 1 ≤ h) (u : Rule p h r) : Rule p 1 (⌈r⌉₊:ℝ) := by
  refine ⟨u.1, ?_⟩
  intro π σ near
  obtain ⟨γ,nn,row,col,cost⟩ := (restrict u hh).2 π σ near
  exact ⟨γ,nn,row,col,cost.trans (Nat.le_ceil r)⟩

lemma scale (p : Law m) (hm : 4 ≤ m) :
    ∃ L : ℕ, 1 ≤ L ∧ L ≤ m ∧ ∀ h : ℕ, 1 ≤ h → ∀ r : ℝ, Rule p h r →
      min (m : ℝ) ((m : ℝ)/L + (h : ℝ)*L) ≤ 500*r := by
  classical
  by_cases ex : ∃ k : ℕ, Rule p 1 (k:ℝ)
  · let k := Nat.find ex
    have v : Rule p 1 (k:ℝ) := Nat.find_spec ex
    have kp : 0 < k := by
      have e := unit_cost hm le_rfl v
      exact_mod_cast (show (0:ℝ) < k by linarith)
    let L := m/(80*k)
    have hi : m < 80*k*(L+1) := Nat.lt_mul_div_succ m (by positivity : 0 < 80*k)
    refine ⟨max 1 L,le_max_left _ _,max_le (by omega) (Nat.div_le_self _ _),?_⟩
    intro h hh r u
    have kr : k ≤ ⌈r⌉₊ := Nat.find_min' ex (ceil_rule hh u)
    have rc := unit_cost hm hh u
    have bound : (k:ℝ) ≤ 3*r := by
      have z : (k:ℝ) ≤ (⌈r⌉₊:ℝ) := by exact_mod_cast kr
      linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ r)]
    by_cases hl : 1 ≤ L
    · rw [max_eq_right hl]
      have room : 2*(4*k*(10*L)) ≤ m := by
        rw [show 2*(4*k*(10*L)) = 80*k*L by ring]
        exact Nat.mul_div_le _ _
      have len : m ≤ 160*k*L := by
        calc m ≤ 80*k*(L+1) := hi.le
             _ ≤ 80*k*(2*L) := Nat.mul_le_mul_left _ (by omega)
             _ = 160*k*L := by ring
      have len' : (m:ℝ) ≤ 160*k*L := by exact_mod_cast len
      by_cases kh : h ≤ k
      · have e := strips hm hl kh u v room
        have f : (m:ℝ) / L ≤ 160*k := (div_le_iff₀ (by positivity)).mpr len'
        exact (min_le_right _ _).trans (by linarith)
      have e := strips hm hl le_rfl (restrict u (by omega : k ≤ h)) v room
      exact (min_le_left _ _).trans (by linarith)
    have len : m < 80*k := by simpa [show L = 0 from Nat.eq_zero_of_not_pos hl] using hi
    have len' : (m:ℝ) < 80*k := by exact_mod_cast len
    exact (min_le_left _ _).trans (by linarith)
  exact ⟨1,le_rfl,by omega,fun h hh r u => (ex ⟨_,ceil_rule hh u⟩).elim⟩

end OrdinalEF1Diagonal

theorem ordinal_ef1_diagonal_tradeoff {m : ℕ} (hm : 4 ≤ m)
    (μ : Equiv.Perm (Fin m) → (Fin m → Fin 2) → ℝ) :
    ∃ L : ℕ, 1 ≤ L ∧ L ≤ m ∧ ∀ h : ℕ, 1 ≤ h → ∀ r : ℝ,
      ordinal_ef1_batch_rule h r μ →
      min (m : ℝ) ((m : ℝ)/L + (h : ℝ)*L) ≤ 500*r := by
  obtain ⟨L,lo,hi,bound⟩ := OrdinalEF1Diagonal.scale (NeutralPairs.avg μ 1) hm
  refine ⟨L,lo,hi,fun h hh r u => bound h hh r ?_⟩
  have e : (fun (π : Equiv.Perm (Fin m)) a => NeutralPairs.avg μ 1 (a ∘ π)) =
      NeutralPairs.avg μ := by
    funext π a
    exact (NeutralPairs.neutral μ π a).symm
  unfold OrdinalEF1CutPath.Rule
  rw [e]
  exact NeutralPairs.preserve u
