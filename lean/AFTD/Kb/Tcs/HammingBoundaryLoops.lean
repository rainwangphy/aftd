import AFTD.Prelude
import AFTD.Kb.Tcs.HammingLoopPrimePower
import AFTD.Kb.Tcs.HammingLoopDimensionExtension
import AFTD.Kb.Tcs.HammingProductCellLoop
import AFTD.Kb.Tcs.HammingGridPlanePath
import AFTD.Kb.Tcs.HammingGridLinePaths
import AFTD.Kb.Tcs.WengerCycleLengthLowerBound
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# hamming_boundary_loops

Topic: graphs   Node: 73999b171f30

Provenance: helper lemma. OP-4852, IN-4003. Extends the incidence model of arXiv:2612.38329, Proposition 2.3 and Corollary 3.9. For the Hamilton case compare arXiv:2406.00401v1 Question 7.2 and the revised paper on page 13. See state/campaigns/hamming_incidence_cycle_lengths/product.md, experiments 102246 and 102899, and the OP-4398 technique of fixing both ends of each cell.

For every finite alphabet of size q at least three and every k from four through q^q other than five, there is a cyclic sequence of k distinct words in dimension q whose successive steps use distinct coordinate lines.
-/

set_option maxHeartbeats 1500000
open Finset
theorem hamming_product_size (a p q k : ℕ) (ha : 2 ≤ a) (hp : 3 ≤ p)
    (hq : q = a*p) (lo : (2*q+1)*q^(q-2) < k) (hi : k ≤ q^q) :
    ∃ j ≤ (a-1)*p, p^p ≤ a^q * p^j ∧ a^q * p^j * max 6 p ≤ k ∧
      k ≤ a^q * p^j * p^p := by
  have qp : 2*p ≤ q := (Nat.mul_le_mul_right p ha).trans_eq hq.symm
  have qa : a*3 ≤ q := (Nat.mul_le_mul_left a hp).trans_eq hq.symm
  have pp : 0 < p := by omega
  have pq : p ≤ q := by omega
  have tq : max 6 p ≤ q := by omega
  have tp : max 6 p ≤ p^2 := max_le (by nlinarith) (by nlinarith)
  have low : q^(q-1) ≤ k := by
    calc
      q^(q-1) = q*q^(q-2) := by rw [← pow_succ',show q-2+1=q-1 by omega]
      _ ≤ (2*q+1)*q^(q-2) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ k := lo.le
  have base : a^q * max 6 p ≤ q^(q-1) := by
    have ap : a ≤ p^(q-3) :=
      (show a ≤ q-3 by omega).trans (Nat.lt_pow_self (by omega : 1 < p)).le
    calc
      a^q * max 6 p = a^(q-1)*(a*max 6 p) := by
        rw [← mul_assoc,← pow_succ,show q-1+1=q by omega]
      _ ≤ a^(q-1)*(p^(q-3)*p^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ap tp)
      _ = (a*p)^(q-1) := by rw [← pow_add,show q-3+2=q-1 by omega,mul_pow]
      _ = q^(q-1) := by rw [← hq]
  have small : p^p * (p * max 6 p) ≤ q^(q-1) := by
    calc
      p^p * (p * max 6 p) ≤ q^p * (q*q) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left pq p) (Nat.mul_le_mul pq tq)
      _ = q^(p+2) := by rw [pow_add,sq]
      _ ≤ q^(q-1) := Nat.pow_le_pow_right (by omega) (by omega)
  have cover : p * max 6 p ≤ p^p := by
    calc
      p * max 6 p ≤ p*p^2 := Nat.mul_le_mul_left _ tp
      _ = p^3 := (pow_succ' p 2).symm
      _ ≤ p^p := Nat.pow_le_pow_right pp hp
  let M (j : ℕ) := a^q * p^j
  have top : M ((a-1)*p) * p^p = q^q := by
    have shift : (a-1)*p+p = q := by rw [← add_one_mul,show a-1+1=a by omega,hq]
    unfold M
    rw [mul_assoc,← pow_add,shift,← mul_pow,← hq]
  have last : p^p ≤ M ((a-1)*p) ∧ k ≤ M ((a-1)*p) * p^p := by
    refine ⟨?_,hi.trans_eq top.symm⟩
    exact (Nat.pow_le_pow_right pp (Nat.le_mul_of_pos_left p (by omega : 0 < a-1))).trans
      (Nat.le_mul_of_pos_left _ (pow_pos (by omega : 0 < a) q))
  have ex : ∃ j, p^p ≤ M j ∧ k ≤ M j * p^p := ⟨_,last⟩
  let j := Nat.find ex
  have hj : p^p ≤ M j ∧ k ≤ M j * p^p := Nat.find_spec ex
  refine ⟨j,Nat.find_min' ex last,hj.1,?_,hj.2⟩
  change M j * max 6 p ≤ k
  by_cases hz : j = 0
  · simpa only [hz,M,pow_zero,mul_one] using base.trans low
  have prev : ¬ (p^p ≤ M (j-1) ∧ k ≤ M (j-1) * p^p) :=
    Nat.find_min ex (show j-1 < j by omega)
  have step : M j = M (j-1)*p := by
    unfold M
    rw [mul_assoc,← pow_succ,show j-1+1=j by omega]
  rw [step,mul_assoc]
  by_cases h : p^p ≤ M (j-1)
  · have lim : M (j-1) * p^p < k := lt_of_not_ge fun he => prev ⟨h,he⟩
    exact (Nat.mul_le_mul_left _ cover).trans lim.le
  exact (Nat.mul_le_mul_right _ (le_of_not_ge h)).trans (small.trans low)

theorem hamming_product_factor {q : ℕ} (hq : 3 ≤ q) (h : ¬ IsPrimePow q) :
    ∃ a p : ℕ, 2 ≤ a ∧ 3 ≤ p ∧ p.Prime ∧ q = a*p := by
  obtain ⟨p,hp,hn⟩ := ((Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega : 2 ≤ q)).mp h).exists_ne 2
  obtain ⟨hprime,⟨a,ha⟩,_⟩ := Nat.mem_primeFactors.mp hp
  refine ⟨a, p, ?_, by have := hprime.two_le; omega, hprime, ha.trans (mul_comm p a)⟩
  by_contra! hlt
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
  · rw [mul_zero] at ha
    omega
  · rw [mul_one] at ha
    exact h (ha.symm ▸ hprime.isPrimePow)

namespace HProd
lemma square : WGS.Loop (ZMod 2) 2 4 := by
  let X (i : ℕ) : WGS.Word 2 (ZMod 2) :=
    ![if i = 1 ∨ i = 2 then 1 else 0, if i = 2 ∨ i = 3 then 1 else 0]
  let t (i : ℕ) : Fin 2 := if i%2=0 then 0 else 1
  have inj : ∀ i j : Fin 4, X i = X j → i.val = j.val := by
    unfold X
    decide
  have step : ∀ i : Fin 4, WGS.same (X i) (X (i.val+1)) (t i) := by
    unfold WGS.same X t
    decide
  have lines : ∀ i j : Fin 4, t i = t j → WGS.same (X i) (X j) (t i) → i.val=j.val := by
    unfold WGS.same X t
    decide
  exact ⟨X,t,rfl,fun i hi j hj => inj ⟨i,hi⟩ ⟨j,hj⟩,
    fun i hi => step ⟨i,hi⟩,fun i hi j hj => lines ⟨i,hi⟩ ⟨j,hj⟩⟩

lemma short {q : ℕ} [NeZero q] (hq : 3 ≤ q) (k : ℕ) (lo : 4 ≤ k)
    (hi : k ≤ (2*q+1)*q^(q-2)) (hne : k ≠ 5) : WGS.Loop (ZMod q) q k := by
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  have hc := ZMod.card q
  have rich := hamming_grid_line_paths (F := ZMod q) (by omega) (q-3)
  rw [hc] at rich
  have pos := Nat.one_le_pow (q-3) q (by omega)
  have val : 7 ≤ (2*q+1)*q^(q-3) := by nlinarith
  have hi' : k ≤ Fintype.card (ZMod q) * ((2*q+1)*q^(q-3) - 1 + 1) := by
    rw [hc,Nat.sub_add_cancel (by omega),mul_comm q,mul_assoc,← pow_succ,
      show q-3+1 = q-2 by omega]
    exact hi
  have h := WGS.loop (by omega) (by omega) (by omega) rich k lo hi' hne
  rwa [show q-3+2+1=q by omega] at h

lemma loops (q : ℕ) (hq : 2 ≤ q) (k : ℕ) (lo : 4 ≤ k) (hi : k ≤ q^q) (hne : k ≠ 5) :
    WGS.Loop (ZMod q) q k := by
  induction q using Nat.strong_induction_on generalizing k with
  | h q ih =>
    rcases hq.eq_or_lt with e|hq
    · subst q
      have hk : k=4 := by norm_num at hi; omega
      subst k
      exact square
    let : NeZero q := ⟨by omega⟩
    have hc := ZMod.card q
    by_cases pp : IsPrimePow q
    · have h := hamming_loop_prime_power (ZMod q) (by omega) (by rwa [hc]) k lo (by rwa [hc]) hne
      rwa [hc] at h
    rcases le_or_gt k ((2*q+1)*q^(q-2)) with small|big
    · exact short hq k lo small hne
    obtain ⟨a,p,ha,hp,prime,mul⟩ := hamming_product_factor hq pp
    let : NeZero a := ⟨by omega⟩
    let : Fact p.Prime := ⟨prime⟩
    have lt : a < q := by nlinarith
    have above : 6 ≤ a^a ∨ a^a=4 := by
      rcases ha.eq_or_lt with e|h
      · subst a; decide
      have h' := (Nat.pow_le_pow_left (show 3 ≤ a by omega) 3).trans
        (Nat.pow_le_pow_right (by omega) (show 3 ≤ a by omega))
      omega
    have base := ih a lt ha (a^a) (by omega) le_rfl (by omega)
    obtain ⟨j,hj,mh,lk,uk⟩ := hamming_product_size a p q k ha hp mul big hi
    rw [mul] at mh lk uk
    have h := hamming_product_cell_loop ha hp base j hj k mh lk uk
    let e : Letter a p ≃ ZMod q := Fintype.equivOfCardEq (by simp [Letter,ZMod.card,mul])
    have out := hamming_loop_relabel e h
    rwa [← mul] at out
end HProd

theorem hamming_boundary_loops (F : Type*) [Fintype F] (hq : 3 ≤ Fintype.card F)
    (k : ℕ) (lo : 4 ≤ k) (hi : k ≤ Fintype.card F ^ Fintype.card F) (hne : k ≠ 5) :
    WGS.Loop F (Fintype.card F) k := by
  let : NeZero (Fintype.card F) := ⟨by omega⟩
  let e : ZMod (Fintype.card F) ≃ F := Fintype.equivOfCardEq (ZMod.card _)
  exact hamming_loop_relabel e (HProd.loops _ (by omega) k lo hi hne)
