import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicInternalBlockSlope
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# stern_diatomic_internal_block_balance

Topic: elementary_number_theory   Node: 06aabbb92e39

Provenance: original. Related work: OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. The paper proves unshifted nonvanishing and gives numerical tests of dyadic shifts. This is a distribution estimate for the remaining half-grid factor.

Let a be any residue modulo 128. Let k,t,r,s be natural numbers with s < 2^r. For every natural i, add the three natural numbers sternDiatomic i, sternDiatomic (i+1), sternDiatomic (i+2) and divide the sum by 2 in ℕ. Cast this natural quotient to ZMod 128 to obtain b(i). Write H(h,n) for the determinant in ZMod 128 of the n by n matrix with (i,j) entry b(i+j+h), indexed from zero. For a natural z put n=8(z+1) and R(z)=H(4,n−2) times Ring.inverse of H(0,n) in ZMod 128, with inverse zero for nonunits. For a residue c take the cardinality of the finite set of j in Finset.range (2048^t) for which R((k·2048^t+j)·2^r+s)=c. Cast each cardinality to ℤ. The absolute value of the cardinality for c=a minus the cardinality for c=a+64 is at most 2046^t in ℤ.
-/

namespace DiatomicSlot.Count
open Finset
set_option maxHeartbeats 1000000
set_option maxRecDepth 2000

lemma blocks (m n : ℕ) (g : ℕ → ℤ) :
    ∑ i ∈ range (m*n), g i = ∑ d ∈ range m, ∑ j ∈ range n, g (d*n+j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

lemma cancelDigits (g : ℕ → ℤ) (L : ℤ) (h : ∀ i, |g i| ≤ L)
    (e : g 588 = -g 524) : |∑ i ∈ range 2048, g i| ≤ 2046*L := by
  have ha : 524 ∈ range 2048 := mem_range.mpr (by decide)
  have hb : 588 ∈ (range 2048).erase 524 :=
    mem_erase.mpr ⟨by decide,mem_range.mpr (by decide)⟩
  let s := ((range 2048).erase 524).erase 588
  have hc : s.card=2046 := by
    rw [show s = _ from rfl,card_erase_of_mem hb,card_erase_of_mem ha,card_range]
  have he : ∑ i ∈ range 2048, g i = ∑ i ∈ s, g i := by
    rw [← add_sum_erase _ g ha,← add_sum_erase _ g hb,e,← add_assoc,add_neg_cancel,zero_add]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => h i)).trans ?_)
  rw [sum_const,hc,nsmul_eq_mul,Nat.cast_ofNat]

lemma signed (f : ℕ → ℤ) (hf : ∀ n, |f n| ≤ 1)
    (hswap : ∀ k r s : ℕ, s < 2^r →
      f ((2048*k+588)*2^r+s) = -f ((2048*k+524)*2^r+s))
    (k t r s : ℕ) (hs : s < 2^r) :
    |∑ j ∈ range (2048^t), f ((k*2048^t+j)*2^r+s)| ≤ (2046:ℤ)^t := by
  induction t generalizing k with
  | zero => simpa only [pow_zero,mul_one,sum_range_one,add_zero] using hf (k*2^r+s)
  | succ t ih =>
    let g (d : ℕ) := ∑ j ∈ range (2048^t), f (((2048*k+d)*2048^t+j)*2^r+s)
    have e : ∑ j ∈ range (2048^(t+1)), f ((k*2048^(t+1)+j)*2^r+s) = ∑ d ∈ range 2048, g d := by
      rw [pow_succ',blocks]
      refine sum_congr rfl (fun d _ => sum_congr rfl (fun j _ => ?_))
      congr 1
      ring
    rw [e,pow_succ']
    refine cancelDigits g _ (fun d => ih (2048*k+d)) ?_
    unfold g
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    have p : 2^(11*t+r) = 2048^t*2^r := by rw [pow_add,pow_mul];rfl
    have hjs : j*2^r+s<2^(11*t+r) := by
      rw [p]
      have hm := Nat.mul_le_mul_right (2^r) (show j+1≤2048^t from mem_range.mp hj)
      rw [Nat.succ_mul] at hm
      omega
    have a:=hswap k _ _ hjs
    rw [p] at a
    simpa only [add_mul,mul_assoc,add_assoc] using a

def diff (a x : ZMod 128) : ℤ :=
  (if x=a then 1 else 0) - (if x=a+64 then 1 else 0)

lemma diffBound (a x : ZMod 128) : |diff a x| ≤ 1 := by
  unfold diff
  split_ifs <;> norm_num

lemma diffSwap (a x y : ZMod 128) (h : x-y = 64) : diff a x = -diff a y := by
  have t : (64 : ZMod 128)+64=0 := by decide
  have v : x=y+64 := (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  have e : x=a ↔ y=a+64 := by
    rw [v]
    constructor
    · intro q
      rw [← q,add_assoc,t,add_zero]
    · intro q
      rw [q,add_assoc,t,add_zero]
  have u : x=a+64 ↔ y=a := by rw [v,add_left_inj]
  simp only [diff,e,u,neg_sub]

theorem balance (R : ℕ → ZMod 128)
    (hswap : ∀ k r s : ℕ, s < 2^r →
      R ((2048*k+588)*2^r+s)-R ((2048*k+524)*2^r+s)=64)
    (a : ZMod 128) (k t r s : ℕ) (hs : s < 2^r) :
    |(((range (2048^t)).filter (fun j => R ((k*2048^t+j)*2^r+s)=a)).card : ℤ) -
      (((range (2048^t)).filter (fun j => R ((k*2048^t+j)*2^r+s)=a+64)).card : ℤ)| ≤
        (2046:ℤ)^t := by
  have h:=signed (fun n => diff a (R n)) (fun n => diffBound _ _)
    (fun i u v h => diffSwap a _ _ (hswap i u v h)) k t r s hs
  simpa only [diff,sum_sub_distrib,sum_boole] using h

end DiatomicSlot.Count

theorem stern_diatomic_internal_block_balance (a : ZMod 128) (k t r s : ℕ) (hs : s < 2^r) :
    let b := fun j : ℕ => (((sternDiatomic j+sternDiatomic (j+1)+sternDiatomic (j+2))/2 : ℕ) : ZMod 128)
    let H := fun h n : ℕ => (Matrix.of (fun i j : Fin n => b (i.val+j.val+h))).det
    let R := fun z : ℕ =>
      let n := 8*(z+1)
      H 4 (n-2)*Ring.inverse (H 0 n)
    |(((Finset.range (2048^t)).filter (fun j => R ((k*2048^t+j)*2^r+s)=a)).card : ℤ) -
      (((Finset.range (2048^t)).filter (fun j => R ((k*2048^t+j)*2^r+s)=a+64)).card : ℤ)| ≤
        (2046:ℤ)^t := by
  let b := fun j : ℕ => (((sternDiatomic j+sternDiatomic (j+1)+sternDiatomic (j+2))/2 : ℕ) : ZMod 128)
  let H := fun h n : ℕ => (Matrix.of (fun i j : Fin n => b (i.val+j.val+h))).det
  let R := fun z : ℕ =>
    let n := 8*(z+1)
    H 4 (n-2)*Ring.inverse (H 0 n)
  exact DiatomicSlot.Count.balance R stern_diatomic_internal_block_slope a k t r s hs
