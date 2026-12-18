import AFTD.Prelude
import AFTD.Kb.Tcs.LuGirthTwoThirds
import AFTD.Kb.Tcs.LuPowerSplitPair
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.LuMonomialInflation
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuTransfer

/-!
# lu_extension_girth_sqrt

Topic: graphs   Node: 24e973e09297

Provenance: original. Related work: OP-3475, Conjecture 1 of arXiv:2612.15984. Compare arXiv:2209.01896 Theorem 2 and (36) for dyadic lifting. Experiments 66022 and 66030. Uses lu_power_split_pair, lu_parity_split_iff and the polynomial division of lu_girth_shift_count.

For a finite field of odd characteristic p with more than p elements, k≥2 and a positive integer R such that k+4≤R², the girth is between k+4 and k+4+9pR. Thus over nonprime fields the additive error at fixed p is at most of order the square root of k.
-/

theorem lu_extension_girth_sqrt (F : Type) [Field F] [Fintype F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (hp : p ≠ 2) (hq : p < Fintype.card F)
    (k R : ℕ) (hk : 2 ≤ k) (hr : 0 < R) (hx : k+4 ≤ R^2) :
    k+4 ≤ (lazebnik_ustimenko_lambda_graph F k).girth ∧
      (lazebnik_ustimenko_lambda_graph F k).girth ≤ k+4 + 9*p*R := by
  classical
  have pp : Nat.Prime p := Fact.out
  have h2 : (2:F)≠0 := LUInflate.odd_char (p:=p) hp
  let s := (Finset.range p).image (fun j : ℕ => (j:F))
  have h : s.card < (Finset.univ : Finset F).card :=
    lt_of_le_of_lt Finset.card_image_le (by simpa using hq)
  obtain ⟨t,_,ht⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  have ht' (j : ℕ) : t ≠ (j:F) := by
    intro e
    exact ht (Finset.mem_image.mpr ⟨j%p,Finset.mem_range.mpr (Nat.mod_lt _ pp.pos),
      (CharP.cast_eq_mod F p j).symm.trans e.symm⟩)
  obtain ⟨j,l,h⟩ := LUInflate.nextPower hr pp
  let a := (k+3)/(8*(p^j-1))
  obtain ⟨P,_,g⟩ := lu_power_split_pair a t (fun i _ => ht' i) (a+1) (Nat.succ_pos _)
    (Nat.succ_le_succ (Nat.lt_two_pow_self (n:=a)).le)
  have e := LUInflate.path_good (h:=a) (P:=P) h2 g
  have v : LUInflate.Path F 0 := ⟨[1],1,rfl,by simp,one_ne_zero,by simp [lu_transfer]⟩
  have low : k+4 ≤ 8*(p^j-1)*(a+1)*(0+1) := by
    rw [zero_add,mul_one]
    exact Nat.lt_mul_div_succ (k+3) (by omega)
  obtain ⟨below,above⟩ := LUInflate.realize_walk F p hk e v low
  refine ⟨below,above.trans ?_⟩
  have z : a*(8*(p^j-1)) ≤ k+3 := Nat.div_mul_le_self _ _
  have small : 8*a ≤ R := by
    apply (mul_le_mul_iff_left₀ hr).mp
    nlinarith [Nat.mul_le_mul_left a (show R ≤ p^j-1 by omega)]
  have m : 8*p^j*(a+1)=a*(8*(p^j-1))+8*a+8*p^j := by
    nth_rw 1 3 [←Nat.sub_add_cancel (by omega : 1≤p^j)];ring
  rw [zero_add,mul_one,m]
  nlinarith [Nat.le_mul_of_pos_left R pp.pos]
