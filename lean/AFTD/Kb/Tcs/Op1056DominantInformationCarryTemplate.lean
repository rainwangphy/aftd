import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056ProductLeTwoPowDeficits
import AFTD.Kb.Tcs.Op1056UnitLocatorSystematicTemplate
import AFTD.Kb.Tcs.Op1056MixedRadixSystematicTemplate
import AFTD.Kb.Tcs.Op1056BoundedOuterDigitTemplate
import AFTD.Kb.Tcs.Op1056CarryCompressionPreservesSeparation

/-!
# op1056_dominant_information_carry_template

Topic: combinatorics   Node: c3eeb49f8cc0

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Conjecture 5.6 and Section 5.2. Choose a low prime between one quarter and one half of S, combine a normalized interpolation check and a bounded high-digit code, then carry the change of checksum modulus into later checks.

Let j positive information alphabets all fit within d, and write S for the total deficit after removing the distinguished digit l. If S is at least 4(j+s+1) and the alphabet at l is at least 256S, there are s later systematic checks with fewer than j total agreements, counting the information and the checksum given by digit sum modulo d. At zero-based later check k the label is at most 2 raised to k times the sum of every information deficit and d-1.
-/

set_option maxHeartbeats 1000000 in
private theorem tag_capacity_16 (k : ℕ) (hk : 6 ≤ k) : (k+2)*16 ≤ 2^k*2 := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    have E : 16 ≤ 2^k*2 := by omega
    omega

theorem op1056_dominant_information_carry_template (j s d : ℕ) (a : Fin j → ℕ) (l : Fin j)
    (pos : ∀ i,0 < a i) (first : ∀ i,a i ≤ d)
    (length : 4*(j+s+1) ≤ ∑ i∈Finset.univ.erase l,(a i-1))
    (large : 256*(∑ i∈Finset.univ.erase l,(a i-1)) ≤ a l) :
    ∃ g : Fin s → ((i : Fin j) → Fin (a i)) → ℕ,
      (∀ k x,g k x < 2^k.val*((∑ i,(a i-1))+(d-1))+1) ∧ ∀ x y,x≠y →
      (Finset.univ.filter (fun i => x i=y i)).card + (Finset.univ.filter (fun k => g k x=g k y)).card +
      (if (∑ i,(x i).val)%d=(∑ i,(y i).val)%d then 1 else 0) < j := by
  classical
  let I := Finset.univ.erase l
  let S := ∑ i∈I,(a i-1)
  change 4*(j+s+1) ≤ S at length
  change 256*S ≤ a l at large
  obtain ⟨p,prime,above,upper⟩ := Nat.exists_prime_lt_and_le_two_mul (S/4) (by omega)
  have pp := prime.pos
  have tally : 2*p ≤ S := by omega
  let b (i : Fin j) := (a i-1)/p+1
  let H := b l
  have size (i : Fin j) : a i ≤ p*b i := by
    have h := Nat.mod_add_div (a i-1) p
    have rem := Nat.mod_lt (a i-1) pp
    dsimp [b]; rw [Nat.mul_add,Nat.mul_one]; omega
  have Hbig : 512 ≤ H := by
    by_contra! less
    have bad := Nat.mul_le_mul_left p (show H ≤ 511 by omega)
    have use := size l
    change a l ≤ p*H at use
    omega
  have weight : (∑ i∈I,(b i-1)) ≤ 4 := by
    have v : p*(∑ i∈I,(b i-1)) ≤ S := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      simpa [b,Nat.mul_comm] using Nat.div_mul_le_self (a i-1) p
    by_contra! h
    have high := Nat.mul_le_mul_left p (show 5 ≤ ∑ i∈I,(b i-1) from h)
    omega
  have prod : (∏ i∈I,b i) ≤ 16 := by
    have a := op1056_product_le_two_pow_deficits I b (by simp [b])
    exact a.trans (Nat.pow_le_pow_right (by decide : 0 < 2) weight)
  have cop (k : ℕ) (pos : 1 ≤ k) (lt : k < j+s+1) : Nat.Coprime k p := by
    apply Nat.Coprime.symm
    apply prime.coprime_iff_not_dvd.mpr
    intro h
    have := Nat.le_of_dvd pos h
    omega
  obtain ⟨low,ll,ls⟩ := op1056_unit_locator_systematic_template j s p
    (by have := l.isLt; omega) prime.two_le cop (fun _ => p) (fun _ => le_rfl)
  obtain ⟨high,hh,hs⟩ := op1056_bounded_outer_digit_template j s H l b Hbig le_rfl prod weight
  let B (k : Fin s) := if k.val<6 then H else 16*H
  obtain ⟨f,hf,sep⟩ := op1056_mixed_radix_systematic_template j s p H pp a b size (fun _ => p) B low high ll hh ls hs
  have dp : 0 < d := (pos l).trans_le (first l)
  have carry := op1056_carry_compression_preserves_separation d (p*H) dp a first f sep
  let m := p*H
  let D := (∑ i,(a i-1))+(d-1)
  have fit : 2*m ≤ D := by
    have split : S+(a l-1)=∑ i,(a i-1) := Finset.sum_erase_add _ (fun k => a k-1) (Finset.mem_univ l)
    have div := Nat.div_mul_le_self (a l-1) p
    rw [Nat.mul_comm] at div
    have hi := first l; have := pos l
    dsimp [m,H,b,D]; rw [Nat.mul_add,Nat.mul_one]; omega
  let tag (k : Fin s) (x : (i : Fin j) → Fin (a i)) := ((∑ i,(x i).val)/d)%(k.val+2)
  let g (k : Fin s) (x : (i : Fin j) → Fin (a i)) := f k x+(p*B k)*tag k x
  have lim (k : Fin s) : (k.val+2)*(p*B k) ≤ 2^k.val*D := by
    have g := Nat.mul_le_mul_left (2^k.val) fit
    by_cases early : k.val<6
    · have h : k.val+2 ≤ 2^k.val*2 := by
        have z := (k.val+1).lt_two_pow_self
        rw [pow_succ] at z; omega
      have z := Nat.mul_le_mul_right m h
      change (k.val+2)*(p*(if k.val<6 then H else 16*H)) ≤ _
      rw [if_pos early]
      change (k.val+2)*m ≤ _
      rw [Nat.mul_assoc] at z; exact z.trans g
    · have z := Nat.mul_le_mul_right m (tag_capacity_16 k.val (by omega))
      dsimp [B]; rw [if_neg early]
      calc _ = ((k.val+2)*16)*m := by dsimp [m]; ring
           _ ≤ _ := z.trans (by simpa [Nat.mul_assoc] using g)
  refine ⟨g,?_,?_⟩
  · intro k x
    have tval : tag k x < k.val+2 := Nat.mod_lt _ (by omega)
    have M := Nat.mul_le_mul_left (p*B k) (show tag k x+1≤k.val+2 from tval)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (p*B k) (k.val+2)] at M
    have cap := lim k; have h := hf k x
    dsimp only [g]; change _ < 2^k.val*D+1; omega
  · intro x y ne
    have eq (k : Fin s) : g k x=g k y ↔ f k x=f k y ∧ tag k x=tag k y := by
      constructor
      · intro h
        have z := congrArg (fun w : ℕ => w%(p*B k)) h
        have fEq : f k x=f k y := by
          simpa [g,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf k x),Nat.mod_eq_of_lt (hf k y)] using z
        refine ⟨fEq,?_⟩
        change f k x+(p*B k)*tag k x=f k y+(p*B k)*tag k y at h
        rw [fEq] at h
        exact Nat.eq_of_mul_eq_mul_left (by have := hf k x; omega) (Nat.add_left_cancel h)
      · rintro ⟨h,z⟩; simp only [g,h,z]
    simpa only [eq,tag] using carry x y ne
