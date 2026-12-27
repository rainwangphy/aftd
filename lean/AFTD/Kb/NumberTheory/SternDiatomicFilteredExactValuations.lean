import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicFilteredRayDistribution
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSixteenMultiplier
import AFTD.Kb.NumberTheory.SternDiatomicDoublePair
import AFTD.Kb.NumberTheory.SternDiatomicFilteredGrowingMultiplier
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.NumberTheory.SternDiatomicFilteredMixedDifferences
import AFTD.Kb.NumberTheory.SternDiatomicFilteredAutomatic
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerDifferences
import AFTD.Kb.NumberTheory.SternDiatomicFilteredGrowingSlope
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows

/-!
# stern_diatomic_filtered_exact_valuations

Topic: elementary_number_theory   Node: bc738b71bc04

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Distribution of the normalized gap determinant and its consequences for the dyadic half-grid.

For every natural t put n=704·16^((t+11)^2). Exactly one residue class of natural j modulo 2^(t+1) gives the value 2^(t+9) modulo 2^(t+10) for the determinant of the half-sum of three consecutive diatomic terms at shift four and order n·4^j−2.
-/

namespace DiatomicPack
open DiatomicBinary DiatomicState DiatomicBatch Matrix
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
def radix : ℕ := 2^32
def slot (x i : ℕ) := x / radix^i % radix
def mask : ℕ → ℕ
  | 0 => 0
  | n+1 => 511 + radix * mask n
def trim (n x : ℕ) := x &&& mask n

lemma head (x : ℕ) : slot x 0 = x % radix := by simp [slot]
lemma tail (x i : ℕ) : slot x (i+1) = slot (x / radix) i := by
  simp only [slot,pow_succ',Nat.div_div_eq_div_mul]
lemma slotMask (n i : ℕ) : slot (mask n) i = if i<n then 511 else 0 := by
  induction n generalizing i with
  | zero => simp [mask,slot]
  | succ n ih =>
    cases i with
    | zero => rw [head,mask,Nat.add_mul_mod_self_left];simp [radix]
    | succ i =>
      rw [tail,mask,Nat.add_mul_div_left _ _ (by decide : 0<radix),
        show 511/radix=0 by decide,zero_add,ih]
      simp
lemma slotTrim (n x i : ℕ) : slot (trim n x) i = if i<n then slot x i % 512 else 0 := by
  have e : slot (trim n x) i = slot x i &&& slot (mask n) i := by
    simp only [slot,trim,radix,←pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]
  rw [e,slotMask]
  split
  · exact Nat.and_two_pow_sub_one_eq_mod _ 9
  · exact Nat.and_zero _
lemma lower (n x i : ℕ) (hi : i<n) : slot (x%radix^n) i = slot x i := by
  have d : radix^i*radix ∣ radix^n := by rw [←pow_succ];exact pow_dvd_pow _ hi
  rw [slot,slot,←Nat.mod_mul_right_div_self _ _ _,←Nat.mod_mul_right_div_self x,
    Nat.mod_mod_of_dvd _ d]
lemma lowerJoin {n i : ℕ} (a b : ℕ) (hi : i<n) :
    slot (a+radix^n*b) i = slot a i := by
  rw [←lower n _ i hi, Nat.add_mul_mod_self_left,lower n a i hi]
lemma upperJoin {n i : ℕ} (a b : ℕ) (ha : a < radix^n) :
    slot (a+radix^n*b) (n+i) = slot b i := by
  unfold slot
  rw [pow_add,←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (pow_pos (by decide) _),
    Nat.div_eq_of_lt ha,zero_add]

def tree : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,a,b,c => (a+b+c)/2
  | d+1,a,b,c => tree d a (a+b) b + radix^(2^d)*tree d (a+b) b (b+c)
lemma lmul (a b c d : ℕ) : 2^d*(a+(a+b)+b) ≤ 2^d*2*(a+b+c) := by
  rw [mul_assoc (2^d) 2]
  exact Nat.mul_le_mul_left _ (by omega)
lemma rmul (a b c d : ℕ) (hb : b≤a+c) : 2^d*((a+b)+b+(b+c)) ≤ 2^d*2*(a+b+c) := by
  rw [mul_assoc (2^d) 2]
  exact Nat.mul_le_mul_left _ (by omega)
lemma size (d a b c : ℕ) (hb : b≤a+c) (h : 2^d*(a+b+c)<radix) :
    tree d a b c < radix^(2^d) := by
  induction d generalizing a b c with
  | zero => simp only [tree,pow_zero,one_mul,pow_one] at *; omega
  | succ d ih =>
    rw [pow_succ] at h
    have l:=ih a (a+b) b le_rfl ((lmul a b c d).trans_lt h)
    have r:=ih (a+b) b (b+c) (by omega) ((rmul a b c d hb).trans_lt h)
    rw [tree,pow_succ,mul_two,pow_add]
    exact (Nat.add_lt_add_right l _).trans_le (by
      nlinarith [Nat.mul_le_mul_left (radix^(2^d)) (Nat.succ_le_of_lt r)])
lemma coefficient (d i k : ℕ) (hi : i<2^d)
    (hb : sternDiatomic (k+1) ≤ sternDiatomic k + sternDiatomic (k+2)) (h : 2^d*(sternDiatomic k+
    sternDiatomic (k+1)+sternDiatomic (k+2))<radix) :
    slot (tree d (sternDiatomic k) (sternDiatomic (k+1)) (sternDiatomic (k+2))) i =
      half (2^d*k+i) := by
  induction d generalizing i k with
  | zero =>
    rw [pow_zero] at hi h
    rw [show i=0 by omega,head,tree,Nat.mod_eq_of_lt (by omega),pow_zero,one_mul,add_zero]
    rfl
  | succ d ih =>
    let a:=sternDiatomic k
    let b:=sternDiatomic (k+1)
    let c:=sternDiatomic (k+2)
    change 2^(d+1)*(a+b+c)<radix at h
    rw [pow_succ] at h hi
    have hl := (lmul a b c d).trans_lt h
    have hr := (rmul a b c d hb).trans_lt h
    have h0 : sternDiatomic (2*k)=a := (stern_diatomic_double_pair k).1
    have h1 : sternDiatomic (2*k+1)=a+b := (stern_diatomic_double_pair k).2
    have h2 : sternDiatomic (2*k+2)=b := by
      rw [show 2*k+2=2*(k+1) by omega];exact (stern_diatomic_double_pair (k+1)).1
    have h3 : sternDiatomic (2*k+3)=b+c := by
      rw [show 2*k+3=2*(k+1)+1 by omega];exact (stern_diatomic_double_pair (k+1)).2
    rw [tree,pow_succ]
    rcases lt_or_ge i (2^d) with u|u
    · rw [lowerJoin _ _ u,mul_assoc]
      have e:=ih i (2*k) u (by rw [h0,h1,h2]) (by rw [h0,h1,h2];exact hl)
      rw [h0,h1,h2] at e
      exact e
    · obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le u
      rw [upperJoin _ _ (size _ _ _ _ le_rfl hl),show 2^d*2*k+(2^d+v)=2^d*(2*k+1)+v by ring]
      have e:=ih v (2*k+1) (by omega) (by rw [h1,h2,h3];omega) (by rw [h1,h2,h3]; exact hr)
      rw [h1,h2,h3] at e
      exact e
lemma small (d i a b c : ℕ) (hb : b≤a+c) (h : 2^d*(a+b+c)<radix) :
    slot (tree d a b c) i ≤ 2^d*(a+b+c) := by
  induction d generalizing i a b c with
  | zero =>
    rw [pow_zero,one_mul] at h ⊢
    cases i with
    | zero => rw [tree,head,Nat.mod_eq_of_lt (by omega)];omega
    | succ i => rw [tree,tail,Nat.div_eq_of_lt (by omega)];simp [slot]
  | succ d ih =>
    rw [pow_succ] at h ⊢
    have hl := (lmul a b c d).trans_lt h
    rw [tree]
    rcases lt_or_ge i (2^d) with u|u
    · rw [lowerJoin _ _ u]
      exact (ih i _ _ _ le_rfl hl).trans (lmul a b c d)
    · obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le u
      rw [upperJoin _ _ (size _ _ _ _ le_rfl hl)]
      exact (ih v (a+b) b (b+c) (by omega) ((rmul a b c d hb).trans_lt h)).trans (rmul a b c d hb)

def T := tree 11 0 1 1
lemma Tslot {i : ℕ} (hi : i<2048) : slot T i = half i := by
  have h:=coefficient 11 i 0 hi (by decide +kernel) (by decide +kernel)
  simp only [mul_zero,zero_add,show sternDiatomic 0=0 by decide +kernel,
    show sternDiatomic 1=1 by decide +kernel,show sternDiatomic 2=1 by decide +kernel] at h
  exact h
lemma Tbound (i : ℕ) : slot T i ≤ 4096 := small 11 i 0 1 1 (by decide) (by decide)
end DiatomicPack
namespace DiatomicPack
open DiatomicBinary DiatomicState DiatomicBatch Matrix
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
lemma split (x n : ℕ) :
    ∑ j : Fin n, radix^(n-1-j.val)*slot x (n-1-j.val)=x%radix^n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Nat.succ_sub_one,Fin.val_zero,Nat.sub_zero,Fin.val_succ]
    have he : (∑ j : Fin n, radix^(n-(j.val+1))*slot x (n-(j.val+1)))=x%radix^n := by
      apply Eq.trans _ ih
      apply Finset.sum_congr rfl
      intro j _
      rw [show n-(j.val+1)=n-1-j.val by omega]
    rw [he]
    rw [pow_succ,slot,←Nat.mod_mul_right_div_self]
    have h:=Nat.mod_add_div (x%(radix^n*radix)) (radix^n)
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)] at h
    rw [add_comm]
    exact h

lemma dot (c f : Fin 704 → ℕ) (hc : ∀ j, c j ≤ 511)
    (hf : ∀ j i, slot (f j) i ≤ 4096) (k : ℕ) :
    slot (∑ j, c j * f j) k = ∑ j, c j * slot (f j) k := by
  induction k generalizing f with
  | _ =>
    have h : (∑ j, c j * (f j%radix)) < radix := by
      apply lt_of_le_of_lt (b:=∑ _j : Fin 704, 511*4096)
      · apply Finset.sum_le_sum
        intro j _
        exact Nat.mul_le_mul (hc j) (by rw [←head];exact hf j 0)
      · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
        decide
    have eq : (∑ j, c j*f j) = (∑ j, c j*(f j%radix))+radix*(∑ j,c j*(f j/radix)) := by
      rw [Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_left_comm radix (c j),←mul_add,Nat.mod_add_div]
    first
    | rw [head,eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
      simp only [head]
    | rename_i k ih
      rw [tail,eq,Nat.add_mul_div_left _ _ (by decide : 0<radix),Nat.div_eq_of_lt h,zero_add]
      simp only [tail]
      exact ih (fun j=> f j/radix) (fun j i=>by rw [←tail];exact hf j _)

lemma Tshift {T : ℕ} (Tbound : ∀ i : ℕ, slot T i ≤ 4096) (d i : ℕ) : slot (radix^d*T) i ≤ 4096 := by
  rcases lt_or_ge i d with u|u
  · simpa [slot] using (lowerJoin 0 T u).le.trans (show slot 0 i≤4096 by simp [slot])
  obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le u
  rw [show radix^d*T=0+radix^d*T by simp,upperJoin _ _ (pow_pos (by decide : 0<radix) d)]
  exact Tbound _

def input (x : ℕ) := trim 704 x % radix^704
def col (x : ℕ) (j : Fin 704) := slot (trim 704 x) (703-j.val)
def test (x : ℕ) := trim 704 (input x * T / radix^703)
lemma evalAux (T : ℕ) (Tbound : ∀ i : ℕ, slot T i ≤ 4096)
    (Tslot : ∀ {i : ℕ}, i < 2048 → slot T i = half i) (x : ℕ) (i : Fin 704) :
    slot (trim 704 (input x*T/radix^703)) i.val =
      (∑ j : Fin 704, col x j * half (i.val+j.val)) % 512 := by
  have e : input x*T=∑ j : Fin 704, col x j * (radix^(703-j.val)*T) := by
    rw [input,←split,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm (radix^_),mul_assoc]
    rfl
  have b (j : Fin 704) : col x j ≤511 := by
    rw [col,slotTrim,if_pos (by omega)]
    have:=Nat.mod_lt (slot x (703-j.val)) (by decide : 0<512)
    omega
  have l : slot (input x*T/radix^703) i.val=slot (input x*T) (703+i.val) := by
    rw [slot,slot,pow_add,←Nat.div_div_eq_div_mul]
  rw [slotTrim,if_pos i.isLt,l,e,dot _ _ b (fun j k=>Tshift Tbound _ _)]
  apply congrArg (· % 512)
  apply Finset.sum_congr rfl
  intro j _
  have q : 703+i.val=(703-j.val)+(i.val+j.val) := by omega
  rw [q,show radix^(703-j.val)*T=0+radix^(703-j.val)*T by simp,
    upperJoin _ _ (pow_pos (by decide : 0<radix) _),Tslot (by omega)]
lemma eval (x : ℕ) (i : Fin 704) :
    slot (test x) i.val =
      (∑ j : Fin 704, col x j * half (i.val+j.val)) % 512 :=
  evalAux T Tbound Tslot x i
end DiatomicPack
namespace DiatomicPack
open DiatomicBinary DiatomicState DiatomicBatch DiatomicRatioScale Matrix
set_option maxHeartbeats 2100000
set_option maxRecDepth 14000

lemma basis (j i : ℕ) : slot (radix^j) i=if i=j then 1 else 0 := by
  rcases lt_trichotomy i j with l|rfl|l
  · rw [if_neg l.ne,show radix^j=0+radix^j*1 by simp,lowerJoin _ _ l]
    simp [slot]
  · rw [if_pos rfl,slot,Nat.div_self (pow_pos (by decide : 0<radix) _)]
    decide
  rw [if_neg l.ne',slot,Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1<radix) l)]
  rfl

lemma entry (x : ℕ) (j : Fin 704) (h : test x=radix^j.val) (i : Fin 704) :
    (K 8 704)⁻¹ i j = (col x i:Z 8) := by
  let v : V 8 704 := fun k=>(col x k:Z 8)
  have g : K 8 704 *ᵥ v=unitV 8 j := by
    funext u
    have f:=eval x u
    rw [h,basis] at f
    have t:=congrArg (fun n : ℕ => (n:ZMod 512)) f
    rw [ZMod.natCast_mod,Nat.cast_sum] at t
    rw [mulVec,dotProduct,unitV]
    change ∑ l : Fin 704, (half (u.val+l.val) : ZMod 512)*(col x l:ZMod 512) =
      if u=j then 1 else 0
    simp only [Nat.cast_mul,Fin.val_inj,apply_ite Nat.cast,Nat.cast_one,Nat.cast_zero] at t
    simpa only [mul_comm] using t.symm
  have r : Reg 8 704 := regOrd 8 10 4
  have e:=r.inv v
  rw [g] at e
  have q : DiatomicState.solve (unitV 8 j) i=(K 8 704)⁻¹ i j := by
    simp [DiatomicState.solve,unitV,mulVec,dotProduct]
  rw [←q,e]

def V0 : ℕ := 0x16400000188000000e0000001a400000184000000c0000000e40000009000000020000001480000001c0000007000000024000000380000008000000018000000c000000028000001ec00000190000000540000005800000020000001a80000015c000000c00000007c0000015c00000120000000f80000001c000001230000007200000038000000460000017a000001ac000001ac000001e2000001f00000008600000084000001b40000006e00000042000000c8000000160000011b00000072000000bc00000014000001420000019e00000188000001d2000001d8000001dc0000019400000092000001c40000005a000000e4000000cc000001a5000000240000012800000150000000a4000001d4000000a0000001240000009000000190000000c8000001cc000000e0000000e400000098000000f00000014000000110000000a8000001fc000000a00000009400000178000000f0000001c80000016c000000e00000007c000001ac000000b0000000f8000000ac00000123000001b2000000d8000000b6000000fa0000007c0000018c000000a200000030000000f60000000400000164000000de0000000200000128000001860000011300000022000000bc000000c4000000320000009e000001e800000102000000f80000010c00000174000001d2000000b4000000ca000001640000017c000000b40000009e000001a00000003e00000006000000600000019c0000014e000000200000019e0000009c000000e0000000b60000000e000000a00000004e000001030000014a000000a4000001b80000004a000000d2000001d00000004a00000150000000b0000000c4000000ce00000078000001f20000015c00000020000001f50000010c00000028000001f8000000ac00000094000001f0000000cc00000090000001d8000001d80000000c000001480000012c0000009800000178000001c4000001c000000188000001fc00000010000000440000007800000120000000180000002c000000000000006c0000006c00000080000000580000006c000000f40000016c00000188000001280000010c00000144000000d00000002c000001d0000001e8000000d8000000dc000001d8000001ec0000003800000188000001bc00000098000000d80000016c000001e8000001ac000001d8000000f8000001680000007c000000b0000000a40000015c000001d8000000480000017c0000005b0000019a000001980000017e000001420000019c0000009c000001ca000001b00000013e0000005400000144000001460000002a000001680000000e000001b70000001a0000006c000001e40000002a00000076000000a8000000fa00000178000000cc000000a4000000fa000000d400000022000000b40000007c0000009b000001fc00000110000001940000006c00000068000001e80000001c000000e0000000540000013800000058000001840000001c000001f000000134000000e20000009c00000168000001e80000003c00000134000001100000015c000001f000000098000001d8000001ac000001c8000000cc000001d8000001b8000000b00000003400000000000000d4000000a40000016000000068000000540000004000000114000000a80000012000000024000000d400000180000000340000000a000000ec00000058000001c00000002c000001ac000000c00000006c000001a000000190000000f80000019400000180000000dc000000a8000000b0000000a6000001a4000000a800000110000001240000019400000020000000a40000019000000150000001c80000000c000000a00000006400000118000000b00000002000000050000000a80000003c000000e000000194000001f80000003000000148000001ac000001600000007c000000ec000000f0000000f8000000ec000000130000019200000158000000560000005a000000bc000000cc000001820000013000000096000001c400000124000001fe000000e2000000a8000000260000016300000002000000fc0000008400000112000000be00000168000000e2000001780000004c00000034000000b2000001740000002a00000124000001bc00000098000000c6000000a0000000260000010e000000a0000000ec000001b6000000a0000000060000016c000001a00000013e00000176000000a0000000f600000167000000c2000000d400000018000000c2000000ea00000110000001c200000090000001b0000001f400000136000000d80000014a0000012c00000060000001d10000005c00000008000000580000007c00000184000000b00000011c00000050000000b8000001780000009c00000068000001fc000001b8000001d8000001540000008000000168000001cc00000090000001340000001800000060000000380000013c00000180000001bc0000017c00000140000000f80000007c00000074000001cc000000c8000000e80000006c000001e4000000500000008c00000050000001a8000001980000013c000001180000004c000000f800000048000001dc000000d8000001980000004c000000a80000010c0000019800000038000001a8000001dc00000130000001c4000001bc0000001800000088000000dc000001f3000001ea000001580000016e000000d2000001fc0000017c0000019a000001300000012e000001f4000001e400000176000000fa000001a80000007e000000ef000000ea000000cc000000840000017a000000a6000000e8000000ca00000038000000ac000001c40000004a000000f40000013200000154000001dc000000920000000a0000011000000112000000e2000000f800000004000000da0000004000000132000000b4000001880000003a0000009a0000013000000142000001f5000001e6000001ac000000d0000000c6000000d6000001400000012600000120000000b80000019c0000016a000000b00000003e00000114000000480000008d00000010000001280000019c000001e0000001f4000000f800000070000000900000013c00000120000000ac000001fc00000050000000180000007c000000360000017c000000800000013c0000000c00000140000001380000005c000001f80000017c0000001800000130000001ec0000006c000001600000005c000001c2000000940000017800000058000000f40000013c00000030000001d4000000300000009800000128000000a4000000a800000114000000c8000000f8000001c4000000a8000001a800000094000001580000019400000028000000480000001800000084000001d00000011c000000a4000001680000013800000184000000e5000000a600000068000001c2000001fe00000164000001e40000007600000050000001020000002c000001bc000001fa00000116000000980000003200000149000001a600000194000000dc000000960000008a000000d8000000c600000008000001f4000000dc00000106000000ec0000009e0000014c00000044000001c40000014e000000680000002a0000008600000024000001b40000015e000001f00000018a0000003c0000013c00000062000001de000000180000007a000000890000010e0000007400000054000000de000001fa000001480000016e00000198000001ec0000006c000001b60000000400000026000000ac0000017c000001fa000000b600000170000000ee0000019e000001c8000000fc0000016600000120000000ce0000004c0000007800000186000000e6000001d00000003e000001a7000001320000019400000068000001720000018a000001b0000001b2000001e0000000400000009400000036000000e80000015a000000ac000001f00000019d
def V1 : ℕ := 0x188000001900000003c000001c4000000a80000005400000170000001f000000060000001bc000000a80000005c000000f800000090000001b00000005c000000600000008c00000028000001cc0000005800000070000001a00000006c000000580000006c0000003c00000118000001d00000013c000000db000001b600000094000001ee000001120000000800000160000000020000011c000000e6000000ec000000dc0000017a0000012a000001640000006e00000193000000b6000001a40000008c0000019600000166000000fc0000017a00000070000000ac0000010800000192000000700000007e0000007c00000154000001f90000016000000188000001800000019c0000017400000008000001d4000000d0000001a0000001c00000012c000000180000007c000000b80000008000000138000000bc00000080000001dc00000038000001ac00000098000001c0000001e0000001bc000001780000012c000000ec000000a8000001700000018c0000015b0000017600000194000001de000001f200000038000001c000000002000000bc000000160000004c0000004c000000ea0000004a000001240000015e000001eb0000017600000184000001fc00000106000000460000003c0000012a000000f00000009c0000006800000112000001000000016e000001dc0000004400000108000000c20000016c0000003600000096000001ec000000080000015e000001dc0000012e0000003c000001c8000001ea000001ce0000002c0000009600000173000000620000007400000130000000b6000000c200000034000000020000015000000070000000d00000015e000001540000010e000001fc000000e8000001410000001c00000198000000c8000000e400000044000000680000013c0000012000000188000001d0000001cc000001b0000001c400000008000000e80000007c00000054000000600000011c000001c8000001dc0000017800000030000000b0000000dc000001f80000009c0000010c00000058000001500000018c0000008c00000084000000d8000001f8000000e4000001d4000000080000005c00000040000001f8000001f0000001dc00000140000001a4000001480000007800000014000001b4000001900000012c000001900000012400000048000000e8000001200000018c000001d8000001d4000000cc00000020000001600000007c000001a30000008e000000a400000146000001ba000000a8000000e00000006a000001cc0000009e000001dc0000008c000001c200000032000000b4000000460000008f0000006e000001f4000000bc0000000e0000005e000000ac000001c200000070000000dc00000128000000fa0000017000000116000001ac000000a40000017f000000bc00000198000001c4000000bc000001f000000140000001dc000000c8000001d4000001e8000000880000012c000000cc000000780000000400000072000000a40000003800000078000001b40000014400000128000001cc000000600000013800000010000000ec000000f000000124000000c800000028000000a80000011c00000088000001a4000001c400000168000001f00000013400000068000000f400000128000000100000015c0000011400000088000000e40000006a0000003c0000009800000150000001b4000001ac000000f80000003c0000008000000010000001c000000034000000c800000004000001c8000000a00000016e000001d800000088000001400000009c000000b400000088000000540000015000000060000001400000006c000000d80000007c000000b800000040000000980000013c000001000000011c000000780000012c0000019800000100000001e0000000fc000001f80000002c000001ac000000e8000001f0000000cc0000004b0000009600000054000000fe000001d2000000b8000001c0000000e2000000fc000001b60000018c0000018c0000014a000000aa000000e40000007e000000bb00000116000001440000003c000000a6000001e60000007c0000008a000001f0000000dc000001e8000001f2000001000000008e0000001c00000004000001ac0000005a000001fc000000be000000de000000bc000001e8000001860000012c000001560000010c0000016800000162000000b6000000bc0000019e00000197000001ba000001e400000130000001be0000019a000000240000011a000000100000017000000010000001860000000400000136000000cc000000880000002d0000016c00000038000001e800000154000000f400000048000000cc00000120000000a8000001100000005c00000030000001b4000001e800000188000000ac00000084000000600000016c00000168000001ec0000009800000130000001f00000002c000001980000002c0000001c000001b8000001900000001c000001ac000001d4000001980000003800000004000001f4000001480000003c0000014000000038000000700000003c000001c0000000c400000188000000b8000001f400000054000001100000000c000001900000014400000088000001a8000000200000016c0000019800000074000001ac000000a000000160000001dc0000017b0000017e000000c4000001760000000a00000168000000e00000013a0000002c0000018e000000bc0000016c000000d2000000420000015400000076000001870000015e000001940000001c0000017e000000ce0000010c000001d2000001f00000013c000001680000004a00000070000000c60000010c0000014400000196000001de000000e40000007a000000e20000008c00000028000001ea000001e400000002000000240000012000000036000001aa000001c40000001a00000115000001760000002c000001580000000a000001b6000001bc0000008e000000700000005800000040000000fa00000034000001920000000400000000000000b100000058000000400000007c000000b8000000cc0000011800000140000000e80000004c000001980000011c0000007c00000028000000b00000015c000000ce0000000000000198000001ac0000012c000001d800000090000001fc000000f0000001ac000000b800000180000001b4000001cc000000f8000001ac00000002000000fc00000128000001880000001c000001ac000000f8000001a4000000c00000018800000110000001a4000001400000005c000000b8000000080000006c000000cc000000f0000001d4000001300000001c0000003800000158000000600000007400000028000001ec000000b4000000a000000020000001840000011d000001b2000001dc000000fa00000186000000d800000020000001d6000000b4000000a2000000a400000174000000fe0000010e000001cc000000fa00000071000001920000018c00000104000000b20000002200000054000001fe00000090000000e40000005800000006000000d0000001aa000001d40000011c000000e0000001860000006c000001020000014e000001a8000001800000007e000001240000008a000000340000005400000096000000560000001c00000122000000f1000000f20000019c0000009c000001da000001c2000000d400000026000001900000013c00000048000000d6000001180000011200000064000001b4000001b60000002a0000019c000000860000001e000000b400000158000001560000007c000001be000000dc000000e00000018a000000d60000003c000001660000008700000152000000c400000140000000ae000001da000001240000010a00000000000000a0000001b00000014600000174000001c6000001ec000000d80000017900000114
lemma check0 : test V0=1 := by decide +kernel
lemma check1 : test V1=radix := by decide +kernel
lemma initial : ray 10 3 8 = 0 := by
  rw [topMinor]
  change (K 8 704)⁻¹ 0 0 * (K 8 704)⁻¹ 1 1 - (K 8 704)⁻¹ 0 1 ^ 2 = 0
  rw [entry V0 0 (by simpa using check0),entry V1 1 (by simpa using check1),entry V1 1 (by simpa using check1)]
  have a : col V0 0 = 356 := by decide +kernel
  have b : col V1 0 = 392 := by decide +kernel
  have c : col V1 1 = 400 := by decide +kernel
  rw [a,b,c]
  decide
lemma later (k : ℕ) : ray 10 (3+4*k) 8 = 0 := by
  have e : Q 8 (16^k*(64*(10+1)))=9^k*Q 8 (64*(10+1)) :=
    stern_diatomic_filtered_sixteen_multiplier 10 k
  rw [show Q 8 (64*(10+1))=0 from initial,mul_zero] at e
  rw [ray,show order 10 (3+4*k+1)=16^k*(64*(10+1)) by
    unfold order
    rw [show 3+4*k+1=4+4*k by omega,pow_add,pow_mul,show (2:ℕ)^4=16 by decide]
    ring]
  exact e
end DiatomicPack
namespace DiatomicPack
open DiatomicBinary DiatomicState DiatomicBatch DiatomicRatioScale Matrix
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
lemma highest (p : ℕ) (u x : A p) (hu : IsUnit u) :
    x*Ring.inverse u=2^p ↔ x=2^p := by
  have h : cut p 0 (Nat.zero_le _) u=1 := by
    letI : Nontrivial (A 0) := inferInstanceAs (Nontrivial (ZMod 2))
    have h0 : IsUnit (cut p 0 (Nat.zero_le _) u : ZMod 2) := hu.map (cut p 0 (Nat.zero_le _))
    exact (show ∀ y : ZMod 2, y≠0 → y=1 by decide) _ h0.ne_zero
  have d : (2:A p)^1 ∣ u-1 := by
    apply recover (cut p 0 (Nat.zero_le _)) (by decide)
    rw [map_sub,map_one,h,sub_self]
    exact dvd_zero _
  have e : (2:A p)^(p+1)=0 := by exact_mod_cast ZMod.natCast_self (2^(p+1))
  have k:=mul_dvd_mul (dvd_refl ((2:A p)^p)) d
  rw [←pow_add,e,zero_dvd_iff,mul_sub,mul_one,sub_eq_zero] at k
  rw [←hu.mul_left_inj,mul_assoc,Ring.inverse_mul_cancel _ hu,mul_one,k]

lemma phase11 (t k r : ℕ) (hp : t+10≤2^(r+1)) (ha : (t+11)*(r+1)≤3+4*k) :
    ∃ e, e<2^(t+1) ∧ ∀ j,
      ray 10 (3+4*k+2*j) (t+9)=2^(t+9) ↔ j%2^(t+1)=e := by
  have lo : DiatomicTail.Low 10 (3+4*k) := by
    change (2:A 9)^6 ∣ ray 10 (3+4*k) 9
    apply recover (cut 9 8 (by decide)) (by decide)
    rw [reduceRay,later]
    exact dvd_zero _
  apply DiatomicTail.phase DiatomicTail.law 10 t r _ hp ha lo
  rw [map_pow,map_ofNat,later,pow_add,show (2:A 8)^9=0 by decide,mul_zero]
end
end DiatomicPack

theorem stern_diatomic_filtered_exact_valuations (t : ℕ) :
    let b := fun j : ℕ =>
      (((sternDiatomic j+sternDiatomic (j+1)+sternDiatomic (j+2))/2 : ℕ) : ZMod (2^(t+10)))
    let n := 704 * 16^((t+11)^2)
    ∃ e : ℕ, e<2^(t+1) ∧ ∀ j : ℕ,
      (Matrix.of (fun i l : Fin (n*4^j-2) => b (i.val+l.val+4))).det=2^(t+9) ↔
      j%2^(t+1)=e := by
  intro b n
  let k:=(t+11)^2
  obtain ⟨e,he,h⟩:=DiatomicPack.phase11 t k (t+10)
    (by have : t+10+1 < 2^(t+10+1) := Nat.lt_two_pow_self; omega) (by unfold k;nlinarith)
  refine ⟨e,he,fun j=>?_⟩
  have a:=h j
  let N:=DiatomicBatch.order 10 (3+4*k+2*j+1)
  have f : N=n*4^j := by
    unfold N n k DiatomicBatch.order
    rw [show 3+4*(t+11)^2+2*j+1=4+4*(t+11)^2+2*j by omega,
      pow_add,pow_add,pow_mul,pow_mul,show (2:ℕ)^4=16 by decide,
      show (2:ℕ)^2=4 by decide]
    ring
  rw [DiatomicRatioScale.ray,DiatomicBatch.Q,
    DiatomicPack.highest _ _ _ (DiatomicBatch.regOrd _ _ _)] at a
  rw [←f]
  exact a
