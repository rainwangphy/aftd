import AFTD.Prelude
import AFTD.Kb.Tcs.LuGrowingSplitMajority
import AFTD.Kb.Tcs.LuLayerSplitDiscrepancy
import AFTD.Kb.Tcs.LuPrefixMonicMass
import AFTD.Kb.Tcs.LuMarkedPrimeOneStep
import AFTD.Kb.Tcs.LuLayerConcentrationOfData
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuEdgeDivisorMean
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.G

/-!
# lu_fixed_field_split_law

Topic: graphs   Node: 04e41d7ed82d

Provenance: original. Related work: AFTD research on OP-3475, arXiv:2612.15984, Conjecture 1. The fixed-field prime marking and collision method builds on lu_pooled_early_split_majority and lu_shift_growing_prefix. Related integer CRT equidistribution is treated in arXiv:2003.12965, whose Appendix A varies the field size. Here the determinant equation varies with n over a fixed field.

Fix a finite field F of order q≥5 with 2 nonzero, any natural r and ε>0. For all sufficiently large n nonzero in F, simultaneously for all K≠0, sum over monic D of degree floor((n−1)/2). Let W(D) be the number of reduced roots of H(n,K) modulo X^(1−n%2)D and N(D) the number passing the first r split tests in LUCount.pack. Then ∑ |N(D)−((q−1)/q)^r W(D)| ≤ ε ∑ W(D).
-/

namespace LUPoolGrowth
open Polynomial LUCount LUPoly Finset Classical LUCover LUMark LUMass LUGap
noncomputable section

variable {F : Type} [Field F] [Fintype F] {n r a z d L t i : ℕ} {τ : ℝ} {K : F}

lemma block (x : ℕ) (hx : 0 < x) :
    1 ≤ 4*∑ j ∈ Ico x (2*x), 1/(2*(j:ℝ)) := by
  have x0 : 0 < (x:ℝ) := by exact_mod_cast hx
  have v : ∑ _j ∈ Ico x (2*x), 1/(4*(x:ℝ)) ≤ ∑ j ∈ Ico x (2*x), 1/(2*(j:ℝ)) := by
    refine sum_le_sum fun j hj => ?_
    obtain ⟨l,h⟩ := mem_Ico.mp hj
    have u : (x:ℝ) ≤ j := by exact_mod_cast l
    have v : (j:ℝ) ≤ 2*x := by exact_mod_cast h.le
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show 2*x-x=x by omega] at v
  have : (x:ℝ)*(1/(4*(x:ℝ)))=1/4 := by field_simp
  linarith only [v,this]

lemma dyadic (a k : ℕ) (ha : 0<a) :
    (k:ℝ) ≤ 4*∑ j ∈ Ico a (2^k*a), 1/(2*(j:ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have pos : 0 < 2^k*a := by positivity
    have l : a ≤ 2^k*a := Nat.le_mul_of_pos_left _ (by positivity)
    rw [Nat.cast_succ,pow_succ',mul_assoc,←sum_Ico_consecutive _ l (by omega : 2^k*a ≤ 2*(2^k*a))]
    linarith only [ih,block _ pos]

lemma reach (a c : ℕ) (ha : 0<a) : (c:ℝ) ≤ harmonic a (2^(4*c)*a) := by
  have v := dyadic a (4*c) ha
  rw [Nat.cast_mul,Nat.cast_ofNat] at v
  apply le_trans (b:=∑ j ∈ Ico a (2^(4*c)*a), 1/(2*(j:ℝ))) (by linarith)
  apply sum_le_sum_of_subset_of_nonneg
  · intro j hj
    exact mem_Icc.mpr ⟨(mem_Ico.mp hj).1,(mem_Ico.mp hj).2.le⟩
  intro j _ _
  positivity

lemma cubic (s : ℕ) : s^3 ≤ 5^s := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    by_cases h : s < 2
    · interval_cases s <;> norm_num
    rw [pow_succ 5]
    have a : 2 ≤ s := by omega
    have b := Nat.mul_le_mul_right (s^2) a
    have c := Nat.mul_le_mul_right s a
    nlinarith only [ih,b,c,a]

def widthCap (B : ℕ) := 16*(24*B)^2+11

lemma envelope {s B C : ℕ} (p : 1 ≤ s) (hc : 18 ≤ C)
    (hs : 8*C^2*widthCap B ≤ s) (sn : 5^s ≤ n) (n5 : 5 ≤ n) :
    let d := 2*(B*(12*s))
    let L : ℕ := C*(16*d^2+11)
    18*radius d ≤ L ∧ 2*L ≤ compressedWidth n ∧
      2*(L:ℝ)/(compressedWidth n:ℝ) ≤ 1/(C:ℝ) := by
  intro d L
  have e : (L:ℝ)=C*radius d := by unfold L radius;push_cast <;> rfl
  have hb : L ≤ C*(widthCap B*s^2) := by
    apply Nat.mul_le_mul_left
    have t : 1 ≤ s^2 := by exact Nat.pow_pos (by omega)
    unfold d widthCap
    nlinarith only [t]
  have u : 8*C*L ≤ n := by
    apply le_trans _ ((cubic s).trans sn)
    calc
      _ ≤ 8*C*(C*(widthCap B*s^2)) := Nat.mul_le_mul_left _ hb
      _ = (8*C^2*widthCap B)*s^2 := by ring
      _ ≤ s*s^2 := Nat.mul_le_mul_right _ hs
      _ = s^3 := by ring
  have w : n ≤ 4*compressedWidth n := by unfold compressedWidth LUCount.c;omega
  have v : 2*L*C ≤ compressedWidth n := by
    rw [show 8*C*L=4*(2*L*C) by ring] at u
    omega
  refine ⟨?_,(Nat.le_mul_of_pos_right (2*L) (by omega : 0<C)).trans v,?_⟩
  · rw [e]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by linarith [(radii d).1])
  · have l0 : 0 < (compressedWidth n:ℝ) := by exact_mod_cast (show 0 < compressedWidth n by omega)
    have c0 : 0 < (C:ℝ) := by exact_mod_cast (show 0 < C by omega)
    rw [div_le_div_iff₀ l0 c0,one_mul]
    exact_mod_cast v

end
end LUPoolGrowth

namespace LUPoolGrowth
open Polynomial LUCount LUPoly Finset Classical LUCover LUMark LUMass LUGap
noncomputable section

variable {F : Type} [Field F] [Fintype F] {n r a z d L t i : ℕ} {τ : ℝ} {K : F}

def error (n a z d L : ℕ) (τ : ℝ) : ℝ :=
  2*τ + 32/harmonic a z + 1000*radius d/L + 2*L/(compressedWidth n:ℝ)

lemma constants {ε : ℝ} (hε : 0 < ε) (F : Type) [Field F] [Fintype F] (r : ℕ) :
    ∃ τ : ℝ, ∃ t C : ℕ, 0 < τ ∧ 0 < t ∧ 2*t ≤ C ∧ 18 ≤ C ∧
      32*((Nat.card F-1:ℕ):ℝ)^r ≤ τ^2*2^t ∧ 2*τ+1033/(C:ℝ) ≤ ε := by
  let τ := ε/4
  have pos : 0 < τ := by unfold τ;positivity
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (32*((Nat.card F-1:ℕ):ℝ)^r/τ^2)
    (by norm_num : (1:ℝ)<2)
  obtain ⟨c,hc⟩ := exists_nat_gt (2066/ε)
  let C := c + 2*(k+1) + 18
  refine ⟨τ,k+1,C,pos,Nat.succ_pos _,by unfold C;omega,by unfold C;omega,?_,?_⟩
  · rw [mul_comm (τ^2)]
    exact (div_le_iff₀ (by positivity)).mp
      (hk.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)))
  have le : 2066/ε ≤ (C:ℝ) := hc.le.trans (by exact_mod_cast (show c ≤ C by unfold C;omega))
  have c0 : 0 < (C:ℝ) := by unfold C;positivity
  rw [div_le_iff₀ hε] at le
  unfold τ
  field_simp
  linarith

lemma choose_range (hr : 2 ≤ r) (h2 : (2:F) ≠ 0) (hq : 5 ≤ Nat.card F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (n:F) ≠ 0 → ∃ a z d L t : ℕ, ∃ τ : ℝ,
      Range F n r a z d L t τ ∧ error n a z d L τ ≤ ε := by
  have q0 : 0 < (Nat.card F:ℝ) := by exact_mod_cast (show 0 < Nat.card F by omega)
  have q1 : 0 < ((Nat.card F-1:ℕ):ℝ) := by exact_mod_cast (show 0 < Nat.card F-1 by omega)
  have hv : 0 < density F r := by unfold density;positivity
  obtain ⟨τ,t,C,p,ht,tc,hc,size,err⟩ := constants (lt_min hε (show 0 < density F r/16 by positivity)) F r
  let B : ℕ := 2^(4*C)
  let M := 8*C^2*widthCap B + r
  refine ⟨5^M,?_⟩
  intro n nn hn
  let s := Nat.log 5 n
  have sl : M ≤ s := Nat.le_log_of_pow_le (by decide) nn
  have rs : r ≤ s := by unfold M at sl;omega
  have s0 : 1 ≤ s := by omega
  have n5 : 5 ≤ n := (show 5^1 ≤ 5^M from Nat.pow_le_pow_right (by decide)
    (by unfold M;omega)).trans nn
  have sn : 5^s ≤ n := Nat.pow_log_le_self 5 (by omega)
  have ns : n ≤ 5^(s+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 5) n).le
  let a := 12*s
  let z := B*a
  let d := 2*z
  let L := C*(16*d^2+11)
  have aa : r ≤ a := by unfold a;omega
  have az : a ≤ z := Nat.le_mul_of_pos_left a (by unfold B;positivity)
  have sh : 8*C^2*widthCap B ≤ s := by unfold M at sl;omega
  obtain ⟨u,w,e⟩ := envelope s0 hc sh sn n5
  have pow : n^2 ≤ Nat.card F^(d/2) := by
    apply le_trans (Nat.pow_le_pow_left ns 2)
    rw [←pow_mul]
    apply le_trans (Nat.pow_le_pow_left hq _)
    exact Nat.pow_le_pow_right (by omega) (by unfold d;unfold a at *;omega)
  have small : 100*n ≤ Nat.card F^(a/2) := by
    apply le_trans (Nat.mul_le_mul (show 100 ≤ 5^3 by decide) ns)
    rw [←pow_add]
    apply le_trans (Nat.pow_le_pow_left hq _)
    exact Nat.pow_le_pow_right (by omega) (by unfold a;omega)
  have l : 2*t*z ≤ L := by
    have u : z ≤ 16*d^2+11 := by unfold d;nlinarith
    exact Nat.mul_le_mul tc u
  have h := reach a C (by omega)
  change (C:ℝ) ≤ harmonic a z at h
  have v : 2*(t:ℝ) ≤ harmonic a z := le_trans (by exact_mod_cast tc) h
  have er : error n a z d L τ ≤ min ε (density F r / 16) := by
    have c0 : 0 < (C:ℝ) := by exact_mod_cast (show 0<C by omega)
    have r0 : 0 < radius d := by linarith [(radii d).1]
    have f : 1000*radius d/L = 1000/(C:ℝ) := by
      have g : (L:ℝ)=C*radius d := by unfold L radius;push_cast;rfl
      rw [g];field_simp
    have j : 32/harmonic a z ≤ 32/(C:ℝ) := div_le_div_of_nonneg_left (by norm_num) c0 h
    change 2*(L:ℝ)/(compressedWidth n:ℝ) ≤ 1/(C:ℝ) at e
    unfold error
    rw [f]
    simp only [div_eq_mul_inv] at j e err ⊢
    linarith only [j,e,err]
  refine ⟨a,z,d,L,t,τ,?_,er.trans (min_le_left ..)⟩
  refine ⟨h2,hn,n5,hq,hr,aa,az,le_rfl,by exact_mod_cast pow,small,u,w,ht,l,p.le,size,v,?_⟩
  change 16*error n a z d L τ ≤ density F r
  linarith only [er.trans (min_le_right ..)]

end
end LUPoolGrowth

open Polynomial Finset LUCount LUPoly LUMark Classical in
theorem lu_fixed_field_split_law {F : Type} [Field F] [Fintype F]
    (h2 : (2:F) ≠ 0) (hq : 5 ≤ Nat.card F) (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (n:F) ≠ 0 → ∀ K : F, K ≠ 0 →
      ∑ D ∈ mons F (compressedWidth n),
        |((cutRoots n K r D).card:ℝ) - (((Nat.card F-1:ℕ):ℝ)^r/(Nat.card F:ℝ)^r) *
          rootWeight n K (LUCount.c n) D| ≤ ε*(amount n K (LUCount.c n) (compressedWidth n):ℝ) := by
  obtain ⟨N,hN⟩ := LUPoolGrowth.choose_range (le_max_left 2 r) h2 hq hε
  refine ⟨N,?_⟩
  intro n nn hn K hk
  obtain ⟨a,z,d,L,t,τ,h,u⟩ := hN n nn hn
  have v := LUPoolGrowth.strong h (le_max_right 2 r) hk (LUPoolGrowth.given h hk)
  exact v.trans (mul_le_mul_of_nonneg_right u (Nat.cast_nonneg _))
