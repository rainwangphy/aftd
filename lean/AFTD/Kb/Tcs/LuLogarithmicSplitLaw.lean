import AFTD.Prelude
import AFTD.Kb.Tcs.LuMediumSplitLaplace
import AFTD.Kb.Tcs.LuFixedFieldSplitLaw
import AFTD.Kb.Tcs.LuGrowingSplitMajority
import AFTD.Kb.Tcs.LuLayerSplitDiscrepancy
import AFTD.Kb.Tcs.LuPrimeSplitDiscrepancy
import AFTD.Kb.Tcs.LuMediumSplitSupply
import AFTD.Kb.Tcs.LuPrefixMonicMass
import AFTD.Kb.Tcs.LuMarkedPrimeOneStep
import AFTD.Kb.Tcs.LuLayerConcentrationOfData
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuEdgeDivisorMean
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuSplitPrimeSupply
import AFTD.Kb.Tcs.LuRoughProgressionBound
import AFTD.Kb.Tcs.Tau
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.G

/-!
# lu_logarithmic_split_law

Topic: graphs   Node: 206923f1ed14

Provenance: helper lemma. Helper for the OP-3475 campaign, arXiv:2612.15984, Conjecture 1. Next uniform range in the fixed-field prefix comparison route for OP-3475.

In any finite field of order q≥5 and odd characteristic, there are positive c and a threshold N such that for all n≥N nonzero in the field and q^(cr)≤n, uniformly over nonzero K, the sum over monics D of degree floor((n−1)/2) of the absolute discrepancy of the count passing the first r splits from ((q−1)/q)^r times the root count is at most one sixteenth of that predicted total.
-/

namespace LULogLaw
open Polynomial LUCount LUPoly Finset Classical LUMark LUMass LUGap LUCover LUPoolGrowth
noncomputable section

variable {F : Type} [Field F] [Fintype F] {n r a z d L t i k m j b e : ℕ}
    {τ : ℝ} {K : F} {S : Finset F[X]} {E : F[X]}

lemma trim {I : Type} (s : Finset I) (w : I → ℝ) (hs : ∀ x ∈ s, w x ≤ 1)
    (u : ℝ) (hu : 0 ≤ u) (he : u ≤ ∑ x ∈ s, w x) :
    ∃ T ⊆ s, u ≤ ∑ x ∈ T, w x ∧ ∑ x ∈ T, w x ≤ u+1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,Subset.rfl,he,by simp; linarith⟩
  | @insert x s hx ih =>
    by_cases h : u ≤ ∑ y ∈ s, w y
    · obtain ⟨T,hT,hh⟩ := ih (fun y hy => hs y (mem_insert_of_mem hy)) h
      exact ⟨T,hT.trans (subset_insert _ _),hh⟩
    refine ⟨_,Subset.rfl,he,?_⟩
    rw [sum_insert hx]
    linarith [hs x (mem_insert_self ..)]

lemma exp_upper {p : ℕ} {x : ℝ} {c : ℕ} (h : x ≤ c*(p:ℝ)) :
    Real.exp x ≤ ((2:ℝ)^p)^(2*c) := by
  have b : Real.exp 1 ≤ 2^2 := by linarith [Real.exp_one_lt_three]
  calc
    _ ≤ Real.exp (((c*p:ℕ):ℝ)*1) := Real.exp_le_exp.mpr (by simpa using h)
    _ = Real.exp 1 ^ (c*p) := Real.exp_nat_mul .. 
    _ ≤ ((2:ℝ)^2)^(c*p) := pow_le_pow_left₀ (by positivity) b _
    _ = _ := by rw [←pow_mul,←pow_mul];congr 1;ring

lemma small_mass {I : Type} (s : Finset I) (w : I → ℝ) (Hpos : ∀ x ∈ s, 0 ≤ w x) (h : ∀ x ∈ s, w x ≤ 1)
    (p : ℕ) (hp : 1 ≤ p) (low : 16*(p:ℝ) ≤ ∑ x ∈ s, w x)
    (high : ∑ x ∈ s, w x ≤ 17*(p:ℝ))
    {x : ℝ} (px : 0 ≤ x) (ux : x ≤ 1/((2:ℝ)^p)^64) :
    (∏ a ∈ s, (1-w a)) + (∑ a ∈ s, w a)^(2*(64*p)+1) /
      (((2*(64*p)+1).factorial):ℝ) + 32*x*(∏ a ∈ s, (1+w a)) ≤
      3/((2:ℝ)^p)^16 := by
  let T := (2:ℝ)^p
  let μ := ∑ a ∈ s, w a
  have ht : 2 ≤ T := le_self_pow₀ (by norm_num) (by omega)
  have tp : 0 < T := by linarith
  have ht1 : 1 ≤ T := by linarith
  have pm : 0 ≤ μ := (by positivity : 0 ≤ 16*(p:ℝ)).trans low
  have h₁ : (∏ a ∈ s, (1-w a)) ≤ 1/T^16 := by
    have hh : T^16 ≤ Real.exp μ := by
      calc
        _ = (2:ℝ)^(16*p) := by unfold T;rw [←pow_mul,mul_comm p]
        _ ≤ (Real.exp 1)^(16*p) := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
        _ = Real.exp (((16*p:ℕ):ℝ)*1) := (Real.exp_nat_mul ..).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by simpa [μ] using low)
    apply le_trans _ (one_div_le_one_div_of_le (by positivity) hh)
    rw [one_div,←Real.exp_neg,show -μ=∑ a ∈ s, -w a by simp [μ],Real.exp_sum]
    exact prod_le_prod (fun a ha => sub_nonneg.mpr (h a ha))
      (fun a _ => by linarith [Real.add_one_le_exp (-w a)])
  have h₂ : μ^(2*(64*p)+1) / (((2*(64*p)+1).factorial):ℝ) ≤ 1/T^16 := by
    let k := 2*(64*p)+1
    have a1 := Real.pow_div_factorial_le_exp (2*μ) (by positivity : 0 ≤ 2*μ) k
    have a2 : Real.exp (2*μ) ≤ T^68 :=
      exp_upper (p:=p) (c:=34) (by norm_num; unfold μ; linarith)
    have a3 : T^16*T^68 ≤ (2:ℝ)^k := by
      rw [←pow_add]
      unfold T
      rw [←pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by unfold k; omega)
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (show 0 < T^68 by positivity)
    calc
      _ = (T^16*T^68)*(μ^k / (k.factorial:ℝ)) := by unfold k; ring
      _ ≤ (2:ℝ)^k*(μ^k / (k.factorial:ℝ)) := mul_le_mul_of_nonneg_right a3 (by positivity)
      _ = (2*μ)^k/(k.factorial:ℝ) := by rw [mul_pow,mul_div_assoc]
      _ ≤ _ := by rw [mul_one];exact a1.trans a2
  have h₃ : 32*x*(∏ a ∈ s, (1+w a)) ≤ 1/T^16 := by
    have hplus : (∏ a ∈ s, (1+w a)) ≤ T^34 := by
      have hnon : ∀ a ∈ s, 0 ≤ 1+w a := fun a ha => by linarith [Hpos a ha]
      apply le_trans _ (show Real.exp μ ≤ T^34 from exp_upper (p:=p) (c:=17) (by simpa using high))
      unfold μ
      rw [Real.exp_sum]
      exact prod_le_prod hnon (fun a _ => by linarith [Real.add_one_le_exp (w a)])
    have h32 : (32:ℝ) ≤ T^5 := by exact le_trans (by norm_num : (32:ℝ) ≤ 2^5) (pow_le_pow_left₀ (by norm_num) ht 5)
    apply le_trans (mul_le_mul_of_nonneg_left hplus (by positivity : 0 ≤ 32*x))
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul h32 ux px (by positivity)) (by positivity : 0 ≤ T^34))
    change T^5 * (1 / T^64) * T^34 ≤ 1 / T^16
    rw [mul_one_div,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    rw [←pow_add,←pow_add]
    exact pow_le_pow_right₀ ht1 (by decide)
  change _ + μ^(2*(64*p)+1) / _ + _ ≤ 3/T^16
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)

structure Frame (F : Type) [Field F] [Fintype F] (n r a z d L t : ℕ) (τ : ℝ) : Prop where
  two : (2:F) ≠ 0
  hn : (n:F) ≠ 0
  n5 : 5 ≤ n
  q5 : 5 ≤ Nat.card F
  r2 : 2 ≤ a
  ra : r ≤ a
  az : a ≤ z
  zd : 2*z ≤ d
  pow : (n:ℝ)^2 ≤ (Nat.card F:ℝ)^(d/2)
  small : 100*n ≤ Nat.card F^(a/2)
  size : 18*radius d ≤ L
  width : 2*L ≤ compressedWidth n
  pos : 0 < t
  mem : 2*t*z ≤ L
  tau : 0 ≤ τ
  roots : 32*((Nat.card F-1:ℕ):ℝ)^r ≤ τ^2*2^t

lemma numbers (h : Frame F n r a z d L t τ) :
    2 ≤ a ∧ 2 ≤ d ∧ z ≤ n ∧ r < n ∧ compressedWidth n ≤ n := by
  have l : d ≤ L := by
    obtain ⟨u,v⟩ := radii d
    exact_mod_cast (show (d:ℝ) ≤ L by linarith [h.size])
  have w : compressedWidth n ≤ n/2 := Nat.sub_le .. 
  have := h.width
  have := h.r2
  have := h.ra
  have := h.az
  have := h.zd
  omega

lemma selected (h : Frame F n r a z d L t τ) (hi : i ≤ r) {E : F[X]}
    (s : Selected n K a z t E) :
    LUCentral.ample n (LUCount.c n) L i K τ E := by
  obtain ⟨P,R,hp,hm,u,cp,pa,pz,v,s⟩ := s
  have sp : 2*P.natDegree ≤ L := by
    have x := h.mem
    rw [mul_assoc] at x
    omega
  have c : IsCoprime P (X^(LUCount.c n)*R) :=
    (cp.of_mul_right_left.pow_right).mul_right cp.of_mul_right_right
  have e := numbers h
  have l : L ≤ n := by have := h.width;omega
  refine ⟨P,X^(LUCount.c n)*R,hp,(monic_X_pow _).mul hm,by rw [u];ring,c,
    hi.trans (h.ra.trans pa),sp,?_,?_⟩
  · intro p a1 a2 a3
    have w := s p a1 a2 a3
    exact ⟨hi.trans (h.ra.trans w.1),by omega⟩
  unfold rho
  rw [v,Nat.cast_pow,Nat.cast_ofNat]
  apply le_trans _ h.roots
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have : 1 ≤ ((Nat.card F-1:ℕ):ℝ) := by
    have := h.q5
    exact_mod_cast (show 1 ≤ Nat.card F-1 by omega)
  exact pow_le_pow_right₀ this hi

lemma extract (h : Frame F n r a z d L t τ) (he : E.Monic) (hs : PrimeSet n K a z S)
    (ht : t ≤ (S.filter fun p => p ∣ E ∧ ¬p^2 ∣ E).card) : Selected n K a z t E := by
  obtain ⟨T,ht',ct⟩ := Finset.exists_subset_card_eq ht
  have m (p : F[X]) (hp : p ∈ T) := hs p (mem_filter.mp (ht' hp)).1
  have mon : primeSet T := fun p hp => ⟨(m p hp).1,(m p hp).2.1⟩
  have nx : ∀ p ∈ T, 2 ≤ p.natDegree :=
    fun p hp => (numbers h).1.trans (m p hp).2.2.2.1
  obtain ⟨R,hm,eq,c⟩ := decompose he mon nx (fun p hp => (mem_filter.mp (ht' hp)).2)
  let P := ∏ p ∈ T, p
  have dp : P.natDegree=∑ p ∈ T, p.natDegree :=
    natDegree_prod_of_monic _ _ (fun p hp => (mon p hp).1)
  have pm : P.Monic := monic_prod_of_monic _ _ (fun p hp => (mon p hp).1)
  refine ⟨P,R,pm,hm,eq,c,?_,?_,?_,?_⟩
  · obtain ⟨p,hp⟩ := card_pos.mp (ct.symm ▸ h.pos : 0 < T.card)
    exact (m p hp).2.2.2.1.trans (natDegree_le_of_dvd (dvd_prod_of_mem _ hp) pm.ne_zero)
  · rw [dp]
    apply (sum_le_sum (fun p hp => (m p hp).2.2.2.2.1)).trans
    rw [sum_const,smul_eq_mul,ct]
  · have v := count_product mon (fun p hp => (m p hp).2.2.1)
    unfold rho at v
    rw [ct] at v
    exact_mod_cast v
  intro p hp hi dv
  obtain ⟨q,hq,l⟩ := (hi.prime.dvd_finsetProd_iff (fun p : F[X] => p)).mp dv
  have e : p=q := by_contra fun no => sep ⟨hp,hi⟩ (mon q hq) no l
  subst q
  exact ⟨(m p hq).2.2.2.1,(m p hq).2.2.2.2.2⟩

open LUCentral in
lemma tilted_cohort {p : ℕ} (hp : 1 ≤ p)
    (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0) (hq : 5 ≤ Nat.card F)
    (hd : 2 ≤ d) (hpow : (n:ℝ)^2 ≤ (Nat.card F:ℝ)^(d/2))
    (mn : m ≤ n) (hr : 18*radius d ≤ L) (hj : j ∈ Icc L (m-L))
    (τ0 : 0 ≤ τ) (S : Finset F[X])
    (hs : ∀ f ∈ S, f.Monic ∧ Irreducible f ∧ (solutions n K f).card=2 ∧
      2 ≤ f.natDegree ∧ (2*(64*p)+2)*f.natDegree ≤ d ∧ m ≤ Nat.card F^f.natDegree)
    (lo : 16*(p:ℝ) ≤ ∑ f ∈ S, LURough.w f)
    (hi : ∑ f ∈ S, LURough.w f ≤ 17*(p:ℝ))
    (size : radius d/(L:ℝ) ≤ 1/((2:ℝ)^p)^64)
    (enough : ∀ E ∈ mons F (m-j),
      8*p ≤ (S.filter fun f => f ∣ E ∧ ¬f^2 ∣ E).card → ample n b L r K τ E)
    (A : F[X] → F[X]) (ha : ∀ D ∈ mons F m, A D ≠ 0 ∧ (A D).natDegree+1=e+2*(m+b)) :
    cohort (diff n b e r K A) j (m-j) ≤
      (τ+6/((2:ℝ)^p)^8)*((Nat.card F:ℝ)^j * (amount n K b (m-j):ℝ)) := by
  let W := rootWeight n K b
  let Z := fun E : F[X] => (S.filter fun f => f ∣ E ∧ ¬f^2 ∣ E).card
  let q := (Nat.card F:ℝ)
  let s := m-j
  let M := (amount n K b (m-j):ℝ)
  let T := (2:ℝ)^p
  have tp : 0 < T := by unfold T;positivity
  have M0 : 0 ≤ M := Nat.cast_nonneg _
  have q0 : 0 < q := by unfold q;exact_mod_cast (show 0 < Nat.card F by omega)
  have R := (radii d).1
  have l0 : 0 < (L:ℝ) := by linarith
  have lp : 0 < L := by exact_mod_cast l0
  obtain ⟨lj,jm⟩ := mem_Icc.mp hj
  have ls : (L:ℝ) ≤ s := by exact_mod_cast (show L ≤ s by unfold s;omega)
  have u (E : F[X]) (hE : E ∈ mons F (m-j)) :
      (j:ℝ)*(∑ Q ∈ primes F j, diff n b e r K A (E*Q)) ≤
        q^j*(τ*W E+(2*T^8)*(W E*((1:ℝ)/2)^(Z E))) := by
    have pos : 0 ≤ W E := rho_pos ..
    rcases le_or_gt (8*p) (Z E) with v|v
    · apply (fine h2 hn hk hq (by omega) lj (by omega) hE τ0 (enough E hE v) A ha).trans
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    apply (crude h2 hn hk (show 0<j by omega) b e r A (mem_mons.mp hE).1).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_add_of_nonneg_of_le (mul_nonneg τ0 pos)
    have hT : (2:ℝ)^(Z E) ≤ T^8 := by
      unfold T
      rw [←pow_mul,mul_comm p]
      exact pow_le_pow_right₀ (by norm_num) v.le
    change 2*W E ≤ _
    rw [one_div,inv_pow,←div_eq_mul_inv,←mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hT pos]
  have z : ∑ E ∈ mons F (m-j), W E * ((1:ℝ)/2)^(Z E) ≤ 3/T^16*M := by
    have u := lu_medium_split_laplace b h2 hn hk hq hd hpow (m:=m-j) (k:=64*p)
      (by linarith : 18*radius d ≤ (s:ℝ)) (by omega) S
      (fun f hf => by
        obtain ⟨x,y,z,h,l,w⟩ := hs f hf
        exact ⟨x,y,z,h,l,by omega⟩)
    have x : radius d/s ≤ 1/T^64 := (div_le_div_of_nonneg_left
      (by linarith : 0 ≤ radius d) l0 ls).trans size
    have H := small_mass S LURough.w (fun f _ => (LURough.pos f).le)
      (fun f _ => LURough.at_most f) p hp lo hi
      (div_nonneg (by linarith : 0 ≤ radius d) (Nat.cast_nonneg _)) x
    exact u.trans (mul_le_mul_of_nonneg_right H M0)
  rw [cohort,mul_sum]
  apply (sum_le_sum u).trans
  rw [←mul_sum,sum_add_distrib,←mul_sum,←mul_sum]
  have eq : ∑ E ∈ mons F (m-j), W E = M := root_mass_eq ..
  rw [eq]
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 2*T^8)) _)
    (by positivity : 0 ≤ q^j))
  change _ ≤ (τ+6/T^8)*(q^j*M)
  exact le_of_eq (by field_simp;ring)

lemma law {p : ℕ} (hp : 1 ≤ p)
    (h : Frame F n r a z d L (8*p) τ) (hk : K ≠ 0)
    (hd : (2*(64*p)+2)*z ≤ d) (hv : 32*(p:ℝ) ≤ harmonic a z)
    (size : radius d/(L:ℝ) ≤ 1/((2:ℝ)^p)^64) :
    ∑ D ∈ mons F (compressedWidth n), |((cutRoots n K r D).card:ℝ) -
      density F r * rootWeight n K (LUCount.c n) D| ≤
      (2*(τ+6/((2:ℝ)^p)^8)+8*radius d/L+2*L/(compressedWidth n:ℝ)) *
        (amount n K (LUCount.c n) (compressedWidth n):ℝ) := by
  let m := compressedWidth n
  let b := LUCount.c n
  obtain ⟨a2,d2,zn,rn,mn⟩ := numbers h
  let S₀ := (Icc a z).biUnion (LUCover.splitPrimes n K)
  obtain ⟨hs₀,v⟩ := lu_medium_split_supply h.two hk a2 zn h.small
  have v' : 16*(p:ℝ) ≤ ∑ f ∈ S₀, LURough.w f := by
    have he : (∑ f ∈ S₀, 2/(Nat.card F:ℝ)^f.natDegree) = 2*∑ f ∈ S₀, LURough.w f := by
      rw [mul_sum]
      exact sum_congr rfl fun f _ => (show 2/(Nat.card F:ℝ)^f.natDegree =
        2*(1/(Nat.card F:ℝ)^f.natDegree) by ring)
    have vv := hv.trans v
    rw [he] at vv
    linarith only [vv]
  obtain ⟨S,sub,lo,hi⟩ := trim S₀ LURough.w (fun f _ => LURough.at_most f)
    (16*(p:ℝ)) (by positivity) v'
  have hi' : ∑ f ∈ S, LURough.w f ≤ 17*(p:ℝ) := by
    have : 1 ≤ (p:ℝ) := by exact_mod_cast hp
    linarith only [hi,this]
  have hs : PrimeSet n K a z S := fun f hf => hs₀ f (sub hf)
  have good (f) (hf : f ∈ S) :
      f.Monic ∧ Irreducible f ∧ (solutions n K f).card=2 ∧
      2 ≤ f.natDegree ∧ (2*(64*p)+2)*f.natDegree ≤ d ∧ m ≤ Nat.card F^f.natDegree := by
    obtain ⟨x,y,l,k,w,u⟩ := hs f hf
    exact ⟨x,y,l,a2.trans k,(Nat.mul_le_mul_left _ w).trans hd,by unfold m;omega⟩
  have ad (D : F[X]) (hD : D ∈ mons F m) :
      subst2 b D ≠ 0 ∧ (subst2 b D).natDegree+1=n%2+2*(m+b) := by
    obtain ⟨hm,e⟩ := mem_mons.mp hD
    refine ⟨subst2_ne _ hm.ne_zero,?_⟩
    rw [subst2_deg _ hm.ne_zero,e]
    unfold b LUCount.c
    omega
  have vτ := h.tau
  refine LUCentral.total_bound h.two h.hn hk h.q5 d2 h.pow mn h.width
    (by linarith [h.size,(radii d).1]) b (show 0 ≤ τ+6/((2:ℝ)^p)^8 by positivity)
    (LUCentral.diff n b (n%2) r K (subst2 b)) (fun D _ => LUCentral.trivial_bound ..) ?_
  intro j hj
  refine tilted_cohort hp h.two h.hn hk h.q5 d2 h.pow mn h.size hj h.tau S good lo hi' size ?_ _ ad
  intro E hE ht
  exact selected h le_rfl (extract h (mem_mons.mp hE).1 hs ht)

lemma error_control {T q y m L R : ℝ} (ht : 1024 ≤ T)
    (q0 : 0 < q) (q1 : q ≤ T) (y1 : 1 ≤ y)
    (_l0 : 0 < L) (hR : R/L ≤ 1/T^64) (hm : L/m ≤ 1/T^2) :
    2*(1/T^2+6/T^8)+8*R/L+2*L/m ≤ (y/q)/16 := by
  have h1 : 1 ≤ T := by linarith
  have h0 : 0 < T := by linarith
  have h6 : 6/T^8 ≤ 6/T^2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ h1 (by decide))
  have hr : R/L ≤ 1/T^2 :=
    hR.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by decide)))
  have hq : (1:ℝ)/T ≤ y/q :=
    (one_div_le_one_div_of_le q0 q1).trans (div_le_div_of_nonneg_right y1 q0.le)
  have er : (24:ℝ)/T^2 ≤ 1/T/16 := by
    field_simp
    nlinarith
  simp only [div_eq_mul_inv] at h6 hr hm er hq ⊢
  linarith only [h6,hr,hm,er,hq]

lemma roots_control {T Q : ℝ} (ht : 1024 ≤ T) (h : Q ≤ T) :
    32*Q ≤ (1/T^2)^2*T^8 := by
  have ht0 : 0 < T := by linarith
  have h1 : 1 ≤ T := by linarith
  have a : 32*Q ≤ T*T := (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 32)).trans
    (mul_le_mul_of_nonneg_right (by linarith) ht0.le)
  have ex : (1/T^2)^2*T^8 = T^4 := by field_simp
  rw [ex]
  exact a.trans (by rw [←pow_two];exact pow_le_pow_right₀ h1 (by decide))

lemma envelope {v p T : ℕ} (hp : 32 ≤ p) (hv : v < 2048*(p+1))
    (e : T = 2^p) (ea : a=12*v) (ez : z=2^(128*p)*a)
    (ed : d=(2*(64*p)+2)*z) :
    16*d^2+11 ≤ T^512 := by
  have ht : 65536 ≤ T := by
    rw [e]
    exact (show 65536 ≤ 2^16 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have pt : p ≤ T := by
    rw [e]
    suffices ∀ i : ℕ, i < 2^i from (this p).le
    intro i
    induction i with
    | zero => decide
    | succ i ih => rw [pow_succ]; omega
  have ha : a ≤ T^2 := by
    rw [pow_two]
    exact le_trans (b:=65536*T) (by omega) (Nat.mul_le_mul_right _ ht)
  have hz : z ≤ T^130 := by
    rw [ez,show 2^(128*p)=T^128 by rw [e,←pow_mul,mul_comm p]]
    exact (Nat.mul_le_mul_left _ ha).trans_eq (pow_add T 128 2).symm
  have h1 : 2*(64*p)+2 ≤ T^2 := by
    rw [pow_two]
    exact le_trans (b:=65536*T) (by omega) (Nat.mul_le_mul_right _ ht)
  have h2 : d ≤ T^132 := by rw [ed];exact (Nat.mul_le_mul h1 hz).trans_eq (pow_add T 2 130).symm
  have h3 : d^2 ≤ T^264 := (Nat.pow_le_pow_left h2 2).trans_eq (pow_mul T 132 2).symm
  have h4 : 0 < T^264 := pow_pos (by omega) _
  calc
    _ ≤ 65536*T^264 := by omega
    _ ≤ T*T^264 := Nat.mul_le_mul_right _ ht
    _ = T^265 := (pow_succ' ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

lemma scale {p v T : ℕ} (hp : 32 ≤ p) (hv : v < 2048*(p+1))
    (ht : T = 2^p) (hn : T^2048 ≤ n)
    (ea : a=12*v) (ez : z=2^(128*p)*a) (ed : d=(2*(64*p)+2)*z)
    (el : L = T^1024) :
    18*radius d ≤ L ∧ 2*L ≤ compressedWidth n ∧
      radius d/L ≤ 1/((2:ℝ)^p)^64 ∧
      (L:ℝ)/compressedWidth n ≤ 1/((2:ℝ)^p)^2 := by
  have hT : 1024 ≤ T := by
    rw [ht]
    exact (show 1024 ≤ 2^10 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have u := envelope hp hv ht ea ez ed
  have pT : 0 < T := by omega
  have ml : L*T^2 ≤ compressedWidth n := by
    have h0 : 0 < L := by rw [el];positivity
    have h1 : 0 < L*T^2 := by positivity
    have h2 : 1024*(L*T^2) ≤ n := by
      apply le_trans _ hn
      apply le_trans (Nat.mul_le_mul_right _ hT)
      rw [el,←pow_add,←pow_succ']
      exact Nat.pow_le_pow_right pT (by decide)
    unfold compressedWidth LUCount.c
    omega
  have ml' : 2*L ≤ compressedWidth n := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left L (show 2 ≤ T^2 from le_trans (by decide : 2 ≤ 1024^2)
      (Nat.pow_le_pow_left hT 2))).trans ml
  have r1 : 18*(16*d^2+11) ≤ L := by
    apply le_trans (Nat.mul_le_mul (by omega : 18 ≤ T) u)
    rw [el,←pow_succ']
    exact Nat.pow_le_pow_right pT (by decide)
  have r2 : (16*d^2+11)*T^64 ≤ L := by
    apply le_trans (Nat.mul_le_mul_right _ u)
    rw [el,←pow_add]
    exact Nat.pow_le_pow_right pT (by decide)
  have lp : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by rw [el];positivity)
  have mp : 0 < (compressedWidth n:ℝ) := by
    exact_mod_cast (show 0 < compressedWidth n by have : 0 < L := Nat.cast_pos.mp lp;omega)
  have hcast : (2:ℝ)^p = T := by exact_mod_cast ht.symm
  refine ⟨?_,ml',?_,?_⟩
  · unfold radius
    exact_mod_cast r1
  · rw [div_le_div_iff₀ lp (by positivity),one_mul,hcast]
    unfold radius
    exact_mod_cast r2
  · rw [div_le_div_iff₀ mp (by positivity),one_mul,hcast]
    exact_mod_cast ml

lemma parameters (hq : 5 ≤ Nat.card F) (nn : 2^(2048*32) ≤ n)
    (hr : Nat.card F^(4096*r) ≤ n) :
    ∃ p a z d L : ℕ, 32 ≤ p ∧ Nat.card F^r ≤ 2^p ∧
      2 ≤ a ∧ r ≤ a ∧ a ≤ z ∧ d=(2*(64*p)+2)*z ∧
      100*n ≤ Nat.card F^(a/2) ∧ n^2 ≤ Nat.card F^(d/2) ∧
      18*radius d ≤ L ∧ 2*L ≤ compressedWidth n ∧
      radius d/L ≤ 1/((2:ℝ)^p)^64 ∧
      (L:ℝ)/compressedWidth n ≤ 1/((2:ℝ)^p)^2 ∧
      32*(p:ℝ) ≤ harmonic a z := by
  let v := Nat.log 2 n
  have vn : 2048*32 ≤ v := Nat.le_log_of_pow_le (by decide) nn
  let p := v/2048
  have hp : 32 ≤ p := by unfold p;omega
  have h1 : v < 2048*(p+1) := by unfold p;omega
  have n0 : 0 < n := lt_of_lt_of_le (pow_pos (by decide) _) nn
  have ns : 2^v ≤ n := Nat.pow_log_le_self _ n0.ne'
  have sn : n ≤ 2^(v+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have nq : Nat.card F^r ≤ 2^p := by
    apply (Nat.pow_le_pow_iff_left (by decide : 4096 ≠ 0)).mp
    rw [←pow_mul,mul_comm r,←pow_mul]
    exact (hr.trans sn).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have r1 : r ≤ p := by
    by_contra! gt
    have g := Nat.pow_lt_pow_right (show 1 < 2 by decide) gt
    exact g.not_ge ((Nat.pow_le_pow_left (show 2 ≤ Nat.card F by omega) r).trans nq)
  let a := 12*v
  let z := 2^(128*p)*a
  let d := (2*(64*p)+2)*z
  let L := (2^p)^1024
  have az : a ≤ z := Nat.le_mul_of_pos_left a (by positivity)
  have a2 : 2 ≤ a := by unfold a;omega
  have dz : 2*z ≤ d := Nat.mul_le_mul_right _ (by omega : 2 ≤ 2*(64*p)+2)
  have small : 100*n ≤ Nat.card F^(a/2) := by
    apply le_trans (Nat.mul_le_mul (by decide : 100 ≤ 2^7) sn)
    rw [←pow_add]
    apply le_trans (Nat.pow_le_pow_left (by omega : 2 ≤ Nat.card F) _)
    exact Nat.pow_le_pow_right (by omega) (by unfold a;omega)
  have power : n^2 ≤ Nat.card F^(d/2) := by
    apply le_trans (Nat.pow_le_pow_left sn 2)
    rw [←pow_mul]
    apply le_trans (Nat.pow_le_pow_left (by omega : 2 ≤ Nat.card F) _)
    exact Nat.pow_le_pow_right (by omega) (by unfold a at az;omega)
  have big : (2^p)^2048 ≤ n := by
    rw [←pow_mul]
    exact le_trans (Nat.pow_le_pow_right (by decide) (by unfold p;omega)) ns
  obtain ⟨u,w,g,m⟩ := scale (T:=2^p) (z:=z) (a:=a) (d:=d) (L:=L) hp h1 rfl big rfl rfl rfl rfl
  refine ⟨p,a,z,d,L,hp,nq,a2,by unfold a; unfold p at r1; omega,az,rfl,small,power,u,w,g,m,?_⟩
  have he := reach a (32*p) (by omega)
  rw [show 4*(32*p)=128*p by omega,Nat.cast_mul,Nat.cast_ofNat] at he
  exact he

end
end LULogLaw

open Polynomial Finset LUCount LUPoly LUMark Classical in
theorem lu_logarithmic_split_law {F : Type} [Field F] [Fintype F]
    (h2 : (2:F) ≠ 0) (hq : 5 ≤ Nat.card F) :
    ∃ c N : ℕ, 1 ≤ c ∧ ∀ n ≥ N, (n:F) ≠ 0 → ∀ r : ℕ, Nat.card F^(c*r) ≤ n →
      ∀ K : F, K ≠ 0 →
      ∑ D ∈ mons F (compressedWidth n),
        |((cutRoots n K r D).card:ℝ) - (((Nat.card F-1:ℕ):ℝ)^r/(Nat.card F:ℝ)^r) *
          rootWeight n K (LUCount.c n) D| ≤
        (((Nat.card F-1:ℕ):ℝ)^r/(Nat.card F:ℝ)^r)/16 *
          (amount n K (LUCount.c n) (compressedWidth n):ℝ) := open LULogLaw LUPoolGrowth LUMass in by
  refine ⟨4096,2^(2048*32),by decide,?_⟩
  intro n nn hn r hr K hk
  obtain ⟨p,a,z,d,L,hp,nq,a2,ra,az,ed,small,power,u,w,g,m,hv⟩ := parameters hq nn hr
  let T := (2:ℝ)^p
  have ht : 1024 ≤ T := le_trans (by norm_num : (1024:ℝ) ≤ 2^10)
    (pow_le_pow_right₀ (by norm_num) (by omega))
  have hq' : (Nat.card F:ℝ)^r ≤ T := by unfold T;exact_mod_cast nq
  have q0 : 0 < (Nat.card F:ℝ) := by exact_mod_cast (by omega : 0 < Nat.card F)
  have main : 32*((Nat.card F-1:ℕ):ℝ)^r ≤ (1/T^2)^2*2^(8*p) := by
    rw [mul_comm 8 p,pow_mul]
    refine roots_control ht (le_trans ?_ hq')
    exact_mod_cast Nat.pow_le_pow_left (Nat.sub_le (Nat.card F) 1) r
  have rn : 0 < L := by
    exact_mod_cast (show 0 < (L:ℝ) by linarith [LUMass.radii d |>.1])
  have l : d ≤ L := by
    obtain ⟨u1,v1⟩ := LUMass.radii d
    exact_mod_cast (show (d:ℝ) ≤ L by linarith)
  have z2 : 2*z ≤ d := by rw [ed];exact Nat.mul_le_mul_right _ (by omega)
  have t : 2*(8*p)*z ≤ L := by
    apply le_trans _ l
    rw [ed]
    exact Nat.mul_le_mul_right _ (by omega)
  have h : Frame F n r a z d L (8*p) (1/T^2) :=
    ⟨h2,hn,by have : compressedWidth n ≤ n/2 := Nat.sub_le ..;omega,hq,a2,ra,az,z2,
      by exact_mod_cast power,small,u,w,by omega,t,by positivity,main⟩
  have one : 1 ≤ ((Nat.card F-1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ Nat.card F-1 by omega)
  have er := error_control ht (pow_pos q0 r) hq' (one_le_pow₀ (n:=r) one)
    (by exact_mod_cast rn : 0 < (L:ℝ)) g m
  exact (law (by omega : 1 ≤ p) h hk ed.ge hv g).trans
    (mul_le_mul_of_nonneg_right er (Nat.cast_nonneg _))
