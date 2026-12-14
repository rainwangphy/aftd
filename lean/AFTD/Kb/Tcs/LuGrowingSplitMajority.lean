import AFTD.Prelude
import AFTD.Kb.Tcs.LuLayerSplitDiscrepancy
import AFTD.Kb.Tcs.LuMediumSplitSupply
import AFTD.Kb.Tcs.LuPrefixMonicMass
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuLayerConcentrationOfData
import AFTD.Kb.Tcs.LuPooledEarlySplitMajority
import AFTD.Kb.Tcs.LuMediumSplitConcentration
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuSplitPrimeSupply
import AFTD.Kb.Tcs.LuRoughProgressionBound
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuEdgeDivisorMean
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuPooledSurvivorCount
import AFTD.Kb.Tcs.LuMarkedPrimeOneStep
import AFTD.Kb.Tcs.LuMonicMarkedFactorIdentity
import AFTD.Kb.Tcs.Tau
import AFTD.Kb.Tcs.C

/-!
# lu_growing_split_majority

Topic: graphs   Node: be53032de35c

Provenance: helper lemma. Helper for the OP-3475 campaign, arXiv:2612.15984, Conjecture 1. Next step on the general route to lu_girth_of_prefix_majority. The earlier lu_pooled_early_split_majority has a constant cutoff for fixed q.

Write m=compressedWidth n and R=16d²+11. Over a field of order q≥5 with 2,n nonzero and n≥5, let 2≤r≤a≤z≤d/2, n²≤q^floor(d/2), 100n≤q^floor(a/2), 18R≤L≤m/2, t≥1 and 2tz≤L. Write H=∑ from a through z of 1/(2j). For τ≥0 with 32(q−1)^r≤τ² 2^t, 2t≤H and 16(2τ+32/H+1000R/L+2L/m)≤((q−1)/q)^r, the pooled top prefix count at r is at least twice the lower one.
-/

namespace LUPoolGrowth
open Polynomial LUCount LUPoly Finset Classical LUCover LUMark LUMass LUGap
noncomputable section

variable {F : Type} [Field F] [Fintype F] {n r a z d L t i : ℕ} {τ : ℝ} {K : F}

def density (F : Type) [Field F] [Fintype F] (i : ℕ) :=
  ((Nat.card F-1:ℕ):ℝ)^i/(Nat.card F:ℝ)^i

def harmonic (a z : ℕ) := ∑ j ∈ Icc a z, 1/(2*(j:ℝ))

structure Range (F : Type) [Field F] [Fintype F] (n r a z d L t : ℕ) (τ : ℝ) : Prop where
  two : (2:F) ≠ 0
  hn : (n:F) ≠ 0
  n5 : 5 ≤ n
  q5 : 5 ≤ Nat.card F
  r2 : 2 ≤ r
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
  many : 2*(t:ℝ) ≤ harmonic a z
  budget : 16*(2*τ + 32/harmonic a z + 1000*radius d/L + 2*L/(compressedWidth n:ℝ)) ≤ density F r

def PrimeSet (n : ℕ) (K : F) (a z : ℕ) (S : Finset F[X]) : Prop :=
  ∀ p ∈ S, p.Monic ∧ Irreducible p ∧ (solutions n K p).card=2 ∧
    a ≤ p.natDegree ∧ p.natDegree ≤ z ∧ 100*n ≤ Nat.card F^p.natDegree

def Selected (n : ℕ) (K : F) (a z t : ℕ) (E : F[X]) : Prop :=
  ∃ P R : F[X], P.Monic ∧ R.Monic ∧ E=P*R ∧ IsCoprime P (X*R) ∧
    a ≤ P.natDegree ∧ P.natDegree ≤ t*z ∧ (solutions n K P).card=2^t ∧
    ∀ p : F[X], p.Monic → Irreducible p → p ∣ P →
      a ≤ p.natDegree ∧ 100*n ≤ Nat.card F^p.natDegree

def Given (n : ℕ) (K : F) (a z t : ℕ) : Prop :=
  ∃ S : Finset F[X], PrimeSet n K a z S ∧
    harmonic a z ≤ ∑ p ∈ S, 2/(Nat.card F:ℝ)^p.natDegree ∧
    ∀ E : F[X], E.Monic → t ≤ (S.filter fun p => p ∣ E ∧ ¬p^2 ∣ E).card →
      Selected n K a z t E

lemma numbers (h : Range F n r a z d L t τ) :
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

lemma ratio (hq : 5 ≤ Nat.card F) (i : ℕ) :
    4*density F i ≤ 5*density F (i+1) := by
  have v : 0 < (Nat.card F:ℝ) := by exact_mod_cast (show 0 < Nat.card F by omega)
  have k : 4*(Nat.card F:ℝ) ≤ 5*((Nat.card F-1:ℕ):ℝ) := by
    exact_mod_cast (show 4*Nat.card F ≤ 5*(Nat.card F-1) by omega)
  unfold density
  rw [pow_succ,pow_succ (Nat.card F:ℝ)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right k
    (by positivity : 0 ≤ ((Nat.card F-1:ℕ):ℝ)^i)]

lemma selected (h : Range F n r a z d L t τ) (hi : i ≤ r) {E : F[X]}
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

end
end LUPoolGrowth

namespace LUPoolGrowth
open Polynomial LUCount LUPoly Finset Classical LUCover LUMark LUMass LUGap
noncomputable section

variable {F : Type} [Field F] [Fintype F] {n r a z d L t i : ℕ} {τ : ℝ} {K : F}

variable {T S : Finset F[X]} {E : F[X]}

lemma count_product (mon : primeSet T) (two : ∀ p ∈ T, (solutions n K p).card=2) :
    rho n K (∏ p ∈ T, p) = 2^T.card := by
  induction T using Finset.induction_on with
  | empty => simp [rho_one]
  | @insert a T ha ih =>
    have ha' := mon a (mem_insert_self _ _)
    have u : primeSet T := fun p hp => mon p (mem_insert_of_mem hp)
    have cop : IsCoprime a (∏ p ∈ T, p) := IsCoprime.prod_right fun p hp =>
      ha'.2.coprime_iff_not_dvd.mpr (sep ha' (u p hp) (by rintro rfl;contradiction))
    have va : rho n K a=2 := by unfold rho;rw [two a (mem_insert_self _ _)];norm_num
    rw [prod_insert ha,rho_mul _ _ _ _ ha'.1 (monic_prod_of_monic _ _ fun p hp => (u p hp).1) cop,
      ih u (fun p hp => two p (mem_insert_of_mem hp)),va,card_insert_of_notMem ha,pow_succ,mul_comm]

lemma decompose (he : E.Monic) (mon : primeSet T) (nx : ∀ p ∈ T, 2 ≤ p.natDegree)
    (once : ∀ p ∈ T, p ∣ E ∧ ¬p^2 ∣ E) :
    ∃ R : F[X], R.Monic ∧ E=(∏ p ∈ T, p)*R ∧ IsCoprime (∏ p ∈ T, p) (X*R) := by
  obtain ⟨R,eq⟩ := (LURough.prod_iff mon E).mpr fun p hp => (once p hp).1
  refine ⟨R,(monic_prod_of_monic T _ fun p hp => (mon p hp).1).of_mul_monic_left
    (by rwa [←eq]),eq,?_⟩
  apply IsCoprime.prod_left
  intro p hp
  have l := mon p hp
  apply l.2.coprime_iff_not_dvd.mpr
  intro dv
  rcases l.2.prime.dvd_mul.mp dv with x|x
  · have e := natDegree_le_of_dvd x X_ne_zero
    rw [natDegree_X] at e
    have := nx p hp
    omega
  apply (once p hp).2
  rw [eq,pow_two]
  exact mul_dvd_mul (dvd_prod_of_mem _ hp) x

lemma take (h : Range F n r a z d L t τ) (he : E.Monic) (hs : PrimeSet n K a z S)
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
  obtain ⟨q,hq,l⟩ := (hi.prime.dvd_finset_prod_iff (fun p : F[X] => p)).mp dv
  have e : p=q := by_contra fun no => sep ⟨hp,hi⟩ (mon q hq) no l
  subst q
  exact ⟨(m p hq).2.2.2.1,(m p hq).2.2.2.2.2⟩

end
end LUPoolGrowth

namespace LUPoolGrowth
open Polynomial LUCount LUPoly Finset Classical LUCover LUMark LUMass LUGap
noncomputable section

variable {F : Type} [Field F] [Fintype F] {n r a z d L t i : ℕ} {τ : ℝ} {K : F}

def count (n : ℕ) (K : F) (i : ℕ) : ℕ :=
  ∑ D ∈ mons F (compressedWidth n), (cutRoots n K i D).card

lemma strong (h : Range F n r a z d L t τ) (hi : i ≤ r) (hk : K ≠ 0)
    (given : Given n K a z t) :
    ∑ D ∈ mons F (compressedWidth n), |((cutRoots n K i D).card:ℝ) -
      density F i * rootWeight n K (LUCount.c n) D| ≤
      (2*τ+32/harmonic a z+1000*radius d/L+2*L/(compressedWidth n:ℝ)) *
        (amount n K (LUCount.c n) (compressedWidth n):ℝ) := by
  obtain ⟨S,hs,hB,v⟩ := given
  let m := compressedWidth n
  let b := LUCount.c n
  let B := ∑ p ∈ S, 2/(Nat.card F:ℝ)^p.natDegree
  have h0 : 0 < harmonic a z := by
    have : 0 < (t:ℝ) := by exact_mod_cast h.pos
    linarith only [h.many,this]
  have B0 : 0 < B := h0.trans_le hB
  obtain ⟨a2,d2,zn,rn,mn⟩ := numbers h
  have u (E : F[X]) (he : E.Monic) (_ : L ≤ E.natDegree) (_ : E.natDegree ≤ m-L)
      (x : B ≤ 2*((S.filter fun p => p ∣ E ∧ ¬p^2 ∣ E).card:ℝ)) :
      LUCentral.ample n b L i K τ E := by
    apply selected h hi
    apply v E he
    have y := h.many.trans (hB.trans x)
    exact_mod_cast (le_of_mul_le_mul_left y (by norm_num : (0:ℝ)<2))
  have s (p : F[X]) (hp : p ∈ S) :
      p.Monic ∧ Irreducible p ∧ (solutions n K p).card=2 ∧
      2 ≤ p.natDegree ∧ 2*p.natDegree ≤ d ∧ m ≤ Nat.card F^p.natDegree := by
    obtain ⟨x,y,l,k,w,f⟩ := hs p hp
    have := h.zd
    unfold m
    exact ⟨x,y,l,by omega,by omega,by omega⟩
  have ad (D : F[X]) (hd : D ∈ mons F m) :
      subst2 b D ≠ 0 ∧ (subst2 b D).natDegree+1=n%2+2*(m+b) := by
    obtain ⟨hm,e⟩ := mem_mons.mp hd
    refine ⟨subst2_ne _ hm.ne_zero,?_⟩
    rw [subst2_deg _ hm.ne_zero,e]
    unfold b LUCount.c
    omega
  have y := lu_layer_split_discrepancy h.two h.hn hk h.q5 d2 h.pow mn h.width h.size
    h.tau S s B0 rfl u (subst2 b) ad
  have err : 2*τ+32/B+1000*radius d/L+2*L/(m:ℝ) ≤
      2*τ+32/harmonic a z+1000*radius d/L+2*L/(m:ℝ) := by
    have z : 32/B ≤ 32/harmonic a z := div_le_div_of_nonneg_left (by norm_num) h0 hB
    linarith only [z]
  apply le_trans _ (y.trans (mul_le_mul_of_nonneg_right err (Nat.cast_nonneg _)))
  exact le_rfl

lemma approx (h : Range F n r a z d L t τ) (hi : i ≤ r) (hk : K ≠ 0)
    (given : Given n K a z t) :
    |(count n K i:ℝ)-density F i * (amount n K (LUCount.c n) (compressedWidth n):ℝ)| ≤
      density F r/16 * (amount n K (LUCount.c n) (compressedWidth n):ℝ) := by
  have y := strong h hi hk given
  have err : 2*τ+32/harmonic a z+1000*radius d/L+2*L/(compressedWidth n:ℝ) ≤
      density F r/16 := by linarith only [h.budget]
  unfold count
  rw [Nat.cast_sum,←root_mass_eq,monicMass,mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  have eq := root_mass_eq n (LUCount.c n) (compressedWidth n) K
  unfold monicMass at eq
  rw [eq]
  apply le_trans _ (y.trans (mul_le_mul_of_nonneg_right err (Nat.cast_nonneg _)))
  exact le_rfl

lemma comparison (h : Range F n r a z d L t τ) (hk : K ≠ 0) (given : Given n K a z t) :
    2*count n K (r-1) ≤ 3*count n K r := by
  have u := abs_le.mp (approx h (Nat.sub_le r 1) hk given)
  have v := abs_le.mp (approx h (le_refl r) hk given)
  have c := ratio h.q5 (r-1)
  rw [Nat.sub_add_cancel (by have := h.r2;omega)] at c
  have l := mul_le_mul_of_nonneg_right c
    (Nat.cast_nonneg (α:=ℝ) (amount n K (LUCount.c n) (compressedWidth n)))
  have p : 0 ≤ density F r * (amount n K (LUCount.c n) (compressedWidth n):ℝ) := by
    unfold density;positivity
  exact_mod_cast (show 2*(count n K (r-1):ℝ) ≤ 3*(count n K r:ℝ) by
    linarith only [u.2,v.1,l,p])

lemma finish (h : Range F n r a z d L t τ)
    (primes : ∀ K : F, K ≠ 0 → Given n K a z t) :
    2*prefixPool F n r false ≤ prefixPool F n r true := by
  have rn := (numbers h).2.2.2.1
  have r2 := h.r2
  have n3 := h.n5
  have p : 2*prefixPool F n (r-1) true ≤ 3*prefixPool F n r true := by
    rw [←lu_prefix_monic_mass h.two (by omega),←lu_prefix_monic_mass h.two (by omega),mul_sum,mul_sum]
    apply sum_le_sum
    intro K hk
    exact comparison h (mem_erase.mp hk).1 (primes K (mem_erase.mp hk).1)
  have b := (lu_pooled_prefix_balance h.two (show r-1+1<n by omega)).2
  have u := (lu_pooled_prefix_balance h.two (show r-2+1<n by omega)).1
  rw [show r-1+1=r by omega] at b
  rw [show r-2+1=r-1 by omega] at u
  omega

end
end LUPoolGrowth

namespace LUPoolGrowth
open Polynomial LUCount LUPoly Finset Classical LUCover LUMark LUMass LUGap
noncomputable section

variable {F : Type} [Field F] [Fintype F] {n r a z d L t i : ℕ} {τ : ℝ} {K : F}

lemma given (h : Range F n r a z d L t τ) (hk : K ≠ 0) :
    Given n K a z t := by
  have num := numbers h
  have hz := num.2.2.1
  have hS := lu_medium_split_supply h.two hk num.1 hz h.small
  let S := (Icc a z).biUnion (LUCover.splitPrimes n K)
  refine ⟨S,hS.1,hS.2,?_⟩
  intro E he et
  exact LUPoolGrowth.take h he hS.1 et

end
end LUPoolGrowth

open Finset LUMass LUGap LUMark in
theorem lu_growing_split_majority {F : Type} [Field F] [Fintype F] {n r a z d L t : ℕ}
    {τ : ℝ} (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hn5 : 5 ≤ n) (hq : 5 ≤ Nat.card F)
    (hr : 2 ≤ r) (ra : r ≤ a) (az : a ≤ z) (zd : 2*z ≤ d)
    (hpow : (n:ℝ)^2 ≤ (Nat.card F:ℝ)^(d/2)) (hs : 100*n ≤ Nat.card F^(a/2))
    (hL : 18*radius d ≤ L) (hm : 2*L ≤ compressedWidth n)
    (ht : 0 < t) (tl : 2*t*z ≤ L) (τ0 : 0 ≤ τ)
    (hsize : 32*((Nat.card F-1:ℕ):ℝ)^r ≤ τ^2*2^t)
    (harm : 2*(t:ℝ) ≤ ∑ j ∈ Icc a z, 1/(2*(j:ℝ)))
    (budget : 16*(2*τ + 32/(∑ j ∈ Icc a z, 1/(2*(j:ℝ))) + 1000*radius d/L +
        2*L/(compressedWidth n:ℝ)) ≤ ((Nat.card F-1:ℕ):ℝ)^r/(Nat.card F:ℝ)^r) :
    2*prefixPool F n r false ≤ prefixPool F n r true := by
  classical
  have h : LUPoolGrowth.Range F n r a z d L t τ :=
    ⟨h2,hn,hn5,hq,hr,ra,az,zd,hpow,hs,hL,hm,ht,tl,τ0,hsize,harm,budget⟩
  apply LUPoolGrowth.finish h
  exact fun _ hk => LUPoolGrowth.given h hk
