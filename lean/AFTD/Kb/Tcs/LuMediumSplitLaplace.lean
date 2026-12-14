import AFTD.Prelude
import AFTD.Kb.Tcs.LuMediumSplitConcentration
import AFTD.Kb.Tcs.LuRoughProgressionBound
import AFTD.Kb.Tcs.LuRootLayerConcentration
import AFTD.Kb.Tcs.LuLayerConcentrationOfData
import AFTD.Kb.Tcs.LuMarkedPrimeOneStep
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuEdgeDivisorMean
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuGrowingSplitMajority
import AFTD.Kb.Tcs.LuMonicMarkedFactorIdentity
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# lu_medium_split_laplace

Topic: graphs   Node: 20ee3c2138c1

Provenance: helper lemma. Helper for the OP-3475 campaign, arXiv:2612.15984, Conjecture 1. Exponential lower tail estimate for the factor-selection step of the OP-3475 route, aimed at prefixes of logarithmic length.

In the setting of lu_medium_split_concentration let k be natural, additionally restrict (2k+2) deg p≤d, and write w_p=q^(−deg p). For a degree-m monic E let Z count the selected split primes occurring exactly once. Under the root weights at X^b E, the mean of 2^(−Z) is at most ∏(1−w_p) + (∑ w_p)^(2k+1)/(2k+1)! + 32(R/m)∏(1+w_p), expressed after multiplying by the total mass.
-/

namespace LUTilt
open Polynomial LUCount LUPoly Finset Classical LUMark LUMass
noncomputable section

variable {I : Type} {p : I} {S : Finset I}

def cut (k : ℕ) (S : Finset I) (w : I → ℝ) :=
  ∑ T ∈ S.powerset, if T.card < k then ∏ i ∈ T, -w i else 0

def symmSum (k : ℕ) (S : Finset I) (w : I → ℝ) :=
  ∑ T ∈ S.powerset, if T.card=k then ∏ i ∈ T, w i else 0

def gap (k : ℕ) (S : Finset I) (w : I → ℝ) :=
  (-1:ℝ)^k * ((∏ p ∈ S, (1-w p))-cut k S w)

lemma add_cut (hp : p ∉ S) (k : ℕ) (w : I → ℝ) :
    cut (k+1) (insert p S) w=cut (k+1) S w-w p*cut k S w := by
  unfold cut
  rw [sum_powerset_insert hp,sub_eq_add_neg,←neg_mul,mul_sum]
  congr 1
  refine sum_congr rfl fun T hT => ?_
  have a := notMem_mono (mem_powerset.mp hT) hp
  rw [card_insert_of_notMem a,prod_insert a]
  simp only [Nat.succ_lt_succ_iff]
  split <;> simp

lemma add_symm (hp : p ∉ S) (k : ℕ) (w : I → ℝ) :
    symmSum (k+1) (insert p S) w=symmSum (k+1) S w+w p*symmSum k S w := by
  unfold symmSum
  rw [sum_powerset_insert hp,mul_sum]
  congr 1
  refine sum_congr rfl fun T hT => ?_
  have a := notMem_mono (mem_powerset.mp hT) hp
  rw [card_insert_of_notMem a,prod_insert a]
  simp only [Nat.succ_inj]
  split <;> simp

lemma symm_zero (S : Finset I) (w : I → ℝ) : symmSum 0 S w=1 := by
  unfold symmSum
  simp only [card_eq_zero]
  simp

lemma bonferroni (S : Finset I) (w : I → ℝ) (h : ∀ p ∈ S, 0 ≤ w p ∧ w p ≤ 1) (k : ℕ) :
    0 ≤ gap k S w ∧ gap k S w ≤ symmSum k S w := by
  induction S using Finset.induction_on generalizing k with
  | empty =>
    cases k <;> simp [gap,cut,symmSum]
  | @insert p S hp ih =>
    have u := h p (mem_insert_self ..)
    have v := ih (fun i a => h i (mem_insert_of_mem a))
    cases k with
    | zero =>
      rw [symm_zero]
      simp only [gap,pow_zero,one_mul,cut,Nat.not_lt_zero,if_false,sum_const_zero,sub_zero]
      exact ⟨prod_nonneg fun i a => sub_nonneg.mpr (h i a).2,
        prod_le_one (fun i a => sub_nonneg.mpr (h i a).2)
          (fun i a => sub_le_self _ (h i a).1)⟩
    | succ k =>
      have e : gap (k+1) (insert p S) w=gap (k+1) S w+w p*gap k S w := by
        unfold gap
        rw [prod_insert hp,add_cut hp,pow_succ]
        ring
      rw [e,add_symm hp]
      exact ⟨add_nonneg (v _).1 (mul_nonneg u.1 (v _).1),
        add_le_add (v _).2 (mul_le_mul_of_nonneg_left (v _).2 u.1)⟩

lemma tangent (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    x^(k+1)+((k:ℝ)+1)*y*x^k ≤ (y+x)^(k+1) := by
  induction k with
  | zero => simp [add_comm]
  | succ k ih =>
    rw [Nat.cast_succ,pow_succ _ (k+1),pow_succ (y+x) (k+1)]
    have e := mul_le_mul_of_nonneg_right ih (add_nonneg hy hx)
    rw [pow_succ x k] at e ⊢
    linarith only [e,show 0 ≤ ((k:ℝ)+1)*y^2*x^k by positivity]

lemma elem (S : Finset I) (w : I → ℝ) (h : ∀ p ∈ S, 0 ≤ w p) (k : ℕ) :
    (k.factorial:ℝ) * symmSum k S w ≤ (∑ p ∈ S,w p)^k := by
  induction S using Finset.induction_on generalizing k with
  | empty =>
    cases k <;> simp [symmSum]
  | @insert p S hp ih =>
    have u := h p (mem_insert_self ..)
    have h' := fun i (a : i ∈ S) => h i (mem_insert_of_mem a)
    cases k with
    | zero => simp [symm_zero]
    | succ k =>
      rw [add_symm hp,sum_insert hp]
      apply le_trans _ (tangent _ _ (sum_nonneg h') u k)
      have e := ih h' (k+1)
      have a := mul_le_mul_of_nonneg_left (ih h' k)
        (by positivity : 0 ≤ ((k:ℝ)+1)*w p)
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at e ⊢
      linarith only [a,e]

end
end LUTilt

namespace LUTilt
open Polynomial LUCount LUPoly Finset Classical LUMark LUMass
noncomputable section

variable {I J : Type}

lemma upper (S : Finset I) (w : I → ℝ) (h : ∀ p ∈ S, 0 ≤ w p ∧ w p ≤ 1) (k : ℕ) :
    cut (2*k+1) S w ≤ (∏ i ∈ S, (1-w i)) +
      (∑ i ∈ S, w i)^(2*k+1) / ((2*k+1).factorial:ℝ) := by
  have v := (bonferroni S w h (2*k+1)).2
  rw [gap,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul,neg_one_mul] at v
  have t : symmSum (2*k+1) S w ≤ (∑ i ∈ S, w i)^(2*k+1) / ((2*k+1).factorial:ℝ) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact elem S w (fun i hi => (h i hi).1) _
  linarith only [v,t]

lemma estimate (T : Finset J) (S : Finset I) (w : I → ℝ) (f : J → I → ℝ)
    (W : J → ℝ) (W0 : ∀ j ∈ T, 0 ≤ W j) (A C : ℝ) (A0 : 0 ≤ A) (C0 : 0 ≤ C)
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ 1)
    (hf : ∀ j ∈ T, ∀ i ∈ S, 0 ≤ f j i ∧ f j i ≤ 1)
    (k : ℕ) (test : ∀ U ⊆ S, U.card ≤ 2*k →
      |(∑ j ∈ T, W j * ∏ i ∈ U, f j i) - A*(∏ i ∈ U, w i)| ≤
        C*A*(∏ i ∈ U, w i)) :
    ∑ j ∈ T, W j * (∏ i ∈ S, (1-f j i)) ≤
      ((∏ i ∈ S, (1-w i)) + (∑ i ∈ S, w i)^(2*k+1) / ((2*k+1).factorial:ℝ) +
        C * ∏ i ∈ S, (1+w i))*A := by
  have low (j : J) (hj : j ∈ T) : (∏ i ∈ S, (1-f j i)) ≤ cut (2*k+1) S (f j) := by
    have v := (bonferroni S _ (hf j hj) (2*k+1)).1
    rw [gap,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul,neg_one_mul] at v
    linarith
  apply (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (low j hj) (W0 j hj)).trans
  apply le_trans (b:=(cut (2*k+1) S w+C*∏ i ∈ S,(1+w i))*A)
  · have e : ∏ i ∈ S, (1+w i) = ∑ U ∈ S.powerset, ∏ i ∈ U, w i := by
      simp_rw [add_comm (1:ℝ)]
      rw [prod_add]
      simp
    unfold cut
    simp_rw [e,mul_sum]
    rw [sum_comm,←sum_add_distrib,sum_mul]
    refine sum_le_sum fun U hU => ?_
    have sub := mem_powerset.mp hU
    have u0 := prod_nonneg (s:=U) (f:=w) (fun i hi => (hw i (sub hi)).1)
    by_cases n : U.card < 2*k+1
    · simp only [if_pos n,prod_neg]
      have t := test U sub (by omega)
      rw [abs_le] at t
      rw [sum_congr rfl (g:=fun j => (-1:ℝ)^U.card*(W j*∏ i ∈ U, f j i))
        (fun j _ => by ring),←mul_sum]
      rcases Nat.even_or_odd U.card with h|h
      · rw [h.neg_one_pow];linarith only [t.2]
      · rw [h.neg_one_pow];linarith only [t.1]
    simp only [if_neg n,mul_zero,sum_const_zero,zero_mul,zero_add]
    positivity
  · exact mul_le_mul_of_nonneg_right (add_le_add_left (upper S w hw k) _) A0

end
end LUTilt

namespace LUTilt
open Polynomial LUCount LUPoly Finset Classical LUMark LUMass
noncomputable section

variable {F : Type} [Field F] [Fintype F] {m n d k b : ℕ} {K : F} {T S : Finset F[X]}

def hit (E p : F[X]) : ℝ := if p ∣ E ∧ ¬p^2 ∣ E then 1/2 else 0
def clean (T : Finset F[X]) (V : F[X]) : Prop := ∀ p ∈ T, ¬p ∣ V

lemma once (u : primeSet T) (V : F[X]) :
    (∀ p ∈ T, p ∣ V*(∏ p ∈ T,p) ∧ ¬p^2 ∣ V*(∏ p ∈ T,p)) ↔ clean T V := by
  constructor
  · intro h p hp dv
    apply (h p hp).2
    rw [pow_two]
    exact mul_dvd_mul dv (dvd_prod_of_mem _ hp)
  intro h p hp
  refine ⟨dvd_mul_of_dvd_right (dvd_prod_of_mem _ hp) _,?_⟩
  rw [←mul_prod_erase _ _ hp,mul_left_comm,pow_two,mul_dvd_mul_iff_left (u p hp).1.ne_zero]
  intro d
  have v := ((u p hp).2.prime.dvd_mul.mp d).resolve_left (h p hp)
  obtain ⟨q,hq,dq⟩ := ((u p hp).2.prime.dvd_finset_prod_iff (fun q : F[X] => q)).mp v
  exact sep (u p hp) (u q (mem_of_mem_erase hq)) (Ne.symm (mem_erase.mp hq).1) dq

lemma joint (u : primeSet T) (v : ∀ p ∈ T, (solutions n K p).card=2 ∧ 2 ≤ p.natDegree)
    (deg : (∏ p ∈ T, p).natDegree ≤ m) (b : ℕ) :
    ∑ E ∈ mons F m, rootWeight n K b E * (∏ p ∈ T, hit E p) =
        ∑ V ∈ (mons F (m-(∏ p ∈ T,p).natDegree)).filter (clean T), rootWeight n K b V := by
  let P := ∏ p ∈ T,p
  let W := rootWeight n K b
  have pm : P.Monic := monic_prod_of_monic _ _ (fun p hp => (u p hp).1)
  have eq : (∑ E ∈ mons F m, W E * (∏ p ∈ T, hit E p)) =
      ∑ E ∈ (mons F m).filter (P ∣ ·), W E * (∏ p ∈ T, hit E p) := by
    symm
    apply sum_subset (filter_subset ..)
    intro E hE h
    have z : ¬P ∣ E := fun d => h (mem_filter.mpr ⟨hE,d⟩)
    unfold P at z
    rw [LURough.prod_iff u] at z
    push Not at z
    obtain ⟨p,hp,no⟩ := z
    rw [prod_eq_zero hp (by simp [hit,no]),mul_zero]
  rw [eq,LUMedium.remove pm deg,sum_filter]
  refine sum_congr rfl fun V hV => ?_
  unfold hit
  rw [prod_ite_zero,prod_const]
  unfold P
  simp only [once u]
  split
  next h =>
    have c : IsCoprime (X^b*V) P := by
      apply IsCoprime.prod_right
      intro p hp
      apply IsCoprime.symm
      apply (u p hp).2.coprime_iff_not_dvd.mpr
      intro dv
      have x := (u p hp).2.prime.dvd_of_dvd_pow (((u p hp).2.prime.dvd_mul.mp dv).resolve_right (h p hp))
      have le := natDegree_le_of_dvd x X_ne_zero
      rw [natDegree_X] at le
      have := (v p hp).2
      omega
    have sz : rho n K P = 2^T.card := LUPoolGrowth.count_product u (fun p hp => (v p hp).1)
    unfold W rootWeight
    rw [←mul_assoc,rho_mul n K _ P ((monic_X_pow b).mul (mem_mons.mp hV).1) pm c,
      sz,mul_assoc,←mul_pow]
    norm_num
  rw [mul_zero]

lemma omit_one (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0) (u : primeSet T)
    (hdeg : ∀ p ∈ T, p.natDegree ≤ m) (b : ℕ) :
    (amount n K b m:ℝ) - (∑ p ∈ T, 2*(amount n K b (m-p.natDegree):ℝ)) ≤
      ∑ V ∈ (mons F m).filter (clean T), rootWeight n K b V := by
  let W := rootWeight n K b
  have h : ∑ V ∈ mons F m, W V ≤
      (∑ V ∈ (mons F m).filter (clean T), W V) +
      ∑ p ∈ T, ∑ V ∈ (mons F m).filter (p ∣ ·), W V := by
    simp_rw [sum_filter]
    rw [sum_comm (s:=T),←sum_add_distrib]
    refine sum_le_sum fun V hV => ?_
    have z : 0 ≤ W V := rho_pos ..
    have nn (p : F[X]) (_ : p ∈ T) : 0 ≤ if p ∣ V then W V else 0 := by split <;> first | assumption | exact le_rfl
    split
    · exact le_add_of_nonneg_right (sum_nonneg nn)
    next no =>
      unfold clean at no
      push Not at no
      obtain ⟨p,hp,d⟩ := no
      rw [zero_add]
      exact le_trans (by rw [if_pos d]) (single_le_sum nn hp)
  have v := sum_le_sum (fun p hp => LUMedium.mark_upper h2 hn hk (u p hp) (hdeg p hp) b)
  rw [sub_le_iff_le_add,←root_mass_eq,monicMass]
  exact h.trans (add_le_add_right v _)

end
end LUTilt

namespace LUTilt
open Polynomial LUCount LUPoly Finset Classical LUMark LUMass
noncomputable section

variable {F : Type} [Field F] [Fintype F] {m n d k b : ℕ} {K : F} {T S : Finset F[X]}

lemma compare (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0) (hq : 5 ≤ Nat.card F)
    (hd : 2 ≤ d) (hpow : (n:ℝ)^2 ≤ (Nat.card F:ℝ)^(d/2))
    (hr : 18*radius d ≤ m) (mn : m ≤ n) (b : ℕ)
    (u : primeSet T) (v : ∀ p ∈ T, (solutions n K p).card=2 ∧ 2 ≤ p.natDegree ∧
      (T.card+1)*p.natDegree ≤ d ∧ m ≤ Nat.card F^p.natDegree) :
    |(∑ E ∈ mons F m, rootWeight n K b E * ∏ p ∈ T, hit E p) -
      (amount n K b m:ℝ)*(∏ p ∈ T, LURough.w p)| ≤
      32*(radius d/m)*(amount n K b m:ℝ)*(∏ p ∈ T, LURough.w p) := by
  let P := ∏ p ∈ T,p
  let j := P.natDegree
  let q := (Nat.card F:ℝ)
  let C := radius d/m
  let A := (amount n K b m:ℝ)
  have q0 : 0 < q := by unfold q;exact_mod_cast (show 0<Nat.card F by omega)
  obtain ⟨r1,rd⟩ := radii d
  have m0 : 0 < (m:ℝ) := by linarith
  have dm : d ≤ m := by exact_mod_cast (show (d:ℝ) ≤ m by linarith)
  have eq : j=∑ p ∈ T, p.natDegree := natDegree_prod_of_monic _ _ fun p hp => (u p hp).1
  have jplus (p : F[X]) (hp : p ∈ T) : j+p.natDegree ≤ d := by
    obtain ⟨s,hs,le⟩ := exists_max_image T natDegree ⟨p,hp⟩
    have cmp := le p hp
    have a := sum_le_sum le
    rw [sum_const,smul_eq_mul] at a
    have y := (v s hs).2.2.1
    rw [add_mul,one_mul] at y
    omega
  have jd : j ≤ d := by
    rcases T.eq_empty_or_nonempty with e|⟨p,hp⟩
    · rw [eq,e,sum_empty];exact Nat.zero_le _
    have := jplus p hp
    omega
  have ct : (T.card:ℝ) ≤ radius d := by
    have z : T.card ≤ j := by
      rw [eq]
      simpa using sum_le_sum (s:=T) (fun p hp => (show 1 ≤ p.natDegree from
        (by have := (v p hp).2.1;omega)))
    exact le_trans (by exact_mod_cast (z.trans jd)) rd
  have near (l : ℕ) (hl : l ≤ d) :=
    LUMedium.amount_near h2 hn hk hq hd hpow (by linarith : 2*radius d ≤ m) mn hl b
  have c0 : 0 ≤ C := div_nonneg (by linarith) m0.le
  have c1 : 18*C ≤ 1 := by unfold C;rw [←mul_div_assoc,div_le_iff₀ m0,one_mul];exact hr
  let R := A/q^j
  have r0 : 0 ≤ R := by unfold R A;positivity
  have cost (p : F[X]) (hp : p ∈ T) :
      2*(amount n K b (m-j-p.natDegree):ℝ) ≤ 4*R/m := by
    have z := (near _ (jplus p hp)).2
    change (amount n K b (m-(j+p.natDegree)):ℝ) ≤ (1+18*C)*A/q^(j+p.natDegree) at z
    rw [←Nat.sub_sub,pow_add,←div_div,mul_div_assoc] at z
    have l : (m:ℝ) ≤ q^p.natDegree := by unfold q;exact_mod_cast (v p hp).2.2.2
    apply (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [←mul_div_assoc]
    apply le_trans _ (div_le_div_of_nonneg_left (by positivity : 0 ≤ 4*R) m0 l)
    apply div_le_div_of_nonneg_right _ (by positivity)
    change 2*((1+18*C)*R) ≤ 4*R
    linarith only [mul_le_mul_of_nonneg_right c1 r0]
  rw [joint u (fun p hp => ⟨(v p hp).1,(v p hp).2.1⟩) (jd.trans dm) b,LURough.weight_prod u]
  have y : LURough.w P = 1/q^j := rfl
  rw [y]
  have z : A*(1/q^j)=R := by unfold R;ring
  change |(∑ V ∈ (mons F (m-j)).filter (clean T), rootWeight n K b V)-A*(1/q^j)| ≤
    32*C*A*(1/q^j)
  rw [mul_assoc (32*C),z,abs_le]
  have nearJ : (1-18*C)*R ≤ (amount n K b (m-j):ℝ) ∧ (amount n K b (m-j):ℝ) ≤ (1+18*C)*R := by
    unfold R
    rw [←mul_div_assoc (1-18*C),←mul_div_assoc (1+18*C)]
    exact near j jd
  constructor
  · have h := omit_one h2 hn hk (m:=m-j) u (fun p hp => by have := jplus p hp;omega) b
    have c : ∑ p ∈ T, 2*(amount n K b (m-j-p.natDegree):ℝ) ≤ 4*C*R := by
      apply (sum_le_sum cost).trans
      rw [sum_const,nsmul_eq_mul]
      apply le_trans (mul_le_mul_of_nonneg_right ct (by positivity : 0 ≤ 4*R/m))
      unfold C
      exact le_of_eq (by ring)
    linarith only [nearJ.1,c,h,mul_nonneg c0 r0]
  · have upper : (∑ V ∈ (mons F (m-j)).filter (clean T), rootWeight n K b V) ≤
        (amount n K b (m-j):ℝ) := by
      rw [←root_mass_eq,monicMass]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => rho_pos ..
    linarith only [upper,nearJ.2,mul_nonneg c0 r0]

end
end LUTilt

open Polynomial Finset LUCount LUPoly LUMass LUMark Classical in
theorem lu_medium_split_laplace {F : Type} [Field F] [Fintype F]
    {K : F} {n m d k : ℕ} (b : ℕ)
    (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0) (hq : 5 ≤ Nat.card F)
    (hd : 2 ≤ d) (hpow : (n:ℝ)^2 ≤ (Nat.card F:ℝ)^(d/2))
    (hr : 18*radius d ≤ m) (mn : m ≤ n) (S : Finset F[X])
    (hs : ∀ p ∈ S, p.Monic ∧ Irreducible p ∧ (solutions n K p).card=2 ∧
      2 ≤ p.natDegree ∧ (2*k+2)*p.natDegree ≤ d ∧ m ≤ Nat.card F^p.natDegree) :
    let w := fun p : F[X] => 1/(Nat.card F:ℝ)^p.natDegree
    let Z := fun E : F[X] => (S.filter fun p => p ∣ E ∧ ¬p^2 ∣ E).card
    ∑ E ∈ mons F m, rootWeight n K b E * ((1:ℝ)/2)^(Z E) ≤
      ((∏ p ∈ S, (1-w p)) + (∑ p ∈ S, w p)^(2*k+1)/((2*k+1).factorial:ℝ) +
        32*(radius d/m)*(∏ p ∈ S, (1+w p))) * (amount n K b m:ℝ) := by
  intro w Z
  have u : primeSet S := fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩
  have r0 : 0 ≤ radius d := by linarith [(radii d).1]
  have law := LUTilt.estimate (mons F m) S LURough.w LUTilt.hit (rootWeight n K b)
    (fun _ _ => rho_pos ..) (amount n K b m) (32*(radius d/m)) (by positivity)
    (by positivity) (fun p _ => ⟨(LURough.pos p).le,LURough.at_most p⟩)
    (fun E _ p _ => by unfold LUTilt.hit;split <;> norm_num) k
    (fun T ht a => LUTilt.compare h2 hn hk hq hd hpow hr mn b
      (fun p hp => u p (ht hp)) (fun p hp => by
        obtain ⟨_,_,c,l,h,e⟩ := hs p (ht hp)
        exact ⟨c,l,(Nat.mul_le_mul_right _ (by omega : T.card+1 ≤ 2*k+2)).trans h,e⟩))
  apply le_trans _ law
  refine sum_le_sum fun E hE => ?_
  apply le_of_eq
  congr 1
  let f := fun p : F[X] => p ∣ E ∧ ¬p^2 ∣ E
  have a (p : F[X]) : 1-LUTilt.hit E p = if f p then (1:ℝ)/2 else 1 := by
    unfold f LUTilt.hit
    split <;> norm_num
  simp_rw [a]
  rw [←prod_filter,prod_const]
