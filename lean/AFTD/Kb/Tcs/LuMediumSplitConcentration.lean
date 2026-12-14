import AFTD.Prelude
import AFTD.Kb.Tcs.LuRootLayerConcentration
import AFTD.Kb.Tcs.LuLayerConcentrationOfData
import AFTD.Kb.Tcs.LuMarkedPrimeOneStep
import AFTD.Kb.Tcs.LuMonicMarkedFactorIdentity
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuEdgeDivisorMean
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.G

/-!
# lu_medium_split_concentration

Topic: graphs   Node: f58ee4d7f959

Provenance: helper lemma. Helper for the OP-3475 campaign, arXiv:2612.15984, Conjecture 1. Concentration estimate for selecting the factors needed by the coefficient-window argument. Uses the recurrence of lu_root_layer_concentration.

Let F be a finite field of order q≥5, 2 and n nonzero in F, K nonzero, b natural, 2≤d, n²≤q^floor(d/2), R=16d²+11, 18R≤m≤n. Take a finite set S of monic irreducibles p with two H(n,K) roots modulo p, degree j between 2 and d/2 and q^j≥m. Put B=∑_{p∈S} 2/q^deg(p). Count the p in S dividing the monic E of degree m exactly once by Z(E). Weight E by the number of roots modulo X^b E. The weighted sum of (Z(E)−B)^2 is at most (2B+62(R/m)B²) times the total weight.
-/

namespace LUMedium
open Polynomial LUCount LUPoly Finset Classical LUMark LUMass
noncomputable section

variable {q : ℝ} {a : ℕ → ℝ} {f : ℕ → ℕ → ℝ} {n d s m : ℕ}

lemma lower (h : Data q n a f) (hd : 2 ≤ d) (hq : (n:ℝ)^2 ≤ q^(d/2))
    (hm : 0 < m) (mn : m ≤ n) :
    ((m:ℝ)-radius d)*acc a m ≤ (m:ℝ)^2*a m ∧
    (m:ℝ)^2*a m ≤ ((m:ℝ)+radius d)*acc a m := by
  have u := h.tight hd hq hm mn
  have z := abs_le.mp (show |(m:ℝ)*((m:ℝ)*a m-acc a m)| ≤ radius d * acc a m by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg m)];exact u)
  constructor <;> linarith only [z.1,z.2]

lemma nearby (h : Data q n a f) (hd : 2 ≤ d) (hq : (n:ℝ)^2 ≤ q^(d/2))
    (hr : 2*radius d ≤ m) (mn : m ≤ n) (hs : s ≤ m) (l : m ≤ s+d) :
    (1-18*(radius d/m))*a m ≤ a s ∧ a s ≤ (1+18*(radius d/m))*a m := by
  obtain ⟨r1,rd⟩ := radii d
  have hsm : (s:ℝ) ≤ m := by exact_mod_cast hs
  have lm : (m:ℝ) ≤ s+(d:ℝ) := by exact_mod_cast l
  have m0 : 0 < (m:ℝ) := by linarith
  have s0 : 0 < (s:ℝ) := by linarith
  obtain ⟨lo,hi⟩ := lower h hd hq (by exact_mod_cast m0 : 0 < m) mn
  have upp : (m:ℝ)^2*a s ≤ (m+6*radius d)*acc a m := by
    rcases hs.eq_or_lt with e|e
    · subst s
      exact hi.trans (mul_le_mul_of_nonneg_right (by linarith) (h.acc_pos m))
    exact h.upper_at hd hq hr mn s e l
  have bd : (m:ℝ)*(acc a m-acc a s) ≤ 6*radius d*acc a m := by
    unfold acc
    rw [←sum_Ico_eq_sub _ hs,mul_sum]
    apply le_trans (b:=∑ _i ∈ Ico s m, 6*acc a m)
    · refine sum_le_sum fun i hi' => ?_
      obtain ⟨si,im⟩ := mem_Ico.mp hi'
      have e : (m:ℝ) ≤ 2*i := by
        have : (s:ℝ) ≤ i := by exact_mod_cast si
        linarith
      linarith only [mul_le_mul_of_nonneg_right e (h.pos i), h.coarse i, h.mono im.le]
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
    change _ ≤ 6*radius d*acc a m
    have diff : ((m-s:ℕ):ℝ) ≤ radius d := le_trans (by exact_mod_cast (show m-s ≤ d by omega)) rd
    linarith only [mul_le_mul_of_nonneg_right diff (h.acc_pos m)]
  have low : ((m:ℝ)-8*radius d)*acc a m ≤ (m:ℝ)^2*a s := by
    have u := (lower h hd hq (show 0 < s by exact_mod_cast s0) (hs.trans mn)).1
    have a1 := mul_le_mul_of_nonneg_right (show (m:ℝ)-2*radius d ≤ s-radius d by linarith)
      (h.acc_pos s)
    have a2 := mul_le_mul_of_nonneg_left (h.mono hs) (show 0 ≤ radius d by linarith)
    have a3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s0.le hsm 2) (h.pos s)
    linarith only [a1,a2,a3,bd,u]
  have c : acc a m ≤ 2*(m:ℝ)*a m := by
    apply le_of_mul_le_mul_left _ m0
    linarith only [lo,mul_le_mul_of_nonneg_right hr (h.acc_pos m)]
  have c' := mul_le_mul_of_nonneg_left c (show 0 ≤ radius d by linarith)
  constructor
  · field_simp
    apply le_of_mul_le_mul_left _ m0
    linarith only [low,hi,c']
  · field_simp
    apply le_of_mul_le_mul_left _ m0
    linarith only [upp,lo,c',mul_nonneg (show 0 ≤ radius d by linarith) (h.acc_pos m)]

end
end LUMedium

namespace LUMedium
open Polynomial LUCount LUPoly Finset Classical LUMark LUMass
noncomputable section

variable {F : Type} [Field F] [Fintype F] {n b m j d : ℕ} {K : F} {p t E : F[X]}

def single (p E : F[X]) : Prop := p ∣ E ∧ ¬p^2 ∣ E

lemma remove (hp : p.Monic) (hj : p.natDegree ≤ m) (G : F[X] → ℝ) :
    ∑ E ∈ (mons F m).filter (p ∣ ·), G E = ∑ D ∈ mons F (m-p.natDegree), G (D*p) := by
  symm
  apply sum_bij' (fun D _ => D*p) (fun E _ => E/p)
  · intro D hD
    obtain ⟨h,e⟩ := mem_mons.mp hD
    exact mem_filter.mpr ⟨mem_mons.mpr ⟨h.mul hp,by
      rw [natDegree_mul h.ne_zero hp.ne_zero,e];omega⟩,dvd_mul_left _ _⟩
  · intro E hE
    obtain ⟨hm,hv⟩ := mem_filter.mp hE
    obtain ⟨h,e⟩ := mem_mons.mp hm
    have eq : E/p*p=E := by rw [mul_comm];exact EuclideanDomain.mul_div_cancel' hp.ne_zero hv
    have u : (E/p).Monic := hp.of_mul_monic_right (by rwa [eq])
    have a := natDegree_mul u.ne_zero hp.ne_zero
    rw [eq,e] at a
    exact mem_mons.mpr ⟨u,by omega⟩
  · intro D _
    exact mul_div_cancel_right₀ _ hp.ne_zero
  · intro E hE
    rw [mul_comm]
    exact EuclideanDomain.mul_div_cancel' hp.ne_zero (mem_filter.mp hE).2
  · intro D _
    rfl

lemma local_le (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0)
    (hp : p.Monic ∧ Irreducible p) (he : E.Monic) (b : ℕ) :
    rootWeight n K b (E*p) ≤ 2 * rootWeight n K b E := by
  have l : 0 ≤ (multiplicity p E : ℝ) := by positivity
  have v : 0 ≤ rootWeight n K b E := rho_pos ..
  apply le_of_mul_le_mul_left _ (add_pos_of_nonneg_of_pos l zero_lt_one)
  linarith only [(local_bounds h2 hn hk hp he b).1,mul_nonneg l v]

lemma mark_upper (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0)
    (hp : p.Monic ∧ Irreducible p) (hj : p.natDegree ≤ m) (b : ℕ) :
    ∑ E ∈ (mons F m).filter (p ∣ ·), rootWeight n K b E ≤ 2 * (amount n K b (m-p.natDegree):ℝ) := by
  rw [remove hp.1 hj,←root_mass_eq,monicMass,mul_sum]
  exact sum_le_sum fun D hD => local_le h2 hn hk hp (mem_mons.mp hD).1 b

lemma pair_upper (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0)
    (hp : p.Monic ∧ Irreducible p) (ht : t.Monic ∧ Irreducible t)
    (ne : p ≠ t) (hj : p.natDegree+t.natDegree ≤ m) (b : ℕ) :
    ∑ E ∈ (mons F m).filter (fun E => single p E ∧ single t E), rootWeight n K b E ≤
      4 * (amount n K b (m-(p.natDegree+t.natDegree)):ℝ) := by
  have cop := hp.2.coprime_iff_not_dvd.mpr (sep hp ht ne)
  have u : (p*t).natDegree ≤ m := by rwa [natDegree_mul hp.1.ne_zero ht.1.ne_zero]
  apply le_trans (b:=∑ E ∈ (mons F m).filter (p*t ∣ ·), rootWeight n K b E)
  · apply sum_le_sum_of_subset_of_nonneg
    · intro E hE
      obtain ⟨h,a,c⟩ := mem_filter.mp hE
      exact mem_filter.mpr ⟨h,cop.mul_dvd a.1 c.1⟩
    exact fun _ _ _ => rho_pos ..
  rw [remove (hp.1.mul ht.1) u,natDegree_mul hp.1.ne_zero ht.1.ne_zero,
    ←root_mass_eq,monicMass,mul_sum]
  refine sum_le_sum fun D hD => ?_
  have v := (mem_mons.mp hD).1
  rw [←mul_assoc]
  linarith only [local_le h2 hn hk ht (v.mul hp.1) b,local_le h2 hn hk hp v b]

lemma mark_lower (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0)
    (hp : p.Monic ∧ Irreducible p) (nx : p ≠ X) (hr : rho n K p=2)
    (hj : 2*p.natDegree ≤ m) (b : ℕ) :
    2 * ((amount n K b (m-p.natDegree):ℝ)-2*(amount n K b (m-2*p.natDegree):ℝ)) ≤
      ∑ E ∈ (mons F m).filter (single p), rootWeight n K b E := by
  let W := rootWeight n K b
  let T := mons F (m-p.natDegree)
  have bd : ∑ D ∈ T.filter (p ∣ ·), W D ≤ 2*(amount n K b (m-2*p.natDegree):ℝ) := by
    rw [show m-2*p.natDegree=m-p.natDegree-p.natDegree by omega]
    exact mark_upper h2 hn hk hp (by omega) b
  have a : (amount n K b (m-p.natDegree):ℝ) =
      (∑ D ∈ T.filter (p ∣ ·), W D) + ∑ D ∈ T.filter (fun D => ¬p ∣ D), W D := by
    rw [sum_filter_add_sum_filter_not]
    exact (root_mass_eq ..).symm
  apply le_trans (b:=2*∑ D ∈ T.filter (fun D => ¬p ∣ D), W D)
  · linarith only [a,bd]
  have e : (mons F m).filter (single p) =
      ((mons F m).filter (p ∣ ·)).filter (fun E => ¬p^2 ∣ E) := by ext;simp [single,and_assoc]
  rw [e,sum_filter (p:=fun E => ¬p^2 ∣ E),remove hp.1 (by omega),mul_sum]
  apply le_trans (b:=∑ D ∈ T.filter (fun D => ¬p ∣ D), if ¬p^2 ∣ D*p then W (D*p) else 0)
  · refine sum_le_sum fun D hD => ?_
    obtain ⟨v,g⟩ := mem_filter.mp hD
    have mon := (mem_mons.mp v).1
    have no : ¬p ∣ X^b*D := fun h => sep hp ⟨monic_X,irreducible_X⟩ nx
      (hp.2.prime.dvd_of_dvd_pow ((hp.2.prime.dvd_mul.mp h).resolve_right g))
    rw [if_pos (show ¬p^2 ∣ D*p by
      rw [pow_two,mul_dvd_mul_iff_right hp.1.ne_zero];exact g)]
    unfold W rootWeight
    rw [←mul_assoc,rho_mul _ _ _ _ ((monic_X_pow b).mul mon) hp.1
      (hp.2.coprime_iff_not_dvd.mpr no).symm,hr,mul_comm]
  · apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
    intro D _ _
    split
    · exact rho_pos ..
    exact le_rfl

end
end LUMedium

namespace LUMedium
open Polynomial LUCount LUPoly Finset Classical LUMark LUMass
noncomputable section

variable {I J : Type}
def countHit (S : Finset J) (f : J → I → Prop) (E : I) : ℝ := (S.filter fun p => f p E).card

lemma mean (T : Finset I) (S : Finset J) (W : I → ℝ) (f : J → I → Prop) :
    ∑ E ∈ T, W E * countHit S f E = ∑ p ∈ S, ∑ E ∈ T.filter (f p), W E := by
  simp_rw [sum_filter]
  rw [sum_comm (s:=S)]
  refine sum_congr rfl fun E _ => ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm];rfl

lemma second (T : Finset I) (S : Finset J) (W : I → ℝ) (f : J → I → Prop) :
    ∑ E ∈ T, W E * (countHit S f E)^2 =
    ∑ p ∈ S, ∑ t ∈ S, ∑ E ∈ T.filter (fun E => f p E ∧ f t E), W E := by
  simp_rw [pow_two,←mul_assoc]
  rw [mean]
  simp_rw [mean,filter_filter]

lemma moments (T : Finset I) (S : Finset J) (W : I → ℝ) (f : J → I → Prop)
    (z : J → ℝ) (h : ∀ p ∈ S, 0 ≤ z p) (A c : ℝ) (c0 : 0 ≤ c) (hA : 0 ≤ A)
    (hc : 18*c ≤ 1) (mass : ∑ E ∈ T, W E = A)
    (upper : ∀ p ∈ S, ∑ E ∈ T.filter (f p), W E ≤ (1+18*c)*A*z p)
    (lower : ∀ p ∈ S, (1-22*c)*A*z p ≤ ∑ E ∈ T.filter (f p), W E)
    (pair : ∀ p ∈ S, ∀ t ∈ S, p ≠ t →
      ∑ E ∈ T.filter (fun E => f p E ∧ f t E), W E ≤ (1+18*c)*A*z p*z t) :
    let B := ∑ p ∈ S, z p
    ∑ E ∈ T, W E * (countHit S f E-B)^2 ≤ (2*B+62*c*B^2)*A := by
  intro B
  have B0 : 0 ≤ B := sum_nonneg h
  have l : (1-22*c)*A*B ≤ ∑ E ∈ T, W E * countHit S f E := by
    rw [mean,show B=∑ p ∈ S, z p by rfl,mul_sum]
    exact sum_le_sum lower
  have e : ∑ E ∈ T, W E * (countHit S f E)^2 ≤ (1+18*c)*A*B*B+2*A*B := by
    rw [second]
    have a (p : J) (hp : p ∈ S) (t : J) (ht : t ∈ S) :
        ∑ E ∈ T.filter (fun E => f p E ∧ f t E), W E ≤
          (1+18*c)*A*z p*z t+(if t=p then 2*A*z p else 0) := by
      split
      next eq =>
        subst t
        simp only [and_self]
        have v : 0 ≤ z p := h p hp
        apply (upper p hp).trans
        apply le_add_of_nonneg_of_le (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hA) v
      next ne =>
        rw [add_zero]
        exact pair p hp t ht (Ne.symm ne)
    apply le_trans (sum_le_sum fun p hp => sum_le_sum (a p hp))
    simp_rw [sum_add_distrib,←mul_sum]
    simp only [sum_ite_eq',ite_mul,zero_mul]
    have eq : (∑ x ∈ S, if x ∈ S then 2*A*z x else 0) = 2*A*B := by
      unfold B
      rw [mul_sum]
      exact sum_congr rfl fun x hx => if_pos hx
    rw [eq,←sum_mul,←mul_sum]
  have v (E : I) : W E * (countHit S f E-B)^2 =
      W E * (countHit S f E)^2 - 2*B*(W E*countHit S f E)+B^2*W E := by ring
  simp_rw [v]
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,mass]
  linarith only [e,mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 2*B)]

end
end LUMedium

namespace LUMedium
open Polynomial LUCount LUPoly Finset Classical LUMark LUMass
noncomputable section

variable {F : Type} [Field F] [Fintype F] {n b m j d : ℕ} {K : F} {p t E : F[X]}

lemma amount_near (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0) (hq : 5 ≤ Nat.card F)
    (hd : 2 ≤ d) (hpow : (n:ℝ)^2 ≤ (Nat.card F:ℝ)^(d/2))
    (hr : 2*radius d ≤ m) (mn : m ≤ n) (hj : j ≤ d) (b : ℕ) :
    let c := radius d/m
    let A := (amount n K b m:ℝ)
    (1-18*c)*A/(Nat.card F:ℝ)^j ≤ amount n K b (m-j) ∧
    (amount n K b (m-j):ℝ) ≤ (1+18*c)*A/(Nat.card F:ℝ)^j := by
  intro c A
  obtain ⟨r1,rd⟩ := radii d
  have dm : d ≤ m := by exact_mod_cast (show (d:ℝ) ≤ m by linarith)
  have hjm := hj.trans dm
  have q0 : 0 < (Nat.card F:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 5) hq)
  have z := nearby (from_roots h2 hn hk hq b) hd hpow hr mn (Nat.sub_le m j) (by omega)
  rw [show (Nat.card F:ℝ)^m=(Nat.card F:ℝ)^j*(Nat.card F:ℝ)^(m-j) by
    rw [←pow_add,Nat.add_sub_of_le hjm]] at z
  unfold c A
  constructor
  · have v := z.1
    field_simp at v ⊢
    exact v
  · have v := z.2
    field_simp at v ⊢
    exact v

lemma loss {c A B x y u : ℝ} (hx : 0 < x) (ha : 0 ≤ A)
    (h : 1 ≤ c*x) (hc : 18*c ≤ 1)
    (hb : (1-18*c)*A/x ≤ B) (hy : y ≤ (1+18*c)*A/x^2)
    (hu : 2*(B-2*y) ≤ u) : (1-22*c)*A*(2/x) ≤ u := by
  apply le_trans _ hu
  have lo : (1-22*c)*A*(2/x) ≤ 2*((1-18*c)*A/x-2*((1+18*c)*A/x^2)) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h ha,mul_le_mul_of_nonneg_right hc ha]
  linarith only [lo,hb,hy]

end
end LUMedium

open Polynomial Finset LUCount LUPoly LUMass LUMark Classical in
theorem lu_medium_split_concentration {F : Type} [Field F] [Fintype F]
    {K : F} {n m d : ℕ} (b : ℕ)
    (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0) (hq : 5 ≤ Nat.card F)
    (hd : 2 ≤ d) (hpow : (n:ℝ)^2 ≤ (Nat.card F:ℝ)^(d/2))
    (hr : 18*radius d ≤ m) (mn : m ≤ n) (S : Finset F[X])
    (hs : ∀ p ∈ S, p.Monic ∧ Irreducible p ∧ (solutions n K p).card=2 ∧
      2 ≤ p.natDegree ∧ 2*p.natDegree ≤ d ∧ m ≤ Nat.card F^p.natDegree) :
    let B := ∑ p ∈ S, 2/(Nat.card F:ℝ)^p.natDegree
    let Z := fun E : F[X] => (S.filter fun p => p ∣ E ∧ ¬p^2 ∣ E).card
    ∑ E ∈ mons F m, rootWeight n K b E * ((Z E:ℝ)-B)^2 ≤
      (2*B+62*(radius d/m)*B^2)*(amount n K b m:ℝ) := by
  obtain ⟨r1,rd⟩ := radii d
  have dm : d ≤ m := by exact_mod_cast (show (d:ℝ) ≤ m by linarith)
  have q0 : 0 < (Nat.card F:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 5) hq)
  have m0 : 0 < (m:ℝ) := by linarith
  have c0 : 0 ≤ radius d/m := div_nonneg (by linarith) m0.le
  have hc : 18*(radius d/m) ≤ 1 := by rw [←mul_div_assoc,div_le_iff₀ m0,one_mul];exact hr
  have app := fun j (hj : j ≤ d) =>
    LUMedium.amount_near h2 hn hk hq hd hpow (show 2*radius d ≤ m by linarith) mn hj b
  intro B Z
  have e (E : F[X]) : (Z E:ℝ) = LUMedium.countHit S LUMedium.single E := by
    unfold Z LUMedium.countHit
    congr 2
    unfold LUMedium.single
    exact (filter_congr_decidable _ _ _).symm
  simp_rw [e]
  unfold B
  refine LUMedium.moments (mons F m) S (rootWeight n K b) LUMedium.single
    (fun p => 2/(Nat.card F:ℝ)^p.natDegree) (fun _ _ => by positivity) (amount n K b m:ℝ) (radius d/m) c0
    (Nat.cast_nonneg (amount n K b m)) hc (root_mass_eq n b m K) ?_ ?_ ?_
  · intro p hp
    obtain ⟨pm,pi,_,_,hj,_⟩ := hs p hp
    apply le_trans (b:=∑ E ∈ (mons F m).filter (p ∣ ·), rootWeight n K b E)
    · apply sum_le_sum_of_subset_of_nonneg
      · intro E hE
        exact mem_filter.mpr ⟨(mem_filter.mp hE).1,(mem_filter.mp hE).2.1⟩
      exact fun _ _ _ => rho_pos ..
    apply (LUMedium.mark_upper h2 hn hk ⟨pm,pi⟩ (by omega) b).trans
    apply (mul_le_mul_of_nonneg_left (app p.natDegree (by omega)).2 (by norm_num : (0:ℝ) ≤ 2)).trans
    exact le_of_eq (by ring)
  · intro p hp
    obtain ⟨pm,pi,hv,deg,hj,light⟩ := hs p hp
    have nx : p ≠ X := by intro eq;rw [eq,natDegree_X] at deg;omega
    have u := LUMedium.mark_lower h2 hn hk ⟨pm,pi⟩ nx
      (by unfold rho;rw [hv];norm_num) (show 2*p.natDegree ≤ m by omega) b
    have v : 1 ≤ (radius d/m)*(Nat.card F:ℝ)^p.natDegree := by
      rw [div_mul_eq_mul_div,le_div_iff₀ m0,one_mul]
      have e : (m:ℝ) ≤ (Nat.card F:ℝ)^p.natDegree := by exact_mod_cast light
      exact e.trans (le_mul_of_one_le_left (by positivity) r1)
    have w := (app _ hj).2
    rw [show (Nat.card F:ℝ)^(2*p.natDegree) = ((Nat.card F:ℝ)^p.natDegree)^2 by
      rw [mul_comm,pow_mul]] at w
    exact LUMedium.loss (by positivity) (by positivity) v hc (app p.natDegree (by omega)).1 w u
  · intro p hp t ht ne
    obtain ⟨pm,pi,_,_,hj,_⟩ := hs p hp
    obtain ⟨tm,ti,_,_,hl,_⟩ := hs t ht
    apply (LUMedium.pair_upper h2 hn hk ⟨pm,pi⟩ ⟨tm,ti⟩ ne (by omega) b).trans
    apply (mul_le_mul_of_nonneg_left (app (p.natDegree+t.natDegree) (by omega)).2
      (by norm_num : (0:ℝ) ≤ 4)).trans
    rw [pow_add]
    exact le_of_eq (by rw [←div_div];ring)
