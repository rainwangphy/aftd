import AFTD.Prelude
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.G

/-!
# lu_rough_progression_bound

Topic: graphs   Node: 1b161a3a1e06

Provenance: helper lemma. Helper for the OP-3475 campaign. Progression variant of the elementary sieve of arXiv:2511.22905, Sections 3 and 4 and Lemma 2.7, which treats short intervals. Combine with lu_prescribed_root_window. No novelty claimed for the sieve.

For a finite field of order q≥5, let P be monic of degree d and suppose every monic irreducible dividing P has norm at least 4d. If 2l+d≤m then in any residue class A modulo P the number of monics of degree m having no irreducible divisor of degree at most l, multiplied by l+1, is at most 2q^(m−d).
-/

namespace LURough
open Polynomial Finset LUCount LUPoly Classical
noncomputable section

variable {F : Type} [Field F] [Finite F] {r l : ℕ} {p D P : F[X]}

def w (p : F[X]) : ℝ := 1/level p

theorem pos (p : F[X]) : 0 < w p := by
  have := card_posR F
  unfold w level
  positivity

theorem at_most (p : F[X]) : w p ≤ 1 := by
  have := q2 F
  exact div_le_self zero_le_one (one_le_pow₀ (by linarith : (1:ℝ) ≤ Nat.card F))

theorem count_power (hp : p.Monic ∧ Irreducible p) (a r : ℕ) :
    ∑ D ∈ mons F r, (if p^a ∣ D then (1:ℝ) else 0) ≤ (Nat.card F:ℝ)^r*w p^a := by
  have t := div_sum (fun _ => 1) ∅ (by simp [primeSet]) hp (by simp) a r
  simp only [pref,prod_empty,sum_const,nsmul_eq_mul,mul_one,mons_card,Nat.cast_pow] at t
  have q := card_posR F
  rw [t]
  split
  · rename_i h
    unfold w level
    rw [div_pow,one_pow,←pow_mul,mul_comm p.natDegree,←mul_div_assoc,mul_one,
      le_div_iff₀ (by positivity),←pow_add,Nat.sub_add_cancel h]
  · exact mul_nonneg (by positivity) (pow_nonneg (pos p).le _)

theorem squares (F : Type) [Field F] [Finite F] (hq : 5 ≤ Nat.card F) (l : ℕ) :
    ∑ p ∈ allP F l, w p^2 ≤ 1/4 := by
  let q := (Nat.card F:ℝ)
  have h : 5 ≤ q := by unfold q; exact_mod_cast hq
  have q0 : 0 < q := by linarith
  let f (j : ℕ) := 1/(4*q^j)
  have e (p) (hp : p ∈ allP F l) :
      w p^2 = ∑ j ∈ range l, if p.natDegree=j+1 then w p^2 else 0 := by
    have t := (mem_allP.mp hp).2
    have a := (allP_set F l p hp).2.natDegree_pos
    rw [sum_eq_single_of_mem (p.natDegree-1) (mem_range.mpr (by omega)) (by
      intro j _ hj;rw [if_neg (by omega)]),if_pos (by omega)]
  rw [sum_congr rfl e,sum_comm]
  have row (j) (hj : j ∈ range l) :
      (∑ p ∈ allP F l, if p.natDegree=j+1 then w p^2 else 0) ≤ f j - f (j+1) := by
    rw [←sum_filter,group F l _ (mem_range.mp hj)]
    have H : ((primes F (j+1)).card:ℝ) ≤ q^(j+1) := by
      have t := (Nat.le_mul_of_pos_left _ (Nat.succ_pos j)).trans (upper F _ (Nat.succ_pos j))
      unfold q
      exact_mod_cast t
    have u (p) (hp : p ∈ primes F (j+1)) : w p^2 = (1/q^(j+1))^2 := by
      rw [w,level,(mem_primes.mp hp).2.2]
    rw [sum_congr rfl u,sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right H (sq_nonneg _)).trans
    unfold f
    rw [pow_succ]
    field_simp
    linarith
  apply (sum_le_sum row).trans
  rw [Finset.sum_range_sub']
  unfold f
  simp
  positivity

theorem excluded (hp : P.Monic)
    (light : ∀ p : F[X], p.Monic → Irreducible p → p ∣ P →
      4*P.natDegree ≤ Nat.card F^p.natDegree) (l : ℕ) :
    ∑ p ∈ allP F l, (if p ∣ P then w p else 0) ≤ 1/4 := by
  rw [←sum_filter]
  let T := (allP F l).filter (fun p => p ∣ P)
  have c : T.card ≤ P.natDegree := factors T
    (fun p h => (allP_set _ _ p (mem_filter.mp h).1)) hp.ne_zero
    (fun p h => (mem_filter.mp h).2)
  by_cases hc : P.natDegree = 0
  · have hT : T = ∅ := card_eq_zero.mp (by omega)
    change ∑ p ∈ T, w p ≤ _
    rw [hT,sum_empty]; norm_num
  have p0 : 0 < (P.natDegree:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hc
  calc
    _ ≤ ∑ _ ∈ T, 1/(4*(P.natDegree:ℝ)) := by
      refine sum_le_sum fun p h => ?_
      obtain ⟨a,b⟩ := mem_filter.mp h
      obtain ⟨m,i⟩ := allP_set F l p a
      apply one_div_le_one_div_of_le (by positivity)
      unfold level
      exact_mod_cast light p m i b
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      field_simp
      exact_mod_cast c

end
end LURough

namespace LURough
open Polynomial Finset LUCount LUPoly Classical
noncomputable section

variable {F : Type} [Field F] [Finite F] {r l : ℕ} {p D P : F[X]}

def Clean (P D : F[X]) (l : ℕ) := ∀ p ∈ allP F l, p ∣ D → ¬p ∣ P ∧ ¬p^2 ∣ D

theorem ample (hq : 5 ≤ Nat.card F) (hp : P.Monic)
    (light : ∀ p : F[X], p.Monic → Irreducible p → p ∣ P →
      4*P.natDegree ≤ Nat.card F^p.natDegree) (l r : ℕ) :
    1/2 ≤ ∑ D ∈ (mons F r).filter (fun D => Clean P D l), w D := by
  let B (p D : F[X]) := (if p^2 ∣ D then (1:ℝ) else 0) +
    (if p ∣ P then if p ∣ D then 1 else 0 else 0)
  let q := (Nat.card F:ℝ)
  have q0 : 0 < q := card_posR F
  have u (p) (h : p ∈ allP F l) :
      ∑ D ∈ mons F r, B p D ≤ q^r * (w p^2+(if p ∣ P then w p else 0)) := by
    have a := allP_set _ _ p h
    unfold B
    rw [sum_add_distrib,mul_add]
    apply add_le_add (count_power a 2 r)
    by_cases e : p ∣ P
    · simpa only [if_pos e, pow_one] using count_power a 1 r
    simp [e]
  have e : (∑ D ∈ mons F r, ∑ p ∈ allP F l, B p D) ≤ q^r*(1/2) := by
    rw [sum_comm]
    apply (sum_le_sum u).trans
    rw [←mul_sum,sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [squares F hq l,excluded hp light l]
  have t (D : F[X]) (_h : D ∈ mons F r) :
      (1:ℝ) ≤ (if Clean P D l then 1 else 0) + ∑ p ∈ allP F l, B p D := by
    have nn (p) (_ : p ∈ allP F l) : 0 ≤ B p D := by unfold B; split_ifs <;> norm_num
    split
    · exact le_add_of_nonneg_right (sum_nonneg nn)
    · rename_i a
      unfold Clean at a
      push Not at a
      obtain ⟨p,hp,hb,hp'⟩ := a
      rw [zero_add]
      apply le_trans _ (single_le_sum nn hp)
      unfold B
      by_cases e : p ∣ P
      · rw [if_pos e,if_pos hb]; split <;> norm_num
      · rw [if_neg e,if_pos (hp' e)]; norm_num
  have z := sum_le_sum t
  rw [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,mul_one,mons_card,Nat.cast_pow,
    sum_const,nsmul_eq_mul,mul_one] at z
  have eq (D) (h : D ∈ (mons F r).filter (fun D => Clean P D l)) : w D = 1/q^r := by
    rw [w,level,(mem_mons.mp (mem_filter.mp h).1).2]
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  unfold q at *
  linarith

end
end LURough

namespace LURough
open Polynomial Finset LUCount LUPoly Classical
noncomputable section

variable {F : Type} [Field F] [Finite F] {r l : ℕ} {p D P : F[X]}

def supports (P : F[X]) (l : ℕ) :=
  (allP F l).powerset.filter fun S => (∀ p ∈ S, ¬p ∣ P) ∧ ∑ p ∈ S, p.natDegree ≤ l

def primesOf (D : F[X]) (l : ℕ) := (allP F l).filter (fun p => p ∣ D)

omit [Finite F] in
theorem prod_iff {S : Finset F[X]} (hs : primeSet S) (D : F[X]) :
    (∏ p ∈ S, p) ∣ D ↔ ∀ p ∈ S, p ∣ D := by
  constructor
  · intro h p hp; exact (dvd_prod_of_mem _ hp).trans h
  · intro h
    apply prod_dvd_of_coprime _ h
    intro p hp q hq ne
    exact (hs p hp).2.coprime_iff_not_dvd.mpr (sep (hs p hp) (hs q hq) ne)

theorem split (hm : D.Monic) (hd : D.natDegree ≤ l) (h : Clean P D l) :
    (∏ p ∈ primesOf D l, p) = D := by
  let S := primesOf D l
  have hs : primeSet S := fun _ hp => allP_set _ _ _ (mem_filter.mp hp).1
  have a : (∏ p ∈ S, p).Monic := monic_prod_of_monic _ _ (fun _ hp => (hs _ hp).1)
  have b : (∏ p ∈ S, p) ∣ D := (prod_iff hs D).mpr (fun _ hp => (mem_filter.mp hp).2)
  obtain ⟨E,e⟩ := b
  have m : E.Monic := a.of_mul_monic_left (e ▸ hm)
  have u : IsUnit E := by
    by_contra bad
    obtain ⟨p,pm,pi,U,v⟩ := exists_monic_irreducible_factor E bad
    have pe : p ∣ E := ⟨U,v⟩
    have d : p ∣ D := pe.trans (by rw [e];exact dvd_mul_left _ _)
    have z : p ∈ allP F l := mem_allP.mpr ⟨⟨pm,pi⟩,(natDegree_le_of_dvd d hm.ne_zero).trans hd⟩
    apply (h _ z d).2
    rw [e,pow_two]
    exact mul_dvd_mul (dvd_prod_of_mem _ (show p ∈ S from mem_filter.mpr ⟨z,d⟩)) pe
  simpa only [m.eq_one_of_isUnit u,mul_one] using e.symm

omit [Finite F] in
theorem weight_prod {S : Finset F[X]} (hs : primeSet S) :
    ∏ p ∈ S, w p = w (∏ p ∈ S, p) := by
  simp only [w,level,prod_div_distrib,prod_const_one,← Finset.prod_pow_eq_pow_sum,
    natDegree_prod_of_monic _ _ (fun p hp => (hs p hp).1)]

end
end LURough

namespace LURough
open Polynomial Finset LUCount LUPoly Classical
noncomputable section

variable {F : Type} [Field F] [Finite F] {m r l : ℕ} {p D P : F[X]} {S T : Finset F[X]}

def weight (S : Finset F[X]) := ∏ p ∈ S, w p
def mass (P : F[X]) (l : ℕ) := ∑ S ∈ supports P l, weight S

theorem sup_data (hs : S ∈ supports P l) : primeSet S ∧
    (∀ p ∈ S, ¬p ∣ P) ∧ ∑ p ∈ S, p.natDegree ≤ l := by
  obtain ⟨a,b⟩ := mem_filter.mp hs
  exact ⟨fun p h => allP_set F l p (mem_powerset.mp a h),b⟩

theorem mass_lower (hq : 5 ≤ Nat.card F) (hp : P.Monic)
    (light : ∀ p : F[X], p.Monic → Irreducible p → p ∣ P →
      4*P.natDegree ≤ Nat.card F^p.natDegree) (l : ℕ) :
    ((l:ℝ)+1)/2 ≤ mass P l := by
  let d (S : Finset F[X]) := ∑ p ∈ S, p.natDegree
  have h : ∀ S ∈ supports P l, d S ∈ range (l+1) :=
    fun S hs => mem_range.mpr (Nat.lt_succ_of_le (sup_data hs).2.2)
  have row (r : ℕ) (hr : r ∈ range (l+1)) :
      1/2 ≤ ∑ S ∈ (supports P l).filter (fun S => d S = r), weight S := by
    have g : r ≤ l := Nat.le_of_lt_succ (mem_range.mp hr)
    apply (ample hq hp light l r).trans
    let B := (mons F r).filter (fun D => Clean P D l)
    let f := fun D : F[X] => primesOf D l
    have fs (D) (_h : D ∈ B) : primeSet (f D) :=
      fun p h => allP_set _ _ _ (mem_filter.mp h).1
    have a (D) (hD : D ∈ B) : (∏ p ∈ f D, p) = D := by
      obtain ⟨b,c⟩ := mem_filter.mp hD
      obtain ⟨m,e⟩ := mem_mons.mp b
      exact LURough.split m (e.trans_le g) c
    have sub : B.image f ⊆ (supports P l).filter (fun S => d S = r) := by
      intro S hs
      obtain ⟨D,u,rfl⟩ := mem_image.mp hs
      have eq : d (f D) = r := by
        unfold d
        rw [←natDegree_prod_of_monic (f D) (fun p => p) (fun p h => (fs D u p h).1),a D u]
        exact (mem_mons.mp (mem_filter.mp u).1).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),?_,eq.trans_le g⟩,eq⟩
      intro p t
      exact ((mem_filter.mp u).2 p (mem_filter.mp t).1 (mem_filter.mp t).2).1
    have inj : Set.InjOn f B := by
      intro R hR D hD e
      exact (a R hR).symm.trans ((congrArg (fun s : Finset F[X] => ∏ p ∈ s, p) e).trans (a D hD))
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=weight) sub
      (fun S _ _ => prod_nonneg (fun p _ => (pos p).le)))
    rw [sum_image inj]
    exact le_of_eq (sum_congr rfl fun D hD => by rw [weight,weight_prod (fs D hD),a D hD])
  have a := sum_le_sum row
  rw [sum_fiberwise_of_maps_to h weight,sum_const,card_range,nsmul_eq_mul] at a
  push_cast at a
  unfold mass; linarith

end
end LURough

namespace LURough
open Polynomial Finset LUCount LUPoly Classical
noncomputable section

variable {F : Type} [Field F] [Finite F] {m r l : ℕ} {p D P : F[X]} {S T : Finset F[X]}

def progression (P A : F[X]) (m : ℕ) := (mons F m).filter (fun Q => P ∣ Q-A)

theorem progression_card (hp : P.Monic) (h : P.natDegree ≤ m) (A : F[X]) :
    (progression P A m).card = Nat.card F ^ (m-P.natDegree) := by
  let R := A % P
  have hr : R.degree < (m:WithBot ℕ) := by
    apply (EuclideanDomain.mod_lt A hp.ne_zero).trans_le
    rw [degree_eq_natDegree hp.ne_zero]
    exact_mod_cast h
  have d : P ∣ A-R := rem _ _
  let f := fun D : F[X] => P*D + R
  have eq : progression P A m = (mons F (m-P.natDegree)).image f := by
    ext Q
    rw [progression,mem_filter,mem_image]
    constructor
    · rintro ⟨hq,b⟩
      obtain ⟨q,v⟩ := mem_mons.mp hq
      have z : Q.degree = m := by rw [degree_eq_natDegree q.ne_zero,v]
      have t : R.degree < Q.degree := z.symm ▸ hr
      obtain ⟨D,e⟩ := (show P ∣ Q-R by simpa using dvd_add b d)
      have md : D.Monic := hp.of_mul_monic_left (by rw [←e]; exact q.sub_of_left t)
      have a : P.natDegree+D.natDegree=m := by
        rw [←natDegree_mul hp.ne_zero md.ne_zero,←e]
        exact natDegree_eq_of_degree_eq_some ((degree_sub_eq_left_of_degree_lt t).trans z)
      exact ⟨D,mem_mons.mpr ⟨md,by omega⟩,by unfold f;rw [←e,sub_add_cancel]⟩
    · rintro ⟨D,hD,rfl⟩
      obtain ⟨a,b⟩ := mem_mons.mp hD
      have c : (P*D).natDegree = m := by rw [natDegree_mul hp.ne_zero a.ne_zero,b];omega
      have t : R.degree < (P*D).degree := by rw [degree_eq_natDegree (hp.mul a).ne_zero,c];exact hr
      refine ⟨mem_mons.mpr ⟨(hp.mul a).add_of_left t,?_⟩,?_⟩
      · rw [show f D = P*D+R from rfl,natDegree_add_eq_left_of_degree_lt t,c]
      · unfold f
        rw [add_sub_assoc]
        exact dvd_add (dvd_mul_right _ _) (dvd_sub_comm.mp d)
  have inj : Function.Injective f := fun _ _ a => mul_left_cancel₀ hp.ne_zero (add_right_cancel a)
  rw [eq,card_image_of_injective _ inj,mons_card]

theorem joint_card (hp : P.Monic) (hd : D.Monic) (hc : IsCoprime P D)
    (h : P.natDegree + D.natDegree ≤ m) (A : F[X]) :
    ((progression P A m).filter (D ∣ ·)).card = Nat.card F^(m-(P.natDegree+D.natDegree)) := by
  obtain ⟨a,b,e⟩ := (show IsCoprime P D from hc)
  let Y := b*D*A
  have t : D ∣ Y := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have u : P ∣ A-Y := ⟨a*A,by unfold Y; linear_combination -A*e⟩
  have eq : (progression P A m).filter (D ∣ ·) = progression (P*D) Y m := by
    ext Q
    simp only [progression,mem_filter]
    constructor
    · rintro ⟨⟨v,b1⟩,b2⟩
      exact ⟨v,hc.mul_dvd (by simpa using dvd_add b1 u) (dvd_sub b2 t)⟩
    · rintro ⟨v,hv⟩
      have r := (dvd_mul_right P D).trans hv
      have l := (dvd_mul_left D P).trans hv
      exact ⟨⟨v,by simpa using dvd_sub r u⟩,by simpa using dvd_add l t⟩
  rw [eq,progression_card (hp.mul hd) (by rw [natDegree_mul hp.ne_zero hd.ne_zero];exact h),
    natDegree_mul hp.ne_zero hd.ne_zero]

theorem joint (hp : P.Monic) (hs : primeSet S) (no : ∀ p ∈ S, ¬p ∣ P)
    (space : P.natDegree + ∑ p ∈ S, p.natDegree ≤ m) (A : F[X]) :
    (∑ Q ∈ progression P A m, if ∀ p ∈ S, p ∣ Q then (1:ℝ) else 0) =
      (Nat.card F:ℝ)^(m-P.natDegree) * weight S := by
  let D := ∏ p ∈ S, p
  have hd : D.Monic := monic_prod_of_monic _ _ (fun p h => (hs p h).1)
  have deg : D.natDegree = ∑ p ∈ S, p.natDegree :=
    natDegree_prod_of_monic _ _ (fun p h => (hs p h).1)
  have hc : IsCoprime P D := IsCoprime.prod_right fun p h =>
    ((hs p h).2.coprime_iff_not_dvd.mpr (no p h)).symm
  rw [←deg] at space
  simp_rw [←prod_iff hs]
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,joint_card hp hd hc space,
    Nat.cast_pow,weight,weight_prod hs,w,level,←mul_div_assoc,mul_one]
  have q := card_posR F
  rw [eq_div_iff (by positivity),←pow_add]
  congr 1
  change m - (P.natDegree+D.natDegree) + D.natDegree = m - P.natDegree
  omega

end
end LURough

namespace LURough
open Polynomial Finset LUCount LUPoly Classical
noncomputable section

variable {F : Type} [Field F] [Finite F] {m r l : ℕ} {p D P : F[X]} {S T : Finset F[X]}

theorem independent (hp : P.Monic) (hs : primeSet S) (no : ∀ p ∈ S, ¬p ∣ P)
    (space : P.natDegree + ∑ p ∈ S, p.natDegree ≤ m) (A : F[X]) (f : F[X] → ℝ → ℝ) :
    (∑ Q ∈ progression P A m, ∏ p ∈ S, f p (if p ∣ Q then 1 else 0)) =
      (Nat.card F:ℝ)^(m-P.natDegree) * ∏ p ∈ S, ((f p 1-f p 0)*w p + f p 0) := by
  have expand (Q : F[X]) :
      (∏ p ∈ S, f p (if p ∣ Q then 1 else 0)) =
      ∑ t ∈ S.powerset, (if ∀ p ∈ t, p ∣ Q then (1:ℝ) else 0) *
        ((∏ p ∈ t, (f p 1-f p 0)) * ∏ p ∈ S \ t, f p 0) := by
    have a (p : F[X]) : f p (if p ∣ Q then 1 else 0) =
        (if p ∣ Q then (1:ℝ) else 0)*(f p 1-f p 0) + f p 0 := by split <;> ring
    simp_rw [a]
    rw [prod_add]
    refine sum_congr rfl fun t _ => ?_
    rw [prod_mul_distrib,prod_ite_zero,prod_const_one,mul_assoc]
  simp_rw [expand]
  rw [sum_comm,prod_add,mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have sub := mem_powerset.mp ht
  have h : P.natDegree + ∑ p ∈ t, p.natDegree ≤ m := by
    exact le_trans (Nat.add_le_add_left (sum_le_sum_of_subset sub) _) space
  rw [←sum_mul,joint hp (fun p u => hs p (sub u)) (fun p u => no p (sub u)) h A,
    prod_mul_distrib,weight]
  ring

def psi (S : Finset F[X]) (Q : F[X]) :=
  ∏ p ∈ S, (w p - (if p ∣ Q then 1 else 0))

def pair (S T : Finset F[X]) (p : F[X]) (x : ℝ) :=
  (if p ∈ S then w p-x else 1) * (if p ∈ T then w p-x else 1)

omit [Finite F] in
theorem pair_eq (S T : Finset F[X]) (Q : F[X]) :
    psi S Q * psi T Q = ∏ p ∈ S ∪ T, pair S T p (if p ∣ Q then 1 else 0) := by
  unfold pair
  rw [prod_mul_distrib,prod_ite_mem,prod_ite_mem,
    inter_eq_right.mpr subset_union_left, inter_eq_right.mpr subset_union_right]
  rfl

def kernel (S T : Finset F[X]) (p : F[X]) :=
  (pair S T p 1 - pair S T p 0)*w p + pair S T p 0

theorem beta (S T : Finset F[X]) :
    ∏ p ∈ S ∪ T, kernel S T p ≤ if S=T then weight S else 0 := by
  by_cases e : S=T
  · subst T
    rw [if_pos rfl,union_idempotent]
    have d (p : F[X]) (hp : p ∈ S) : kernel S S p = w p*(1-w p) := by
      simp only [kernel,pair,if_pos hp]; ring
    unfold weight
    rw [prod_congr rfl d]
    refine prod_le_prod (fun p _ => mul_nonneg (pos p).le (sub_nonneg.mpr (at_most p))) ?_
    exact fun p _ => mul_le_of_le_one_right (pos _).le (sub_le_self _ (pos _).le)
  rw [if_neg e]
  apply le_of_eq
  obtain ⟨p,hp⟩ := not_forall.mp (mt Finset.ext e)
  by_cases a : p ∈ S
  · have b : p ∉ T := fun h => hp (iff_of_true a h)
    apply prod_eq_zero (mem_union_left _ a)
    simp only [kernel,pair,if_pos a,if_neg b];ring
  · have b : p ∈ T := by by_contra z; exact hp (iff_of_false a z)
    apply prod_eq_zero (mem_union_right _ b)
    simp only [kernel,pair,if_neg a,if_pos b];ring

end
end LURough

namespace LURough
open Polynomial Finset LUCount LUPoly Classical
noncomputable section

variable {F : Type} [Field F] [Finite F] {m r l : ℕ} {p D P : F[X]} {S T : Finset F[X]}

theorem overlap (hp : P.Monic) (space : 2*l+P.natDegree ≤ m)
    (hs : S ∈ supports P l) (ht : T ∈ supports P l) (A : F[X]) :
    (∑ Q ∈ progression P A m, psi S Q * psi T Q) ≤
      (Nat.card F:ℝ)^(m-P.natDegree) * (if S=T then weight S else 0) := by
  obtain ⟨a,b,c⟩ := sup_data hs
  obtain ⟨d,e,f⟩ := sup_data ht
  have q : primeSet (S ∪ T) := fun p h =>
    (mem_union.mp h).elim (a p) (d p)
  have z : ∀ p ∈ S ∪ T, ¬p ∣ P := fun p h => (mem_union.mp h).elim (b p) (e p)
  have t : P.natDegree + ∑ p ∈ S ∪ T, p.natDegree ≤ m := by
    have u := sum_union_inter (s₁:=S) (s₂:=T) (f := natDegree)
    omega
  simp_rw [pair_eq]
  rw [independent hp q z t A (pair S T)]
  exact mul_le_mul_of_nonneg_left (beta S T) (by positivity)

theorem second (hp : P.Monic) (space : 2*l+P.natDegree ≤ m) (A : F[X]) :
    (∑ Q ∈ progression P A m, (∑ S ∈ supports P l, psi S Q)^2) ≤
      (Nat.card F:ℝ)^(m-P.natDegree) * mass P l := by
  simp only [_root_.sq,Finset.sum_mul_sum]
  rw [sum_comm,mass,mul_sum]
  refine sum_le_sum fun S hs => ?_
  rw [sum_comm]
  apply (sum_le_sum (fun T ht => overlap hp space hs ht A)).trans
  rw [←mul_sum,sum_ite_eq,if_pos hs]

theorem budget (hq : 5 ≤ Nat.card F) (hp : P.Monic) (space : 2*l+P.natDegree ≤ m)
    (light : ∀ p : F[X], p.Monic → Irreducible p → p ∣ P →
      4*P.natDegree ≤ Nat.card F^p.natDegree) (A : F[X])
    (U : Finset F[X]) (sub : U ⊆ progression P A m)
    (rough : ∀ Q ∈ U, ∀ p ∈ allP F l, ¬p ∣ Q) :
    (l+1)*U.card ≤ 2*Nat.card F^(m-P.natDegree) := by
  have const (Q) (hQ : Q ∈ U) : (∑ S ∈ supports P l, psi S Q)^2 = mass P l^2 := by
    unfold mass
    congr 1
    refine sum_congr rfl fun S hs => ?_
    unfold psi weight
    refine prod_congr rfl fun p hp => ?_
    rw [if_neg (rough Q hQ p (mem_powerset.mp (mem_filter.mp hs).1 hp)),sub_zero]
  have up : (∑ _Q ∈ U, mass P l^2) ≤ (Nat.card F:ℝ)^(m-P.natDegree) * mass P l := by
    rw [←sum_congr rfl const]
    apply le_trans _ (second hp space A)
    exact sum_le_sum_of_subset_of_nonneg sub (fun Q _ _ => sq_nonneg _)
  rw [sum_const,nsmul_eq_mul,_root_.sq,←mul_assoc] at up
  have a := mass_lower hq hp light l
  have b := (mul_le_mul_iff_left₀ (by linarith [Nat.cast_nonneg (α:=ℝ) l] : 0 < mass P l)).mp up
  have t : ((l:ℝ)+1)*U.card ≤ 2*(Nat.card F:ℝ)^(m-P.natDegree) := by
    linarith [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) U.card)]
  exact_mod_cast t

end
end LURough

open Polynomial Finset LUPoly Classical in
theorem lu_rough_progression_bound {F : Type} [Field F] [Finite F]
    {m l : ℕ} (hq : 5 ≤ Nat.card F) {P : F[X]} (hp : P.Monic)
    (space : 2*l+P.natDegree ≤ m)
    (light : ∀ p : F[X], p.Monic → Irreducible p → p ∣ P →
      4*P.natDegree ≤ Nat.card F^p.natDegree) (A : F[X]) :
    (l+1)*((mons F m).filter fun Q => P ∣ Q-A ∧
      ∀ p : F[X], p.Monic → Irreducible p → p ∣ Q → l < p.natDegree).card ≤
        2*Nat.card F^(m-P.natDegree) := by
  refine LURough.budget hq hp space light A _ ?_ ?_
  · intro Q h
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  intro Q h p v d
  obtain ⟨⟨a,b⟩,c⟩ := mem_allP.mp v
  exact (Nat.not_lt_of_ge c) ((mem_filter.mp h).2.2 p a b d)
