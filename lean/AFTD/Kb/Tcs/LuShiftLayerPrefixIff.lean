import AFTD.Prelude
import AFTD.Kb.Tcs.LuShiftInjective
import AFTD.Kb.Tcs.LuShiftFree
import AFTD.Kb.Tcs.LuShiftNextDropIff
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.C

/-!
# lu_shift_layer_prefix_iff

Topic: graphs   Node: 07384191b36f

Provenance: helper lemma. For OP-3475, arXiv:2612.15984, Conjecture 1. AFTD complementary factor shift, conditional losses and runs.

Over any field let K be nonzero and (B,P) a state, with j ≤ deg B. All of the next j visits have first degree n−1 if and only if every split a+b=deg B with b≤j admits no pair f,g other than zero with deg f<a, deg g<b and B dividing f−Pg.
-/

namespace LUGap
open Polynomial LUShift LUCurve
variable {F : Type} [Field F] {n j : ℕ} {K : F} {B P : F[X]}

lemma adv_layer {m a b : ℕ} {f g : F[X]} (h : State n K B P) (hK : K ≠ 0) (hn : m < n)
    (hB : B.natDegree = m) (ha : a+(b+1)=m)
    (hf : Low f a) (hg : Low g (b+1)) (hd : B ∣ f-P*g)
    (next : ∀ f' g' : F[X], Low f' (a+(n-m)) → Low g' b →
      (shift n K (B,P)).1 ∣ f' - (shift n K (B,P)).2 * g' → f'=0 ∧ g'=0) :
    f=0 ∧ g=0 := by
  obtain ⟨g',eg⟩ := hd
  obtain ⟨hb,_,_,c,hc,he⟩ := h.complement hK
  let D := LUShift.factor n K B P
  let A := X^n-P
  let f' := A*g'+C c*D*g
  change P*A-C K = C c * B * D at he
  have ef : B*f' = A*f-C K*g := by
    unfold f'
    linear_combination -A*eg-g*he
  have hBd : B.degree = ↑m := by rw [degree_eq_natDegree h.monic.ne_zero,hB]
  have hp := h.low
  rw [hBd] at hp
  have hf' := (degree_lt_iff_coeff_zero f a).mpr hf
  have hg' := (degree_lt_iff_coeff_zero g (b+1)).mpr hg
  have hp' : P.degree ≤ ↑(m-1) := by
    rw [degree_eq_natDegree (h.ne hK)] at hp ⊢
    have : P.natDegree < m := by exact_mod_cast hp
    exact_mod_cast (by omega : P.natDegree ≤ m-1)
  have hgf : Low g' b := by
    by_cases e : g' = 0
    · intro j hj; simp [e]
    apply LUShift.quotient_bound hBd e eg.symm
    apply lt_of_le_of_lt (degree_sub_le _ _) (max_lt (hf'.trans_le (by exact_mod_cast (by omega : a ≤ m+b))) _)
    rw [degree_mul]
    apply lt_of_lt_of_le (lt_of_le_of_lt (add_le_add_left hp' _) (WithBot.add_lt_add_left WithBot.coe_ne_bot hg'))
    rw [← Nat.cast_add]
    exact_mod_cast (by omega : m-1+(b+1) ≤ m+b)
  have hff : Low f' (a+(n-m)) := by
    by_cases e : f' = 0
    · intro j hj; simp [e]
    apply LUShift.quotient_bound hBd e ef
    apply lt_of_le_of_lt (degree_sub_le _ _) (max_lt _ _)
    · have ea : A.degree ≤ ↑n := by
        apply le_trans (degree_sub_le _ _) (max_le (degree_X_pow _).le _)
        exact hp.le.trans (by exact_mod_cast (by omega : m ≤ n))
      rw [degree_mul]
      apply lt_of_lt_of_le (lt_of_le_of_lt (add_le_add_left ea _) (WithBot.add_lt_add_left WithBot.coe_ne_bot hf'))
      rw [← Nat.cast_add]
      exact_mod_cast (by omega : n+a ≤ m+(a+(n-m)))
    · rw [degree_mul,degree_C hK,zero_add]
      exact hg'.trans_le (by exact_mod_cast (by omega : b+1 ≤ m+(a+(n-m))))
  have hdiv : D ∣ f' - (A % D) * g' := by
    have hm := EuclideanDomain.div_add_mod A D
    refine ⟨(A/D)*g' + C c*g,?_⟩
    unfold f'
    linear_combination -g'*hm
  obtain ⟨e1,e2⟩ := next f' g' hff hgf hdiv
  have hzero : C c*D*g = 0 := by simpa [f',e2] using e1
  have hg0 := (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (C_ne_zero.mpr hc) hb.ne_zero)
  exact ⟨by simpa [hg0,e2] using eg,hg0⟩

lemma back_layer (h : State n K B P) (hk : K ≠ 0)
    (hd : (shift n K (B,P)).1.natDegree = n-1)
    {s t : F[X]} (hs : s ≠ 0) (ht : t ≠ 0) (lt : t.natDegree+1 < B.natDegree)
    (ls : s.natDegree < n)
    (rel : (shift n K (B,P)).1 ∣ s-(shift n K (B,P)).2*t) :
    ∃ f g : F[X], f ≠ 0 ∧ g ≠ 0 ∧ B ∣ f-P*g ∧
      f.natDegree+n = s.natDegree+B.natDegree ∧ g.natDegree = t.natDegree+1 := by
  let D := LUShift.factor n K B P
  let A := X^n-P
  change D.natDegree = n-1 at hd
  change D ∣ s-A%D*t at rel
  obtain ⟨hm,_,_,c,hc,eq⟩ := h.complement hk
  change P*A-C K = C c * B * D at eq
  have he : D ∣ s-A*t := by
    obtain ⟨w,hw⟩ := rel
    refine ⟨w-A/D*t,?_⟩
    linear_combination hw + t*(EuclideanDomain.div_add_mod A D)
  obtain ⟨v,hv⟩ := he
  let g := C c⁻¹*v
  have gg : s-A*t = C c*D*g := by
    rw [hv,show C c*D*g=C c*C c⁻¹*(D*v) by unfold g;ring,← map_mul,mul_inv_cancel₀ hc,map_one,one_mul]
  have an : A.natDegree = n := by
    rw [show A=X^n-P by rfl,natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow]
    exact (h.sizes hk).2.2.trans h.small
  have az : A ≠ 0 := fun e => by rw [e,natDegree_zero] at an;omega
  have dt : (s-A*t).natDegree = n+t.natDegree := by
    have p : (A*t).natDegree = n+t.natDegree := by rw [natDegree_mul az ht,an]
    rw [natDegree_sub_eq_right_of_natDegree_lt (by omega : s.natDegree < (A*t).natDegree),p]
  rw [gg] at dt
  have gz : g ≠ 0 := fun e => by rw [e,mul_zero,natDegree_zero] at dt;omega
  rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr hc) hm.ne_zero) gz,natDegree_C_mul hc] at dt
  change D.natDegree+g.natDegree = n+t.natDegree at dt
  have dg : g.natDegree = t.natDegree+1 := by omega
  let f := B*t+P*g
  have ef : A*f = B*s+C K*g := by
    unfold f
    linear_combination -B*gg + g*eq
  have d : (A*f).natDegree = B.natDegree+s.natDegree := by
    have u : (B*s).natDegree = B.natDegree+s.natDegree := by rw [natDegree_mul h.monic.ne_zero hs]
    have l : (C K*g).natDegree < (B*s).natDegree := by rw [natDegree_C_mul hk];omega
    rw [ef,natDegree_add_eq_left_of_natDegree_lt l,u]
  have fz : f ≠ 0 := fun e => by rw [e,mul_zero,natDegree_zero] at d;omega
  rw [natDegree_mul az fz,an] at d
  exact ⟨f,g,fz,gz,⟨t,by unfold f;ring⟩,by omega,dg⟩


end LUGap

open Polynomial LUShift LUCurve in
theorem lu_shift_layer_prefix_iff {F : Type} [Field F] {n j : ℕ} {K : F} {B P : F[X]}
    (hk : K ≠ 0) (h : State n K B P) (hj : j ≤ B.natDegree) :
    (∀ i < j, ((shift n K)^[i+1] (B,P)).1.natDegree=n-1) ↔
    (∀ a b : ℕ, a+b=B.natDegree → b ≤ j → ∀ f g : F[X],
      Low f a → Low g b → B ∣ f-P*g → f=0 ∧ g=0) := by
  have hn := h.small
  constructor
  · intro run a b hab lb f g hf hg rel
    cases b with
    | zero =>
      obtain rfl := hg.zero
      simp only [mul_zero,sub_zero] at rel
      refine ⟨?_,rfl⟩
      by_contra ne
      have d := degree_le_of_dvd rel ne
      rw [degree_eq_natDegree h.monic.ne_zero,←hab,Nat.add_zero] at d
      exact not_le.mpr ((degree_lt_iff_coeff_zero f a).mpr hf) d
    | succ b =>
      apply LUGap.adv_layer h hk hn rfl hab hf hg rel
      exact part hk _ _ (by omega) (by omega) (h.shifted hk)
        (fun i hi => by rw [←Function.iterate_succ_apply];exact run i (by omega))
  · intro ok i lt
    induction i using Nat.strong_induction_on with
    | h i ih =>
    cases i with
    | zero =>
      have e := LUGap.complement_degree h hk
      have le := (h.sizes hk).2.2
      rw [Function.iterate_one]
      by_contra bad
      have z := ok (B.natDegree-1) 1 (by omega) (by omega) P 1
        (low_of_deg (by omega)) (low_of_deg (by simp)) (by simp)
      exact h.ne hk z.1
    | succ i =>
      have run : ∀ k ≤ i, ((shift n K)^[k] (shift n K (B,P))).1.natDegree=n-1 := by
        intro k he
        rw [← Function.iterate_succ_apply]
        exact ih k (by omega) (by omega)
      obtain ⟨s,t,hs,ht,hst,ds,dt⟩ := LUGap.pull (h.shifted hk) hk (by omega) run
      rw [← Function.iterate_succ_apply] at ds
      change s.natDegree+i+1=((shift n K)^[i+1+1] (B,P)).1.natDegree at ds
      have sz := (LUGap.iter h hk (i+1+1)).small
      obtain ⟨f,g,hf,hg,dv,df,dg⟩ := LUGap.back_layer h hk (run 0 (Nat.zero_le _)) hs ht
        (by omega) (by omega) hst
      by_contra bad
      change ((shift n K)^[i+1+1] (B,P)).1.natDegree ≠ n-1 at bad
      exact hf (ok (B.natDegree-(i+2)) (i+2) (by omega) (by omega) f g
        (low_of_deg (by omega)) (low_of_deg (by omega)) dv).1
