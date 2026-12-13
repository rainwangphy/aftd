import AFTD.Prelude
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuShiftInjective
import AFTD.Kb.Tcs.LuShiftFree
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# lu_edge_lift_count

Topic: graphs   Node: 5073c7d0f9ac

Provenance: helper lemma. OP-3535. Counting extension of the transfer, polynomial divisor, character variance and shift methods used for OP-3475 in lu_girth_linear_coprime and its dependencies.

A reduced state of order n with a monic degree n−1 modulus and no short relation has at least q−5n compatible regular pairs of lifts in odd characteristic, for nonzero K.
-/

set_option maxHeartbeats 2800000

namespace LURed
open Polynomial LUShift LUCurve Finset Classical
variable {F : Type} [Field F] {n m a b r : ℕ} {K : F} {B P D Q f g : F[X]}
noncomputable section

structure Reduced (n : ℕ) (K : F) (B P : F[X]) : Prop where
  monic : B.Monic
  pos : 0 < B.natDegree
  small : B.natDegree < n
  low : P.degree < B.degree
  divides : B ∣ N n K P

lemma Reduced.ne (h : Reduced n K B P) (hK : K ≠ 0) : P ≠ 0 := by
  intro e
  have hd := h.divides
  rw [e,N,zero_mul,zero_sub,dvd_neg] at hd
  have he := degree_le_of_dvd hd (C_ne_zero.mpr hK)
  rw [degree_C hK,degree_eq_natDegree h.monic.ne_zero] at he
  exact (not_le.mpr h.pos) (by exact_mod_cast he)

lemma Reduced.sizes (h : Reduced n K B P) (hK : K ≠ 0) :
    N n K P ≠ 0 ∧ (N n K P).natDegree = n+P.natDegree ∧ P.natDegree < B.natDegree := by
  have hp := h.ne hK
  have hl := h.low
  rw [degree_eq_natDegree hp,degree_eq_natDegree h.monic.ne_zero] at hl
  have hl' : P.natDegree < B.natDegree := by exact_mod_cast hl
  have hn : 0 < n := h.pos.trans h.small
  have ha : (X^n-P).degree = ↑n := by
    rw [degree_sub_eq_left_of_degree_lt,degree_X_pow]
    rw [degree_X_pow,degree_eq_natDegree hp]
    exact_mod_cast hl'.trans h.small
  have hd : (N n K P).degree = ↑(n+P.natDegree) := by
    have hh : (P*(X^n-P)).degree = ↑(n+P.natDegree) := by
      rw [degree_mul,ha,degree_eq_natDegree hp,Nat.cast_add,add_comm]
    rw [N,degree_sub_eq_left_of_degree_lt,hh]
    rw [hh,degree_C hK]
    exact_mod_cast (by omega : 0 < n+P.natDegree)
  have hne : N n K P ≠ 0 := by intro e; rw [e,degree_zero] at hd;exact (WithBot.coe_ne_bot hd.symm)
  rw [degree_eq_natDegree hne] at hd
  exact ⟨hne,by exact_mod_cast hd,hl'⟩

lemma Reduced.complement (h : Reduced n K B P) (hK : K ≠ 0) :
    let b := factor n K B P
    b.Monic ∧ P.natDegree < b.natDegree ∧ b.natDegree < n ∧
    ∃ c : F, c ≠ 0 ∧ N n K P = C c * B * b := by
  obtain ⟨hn,hdeg,hl⟩ := h.sizes hK
  let Z := N n K P / B
  have he : B * Z = N n K P := EuclideanDomain.mul_div_cancel' h.monic.ne_zero h.divides
  have hz : Z ≠ 0 := by intro e; exact hn (by rw [← he,e,mul_zero])
  have hu := leadingCoeff_ne_zero.mpr hz
  have ht : B.natDegree + Z.natDegree = n+P.natDegree := by
    rw [← natDegree_mul h.monic.ne_zero hz,he,hdeg]
  have hh : (factor n K B P).natDegree = Z.natDegree := by
    exact natDegree_mul_C (inv_ne_zero hu)
  have hs := h.small
  refine ⟨monic_mul_leadingCoeff_inv hz,by rw [hh];omega,by rw [hh];omega,Z.leadingCoeff,hu,?_⟩
  change N n K P = C Z.leadingCoeff * B * (Z * C Z.leadingCoeff⁻¹)
  rw [show C Z.leadingCoeff * B * (Z * C Z.leadingCoeff⁻¹) =
    B * Z * (C Z.leadingCoeff * C Z.leadingCoeff⁻¹) by ring,← map_mul,mul_inv_cancel₀ hu,map_one,mul_one,he]
lemma Reduced.other (h : Reduced n K B P) (hK : K ≠ 0) : Reduced n K (factor n K B P) P := by
  let b := factor n K B P
  obtain ⟨hb,hp,hs,c,hc,he⟩ := h.complement hK
  refine ⟨hb,by omega,hs,?_,by rw [he];exact dvd_mul_left _ _⟩
  · rw [degree_eq_natDegree (h.ne hK),degree_eq_natDegree hb.ne_zero]
    exact_mod_cast hp

lemma Reduced.flip (h : Reduced n K B P) : Reduced n K B ((X^n-P)%B) := by
  let Q := (X^n-P)%B
  have hl : Q.degree < B.degree := EuclideanDomain.mod_lt _ h.monic.ne_zero
  have hd : B ∣ X^n-P-Q := by
    exact ⟨_,(eq_sub_iff_add_eq.mpr (EuclideanDomain.div_add_mod (X^n-P) B)).symm⟩
  refine ⟨h.monic,h.pos,h.small,hl,?_⟩
  · have he : N n K Q - N n K P = (X^n-P-Q)*(Q-P) := by unfold N;ring
    exact (dvd_sub_left h.divides).mp (he ▸ dvd_mul_of_dvd_left hd _)


lemma restoreR (h : Reduced n K B P) : (X^n-(X^n-P)%B)%B = P := by
  have hd : B ∣ (X^n-(X^n-P)%B) - P := by
    rw [sub_right_comm]
    exact ⟨_,(eq_sub_iff_add_eq.mpr (EuclideanDomain.div_add_mod (X^n-P) B)).symm⟩
  rw [mod_eq_of_dvd_sub hd,(mod_eq_self_iff h.monic.ne_zero).mpr h.low]

lemma Reduced.shifted (h : Reduced n K B P) (hK : K ≠ 0) :
    Reduced n K (shift n K (B,P)).1 (shift n K (B,P)).2 :=
  (h.other hK).flip

lemma Reduced.inject (h : Reduced n K B P) (h' : Reduced n K D Q) (hK : K ≠ 0)
    (he : shift n K (B,P) = shift n K (D,Q)) : (B,P) = (D,Q) := by
  obtain ⟨hb,hq⟩ := Prod.mk.inj he
  change factor n K B P = factor n K D Q at hb
  change (X^n-P)%(factor n K B P) = (X^n-Q)%(factor n K D Q) at hq
  have ee : P = Q := by
    rw [← restoreR (h.other hK),← restoreR (h'.other hK),hq,hb]
  subst Q
  obtain ⟨hm,_,_,c,hc,hh⟩ := h.complement hK
  obtain ⟨_,_,_,d,_,hh'⟩ := h'.complement hK
  rw [← hb] at hh'
  have hand := mul_right_cancel₀ hm.ne_zero (hh.symm.trans hh')
  have ec := congrArg leadingCoeff hand
  simp only [leadingCoeff_mul,leadingCoeff_C,h.monic.leadingCoeff,
    h'.monic.leadingCoeff,mul_one] at ec
  subst d
  rw [mul_left_cancel₀ (C_ne_zero.mpr hc) hand]


theorem permutes (n : ℕ) (K : F) (hK : K ≠ 0) :
    Set.InjOn (LUShift.shift n K) {s | Reduced n K s.1 s.2} ∧
    Set.MapsTo (LUShift.shift n K) {s | Reduced n K s.1 s.2}
      {s | Reduced n K s.1 s.2} := by
  constructor
  · rintro ⟨B,P⟩ h ⟨D,Q⟩ h' he
    exact Reduced.inject h h' hK he
  · rintro ⟨B,P⟩ h
    exact Reduced.shifted h hK

lemma advanceR (h : Reduced n K B P) (hK : K ≠ 0) (hn : n = m+1)
    (hB : B.natDegree = m) (ha : a+(b+1)=m)
    (hf : Low f a) (hg : Low g (b+1)) (hd : B ∣ f-P*g)
    (next : ∀ f' g' : F[X], Low f' (a+1) → Low g' b →
      (shift n K (B,P)).1 ∣ f' - (shift n K (B,P)).2 * g' → f'=0 ∧ g'=0) :
    f=0 ∧ g=0 := by
  obtain ⟨g',eg⟩ := hd
  obtain ⟨hb,_,_,c,hc,he⟩ := h.complement hK
  let D := factor n K B P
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
    apply quotient_bound hBd e eg.symm
    apply lt_of_le_of_lt (degree_sub_le _ _) (max_lt (hf'.trans_le (by exact_mod_cast (by omega : a ≤ m+b))) _)
    rw [degree_mul]
    apply lt_of_lt_of_le (lt_of_le_of_lt (add_le_add_left hp' _) (WithBot.add_lt_add_left WithBot.coe_ne_bot hg'))
    rw [← Nat.cast_add]
    exact_mod_cast (by omega : m-1+(b+1) ≤ m+b)
  have hff : Low f' (a+1) := by
    by_cases e : f' = 0
    · intro j hj; simp [e]
    apply quotient_bound hBd e ef
    apply lt_of_le_of_lt (degree_sub_le _ _) (max_lt _ _)
    · have ea : A.degree ≤ ↑n := by
        apply le_trans (degree_sub_le _ _) (max_le (degree_X_pow _).le _)
        exact hp.le.trans (by exact_mod_cast (by omega : m ≤ n))
      rw [degree_mul]
      apply lt_of_lt_of_le (lt_of_le_of_lt (add_le_add_left ea _) (WithBot.add_lt_add_left WithBot.coe_ne_bot hf'))
      rw [← Nat.cast_add]
      exact_mod_cast (by omega : n+a ≤ m+(a+1))
    · rw [degree_mul,degree_C hK,zero_add]
      exact hg'.trans_le (by exact_mod_cast (by omega : b+1 ≤ m+(a+1)))
  have hdiv : D ∣ f' - (A % D) * g' := by
    have hm := EuclideanDomain.div_add_mod A D
    refine ⟨(A/D)*g' + C c*g,?_⟩
    unfold f'
    linear_combination -g'*hm
  obtain ⟨e1,e2⟩ := next f' g' hff hgf hdiv
  have hzero : C c*D*g = 0 := by simpa [f',e2] using e1
  have hg0 := (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (C_ne_zero.mpr hc) hb.ne_zero)
  exact ⟨by simpa [hg0,e2] using eg,hg0⟩

theorem partR (hK : K ≠ 0) (a b : ℕ) (ha : a+b=n-1) (hn : 1 ≤ n)
    (h : Reduced n K B P)
    (hgood : ∀ j ≤ b, ((shift n K)^[j] (B,P)).1.natDegree = n-1)
    (f g : F[X]) (hf : Low f a) (hg : Low g b) (hd : B ∣ f-P*g) : f=0 ∧ g=0 := by
  induction b generalizing a B P f g with
  | zero =>
    obtain rfl := hg.zero
    simp only [mul_zero,sub_zero] at hd
    refine ⟨?_,rfl⟩
    by_contra he
    have hl := degree_le_of_dvd hd he
    rw [degree_eq_natDegree h.monic.ne_zero] at hl
    have hh : B.natDegree = n-1 := hgood 0 le_rfl
    rw [hh,← ha,Nat.add_zero] at hl
    exact not_le.mpr ((degree_lt_iff_coeff_zero _ _).mpr hf) hl
  | succ b ih =>
    apply advanceR h hK (show n=n-1+1 by omega) (hgood 0 (by omega)) ha hf hg hd
    intro u v hu hv hd'
    apply ih (a+1) (by omega) (h.shifted hK) _ u v hu hv hd'
    intro j hj
    simpa only [Function.iterate_succ_apply] using hgood (j+1) (by omega)



open LUCount
variable {u v : F} {f' g' Y : F[X]}

def liftP (D P : F[X]) (u : F) := P+C u*D

def Bad (D P : F[X]) (a b : ℕ) (u : F) : Prop :=
  ∃ f g : F[X], Low f a ∧ Low g b ∧ X*D ∣ f-liftP D P u*g ∧ ¬(f=0 ∧ g=0)

theorem drop_lift (h : D ∣ f-liftP D P u*g) : D ∣ f-P*g := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z+C u*g,?_⟩
  unfold liftP at hz
  linear_combination hz

theorem cut_low (hf : Low (X*f) (a+1)) : Low f a := by
  intro j hj
  simpa only [mul_comm X,coeff_mul_X] using hf (j+1) (by omega)

theorem bad_bottom (h : Free D P m) (ha : a+b=m) (hf : Low f a) (hg : Low g (b+1))
    (hd : X*D ∣ f-liftP D P u*g) (hn : ¬(f=0 ∧ g=0)) : ¬X ∣ g := by
  intro he
  have hx := (dvd_mul_right X D).trans hd
  obtain ⟨r,hr⟩ := (dvd_sub_left (dvd_mul_of_dvd_right he (liftP D P u))).mp hx
  obtain ⟨s,hs⟩ := he
  subst f g
  rw [mul_left_comm _ X,←mul_sub,mul_dvd_mul_iff_left X_ne_zero] at hd
  obtain ⟨rfl,rfl⟩ := h a b ha r s (cut_low (hf.mono (by omega))) (cut_low hg) (drop_lift hd)
  simp at hn

theorem bad_top (h : Free D P m) (ha : a+b=m) (hf : Low f a) (hg : Low g (b+1))
    (hd : X*D ∣ f-liftP D P u*g) (hn : ¬(f=0 ∧ g=0)) : g.coeff b ≠ 0 := by
  intro he
  exact hn (h a b ha f g hf (hg.drop he) (drop_lift ((dvd_mul_left D X).trans hd)))

theorem bad_unique (hm : D.Monic) (hd : D.natDegree=m) (h : Free D P m)
    (ha : a+b=m+1) (h1 : Bad D P a b u) (h2 : Bad D P a b v) : u=v := by
  obtain ⟨f,g,hf,hg,hv,hn⟩ := h1
  cases b with
  | zero =>
    have e := hg.zero
    rw [e,mul_zero,sub_zero] at hv
    have ef : f=0 := by
      by_contra hh
      have ht := natDegree_le_of_dvd hv hh
      rw [natDegree_mul X_ne_zero hm.ne_zero,natDegree_X,hd] at ht
      have := hf.deg hh;omega
    exact (hn ⟨ef,e⟩).elim
  | succ b =>
    obtain ⟨r,s,hr,hs,hw,hm'⟩ := h2
    have he : a+b=m := by omega
    let x := s.coeff b
    let y := g.coeff b
    have hx : x ≠ 0 := bad_top h he hr hs hw hm'
    have hb := bad_bottom h he hf hg hv hn
    have H : X*D ∣ (C x*f-C y*r) - liftP D P v*(C x*g-C y*s) -
        C x*C (u-v)*D*g := by
      convert dvd_sub (dvd_mul_of_dvd_right hv (C x)) (dvd_mul_of_dvd_right hw (C y)) using 1
      unfold liftP
      rw [map_sub]
      ring
    have hD := (dvd_mul_left D X).trans H
    have hdv := (dvd_sub_left (dvd_mul_of_dvd_left (dvd_mul_left D (C x*C (u-v))) g)).mp hD
    obtain ⟨h1,h2⟩ := h a b he _ _ (hf.mix hr x y)
      ((hg.mix hs x y).drop (by rw [coeff_sub,coeff_C_mul,coeff_C_mul];dsimp [x,y];ring)) (drop_lift hdv)
    rw [h1,h2,mul_zero,sub_zero,zero_sub,dvd_neg,
      show C x*C (u-v)*D*g = C x*C (u-v)*g*D by ring,mul_dvd_mul_iff_right hm.ne_zero] at H
    by_contra he'
    exact hb (((isUnit_iff_ne_zero.mpr (mul_ne_zero hx (sub_ne_zero.mpr he'))).map C).dvd_mul_left.mp
      (by rw [map_mul];exact H))

theorem odd_part (h2 : (2:F) ≠ 0) (hf : Low f a) :
    ∃ t, f-f.comp (-X) = X * expand F 2 t ∧ Low t (a/2) := by
  have hs : Sign 1 (f-f.comp (-X)) := by
    simp [Sign,sub_comp,comp_assoc,neg_comp]
  obtain ⟨t,ht⟩ := sign_exists h2 hs
  refine ⟨t,by simpa [subst2] using ht,?_⟩
  have he : Low (subst2 1 t) a := by
    rw [← show f-f.comp (-X)=subst2 1 t from ht]
    intro j hj
    rw [coeff_sub,neg_coeff,hf j hj,mul_zero,sub_self]
  by_cases h : t=0
  · intro j _;simp [h]
  have hh := he.deg (subst2_ne _ h)
  rw [subst2_deg _ h] at hh
  exact low_of_deg (by omega)

theorem even_part (h2 : (2:F) ≠ 0) (hf : Low f a) (he : f=f.comp (-X)) :
    ∃ t, f=expand F 2 t ∧ Low t ((a+1)/2) := by
  obtain ⟨t,ht⟩ := sign_exists (n:=0) h2 (P:=f) (by simpa [Sign] using he.symm)
  refine ⟨t,by simpa [subst2] using ht,?_⟩
  by_cases h : t=0
  · intro j _;simp [h]
  rw [ht] at hf
  have hh := hf.deg (subst2_ne _ h)
  rw [subst2_deg _ h] at hh
  exact low_of_deg (by omega)

theorem force_even (h2 : (2:F) ≠ 0) (hm : D.Monic) (h : Free D P m)
    (ha : a+b=2*m+1) (hf : Low f a) (hg : Low g b)
    (hd : X*expand F 2 D ∣ f-expand F 2 (liftP D P u)*g) :
    f=f.comp (-X) ∧ g=g.comp (-X) := by
  obtain ⟨p,hp,hp'⟩ := odd_part h2 hf
  obtain ⟨q,hq,hq'⟩ := odd_part h2 hg
  have hd' : X*expand F 2 D ∣ f.comp (-X)-expand F 2 (liftP D P u)*g.comp (-X) := by
    obtain ⟨w,hw⟩ := hd
    have he := congrArg (fun z : F[X] => z.comp (-X)) hw
    have sym (Y : F[X]) : (expand F 2 Y).comp (-X) = expand F 2 Y := by
      rw [expand_eq_comp_X_pow,comp_assoc,pow_comp,X_comp,neg_sq]
    simp only [sub_comp,mul_comp,X_comp,sym,neg_mul] at he
    exact ⟨-w.comp (-X),by rw [mul_neg];exact he⟩
  have hv : expand F 2 D ∣ expand F 2 (p-liftP D P u*q) := by
    apply (mul_dvd_mul_iff_left (X_ne_zero (R:=F))).mp
    convert dvd_sub hd hd' using 1
    rw [map_sub,map_mul]
    linear_combination -hp + expand F 2 (liftP D P u)*hq
  have hs := dvd_down hm.ne_zero (A:=expand F 2 D) (by rw [natDegree_expand];omega) (dvd_refl _) hv
  obtain ⟨rfl,rfl⟩ := h _ _ (by omega) p q hp' hq' (drop_lift hs)
  simp only [map_zero,mul_zero,sub_eq_zero] at hp hq
  exact ⟨hp,hq⟩

theorem bad_of_not_free (h2 : (2:F) ≠ 0) (hm : D.Monic) (h : Free D P m)
    (hn : ¬Free (X*expand F 2 D) (expand F 2 (liftP D P u)) (2*m+1)) :
    ∃ j ∈ range (m+2), Bad D P j (m+1-j) u := by
  unfold LUShift.Free at hn
  push Not at hn
  obtain ⟨a,b,ha,f,g,hf,hg,hd,he⟩ := hn
  obtain ⟨ef,eg⟩ := force_even h2 hm h ha hf hg hd
  obtain ⟨p,rfl,hp⟩ := even_part h2 hf ef
  obtain ⟨q,rfl,hq⟩ := even_part h2 hg eg
  rw [←map_mul,←map_sub] at hd
  have hdiv := (subst2_dvd (P:=p-liftP D P u*q) 2 hm).mp (by simpa [subst2,LUCount.c] using hd)
  refine ⟨(a+1)/2,mem_range.mpr (by omega),p,q,hp,hq.mono (by omega),by simpa [LUCount.c] using hdiv,?_⟩
  rintro ⟨rfl,rfl⟩
  simp at he


def fit (n : ℕ) (K : F) (D P : F[X]) (u v : F) :=
  X*D ∣ (X^n-liftP D P u)*liftP D P v-C K

theorem swap_fit (hn : 0 < n) (h : fit n K D P u v) : fit n K D P v u := by
  have he : (X^n-liftP D P v)*liftP D P u-C K -
      ((X^n-liftP D P u)*liftP D P v-C K) = X^n*D*(C u-C v) := by unfold liftP;ring
  apply (dvd_sub_left h).mp
  rw [he]
  exact dvd_mul_of_dvd_left (mul_dvd_mul_right (dvd_pow_self X hn.ne') D) _

theorem fit_value (hn : 0 < n) (h : fit n K D P u v) :
    -(liftP D P u).eval 0 * (liftP D P v).eval 0 = K := by
  have he := X_dvd_iff.mp ((dvd_mul_right X D).trans h)
  rw [coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_sub,eval_pow,eval_X,zero_pow hn.ne',zero_sub,
    eval_C,sub_eq_zero] at he
  exact he

theorem fit_unique {w : F} (hn : 0 < n) (hK : K ≠ 0) (hm : D.Monic)
    (h1 : fit n K D P u v) (h2 : fit n K D P u w) : v=w := by
  have he : (liftP D P u).eval 0 ≠ 0 := by
    have := fit_value hn h1
    intro e;rw [e,neg_zero,zero_mul] at this;exact hK this.symm
  have hv : X*D ∣ ((X^n-liftP D P u)*C (v-w))*D := by
    convert dvd_sub h1 h2 using 1
    rw [map_sub]
    unfold liftP;ring
  rw [mul_dvd_mul_iff_right hm.ne_zero,X_dvd_iff,coeff_zero_eq_eval_zero,eval_mul,
    eval_sub,eval_pow,eval_X,zero_pow hn.ne',zero_sub,eval_C,mul_eq_zero] at hv
  exact sub_eq_zero.mp (hv.resolve_left (neg_ne_zero.mpr he))

theorem fit_exists (hn : 0 < n) (h : Reduced n K D P)
    (hu : (liftP D P u).eval 0 ≠ 0) : ∃ v, fit n K D P u v := by
  obtain ⟨W,hW⟩ := h.divides
  unfold N at hW
  let T := W-C u*P
  let v := T.eval 0/(liftP D P u).eval 0
  have he : X ∣ T+(X^n-liftP D P u)*C v := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_sub (X^n),eval_pow,eval_X,
      zero_pow hn.ne',zero_sub,eval_C,neg_mul,mul_div_cancel₀ _ hu,add_neg_cancel]
  refine ⟨v,?_⟩
  unfold fit
  rw [show (X^n-liftP D P u)*liftP D P v-C K = (T+(X^n-liftP D P u)*C v)*D by
        dsimp [T,liftP];linear_combination hW]
  exact mul_dvd_mul_right he _

def viable (m : ℕ) (D P : F[X]) (u : F) :=
  Free (X*expand F 2 D) (expand F 2 (liftP D P u)) (2*m+1)

variable [Fintype F]

def pairs (n : ℕ) (K : F) (w : F[X] × F[X]) :=
  (univ : Finset (F × F)).filter fun p => fit n K w.1 w.2 p.1 p.2

def goodPairs (n : ℕ) (K : F) (w : F[X] × F[X]) :=
  (pairs n K w).filter fun p => viable (n-1) w.1 w.2 p.1 ∧ viable (n-1) w.1 w.2 p.2

theorem bad_bound (h2 : (2:F) ≠ 0) (hm : D.Monic) (hd : D.natDegree=m) (h : Free D P m) :
    (univ.filter (fun u => ¬viable m D P u)).card ≤ m+2 := by
  let L (j : ℕ) := univ.filter (Bad D P j (m+1-j))
  have hc (j) (hj : j ∈ range (m+2)) : (L j).card ≤ 1 := by
    have ht := mem_range.mp hj
    exact card_le_one.mpr fun _ hu _ hv =>
      bad_unique hm hd h (by omega : j+(m+1-j)=m+1) (mem_filter.mp hu).2 (mem_filter.mp hv).2
  apply le_trans _ ((card_biUnion_le (s:=range (m+2)) (t:=L)).trans ((sum_le_sum hc).trans (by simp)))
  apply card_le_card
  intro u hu
  obtain ⟨j,hj,hb⟩ := bad_of_not_free h2 hm h (mem_filter.mp hu).2
  exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,hb⟩⟩

theorem fit_low (hn : 0 < n) (hK : K ≠ 0) (h : Reduced n K D P) :
    Nat.card F ≤ (pairs n K (D,P)).card + 1 := by
  let T := univ.filter fun u => (liftP D P u).eval 0=0
  have hc : T.card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    have hx := (mem_filter.mp hu).2
    have hy := (mem_filter.mp hv).2
    simp only [liftP,eval_add,eval_mul,eval_C] at hx hy
    by_cases he : D.eval 0=0
    · have h0 : P.eval 0=0 := by simpa [he] using hx
      obtain ⟨W,hW⟩ := h.divides
      have hh := congrArg (eval 0) hW
      simp [N,h0,he,hK] at hh
    · apply mul_right_cancel₀ he
      linear_combination hx-hy
  have hs : univ ⊆ (pairs n K (D,P)).image Prod.fst ∪ T := by
    intro u hu
    by_cases he : (liftP D P u).eval 0=0
    · exact mem_union_right _ (mem_filter.mpr ⟨hu,he⟩)
    obtain ⟨v,hv⟩ := fit_exists hn h he
    exact mem_union_left _ (mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩)
  rw [Nat.card_eq_fintype_card,←card_univ]
  exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le hc))

theorem pairs_inj (hn : 0 < n) (hK : K ≠ 0) (hm : D.Monic) :
    Set.InjOn (Prod.fst : F×F → F) (pairs n K (D,P) : Set (F × F)) ∧
    Set.InjOn (Prod.snd : F×F → F) (pairs n K (D,P) : Set (F × F)) := by
  constructor
  · rintro ⟨u,v⟩ hu ⟨u',v'⟩ hv (he : u=u')
    subst u'
    exact Prod.ext rfl (fit_unique hn hK hm (mem_filter.mp hu).2 (mem_filter.mp hv).2)
  · rintro ⟨u,v⟩ hu ⟨u',v'⟩ hv (he : v=v')
    subst v'
    exact Prod.ext (fit_unique hn hK hm (swap_fit hn (mem_filter.mp hu).2)
      (swap_fit hn (mem_filter.mp hv).2)) rfl

theorem good_low (h2 : (2:F) ≠ 0) (hn : 0 < n) (hK : K ≠ 0) (h : Reduced n K D P)
    (hd : D.natDegree=n-1) (hf : Free D P (n-1)) :
    Nat.card F ≤ (goodPairs n K (D,P)).card + 5*n := by
  let S := pairs n K (D,P)
  let T := univ.filter (fun u => ¬viable (n-1) D P u)
  let U (f : F×F → F) := S.filter fun p => ¬viable (n-1) D P (f p)
  have hc (f : F×F → F) (hi : Set.InjOn f ↑S) : (U f).card ≤ n-1+2 := by
    apply le_trans _ (bad_bound h2 h.monic hd hf)
    apply card_le_card_of_injOn f
    · exact fun p hp => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩
    · exact hi.mono (filter_subset _ _)
  have hs : S ⊆ goodPairs n K (D,P) ∪ (U Prod.fst ∪ U Prod.snd) := by
    intro p hp
    by_cases he : viable (n-1) D P p.1 ∧ viable (n-1) D P p.2
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,he⟩)
    apply mem_union_right
    by_cases h1 : viable (n-1) D P p.1
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,fun h2 => he ⟨h1,h2⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hp,h1⟩)
  obtain ⟨hi,hj⟩ := pairs_inj (P:=P) hn hK h.monic
  have hv := (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add_left ((card_union_le ..).trans (Nat.add_le_add (hc _ hi) (hc _ hj))) _))
  have hh : Nat.card F ≤ S.card+1 := fit_low hn hK h
  omega


end
end LURed

theorem lu_edge_lift_count {F : Type} [Field F] [Fintype F] {n : ℕ} {K : F}
    {D P : Polynomial F} (h2 : (2:F) ≠ 0) (hn : 0 < n) (hK : K ≠ 0)
    (h : LURed.Reduced n K D P) (hd : D.natDegree=n-1) (hf : LUShift.Free D P (n-1)) :
    Nat.card F ≤ (LURed.goodPairs n K (D,P)).card + 5*n := by
  exact LURed.good_low h2 hn hK h hd hf
