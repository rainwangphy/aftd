import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Monomial
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# lu_interpolation_data

Topic: graphs   Node: 6869abba2f92

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

For n ≥ 3 over an odd finite field with at least 8n² elements, there is a nonzero K and a set of n−1 distinct abscissae stable under negation with values y satisfying y²−x^n y+K=0 and y(−x)=(−1)^n y(x). If deg f < a and deg g < b with a+b=n−1, the interpolation conditions f(x)=y(x)g(x) at these points force f=g=0.
-/

namespace LUCurve
open Polynomial
variable {F : Type} [Field F]

def Low (f : F[X]) (a : ℕ) : Prop := ∀ i, a ≤ i → f.coeff i = 0

lemma low_of_deg {f : F[X]} {a : ℕ} (h : f.natDegree < a) : Low f a :=
  fun _ hi => coeff_eq_zero_of_natDegree_lt (h.trans_le hi)

lemma Low.deg {f : F[X]} {a : ℕ} (h : Low f a) (hf : f ≠ 0) : f.natDegree < a := by
  by_contra! e
  exact leadingCoeff_ne_zero.mpr hf (h f.natDegree e)

lemma Low.zero {f : F[X]} (h : Low f 0) : f = 0 := by
  ext i
  rw [h i (Nat.zero_le i), coeff_zero]

lemma Low.mono {f : F[X]} {a b : ℕ} (h : Low f a) (e : a ≤ b) : Low f b :=
  fun _ hi => h _ (e.trans hi)

lemma Low.drop {f : F[X]} {a : ℕ} (h : Low f (a+1)) (e : f.coeff a = 0) : Low f a := by
  intro i hi
  rcases hi.eq_or_lt with h'|h'
  · rwa [← h']
  · exact h i h'

lemma Low.mix {f g : F[X]} {a : ℕ} (hf : Low f a) (hg : Low g a) (b c : F) :
    Low (C b * f - C c * g) a := by
  intro i hi
  simp [coeff_sub,coeff_C_mul,hf i hi,hg i hi]

lemma neg_coeff (f : F[X]) (i : ℕ) : (f.comp (-X)).coeff i = (-1:F)^i * f.coeff i := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,coeff_add,coeff_add,hp,hq,mul_add]
  | monomial j b =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp,C_comp,pow_comp,X_comp,neg_pow]
    rw [show (-1:F[X])^j = C ((-1:F)^j) by simp,← mul_assoc,← map_mul,coeff_C_mul,coeff_C_mul,coeff_X_pow]
    split <;> simp_all; ring

def Fits (s : Finset F) (y : F → F) (f g : F[X]) : Prop :=
  ∀ x ∈ s, f.eval x = y x * g.eval x

def Free (s : Finset F) (y : F → F) (k : ℕ) : Prop :=
  ∀ (a b : ℕ), a+b=k → ∀ (f g : F[X]), Low f a → Low g b → Fits s y f g → f=0 ∧ g=0

def Sym (s : Finset F) (y : F → F) (n : ℕ) : Prop :=
  ∀ x ∈ s, -x ∈ s ∧ y (-x) = (-1:F)^n * y x

def Curve (n : ℕ) (K x y : F) : Prop := y^2 - x^n*y + K = 0

noncomputable def norm (n : ℕ) (K : F) (f g : F[X]) :=
  f^2 + C K * g^2 - X^n * f * g

theorem norm_bound {n a b : ℕ} {K : F} (hK : K ≠ 0) {f g : F[X]}
    (hf : Low f a) (hg : Low g b) (h : a+b < n) (hne : ¬(f=0 ∧ g=0)) :
    norm n K f g ≠ 0 ∧ (norm n K f g).natDegree ≤ 2*n-2 := by
  by_cases hf' : f = 0
  · have h0 : g ≠ 0 := fun e => hne ⟨hf',e⟩
    have hh := hg.deg h0
    rw [norm,hf']
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add,mul_zero,zero_mul,sub_zero]
    refine ⟨mul_ne_zero (C_ne_zero.mpr hK) (pow_ne_zero _ h0),?_⟩
    apply le_trans (natDegree_mul_le ..)
    rw [natDegree_C,natDegree_pow]; omega
  by_cases hg' : g = 0
  · have hh := hf.deg hf'
    rw [norm,hg']; simp [hf',natDegree_pow]; omega
  have h1 := hf.deg hf'
  have h2 := hg.deg hg'
  have hl : (f^2 + C K * g^2).natDegree < (X^n * f * g).natDegree := by
    refine lt_of_le_of_lt (natDegree_add_le ..) ?_
    have e := (show (C K*g^2).natDegree ≤ (C K).natDegree+(g^2).natDegree from natDegree_mul_le)
    rw [natDegree_C,natDegree_pow] at e
    rw [natDegree_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hf') hg',
      natDegree_mul (pow_ne_zero _ X_ne_zero) hf',natDegree_X_pow,natDegree_pow]
    omega
  constructor
  · exact sub_ne_zero.mpr (fun he => (ne_of_lt hl) (congrArg natDegree he))
  · rw [norm,natDegree_sub_eq_right_of_natDegree_lt hl,
      natDegree_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hf') hg',
      natDegree_mul (pow_ne_zero _ X_ne_zero) hf',natDegree_X_pow]
    omega

theorem norm_root {n : ℕ} {K x y : F} {f g : F[X]} (h : Curve n K x y)
    (he : f.eval x = y * g.eval x) : (norm n K f g).eval x = 0 := by
  simp [norm,he]
  unfold Curve at h
  linear_combination (g.eval x)^2 * h
end LUCurve

namespace LUCurve
open Polynomial Finset
variable {F : Type} [Field F]

open Classical in
theorem reservoir (F : Type) [Field F] [Finite F] (n D : ℕ)
    (hq : 2*D+3 < Nat.card F) :
    ∃ a : F, a ≠ 0 ∧ ∀ B : Finset F, B.card ≤ D →
      ∃ x y : F, x ∉ B ∧ Curve n (-(a^2)) x y := by
  let := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at hq
  let U := (univ : Finset F).erase 0
  let V := (U.erase 1).erase (-1)
  let f := fun p : F × F => p.2 * (p.1^n / (1-p.2^2))
  have hv (x u : F) (h : (x,u) ∈ U ×ˢ V) : x ≠ 0 ∧ u ≠ 0 ∧ 1-u^2 ≠ 0 := by
    simp [U,V] at h
    refine ⟨h.1,h.2.2.2,?_⟩
    rw [show (1:F)-u^2 = -(u-1)*(u+1) by ring]
    exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr h.2.2.1))
      (by rw [← sub_neg_eq_add]; exact sub_ne_zero.mpr h.2.1)
  have hf : ∀ p ∈ U ×ˢ V, f p ∈ U := by
    rintro ⟨x,u⟩ h
    obtain ⟨hx,hu,hd⟩ := hv x u h
    exact mem_erase.mpr ⟨mul_ne_zero hu (div_ne_zero (pow_ne_zero _ hx) hd),mem_univ _⟩
  have hl : U.card * (2*D) < (U ×ˢ V).card := by
    rw [card_product]
    have h1 : U.card = Fintype.card F - 1 := by simp [U]
    have h2 : U.card - 1 ≤ (U.erase 1).card := pred_card_le_card_erase
    have h3 : (U.erase 1).card - 1 ≤ V.card := pred_card_le_card_erase
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  obtain ⟨a,ha,hcnt⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf hl
  have ha' : a ≠ 0 := (mem_erase.mp ha).1
  refine ⟨a,ha',?_⟩
  intro B hB
  by_contra! h
  let S := (U ×ˢ V).filter fun p => f p = a
  have hsub : ∀ p ∈ S, p.1 ∈ B := by
    rintro ⟨x,u⟩ hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hx,hu,hd⟩ := hv x u hp
    by_contra hh
    apply h x (x^n/(1-u^2)) hh
    rw [← he]
    simp only [Curve,f]
    field_simp
    ring
  obtain ⟨x,_,hbig⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (f := Prod.fst)
    hsub (show B.card*2 < S.card by change 2*D < S.card at hcnt; omega)
  let T := S.filter fun p => p.1 = x
  let q : F[X] := C a * X^2 + C (x^n) * X - C a
  have hq' : q.natDegree = 2 := by
    have h0 : q.coeff 2 = a := by
      unfold q
      rw [coeff_sub,coeff_add,coeff_C_mul,coeff_mul_X,coeff_C,coeff_X_pow,coeff_C]; simp
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (by rw [h0]; exact ha' : q.coeff 2 ≠ 0)
    unfold q
    compute_degree!
  have hne : q ≠ 0 := fun e => by simp [e] at hq'
  have hcard : T.card ≤ q.roots.toFinset.card := by
    apply card_le_card_of_injOn Prod.snd
    · rintro ⟨z,u⟩ hz
      obtain ⟨hp,hx⟩ := mem_filter.mp hz
      change z = x at hx
      subst z
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨_,_,hd⟩ := hv x u hp
      change u ∈ q.roots.toFinset
      rw [Multiset.mem_toFinset,mem_roots hne]
      simp only [IsRoot,q,eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C,← he,f]
      field_simp
      ring
    · intro z hz u hu e
      exact Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hu).2.symm) e
  exact (not_lt_of_ge (hcard.trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans hq'.le)))) hbig
end LUCurve

namespace LUCurve
open Polynomial
variable {F : Type} [Field F] {s : Finset F} {y : F → F} {a b n : ℕ}

abbrev Idx := Bool × ℕ

def read (i : Idx) (f g : F[X]) := if i.1 then g.coeff i.2 else f.coeff i.2
def sign (F : Type) [Field F] (i : Idx) (n : ℕ) : F :=
  if i.1 then (-1:F)^n * (-1:F)^i.2 else (-1:F)^i.2

lemma read_mix (i : Idx) (f g p q : F[X]) (c d : F) :
    read i (C c * f - C d * p) (C c * g - C d * q) =
      c * read i f g - d * read i p q := by
  simp only [read,coeff_sub,coeff_C_mul]
  split <;> rfl

lemma read_neg (i : Idx) (n : ℕ) (f g : F[X]) :
    read i (f.comp (-X)) (C ((-1:F)^n) * g.comp (-X)) =
      sign F i n * read i f g := by
  simp only [read,sign,coeff_C_mul,neg_coeff]
  split <;> simp [mul_assoc]

def Test (s : Finset F) (y : F → F) (a b : ℕ) (f g : F[X]) : Prop :=
  Low f a ∧ Low g b ∧ Fits s y f g

lemma Test.mix {f g p q : F[X]} (h : Test s y a b f g) (h' : Test s y a b p q)
    (c d : F) : Test s y a b (C c * f - C d * p) (C c * g - C d * q) := by
  refine ⟨h.1.mix h'.1 c d,h.2.1.mix h'.2.1 c d,?_⟩
  intro x hx
  simp [h.2.2 x hx,h'.2.2 x hx]
  ring

lemma Test.flip {f g : F[X]} (h : Test s y a b f g) (hs : Sym s y n) :
    Test s y a b (f.comp (-X)) (C ((-1:F)^n) * g.comp (-X)) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi; simp [neg_coeff,h.1 i hi]
  · intro i hi; rw [coeff_C_mul,neg_coeff,h.2.1 i hi,mul_zero,mul_zero]
  · intro x hx
    simp [eval_comp,h.2.2 _ (hs x hx).1,(hs x hx).2]
    ring

def Detect (s : Finset F) (y : F → F) (a b : ℕ) (i j : Idx) : Prop :=
  ∀ f g, Test s y a b f g → read i f g = 0 → read j f g = 0 → f = 0 ∧ g = 0

theorem indices (h : a+b < n) (h2 : 2 ≤ a+b) (hpar : Even (n+1-(a+b)))
    (hf : Free s y (a+b-2)) :
    ∃ i j : Idx, Detect s y a b i j ∧ sign F i n = -sign F j n := by
  by_cases ha : 2 ≤ a
  · obtain ⟨m,e⟩ : ∃ m, a = m+1+1 := ⟨a-2,by omega⟩
    subst a
    refine ⟨(false,m+1),(false,m),?_,by simp [sign,pow_succ]⟩
    intro f g ht hi hj
    exact hf m b (by omega) f g ((ht.1.drop hi).drop hj) ht.2.1 ht.2.2
  by_cases hb : 2 ≤ b
  · obtain ⟨m,e⟩ : ∃ m, b = m+1+1 := ⟨b-2,by omega⟩
    subst b
    refine ⟨(true,m+1),(true,m),?_,by simp [sign,pow_succ]⟩
    intro f g ht hi hj
    exact hf a m (by omega) f g ht.1 ((ht.2.1.drop hi).drop hj) ht.2.2
  have ha' : a = 1 := by omega
  have hb' : b = 1 := by omega
  subst a b
  have hodd : Odd n := by obtain ⟨m,hm⟩ := hpar; exact ⟨m,by omega⟩
  refine ⟨(false,0),(true,0),?_,by simp [sign,hodd.neg_one_pow]⟩
  exact fun f g ht hi hj => ⟨(ht.1.drop hi).zero,(ht.2.1.drop hj).zero⟩

open Classical in
theorem avoid_line {K : F} (hK : K ≠ 0) (h : a+b < n) (i j : Idx)
    (hd : Detect s y a b i j) :
    ∃ B : Finset F, B.card ≤ 2*n-2 ∧ ∀ x v : F, x ∉ B → Curve n K x v →
      ∀ f g, Test s y a b f g → read i f g = 0 → f.eval x = v * g.eval x → f = 0 ∧ g = 0 := by
  by_cases H : ∃ p q, Test s y a b p q ∧ read i p q = 0 ∧ ¬ (p = 0 ∧ q = 0)
  · obtain ⟨p,q,hp,hi,hne⟩ := H
    obtain ⟨hn,hl⟩ := norm_bound hK hp.1 hp.2.1 h hne
    refine ⟨(norm n K p q).roots.toFinset,
      le_trans (Multiset.toFinset_card_le _) (le_trans (card_roots' _) hl),?_⟩
    intro x v hx he f g ht hi' hfg
    have hu : read j p q ≠ 0 := fun e => hne (hd _ _ hp hi e)
    have hm := hd _ _ (ht.mix hp (read j p q) (read j f g))
      (by rw [read_mix,hi,hi']; ring) (by rw [read_mix]; ring)
    have hj : read j f g = 0 := by
      by_contra hh
      apply hx
      rw [Multiset.mem_toFinset,mem_roots hn]
      apply norm_root he
      apply mul_left_cancel₀ hh
      have ef := congrArg (Polynomial.eval x) hm.1
      have eg := congrArg (Polynomial.eval x) hm.2
      simp only [eval_sub,eval_mul,eval_C,eval_zero] at ef eg
      linear_combination (read j p q) * hfg - ef + v * eg
    exact hd f g ht hi' hj
  · refine ⟨∅,by simp,?_⟩
    intro x v _ _ f g ht hi _
    exact Classical.byContradiction fun hn => H ⟨f,g,ht,hi,hn⟩
end LUCurve

namespace LUCurve
open Polynomial Finset
variable {F : Type} [Field F] {s : Finset F} {y : F → F} {a b n k : ℕ}

open Classical in
theorem avoid_split {K : F} (hK : K ≠ 0) (h2 : (2:F) ≠ 0)
    (hs : Sym s y n) (hf : Free s y (a+b-2))
    (h : a+b < n) (hle : 2 ≤ a+b) (hpar : Even (n+1-(a+b))) :
    ∃ B : Finset F, B.card ≤ 4*(n-1) ∧ ∀ x v : F, x ∉ B → Curve n K x v →
      ∀ f g, Test s y a b f g → f.eval x = v * g.eval x →
        f.eval (-x) = ((-1:F)^n*v) * g.eval (-x) → f = 0 ∧ g = 0 := by
  obtain ⟨i,j,hd,hsign⟩ := indices h hle hpar hf
  obtain ⟨A,hA,eA⟩ := avoid_line hK h i j hd
  obtain ⟨B,hB,eB⟩ := avoid_line hK h j i (fun f g ht hj hi => hd f g ht hi hj)
  refine ⟨A ∪ B, (card_union_le ..).trans (by omega),?_⟩
  intro x v hx he f g ht h1 h2'
  have e (u : F) : (f.comp (-X) - C u*f).eval x =
      v * (C ((-1:F)^n) * g.comp (-X) - C u*g).eval x := by
    simp [eval_comp,h1,h2']
    ring
  have hi := eA x v (fun ha => hx (mem_union_left _ ha)) he _ _
    ((ht.flip hs).mix ht 1 (sign F i n)) (by rw [read_mix,read_neg]; ring)
    (by simpa only [map_one,one_mul] using e (sign F i n))
  have hj := eB x v (fun hb => hx (mem_union_right _ hb)) he _ _
    ((ht.flip hs).mix ht 1 (sign F j n)) (by rw [read_mix,read_neg]; ring)
    (by simpa only [map_one,one_mul] using e (sign F j n))
  have hn : C (sign F i n) - C (sign F j n) ≠ 0 := by
    rw [← map_sub,hsign,show -sign F j n - sign F j n = -(2*sign F j n) by ring]
    exact C_ne_zero.mpr (neg_ne_zero.mpr (mul_ne_zero h2 (by unfold sign; split <;> simp)))
  constructor
  · apply (mul_eq_zero.mp (_ : (C (sign F i n) - C (sign F j n))*f = 0)).resolve_left hn
    linear_combination hj.1 - hi.1
  · apply (mul_eq_zero.mp (_ : (C (sign F i n) - C (sign F j n))*g = 0)).resolve_left hn
    linear_combination hj.2 - hi.2

open Classical in
theorem avoid_all {K : F} (hK : K ≠ 0) (h2 : (2:F) ≠ 0)
    (hs : Sym s y n) (hf : Free s y k) (h : k+2 < n) (hpar : Even (n+1-(k+2))) :
    ∃ B : Finset F, B.card ≤ n*(4*(n-1)) ∧ ∀ x v : F, x ∉ B → Curve n K x v →
      ∀ (s' : Finset F) (y' : F → F), s ⊆ s' → (∀ z ∈ s, y' z = y z) →
        x ∈ s' → y' x = v → -x ∈ s' → y' (-x) = (-1:F)^n*v → Free s' y' (k+2) := by
  have H (a : ℕ) (ha : a ∈ range (k+3)) := by
    have hsum : a+(k+2-a) = k+2 := by rw [mem_range] at ha; omega
    exact avoid_split (a:=a) (b:=k+2-a) hK h2 hs (by simpa [hsum] using hf)
      (by omega) (by omega) (by rwa [hsum])
  choose B hB hfree using H
  let T := (range (k+3)).attach
  let A := T.biUnion fun a => B a.1 a.2
  have hA : A.card ≤ n*(4*(n-1)) := by
    apply le_trans (card_biUnion_le ..)
    apply le_trans (sum_le_sum (g:=fun _ => 4*(n-1)) (fun i _ => hB i.1 i.2))
    simp only [sum_const,smul_eq_mul,T,card_attach,card_range]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨A,hA,?_⟩
  intro x v hx he s' y' hsub hy hx' hv hx'' hv' a b hab f g hl hl' ht
  have ha : a ∈ range (k+3) := mem_range.mpr (by omega)
  have hx0 : x ∉ B a ha := fun he =>
    hx (mem_biUnion.mpr ⟨⟨a,ha⟩,mem_attach _ _,he⟩)
  apply hfree a ha x v hx0 he f g
  · refine ⟨hl,by rwa [show k+2-a = b by omega],?_⟩
    intro z hz
    rw [ht z (hsub hz),hy z hz]
  · rw [ht x hx',hv]
  · rw [ht _ hx'',hv']
end LUCurve

namespace LUCurve
open Polynomial Finset
variable {F : Type} [Field F]

def Data (n : ℕ) (K : F) (k : ℕ) : Prop :=
  ∃ (s : Finset F) (y : F → F), s.card = k ∧ Sym s y n ∧ Free s y k ∧
    ∀ x ∈ s, Curve n K x (y x)

lemma curve_flip {n : ℕ} {K x y : F} (h : Curve n K x y) : Curve n K (-x) ((-1:F)^n*y) := by
  have he : ((-1:F)^n)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; simp
  unfold Curve at *
  rw [mul_pow,he,one_mul,neg_pow]
  linear_combination h - x^n*y*he

end LUCurve

open Polynomial Finset LUCurve Classical in
theorem lu_interpolation_data (F : Type) [Field F] [Finite F] (h2 : (2:F) ≠ 0)
    (n : ℕ) (hn : 3 ≤ n) (hq : 8*n^2 ≤ Nat.card F) :
    ∃ K : F, K ≠ 0 ∧ Data n K (n-1) := by
  obtain ⟨a,ha,hr⟩ := reservoir F n (n*(4*(n-1))+n+1) (by
    nlinarith [congrArg (fun t : ℕ => n*t) (Nat.sub_add_cancel (by omega : 1 ≤ n))])
  let K := -(a^2)
  have hK : K ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ ha)
  refine ⟨K,hK,?_⟩
  suffices H : ∀ k < n, Even (n+1-k) → Data n K k by
    exact H _ (by omega) (by rw [show n+1-(n-1) = 2 by omega]; exact even_two)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk hpar
    match k with
    | 0 =>
      refine ⟨∅,fun _ => 0,rfl,by simp [LUCurve.Sym],?_,by simp⟩
      intro i j he f g hf hg _
      have ei : i = 0 := by omega
      have ej : j = 0 := by omega
      subst i j
      exact ⟨hf.zero,hg.zero⟩
    | 1 =>
      have he : Even n := by simpa using hpar
      refine ⟨{0},fun _ => a,by simp,by simp [LUCurve.Sym,he.neg_one_pow],?_,?_⟩
      · intro i j heq f g hf hg hfg
        have hx := hfg 0 (by simp)
        change f.eval 0 = a * g.eval 0 at hx
        rw [← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero] at hx
        rcases show i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 by omega with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · have hz := hf.zero
          rw [hz,coeff_zero,eq_comm] at hx
          exact ⟨hz, (hg.drop ((mul_eq_zero.mp hx).resolve_left ha)).zero⟩
        · have hz := hg.zero
          rw [hz,coeff_zero,mul_zero] at hx
          exact ⟨(hf.drop hx).zero,hz⟩
      · simp [Curve,K,zero_pow (show n ≠ 0 by omega)]
    | k+2 =>
      obtain ⟨s,y,hs,hsym,hfree,hc⟩ := ih k (by omega) (by omega)
        (by obtain ⟨m,hm⟩ := hpar; exact ⟨m+1,by omega⟩)
      obtain ⟨B,hB,havoid⟩ := avoid_all hK h2 hsym hfree hk hpar
      obtain ⟨x,v,hx,hv⟩ := hr (insert 0 (s ∪ B))
        ((card_insert_le ..).trans (by have := card_union_le s B; omega))
      simp only [mem_insert,mem_union,not_or] at hx
      obtain ⟨hx0,hxs,hxb⟩ := hx
      have hnx : -x ∉ s := by intro e; exact hxs (by simpa using (hsym _ e).1)
      have hne : x ≠ -x := by
        intro e
        apply mul_ne_zero h2 hx0
        rw [two_mul,← neg_eq_iff_add_eq_zero]; exact e.symm
      let t := insert x (insert (-x) s)
      let z := fun u => if u = x then v else if u = -x then (-1:F)^n*v else y u
      have hz (u) (hu : u ∈ s) : z u = y u := by
        simp [z,show u ≠ x from fun e => hxs (e ▸ hu),show u ≠ -x from fun e => hnx (e ▸ hu)]
      have hzx : z x = v := by simp [z]
      have hzy : z (-x) = (-1:F)^n*v := by simp [z,hne.symm]
      have hsub : s ⊆ t := fun u hu => mem_insert_of_mem (mem_insert_of_mem hu)
      refine ⟨t,z,?_,?_,havoid x v hxb hv t z hsub hz (by simp [t]) hzx (by simp [t]) hzy,?_⟩
      · simp [t,card_insert_of_notMem,hne,hxs,hnx,hs]
      · intro u hu
        simp only [t,mem_insert] at hu
        rcases hu with rfl|rfl|hu
        · simp [t,hzx,hzy]
        · simp only [neg_neg,hzx,hzy,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow]
          exact ⟨by simp [t],trivial⟩
        · obtain ⟨hm,he⟩ := hsym u hu
          exact ⟨hsub hm,by rw [hz u hu,hz _ hm,he]⟩
      · intro u hu
        simp only [t,mem_insert] at hu
        rcases hu with rfl|rfl|hu
        · rw [hzx]; exact hv
        · rw [hzy]; exact curve_flip hv
        · rw [hz _ hu]; exact hc u hu
