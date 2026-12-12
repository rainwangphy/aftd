import AFTD.Prelude
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.C

/-!
# lu_layer_growth

Topic: graphs   Node: e292cd7fd7e1

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

Let F have odd order q, n be nonzero in F, and K ≠ 0. Write e = n mod 2, c = 1−e and H(Y) = X^e Y (X^floor(n/2)−Y)−K. Suppose for every 1 ≤ j ≤ floor(n/2) at least q^j/(5j) monic irreducibles of degree j other than X admit a root of H modulo them. Write L(r) for the number of pairs (D,Y) with D monic of degree r−c, deg Y < r and X^c D dividing H(Y), taking zero pairs if r<c. Then q L(r) ≤ 20 L(r+1) for every natural r < floor(n/2).
-/

namespace LUCount
open Polynomial Finset
variable {F : Type} [Field F] {n j r : ℕ} {K : F} {D P A B p : F[X]}
noncomputable section
open Classical

def c (n : ℕ) := 1-n%2

structure Entry (n : ℕ) (K : F) (r : ℕ) (w : F[X] × F[X]) : Prop where
  mon : w.1.Monic
  size : w.1.natDegree + c n = r
  low : w.2.degree < ↑r
  div : X^(c n)*w.1 ∣ H n K w.2

lemma sizeX (h : D.Monic) (n : ℕ) :
    (X^(c n)*D).degree = ↑(D.natDegree + c n) := by
  rw [degree_mul,degree_X_pow,degree_eq_natDegree h.ne_zero,Nat.cast_add,add_comm]

def Atom (p : F[X]) := p = 1 ∨ (p.Monic ∧ Irreducible p)
def Peak (D : F[X]) (j : ℕ) : Prop :=
  (∃ p : F[X], Atom p ∧ p ∣ D ∧ p.natDegree = j) ∧
  ∀ p : F[X], Atom p → p ∣ D → p.natDegree ≤ j

lemma Atom.mon (h : Atom p) : p.Monic := h.elim (fun e => e.symm ▸ monic_one) And.left

lemma Peak.unique (h : Peak D j) (h' : Peak D r) : j = r := by
  obtain ⟨p,hp,hd,hj⟩ := h.1
  obtain ⟨q,hq,hd',hr⟩ := h'.1
  exact le_antisymm (hj ▸ h'.2 p hp hd) (hr ▸ h.2 q hq hd')

lemma Peak.mul {s : F[X]} (h : Peak D j) (ha : A ∣ D)
    (hm : s.Monic) (hi : Irreducible s) (hs : s.natDegree = j+1) :
    Peak (A*s) (j+1) := by
  refine ⟨⟨s,.inr ⟨hm,hi⟩,dvd_mul_left _ _,hs⟩,?_⟩
  intro p hp hd
  rcases hp with rfl|⟨hp,hp'⟩
  · simp
  rcases hp'.prime.dvd_or_dvd hd with hd|hd
  · exact (h.2 p (.inr ⟨hp,hp'⟩) (hd.trans ha)).trans (by omega)
  · rw [eq_of_monic_of_associated hp hm (hp'.associated_of_dvd hi hd),hs]

def layer (n : ℕ) (K : F) [Finite F] (r : ℕ) : Finset (F[X] × F[X]) :=
  (small F (r+1) ×ˢ small F r).filter (Entry n K r)

variable [Finite F]

lemma mem_layer {w : F[X] × F[X]} : w ∈ layer n K r ↔ Entry n K r w := by
  rw [layer,mem_filter,and_iff_right_of_imp]
  intro h
  rw [mem_product,mem_small,mem_small,degree_eq_natDegree h.mon.ne_zero]
  refine ⟨?_,h.low⟩
  have := h.size
  exact_mod_cast (by omega : w.1.natDegree < r+1)

def atoms (F : Type) [Field F] [Finite F] (j : ℕ) : Finset F[X] :=
  if j=0 then {1} else primes F j

lemma mem_atoms : p ∈ atoms F j ↔ Atom p ∧ p.natDegree=j := by
  unfold atoms
  split
  · subst j
    rw [mem_singleton]
    constructor
    · rintro rfl; exact ⟨.inl rfl,natDegree_one⟩
    · rintro ⟨h|⟨_,hi⟩,he⟩
      · exact h
      · exact absurd he hi.natDegree_pos.ne'
  · rename_i h
    rw [mem_primes]
    constructor
    · rintro ⟨hm,hi,he⟩;exact ⟨.inr ⟨hm,hi⟩,he⟩
    · rintro ⟨rfl|⟨hm,hi⟩,he⟩
      · exact (h (he.symm.trans natDegree_one)).elim
      · exact ⟨hm,hi,he⟩

lemma atom_bound (F : Type) [Field F] [Finite F] (j : ℕ) :
    (j+1)*(atoms F j).card ≤ 2*(Nat.card F)^j := by
  by_cases h : j=0
  · simp [h,atoms]
  rw [atoms,if_neg h]
  have ht := upper F j (by omega)
  nlinarith [Nat.mul_le_mul_right (primes F j).card (show 1 ≤ j by omega)]

lemma exists_peak (h : D.Monic) :
    ∃ j, j ≤ D.natDegree ∧ Peak D j := by
  let S := (small F (D.natDegree+1)).filter fun p => Atom p ∧ p ∣ D
  have hs (p : F[X]) (hp : Atom p) (hd : p ∣ D) : p ∈ S := by
    refine mem_filter.mpr ⟨mem_small.mpr ?_,hp,hd⟩
    rw [degree_eq_natDegree hp.mon.ne_zero]
    exact_mod_cast Nat.lt_succ_of_le (natDegree_le_of_dvd hd h.ne_zero)
  obtain ⟨p,hp,hle⟩ := exists_max_image S natDegree ⟨1,hs 1 (.inl rfl) (one_dvd _)⟩
  obtain ⟨_,hm,hd⟩ := mem_filter.mp hp
  exact ⟨_,natDegree_le_of_dvd hd h.ne_zero,⟨p,hm,hd,rfl⟩,
    fun q hq hdq => hle q (hs q hq hdq)⟩

end
end LUCount

namespace LUCount
open Polynomial Finset
variable {F : Type} [Field F] {n j r : ℕ} {K : F} {D P Q Y A B p : F[X]}

lemma H_sub (n : ℕ) (K : F) (P Q : F[X]) :
    H n K P - H n K Q = X^(n%2) * (P-Q) * (X^(n/2)-P-Q) := by
  unfold H;ring

lemma H_dvd (hd : B ∣ H n K P) (h : B ∣ Q-P) : B ∣ H n K Q := by
  apply (dvd_sub_left hd).mp
  rw [H_sub]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _

lemma unramified (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0)
    (hi : Irreducible p) (hd : p^2 ∣ H n K P) :
    ¬p ∣ X^(n/2)-P-P := by
  intro h
  have he : X^n - C (4*K) = 4 * H n K P + X^(n%2)*(X^(n/2)-P-P)^2 := by
    have hv : (X:F[X])^n=X^(n%2)*(X^(n/2))^2 := by
      rw [← pow_mul,← pow_add,mul_comm (n/2),add_comm,Nat.div_add_mod]
    rw [hv,H,map_mul,map_ofNat];ring
  have hh : p^2 ∣ X^n - C (4*K) := by
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h 2) _)
  have hx : p ∣ X^n - C (4*K) := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hh
  have ht : p ∣ derivative (X^n-C (4*K)) := by
    obtain ⟨Z,hZ⟩ := hh
    rw [hZ,pow_two,mul_assoc,derivative_mul,derivative_mul]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_right _ _)
  rw [map_sub,derivative_C,sub_zero,derivative_X_pow] at ht
  have hu : IsUnit (C (n:F)) := (isUnit_iff_ne_zero.mpr hn).map C
  have hp := hi.prime.dvd_of_dvd_pow (hu.dvd_mul_left.mp ht)
  have hc : p ∣ C (4*K) := (dvd_sub_right (dvd_pow hp (by
    intro e; subst n; simp at hn))).mp hx
  have h4 : (4:F) ≠ 0 := by rw [show (4:F)=2*2 by ring]; exact mul_ne_zero h2 h2
  exact hi.not_isUnit (isUnit_of_dvd_unit hc ((isUnit_iff_ne_zero.mpr (mul_ne_zero h4 hk)).map C))

lemma short_eq (_hb : B ≠ 0) (hl : P.degree < B.degree) (hr : Q.degree < B.degree)
    (hd : B ∣ P-Q) : P=Q := by
  by_contra h
  exact not_le.mpr ((degree_sub_le _ _).trans_lt (max_lt hl hr)) (degree_le_of_dvd hd (sub_ne_zero.mpr h))

lemma two_residues (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0)
    (hp : Atom p) (ha : A ≠ 0)
    (hd : A*p ∣ H n K P) (hd' : A*p ∣ H n K Q)
    (hl : P.degree < (A*p).degree) (hr : Q.degree < (A*p).degree)
    (hm : A ∣ P-Q) (h : P ≠ Q) :
    IsCoprime p A ∧ p ∣ X^(n/2)-P-Q := by
  have hne := mul_ne_zero ha hp.mon.ne_zero
  have he : ¬ A*p ∣ P-Q := fun he => h (short_eq hne hl hr he)
  rcases hp with rfl|⟨_,hi⟩
  · exact (he (by simpa using hm)).elim
  have hb : ¬ p ∣ X^(n%2) := by
    intro hg
    have hc : p ∣ C K :=
      (dvd_sub_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hg P) (X^(n/2)-P))).mp
        ((dvd_mul_left _ A).trans hd)
    exact hi.not_isUnit (isUnit_of_dvd_unit hc ((isUnit_iff_ne_zero.mpr hk).map C))
  have ht : p ∣ X^(n/2)-P-Q := by
    obtain ⟨R,hR⟩ := hm
    have hh := dvd_sub hd hd'
    rw [H_sub,hR,mul_left_comm _ A R,mul_assoc A,mul_dvd_mul_iff_left ha] at hh
    rcases hi.prime.dvd_or_dvd hh with h1|h1
    · have hg := (hi.prime.dvd_or_dvd h1).resolve_left hb
      exact (he (hR.symm ▸ mul_dvd_mul_left A hg)).elim
    exact h1
  refine ⟨hi.coprime_iff_not_dvd.mpr ?_,ht⟩
  intro hv
  have hsq : p^2 ∣ H n K P := by rw [pow_two]; exact (mul_dvd_mul_right hv p).trans hd
  apply unramified h2 hn hk hi hsq
  convert dvd_sub ht (hv.trans hm) using 1
  ring
end LUCount

namespace LUCount
open Polynomial Finset
variable {F : Type} [Field F] [Finite F] {n j r : ℕ} {K : F} {D P Q A p s : F[X]}
noncomputable section
open Classical

def pieces (n : ℕ) (K : F) (r j : ℕ) :=
  (layer n K r).filter fun w => Peak w.1 j

def Trade (n : ℕ) (K : F) (j : ℕ) (v w : (F[X] × F[X]) × F[X]) :=
  ∃ A : F[X], A.Monic ∧ w.2 ∈ atoms F j ∧ v.2 ∈ good n K (j+1) ∧
    v.1.1 = A*w.2 ∧ w.1.1 = A*v.2 ∧ (∀ t ∈ good n K (j+1), ¬ t ∣ A) ∧
    X^(c n)*A ∣ v.1.2-w.1.2

omit [Finite F] in
lemma product_crt (B s : F[X]) (hb : B ≠ 0) (hs : s ≠ 0) (hc : IsCoprime s B)
    (h : B ∣ H n K P) (h' : s ∣ H n K Q) :
    ∃ W : F[X], W.degree < (B*s).degree ∧ B*s ∣ H n K W ∧ B ∣ P-W := by
  obtain ⟨a,b,he⟩ := hc
  let T := a*s*P+b*B*Q
  let W := T%(B*s)
  have hd : B*s ∣ T-W :=
    ⟨_,(eq_sub_iff_add_eq.mpr (EuclideanDomain.div_add_mod T (B*s))).symm⟩
  have h1 : B ∣ P-W := by
    have hh : B ∣ P-T := by
      refine ⟨b*(P-Q),?_⟩
      unfold T
      linear_combination -P*he
    simpa using dvd_add hh ((dvd_mul_right _ s).trans hd)
  have h2 : s ∣ Q-W := by
    have hh : s ∣ Q-T := by
      refine ⟨a*(Q-P),?_⟩
      unfold T
      linear_combination -Q*he
    simpa using dvd_add hh ((dvd_mul_left _ B).trans hd)
  exact ⟨W,EuclideanDomain.mod_lt _ (mul_ne_zero hb hs),
    (show IsCoprime s B from ⟨a,b,he⟩).symm.mul_dvd
      (H_dvd h (dvd_sub_comm.mp h1)) (H_dvd h' (dvd_sub_comm.mp h2)),h1⟩

lemma trade_exists {v : (F[X] × F[X]) × F[X]}
    (hv : v ∈ pieces n K r j ×ˢ good n K (j+1)) :
    ∃ w ∈ pieces n K (r+1) (j+1) ×ˢ atoms F j, Trade n K j v w := by
  rcases v with ⟨⟨D,P⟩,s⟩
  obtain ⟨h0,hs⟩ := mem_product.mp hv
  obtain ⟨hd,hp⟩ := mem_filter.mp h0
  have h := mem_layer.mp hd
  obtain ⟨sm,si,sd,sx,Q,hQ⟩ := mem_good.mp hs
  obtain ⟨p,hm,hpd,hj⟩ := hp.1
  obtain ⟨A,ha⟩ := hpd
  change D=p*A at ha
  rw [mul_comm] at ha
  have hd' : A ∣ D := by rw [ha];exact dvd_mul_right _ _
  have hm' : A.Monic := hm.mon.of_mul_monic_right (by rw [← ha];exact h.mon)
  have hs' : ¬s ∣ A := by
    intro h'
    have he := hp.2 s (.inr ⟨sm,si⟩) (h'.trans hd')
    change s.natDegree = j+1 at sd
    omega
  have hcop : IsCoprime s (X^(c n)*A) := by
    apply si.coprime_iff_not_dvd.mpr
    intro f
    have hg := si.prime.dvd_of_dvd_pow ((si.prime.dvd_or_dvd f).resolve_right hs')
    exact sx (eq_of_monic_of_associated sm monic_X (si.associated_of_dvd irreducible_X hg))
  have h1 : X^(c n)*A ∣ H n K P := (mul_dvd_mul_left _ hd').trans h.div
  obtain ⟨W,hw,ht,hb⟩ := product_crt _ _ (mul_ne_zero (pow_ne_zero _ X_ne_zero) hm'.ne_zero)
    sm.ne_zero hcop h1 hQ
  have h2 : (A*s).natDegree + c n = r+1 := by
    have hh : D.natDegree + c n = r := h.size
    rw [ha,natDegree_mul hm'.ne_zero hm.mon.ne_zero,hj] at hh
    rw [natDegree_mul hm'.ne_zero sm.ne_zero,sd]
    omega
  rw [mul_assoc] at ht hw
  rw [sizeX (hm'.mul sm),h2] at hw
  refine ⟨((A*s,W),p),mem_product.mpr ⟨mem_filter.mpr ⟨mem_layer.mpr
    ⟨hm'.mul sm,h2,hw,ht⟩,hp.mul hd' sm si sd⟩,mem_atoms.mpr ⟨hm,hj⟩⟩,
    A,hm',mem_atoms.mpr ⟨hm,hj⟩,hs,ha,rfl,?_,hb⟩
  intro t ht' hd''
  obtain ⟨tm,ti,td,_⟩ := mem_good.mp ht'
  have he := hp.2 t (.inr ⟨tm,ti⟩) (hd''.trans hd')
  omega

end
end LUCount

namespace LUCount
open Polynomial Finset
variable {F : Type} [Field F] [Finite F] {n j r : ℕ} {K : F}
  {v u w : (F[X] × F[X]) × F[X]}

lemma Trade.common (hv : Trade n K j v w) (hu : Trade n K j u w) :
    v.2=u.2 ∧ v.1.1=u.1.1 ∧
    ∀ A : F[X], w.1.1=A*v.2 → X^(c n)*A ∣ v.1.2-u.1.2 := by
  obtain ⟨A,_,_,hs,hp,he,_,h⟩ := hv
  obtain ⟨B,_,_,ht,hq,hf,hne,h'⟩ := hu
  obtain ⟨sm,si,sd,_⟩ := mem_good.mp hs
  obtain ⟨tm,ti,td,_⟩ := mem_good.mp ht
  have hd : v.2 ∣ B*u.2 := by rw [← hf,he];exact dvd_mul_left _ _
  have hst : v.2 = u.2 := by
    rcases si.prime.dvd_or_dvd hd with ha|ha
    · exact (hne _ hs ha).elim
    · exact eq_of_monic_of_associated sm tm (si.associated_of_dvd ti ha)
  have hab := mul_right_cancel₀ tm.ne_zero (show A*u.2 = B*u.2 by rw [← hst,← he,hf,hst])
  subst B
  refine ⟨hst,hp.trans hq.symm,?_⟩
  intro C hc
  have hca := mul_right_cancel₀ sm.ne_zero (hc.symm.trans he)
  rw [hca]
  simpa using dvd_sub h h'

lemma Trade.rigid (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0)
    (hv : Trade n K j v w) (hu : Trade n K j u w) (hv' : Entry n K r v.1)
    (hu' : Entry n K r u.1) (hne : v ≠ u) :
    w.2 ∣ X^(n/2)-v.1.2-u.1.2 ∧
    ∀ A : F[X], w.1.1=A*v.2 → IsCoprime w.2 (X^(c n)*A) := by
  obtain ⟨hs,hd,hh⟩ := hv.common hu
  obtain ⟨A,hm,hp,hs',ha,he,_,_⟩ := hv
  have he' : v.1.2 ≠ u.1.2 := fun e => hne (Prod.ext (Prod.ext hd e) hs)
  have eq : (X^(c n)*A*w.2).degree = ↑r := by
    rw [mul_assoc,← ha,sizeX hv'.mon,hv'.size]
  have h0 := hv'.div
  have h1 := hu'.div
  rw [← hd] at h1
  rw [ha,← mul_assoc] at h0 h1
  obtain ⟨hc,ht⟩ := two_residues h2 hn hk (mem_atoms.mp hp).1
    (mul_ne_zero (pow_ne_zero _ X_ne_zero) hm.ne_zero) h0 h1
    (by rw [eq];exact hv'.low) (by rw [eq];exact hu'.low) (hh _ he) he'
  refine ⟨ht,?_⟩
  intro B hb
  rw [mul_right_cancel₀ (mem_good.mp hs').1.ne_zero (hb.symm.trans he)]
  exact hc

lemma Trade.triple {z : (F[X] × F[X]) × F[X]} (h2 : (2:F) ≠ 0)
    (hn : (n:F) ≠ 0) (hk : K ≠ 0) (hv : Trade n K j v w) (hu : Trade n K j u w)
    (hz : Trade n K j z w) (hv' : Entry n K r v.1)
    (hu' : Entry n K r u.1) (hz' : Entry n K r z.1)
    (huv : u ≠ v) (hzv : z ≠ v) : u=z := by
  obtain ⟨h0,hc⟩ := hv.rigid h2 hn hk hu hv' hu' huv.symm
  have h1 := (hv.rigid h2 hn hk hz hv' hz' hzv.symm).1
  have hd : w.2 ∣ u.1.2-z.1.2 := by simpa using dvd_sub h1 h0
  obtain ⟨hs,hr,hh⟩ := hu.common hz
  have hs' := (hv.common hu).1
  obtain ⟨A,hm,hp,_,ha,he,_,_⟩ := hu
  have ht : X^(c n)*A*w.2 ∣ u.1.2-z.1.2 := by
    have he' : w.1.1=A*v.2 := by rw [hs'];exact he
    exact (hc _ he').symm.mul_dvd (hh _ he) hd
  rw [mul_assoc,← ha] at ht
  have heq := sizeX hu'.mon n
  rw [hu'.size] at heq
  exact Prod.ext (Prod.ext hr (short_eq
    (mul_ne_zero (pow_ne_zero _ X_ne_zero) hu'.mon.ne_zero)
    (by rw [heq];exact hu'.low) (by rw [heq];exact hz'.low) ht)) hs
end LUCount

namespace LUCount
open Polynomial Finset
variable {F : Type} [Field F] [Finite F] {n j r : ℕ} {K : F}

lemma at_most_two {α : Type} (s : Finset α)
    (h : ∀ v ∈ s, ∀ u ∈ s, ∀ z ∈ s, u ≠ v → z ≠ v → u=z) : s.card ≤ 2 := by
  classical
  by_cases hn : s.Nonempty
  · obtain ⟨v,hv⟩ := hn
    by_cases he : ∃ u ∈ s, u ≠ v
    · obtain ⟨u,hu,huv⟩ := he
      have ht : s ⊆ {v,u} := by
        intro z hz
        by_cases hzv : z=v
        · simp [hzv]
        · simp [← h v hv u hu z hz huv hzv]
      exact (card_le_card ht).trans ((card_insert_le ..).trans (by simp))
    · push Not at he
      have ht : s ⊆ {v} := fun z hz => mem_singleton.mpr (he z hz)
      exact (card_le_card ht).trans (by simp)
  · simp [not_nonempty_iff_eq_empty.mp hn]

lemma trade_count (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0) (j r : ℕ) :
    (pieces n K r j).card * (good n K (j+1)).card ≤
      2 * ((pieces n K (r+1) (j+1)).card * (atoms F j).card) := by
  classical
  let S := pieces n K r j ×ˢ good n K (j+1)
  let T := pieces n K (r+1) (j+1) ×ˢ atoms F j
  have ht : ∀ v ∈ S, ∃ w ∈ T, Trade n K j v w := fun _ hv => trade_exists hv
  choose! f hf he using ht
  rw [← card_product,← card_product]
  refine card_le_mul_card_image_of_maps_to (f:=f) hf 2 ?_
  intro w _
  have key (v) (h : v ∈ S.filter (fun v => f v = w)) :
      Trade n K j v w ∧ Entry n K r v.1 := by
    obtain ⟨hv,hv'⟩ := mem_filter.mp h
    exact ⟨hv' ▸ he v hv,mem_layer.mp (mem_filter.mp (mem_product.mp hv).1).1⟩
  apply at_most_two
  intro v hv u hu z hz
  exact Trade.triple h2 hn hk (key v hv).1 (key u hu).1 (key z hz).1
    (key v hv).2 (key u hu).2 (key z hz).2

lemma piece_count (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0) (j r : ℕ)
    (hg : Nat.card F^(j+1) ≤ 5*(j+1)*(good n K (j+1)).card) :
    Nat.card F * (pieces n K r j).card ≤ 20 * (pieces n K (r+1) (j+1)).card := by
  have ht := trade_count h2 hn hk j r
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (Nat.card_pos (α := F)) j)
  calc
    _ = (pieces n K r j).card * Nat.card F^(j+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hg
    _ = 5*(j+1)*((pieces n K r j).card * (good n K (j+1)).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ht
    _ = 10*(pieces n K (r+1) (j+1)).card * ((j+1)*(atoms F j).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (atom_bound F j)
    _ = _ := by ring

lemma piece_sum (n : ℕ) (K : F) (r : ℕ) :
    (layer n K r).card = ∑ j ∈ range (r+1), (pieces n K r j).card := by
  classical
  have hh : layer n K r = (range (r+1)).biUnion (pieces n K r) := by
    ext v
    rw [mem_biUnion]
    constructor
    · intro hv
      have he := mem_layer.mp hv
      obtain ⟨j,hj,hp⟩ := exists_peak he.mon
      have := he.size
      exact ⟨j,mem_range.mpr (by omega),mem_filter.mpr ⟨hv,hp⟩⟩
    · rintro ⟨_,_,h⟩
      exact (mem_filter.mp h).1
  rw [hh,card_biUnion]
  intro i _ j _ hij
  exact disjoint_left.mpr fun _ hv hw => hij (Peak.unique (mem_filter.mp hv).2 (mem_filter.mp hw).2)
end LUCount

open LUCount Finset in
theorem lu_layer_growth {F : Type} [Field F] [Finite F] (h2 : (2:F) ≠ 0)
    (n : ℕ) (hn : (n:F) ≠ 0) (K : F) (hk : K ≠ 0)
    (hg : ∀ j : ℕ, 0 < j → j ≤ n/2 → Nat.card F ^ j ≤ 5*j*(good n K j).card)
    (r : ℕ) (hr : r < n/2) :
    Nat.card F * (layer n K r).card ≤ 20 * (layer n K (r+1)).card := by
  rw [piece_sum,piece_sum,sum_range_succ' (fun j => (pieces n K (r+1) j).card)]
  refine le_trans ?_ (Nat.mul_le_mul_left 20 (Nat.le_add_right _ _))
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun j hj => piece_count h2 hn hk j r (hg _ (by omega) ?_)
  have := mem_range.mp hj
  omega
