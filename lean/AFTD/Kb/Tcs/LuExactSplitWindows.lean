import AFTD.Prelude
import AFTD.Kb.Tcs.LuShiftFromCoefficientWindow
import AFTD.Kb.Tcs.LuSeparatedTailCollision
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuShiftFree
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.C

/-!
# lu_exact_split_windows

Topic: graphs   Node: d8ee95bcc781

Provenance: helper lemma. Helper for the OP-3475 campaign, arXiv:2612.15984, Conjecture 1. Exact count for unrestricted coefficient windows in the polynomial half-word criterion. Extends the single target of lu_shift_from_coefficient_window.

Over any finite field F with q elements let B be a nonzero polynomial with deg B+1=e+2d. For r≤d, there is a set T of (q−1)^r vectors in F^r such that for every Y of degree <d the first r split tests for B and X^e Y(X²) hold exactly when the r leading slots of Y belong to T.
-/

namespace LUHeads
open Polynomial LUCount LUPoly Finset Classical LUCurve LUShift LUGap LUCover
noncomputable section

variable {F : Type} [Field F] {B P Q W f g Y Z : F[X]} {a b d e j k r : ℕ}

lemma sub_low (u : Low f a) (v : Low g a) : Low (f-g) a := by
  intro i hi
  rw [coeff_sub,u _ hi,v _ hi,sub_self]

lemma add_low (u : Low f a) (v : Low g a) : Low (f+g) a := by
  intro i hi
  rw [coeff_add,u _ hi,v _ hi,add_zero]

lemma from_low {f : F[X]} (hf : Low f a) (hb : B.degree=↑a) (h : B ∣ f) : f=0 := by
  by_contra z
  have v := degree_le_of_dvd h z
  rw [hb] at v
  exact (not_lt_of_ge v) ((degree_lt_iff_coeff_zero _ _).mpr hf)

lemma solve [Finite F] (hb : B.degree=↑b) (prev : splitTest B P j) (ha : a+j=b) :
    ∃ f g : F[X], Low f a ∧ Low g j ∧ B ∣ f-P*(X^j+g) := by
  have hB : B ≠ 0 := by intro z;rw [z,degree_zero] at hb;exact WithBot.coe_ne_bot hb.symm
  let T := small F a ×ˢ small F j
  let φ := fun w : F[X] × F[X] => (w.1-P*w.2)%B
  have smallB (A : F[X]) : A%B ∈ small F b := mem_small.mpr (hb ▸ degree_mod_lt _ hB)
  have mem {w : F[X] × F[X]} (h : w ∈ T) : Low w.1 a ∧ Low w.2 j :=
    ⟨(degree_lt_iff_coeff_zero ..).mp (mem_small.mp (mem_product.mp h).1),
     (degree_lt_iff_coeff_zero ..).mp (mem_small.mp (mem_product.mp h).2)⟩
  have inj : Set.InjOn φ T := by
    intro w hw v hv ev
    have u : B ∣ (w.1-v.1) - P*(w.2-v.2) := by
      rw [show w.1-v.1-P*(w.2-v.2) = (w.1-P*w.2)-(v.1-P*v.2) by ring]
      exact rem_same ev
    have t := prev.2 a j (by rwa [natDegree_eq_of_degree_eq_some hb]) le_rfl _ _
      (sub_low (mem hw).1 (mem hv).1) (sub_low (mem hw).2 (mem hv).2) u
    exact Prod.ext (sub_eq_zero.mp t.1) (sub_eq_zero.mp t.2)
  have im : T.image φ = small F b := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr (fun w _ => smallB _)) ?_
    rw [card_image_of_injOn inj]
    unfold T
    rw [card_product,small_card,small_card,small_card,←pow_add,ha]
  obtain ⟨w,hw,ew⟩ := mem_image.mp (im.symm ▸ smallB (P*X^j) : (P*X^j)%B ∈ T.image φ)
  refine ⟨w.1,w.2,(mem hw).1,(mem hw).2,?_⟩
  rw [show w.1-P*(X^j+w.2)=(w.1-P*w.2)-P*X^j by ring]
  exact rem_same ew

lemma extension (prev : splitTest B P j) (ha : a+1+j=B.natDegree)
    (hf : Low f (a+1)) (hg : Low g j) (div : B ∣ f-P*(X^j+g)) :
    splitTest B P (j+1) ↔ f.coeff a ≠ 0 := by
  have x : Low (X^j+g) (j+1) := add_low (low_of_deg (by rw [natDegree_X_pow];omega))
    (hg.mono (by omega))
  have one : (X^j+g).coeff j=1 := by rw [coeff_add,hg j le_rfl,add_zero,coeff_X_pow_self]
  constructor
  · intro h u
    have y := (h.2 a (j+1) (by omega) le_rfl _ _ (hf.drop u) x div).2
    rw [y,coeff_zero] at one
    exact zero_ne_one one
  intro u
  refine ⟨by omega,?_⟩
  intro a' t ht le F' G' v w h
  rcases lt_or_eq_of_le le with lt|rfl
  · exact prev.2 _ _ ht (by omega) _ _ v w h
  have ea : a'=a := by omega
  subst a'
  let c := G'.coeff j
  have s : Low (G'-C c*(X^j+g)) j := by
    apply Low.drop
    · simpa using w.mix x 1 c
    rw [coeff_sub,coeff_C_mul,one,mul_one,sub_self]
  have y : Low (F'-C c*f) (a+1) := by
    simpa using (v.mono (show a ≤ a+1 by omega)).mix hf 1 c
  have dv : B ∣ (F'-C c*f)-P*(G'-C c*(X^j+g)) := by
    rw [show F'-C c*f-P*(G'-C c*(X^j+g)) = (F'-P*G') - C c*(f-P*(X^j+g)) by ring]
    exact dvd_sub h (dvd_mul_of_dvd_right div _)
  obtain ⟨e,e'⟩ := prev.2 _ _ ha le_rfl _ _ y s dv
  have t := congrArg (fun A : F[X] => A.coeff a) e
  change (F'-C c*f).coeff a = (0:F[X]).coeff a at t
  rw [coeff_sub,coeff_C_mul,v a le_rfl,coeff_zero,zero_sub,neg_eq_zero] at t
  have z := (mul_eq_zero.mp t).resolve_right u
  simpa [z] using And.intro e e'

end
end LUHeads

namespace LUHeads
open Polynomial LUCount LUPoly Finset Classical LUCurve LUShift LUGap LUCover
noncomputable section

variable {F : Type} [Field F] {B P Q W f g Y Z : F[X]} {a b d e j k r : ℕ}

lemma prev_add (prev : splitTest B P j) (hk : k+2*j+1=B.natDegree)
    (hw : W.natDegree ≤ k) : splitTest B (P+W) j := by
  refine ⟨prev.1,?_⟩
  intro a t ht lt f g hf hg u
  have v : Low (W*g) a := (mul_low hw hg).mono (by omega)
  rw [show f-(P+W)*g=(f-W*g)-P*g by ring] at u
  obtain ⟨s,z⟩ := prev.2 a t ht lt _ _ (sub_low hf v) hg u
  exact ⟨by simpa [z] using s,z⟩

lemma pivot (prev : splitTest B P j) (hk : k+2*j+1=B.natDegree)
    (hw : W.natDegree ≤ k) (hf : Low f (k+j+1)) (hg : Low g j)
    (div : B ∣ f-P*(X^j+g)) :
    splitTest B (P+W) (j+1) ↔ f.coeff (k+j) + W.coeff k ≠ 0 := by
  have x : Low (X^j+g) (j+1) := add_low (low_of_deg (by rw [natDegree_X_pow];omega))
    (hg.mono (by omega))
  have t : Low (f+W*(X^j+g)) (k+j+1) := add_low hf ((mul_low hw x).mono (by omega))
  have dv : B ∣ f+W*(X^j+g)-(P+W)*(X^j+g) := by
    rw [show f+W*(X^j+g)-(P+W)*(X^j+g) = f-P*(X^j+g) by ring]
    exact div
  rw [extension (prev_add prev hk hw) (by omega) t hg dv,coeff_add,mul_add,coeff_add,
    coeff_mul_X_pow,(mul_low hw hg) _ le_rfl,add_zero]

lemma data {Y Z : F[X]} (hy : Y.degree < ↑d) (hz : Z.degree < ↑d) (hj : j < d)
    (eq : headVec d j Z = headVec d j Y) (e : ℕ) :
    let k := e+2*(d-j-1)
    (subst2 e (Z-Y)).natDegree ≤ k ∧
      (subst2 e (Z-Y)).coeff k = Z.coeff (d-j-1) - Y.coeff (d-j-1) := by
  intro k
  constructor
  · by_cases z : Z-Y=0
    · simp [z,subst2]
    have u := (natDegree_lt_iff_degree_lt z).mpr (head_diff hz hy eq)
    rw [subst2_deg _ z]
    unfold k
    omega
  · unfold k subst2
    rw [add_comm,coeff_X_pow_mul,coeff_expand (by decide : 0 < 2),
      if_pos (dvd_mul_right 2 _),Nat.mul_div_cancel_left _ (by decide),coeff_sub]

lemma forbidden [Finite F] (b0 : B ≠ 0) (hb : B.natDegree+1=e+2*d)
    (hj : j<d) (hy : Y.degree < ↑d) (prev : splitTest B (subst2 e Y) j) :
    ∃ c : F, ∀ Z : F[X], Z.degree < ↑d → headVec d j Z = headVec d j Y →
      (splitTest B (subst2 e Z) (j+1) ↔ Z.coeff (d-j-1) ≠ c) := by
  let k := e+2*(d-j-1)
  have hk : k+2*j+1=B.natDegree := by unfold k;omega
  obtain ⟨f,g,hf,hg,dv⟩ := solve (degree_eq_natDegree b0) prev
    (show k+j+1+j=B.natDegree by omega)
  refine ⟨Y.coeff (d-j-1) - f.coeff (k+j),?_⟩
  intro Z hz h
  obtain ⟨hw,ec⟩ := data hy hz hj h e
  have eq : subst2 e Z = subst2 e Y + subst2 e (Z-Y) := by unfold subst2;rw [map_sub,mul_sub];ring
  rw [eq,pivot prev hk hw hf hg dv,ec]
  simp only [ne_eq]
  apply not_congr
  constructor <;> intro a <;> linear_combination a

end
end LUHeads

namespace LUHeads
open Polynomial LUCount LUPoly Finset Classical LUCurve LUShift LUGap LUCover
noncomputable section

variable {F : Type} [Field F] {B P Q W f g Y Z : F[X]} {a b d e j k r : ℕ}

lemma realize (hj : j ≤ d) (v : Fin j → F) :
    ∃ Y : F[X], Y.degree < ↑d ∧ headVec d j Y=v := by
  let f : Fin d → F := fun i => if h : d-j ≤ i.val then v ⟨i.val-(d-j),by omega⟩ else 0
  let y := (degreeLTEquiv F d).symm f
  refine ⟨y.1,mem_degreeLT.mp y.2,?_⟩
  ext i
  let t : Fin d := ⟨d-j+i.val,by omega⟩
  change (degreeLTEquiv F d y) t = _
  rw [show degreeLTEquiv F d y=f from (degreeLTEquiv F d).apply_symm_apply f]
  unfold f t
  rw [dif_pos (by dsimp;omega)]
  congr 1
  ext;dsimp;omega

lemma tail_head (hj : j < d) (Y : F[X]) :
    Fin.tail (headVec d (j+1) Y) = headVec d j Y := by
  ext i
  change Y.coeff (d-(j+1)+(i.val+1)) = Y.coeff (d-j+i.val)
  congr 1
  omega

lemma prev_split (h : splitTest B P (j+1)) : splitTest B P j :=
  ⟨(Nat.le_succ _).trans h.1,fun _ _ x l => h.2 _ _ x (l.trans (Nat.le_succ _))⟩

variable [Fintype F]

lemma lift (S : Finset (Fin j → F)) (bad : (Fin j → F) → F) :
    ∃ T : Finset (Fin (j+1) → F), T.card = S.card*(Nat.card F-1) ∧
      ∀ v, v ∈ T ↔ Fin.tail (α:=fun _ : Fin (j+1) => F) v ∈ S ∧ v 0 ≠ bad (Fin.tail (α:=fun _ : Fin (j+1) => F) v) := by
  let T := (univ : Finset (Fin (j+1) → F)).filter fun v =>
    Fin.tail (α:=fun _ : Fin (j+1) => F) v ∈ S ∧ v 0 ≠ bad (Fin.tail (α:=fun _ : Fin (j+1) => F) v)
  refine ⟨T,?_,by intro; simp [T]⟩
  have h : ∀ v ∈ T, Fin.tail (α:=fun _ : Fin (j+1) => F) v ∈ S := fun _ h => (mem_filter.mp h).2.1
  have u (w : Fin j → F) (hw : w ∈ S) :
      (T.filter fun v => Fin.tail (α:=fun _ : Fin (j+1) => F) v=w).card = Nat.card F-1 := by
    rw [Nat.card_eq_fintype_card,←card_univ,←card_erase_of_mem (mem_univ (bad w))]
    symm
    apply card_bij' (fun x _ => Fin.cons (α:=fun _ : Fin (j+1) => F) x w) (fun v _ => v 0)
    · intro x hx
      simpa [T,hw] using (mem_erase.mp hx).1
    · intro v hv
      obtain ⟨h,e⟩ := mem_filter.mp hv
      exact mem_erase.mpr ⟨by rw [←e];exact (mem_filter.mp h).2.2,mem_univ _⟩
    · intro x _
      simp
    · intro v hv
      simp [←(mem_filter.mp hv).2]
  have z := sum_fiberwise_of_maps_to (g:=Fin.tail (α:=fun _ : Fin (j+1) => F)) h (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at z
  rw [sum_congr rfl u,sum_const,smul_eq_mul] at z
  exact z.symm

lemma build (b0 : B ≠ 0) (hb : B.natDegree+1=e+2*d) (hr : r ≤ d) :
    ∃ T : Finset (Fin r → F), T.card = (Nat.card F-1)^r ∧
      ∀ Y : F[X], Y.degree < ↑d → (splitTest B (subst2 e Y) r ↔ headVec d r Y ∈ T) := by
  induction r with
  | zero =>
    refine ⟨univ,by simp,?_⟩
    intro Y _
    rw [iff_true_intro (mem_univ _),iff_true]
    refine ⟨Nat.zero_le _,?_⟩
    intro a j ha hj f g hf hg dv
    have z := (hg.mono hj).zero
    rw [z,mul_zero,sub_zero] at dv
    exact ⟨from_low (hf.mono (by omega)) (degree_eq_natDegree b0) dv,z⟩
  | succ j ih =>
    obtain ⟨S,hS,v⟩ := ih (by omega)
    have ex (w : Fin j → F) : ∃ c : F, w ∈ S →
        ∀ Z : F[X], Z.degree < ↑d → headVec d j Z=w →
          (splitTest B (subst2 e Z) (j+1) ↔ Z.coeff (d-j-1) ≠ c) := by
      by_cases h : w ∈ S
      · obtain ⟨Y,hy,rfl⟩ := realize (show j ≤ d by omega) w
        obtain ⟨c,u⟩ := forbidden b0 hb hr hy ((v Y hy).mpr h)
        exact ⟨c,fun _ => u⟩
      exact ⟨0,fun x => (h x).elim⟩
    choose bad good using ex
    obtain ⟨T,ht,test⟩ := lift S bad
    refine ⟨T,by rw [ht,hS,pow_succ],?_⟩
    intro Y hy
    rw [test,tail_head hr]
    have u : headVec d (j+1) Y 0=Y.coeff (d-j-1) := by
      unfold headVec
      congr 1
    rw [u]
    constructor
    · intro h
      have a := (v Y hy).mp (prev_split h)
      exact ⟨a,(good _ a Y hy rfl).mp h⟩
    · exact fun h => (good _ h.1 Y hy rfl).mpr h.2

end
end LUHeads

open Polynomial Finset LUCount LUGap LUCover in
theorem lu_exact_split_windows {F : Type} [Field F] [Fintype F]
    {B : F[X]} {r d e : ℕ} (b0 : B ≠ 0) (hb : B.natDegree+1=e+2*d) (hr : r ≤ d) :
    ∃ T : Finset (Fin r → F), T.card = (Nat.card F-1)^r ∧
      ∀ Y : F[X], Y.degree < ↑d → (splitTest B (subst2 e Y) r ↔ headVec d r Y ∈ T) := by
  exact LUHeads.build b0 hb hr
