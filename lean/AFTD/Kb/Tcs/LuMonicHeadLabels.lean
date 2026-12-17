import AFTD.Prelude
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuManyIrreducibles

/-!
# lu_monic_head_labels

Topic: graphs   Node: 1c8d8f139b09

Provenance: helper lemma. Helper for OP-3475, Conjecture 1 of arXiv:2612.15984. Prescribing two leading windows in the split prime construction.

Encode the first r coefficients following the leading one of a monic by a multiplicative label in an abelian group of order q^r. Each label occurs equally often in every degree j≥r. For monics of the same degree j≥r equality means their difference has degree below j−r. Use reversed monic polynomials modulo X^(r+1), whose constant term is one.
-/

namespace LUHeads
open Polynomial LUPoly LUCount Finset Classical
noncomputable section
variable {F : Type} [Field F] {r j : ℕ} {A B : F[X]}

def tag (r : ℕ) (A : F[X]) := AdjoinRoot.mk (X^(r+1)) A.reverse

lemma tag_one : tag r (1 : F[X]) = 1 := by
  rw [tag,show (1 : F[X]).reverse = 1 by simpa using (reverse_C (1:F)),map_one]

lemma mult (r : ℕ) (A B : F[X]) : tag r (A*B) = tag r A * tag r B := by
  rw [tag,reverse_mul_of_domain,map_mul]; rfl

lemma equal (hj : r ≤ j) (ha : A.natDegree=j) (hb : B.natDegree=j) :
    tag r A = tag r B ↔ (A-B).degree < ↑(j-r) := by
  rw [tag,tag,←sub_eq_zero,←map_sub,AdjoinRoot.mk_eq_zero,X_pow_dvd_iff,
    degree_lt_iff_coeff_zero]
  constructor
  · intro h i hi
    rw [coeff_sub]
    by_cases hle : i ≤ j
    · have a := h (j-i) (by omega)
      rw [coeff_sub,coeff_reverse,coeff_reverse,ha,hb,revAt_le (by omega),
        Nat.sub_sub_self hle] at a
      exact a
    rw [coeff_eq_zero_of_natDegree_lt (show A.natDegree < i by omega),
      coeff_eq_zero_of_natDegree_lt (show B.natDegree < i by omega),sub_zero]
  · intro h i hi
    rw [coeff_sub,coeff_reverse,coeff_reverse,ha,hb,revAt_le (by omega)]
    rw [←coeff_sub]
    exact h _ (by omega)

def labels (F : Type) [Field F] (r : ℕ) : Submonoid (AdjoinRoot ((X:F[X])^(r+1))) where
  carrier := {u | ∃ D : F[X], D.Monic ∧ tag r D=u}
  one_mem' := ⟨1,monic_one,tag_one⟩
  mul_mem' := by
    rintro _ _ ⟨P,hp,rfl⟩ ⟨Q,hq,rfl⟩
    exact ⟨P*Q,hp.mul hq,mult _ _ _⟩

lemma cancel (u v w : labels F r) (h : u*v=u*w) : v=w := by
  obtain ⟨D,hd,e⟩ := u.property
  have cop : IsCoprime ((X:F[X])^(r+1)) D.reverse := by
    refine IsCoprime.pow_left (irreducible_X.coprime_iff_not_dvd.mpr ?_)
    rw [X_dvd_iff,coeff_zero_reverse,hd.leadingCoeff]
    exact one_ne_zero
  obtain ⟨a,b,eq⟩ := cop
  let φ := AdjoinRoot.mk ((X:F[X])^(r+1))
  have inv : φ b * u.val = 1 := by
    have t : φ ((X:F[X])^(r+1)) = 0 := AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
    have k := congrArg φ eq
    rw [map_add,map_mul,map_mul,t,mul_zero,zero_add,map_one] at k
    rw [←e]
    exact k
  have z := congrArg Subtype.val h
  change u.val*v.val = u.val*w.val at z
  apply Subtype.ext
  simpa only [←mul_assoc,inv,one_mul] using congrArg (φ b * ·) z

def label (r : ℕ) (A : F[X]) : labels F r :=
  if h : A.Monic then ⟨tag r A,A,h,rfl⟩ else 1

lemma val (r : ℕ) (h : A.Monic) : (label r A).val = tag r A := by simp [label,h]

lemma eq_iff (hj : r ≤ j) (ha : A.Monic) (da : A.natDegree=j) (hb : B.Monic) (db : B.natDegree=j) :
    label r A = label r B ↔ (A-B).degree < ↑(j-r) := by
  rw [Subtype.ext_iff,val r ha,val r hb,equal hj da db]

variable [Finite F]

lemma rep (u : labels F r) : ∃ A ∈ mons F r, label r A = u := by
  obtain ⟨D,hd,e⟩ := u.property
  let j := D.natDegree
  let B := (X:F[X])^r * D
  have hb : B.Monic := (monic_X_pow _).mul hd
  have db : B.natDegree = r+j := by
    rw [show B=X^r*D from rfl,natDegree_mul (monic_X_pow _).ne_zero hd.ne_zero,natDegree_X_pow]
  let A := B /ₘ X^j
  have ha : A.Monic := by
    unfold A Monic
    rw [leadingCoeff_divByMonic_of_monic (monic_X_pow _),hb.leadingCoeff]
    rw [degree_X_pow,degree_eq_natDegree hb.ne_zero,db]
    exact_mod_cast (by omega : j ≤ r+j)
  have da : A.natDegree = r := by
    rw [show A=B /ₘ X^j from rfl,natDegree_divByMonic _ (monic_X_pow _),db,natDegree_X_pow,
      Nat.add_sub_cancel]
  have ds : ((X:F[X])^j*A).natDegree = r+j := by
    rw [natDegree_mul (monic_X_pow _).ne_zero ha.ne_zero,natDegree_X_pow,da,Nat.add_comm]
  have close : tag r B = tag r (X^j*A) := by
    apply (equal (by omega) db ds).mpr
    have bound := degree_modByMonic_lt B (monic_X_pow j)
    rw [modByMonic_eq_sub_mul_div,degree_X_pow] at bound
    rwa [Nat.add_sub_cancel_left]
  refine ⟨A,mem_mons.mpr ⟨ha,da⟩,Subtype.ext ?_⟩
  rw [val _ ha,←e]
  simpa only [B,tag,reverse_X_pow_mul] using close.symm

lemma count (hj : r ≤ j) (u : labels F r) :
    ((mons F j).filter fun D => label r D=u).card = Nat.card F^(j-r) := by
  obtain ⟨A,hA,eq⟩ := rep u
  obtain ⟨ha,da⟩ := mem_mons.mp hA
  let B := (X:F[X])^(j-r)*A
  have hb : B.Monic := (monic_X_pow _).mul ha
  have db : B.natDegree = j := by
    unfold B
    rw [natDegree_mul (monic_X_pow _).ne_zero ha.ne_zero,natDegree_X_pow,da,Nat.sub_add_cancel hj]
  have deg : B.degree = ↑j := (degree_eq_natDegree hb.ne_zero).trans (by rw [db])
  have e : label r B = u := by
    rw [←eq,Subtype.ext_iff,val _ hb,val _ ha]
    simp only [B,tag,reverse_X_pow_mul]
  have sets : ((mons F j).filter fun D => label r D=u) = (small F (j-r)).image (B + ·) := by
    ext D
    rw [mem_filter,mem_image,mem_mons,←e]
    constructor
    · rintro ⟨⟨hd,dd⟩,he⟩
      exact ⟨D-B,mem_small.mpr ((eq_iff hj hd dd hb db).mp he),add_sub_cancel _ _⟩
    · rintro ⟨Y,hY,rfl⟩
      have t := mem_small.mp hY
      have l : Y.degree < B.degree := deg.symm ▸
        t.trans_le (by exact_mod_cast Nat.sub_le j r : (↑(j-r) : WithBot ℕ) ≤ ↑j)
      have mon := hb.add_of_left l
      have d : (B+Y).natDegree=j := by rw [natDegree_add_eq_left_of_degree_lt l,db]
      exact ⟨⟨mon,d⟩,(eq_iff hj mon d hb db).mpr (by simpa using t)⟩
  rw [sets,card_image_of_injective _ (add_right_injective _),small_card]

end
end LUHeads

open Polynomial Finset LUPoly Classical in
theorem lu_monic_head_labels (F : Type) [Field F] [Finite F] (r : ℕ) :
    ∃ (G : Type) (_ : CommGroup G) (_ : Finite G) (θ : F[X] → G),
      Nat.card G = Nat.card F^r ∧ θ 1 = 1 ∧
      (∀ A B : F[X], A.Monic → B.Monic → θ (A*B)=θ A*θ B) ∧
      (∀ j, r ≤ j → ∀ g : G, Nat.card G*((mons F j).filter fun D => θ D=g).card=Nat.card F^j) ∧
      ∀ j, r ≤ j → ∀ A ∈ mons F j, ∀ B ∈ mons F j,
        θ A = θ B ↔ (A-B).degree < ↑(j-r) := by
  let S := LUHeads.labels F r
  let θ := LUHeads.label (F:=F) r
  have onto : Function.Surjective (fun A : ↥(mons F r) => θ A) := by
    intro g
    obtain ⟨A,h,e⟩ := LUHeads.rep g
    exact ⟨⟨A,h⟩,e⟩
  let _ : Finite ↥S := Finite.of_surjective _ onto
  let _ : LeftCancelMonoid ↥S := { mul_left_cancel := fun a {b c} h => LUHeads.cancel a b c h }
  let _ : CommGroup ↥S := { LeftCancelMonoid.groupOfFinite (G:=↥S) with
    mul_comm := fun x y => Subtype.ext (mul_comm x.val y.val) }
  have card : Nat.card ↥S = Nat.card F^r := by
    let _ := Fintype.ofFinite ↥S
    have sum := sum_card_fiberwise_eq_card_filter (mons F r) (univ : Finset ↥S) θ
    simp only [θ,LUHeads.count le_rfl,Nat.sub_self,pow_zero,sum_const,smul_eq_mul,mul_one,
      card_univ,mem_univ,filter_true,mons_card] at sum
    rw [Nat.card_eq_fintype_card]
    exact sum
  refine ⟨↥S,inferInstance,inferInstance,θ,card,?_,?_,?_,?_⟩
  · apply Subtype.ext
    exact (LUHeads.val r monic_one).trans LUHeads.tag_one
  · intro A B ha hb
    apply Subtype.ext
    change (LUHeads.label r (A*B)).val =
      (LUHeads.label r A).val * (LUHeads.label r B).val
    rw [LUHeads.val _ (ha.mul hb),LUHeads.val _ ha,LUHeads.val _ hb,LUHeads.mult]
  · intro j hj u
    unfold θ
    rw [card]
    calc
      _ = Nat.card F^r * Nat.card F^(j-r) := by
        apply congrArg (Nat.card F^r * ·)
        refine Eq.trans ?_ (LUHeads.count hj u)
        apply congrArg Finset.card
        ext D
        simp only [mem_filter]
      _ = _ := by rw [←pow_add,Nat.add_sub_of_le hj]
  · intro j hj A ha B hb
    obtain ⟨ma,da⟩ := mem_mons.mp ha
    obtain ⟨mb,db⟩ := mem_mons.mp hb
    exact LUHeads.eq_iff hj ma da mb db
