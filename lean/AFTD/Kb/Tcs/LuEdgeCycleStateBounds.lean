import AFTD.Prelude
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuGirthShiftCount
import AFTD.Kb.Tcs.LuGirthFactorCriterion
import AFTD.Kb.Tcs.LuLinearFraction
import AFTD.Kb.Tcs.LuShiftFree
import AFTD.Kb.Tcs.LuShiftInjective
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuCycleLengthBound
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.SimpleGraphCyclesStartingWithEdge
import AFTD.Kb.Tcs.LuEdgeCycleTransferCount
import AFTD.Kb.Tcs.LuEdgeCycleHalfWordCount
import AFTD.Kb.Tcs.LuTransferFixedBound
import AFTD.Kb.Tcs.LuTransferDet
import AFTD.Kb.Tcs.LuTransferAppend
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.LuCycleHalfTrace
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.CslibURMStateExt

/-!
# lu_edge_cycle_state_bounds

Topic: graphs   Node: 186faa59a6a4

Provenance: helper lemma. OP-3535. Counting extension of the transfer, polynomial divisor, character variance and shift methods used for OP-3475 in lu_girth_linear_coprime and its dependencies.

For any finite field of odd characteristic and n at least three, the number of pure n-letter words is bounded above by q−1 times the number of compressed states over all nonzero parameters. Its deficit is at most n(q−1) times the number of states in lower layers.
-/

set_option maxHeartbeats 2800000

namespace LUEdge
open Polynomial Finset Classical LUShift LUCount
variable {F : Type} [Field F] {n : ℕ} {K a b z t : F} {u v : List F} {A B P D Q : F[X]}
noncomputable section


theorem peel (w : List F) (a z : F) (hw : ∀ y ∈ w, y ≠ 0) (hz : z ≠ 0) :
    (C z * lu_transfer (w++[a]) 0 0)/(C z * lu_transfer (w++[a]) 1 0) = C a*X ∧
    (C z * lu_transfer (w++[a]) 0 0)%(C z * lu_transfer (w++[a]) 1 0) =
      C z * lu_transfer w 1 0 := by
  rw [(LUFrac.step ..).2]
  obtain ⟨hb,hr⟩ := LUFrac.size w hw z hz
  have hn : C z * lu_transfer w 0 0 ≠ 0 := by intro e;simp [e] at hb
  exact LUFrac.div_unique hn (LUFrac.step ..).1 (hr.trans_eq hb.symm)

theorem column_unique (hu : ∀ x ∈ u, x ≠ 0) (hv : ∀ x ∈ v, x ≠ 0)
    (hl : u.length = v.length) (hz : z ≠ 0) (ht : t ≠ 0)
    (h : C z * lu_transfer u 0 0 = C t * lu_transfer v 0 0)
    (e : C z * lu_transfer u 1 0 = C t * lu_transfer v 1 0) : u=v := by
  induction u using List.reverseRecOn generalizing v with
  | nil => exact (List.length_eq_zero_iff.mp hl.symm).symm
  | append_singleton u a ih =>
    induction v using List.reverseRecOn with
    | nil => simp at hl
    | append_singleton v b _ =>
      have hu' := (List.forall_mem_append.mp hu).1
      have hv' := (List.forall_mem_append.mp hv).1
      obtain ⟨h1,h2⟩ := peel u a z hu' hz
      obtain ⟨h3,h4⟩ := peel v b t hv' ht
      rw [h,e,h3] at h1
      rw [h,e,h4] at h2
      rw [(LUFrac.step ..).2,(LUFrac.step ..).2] at e
      have he : b=a := C_injective (mul_right_cancel₀ X_ne_zero h1)
      simp only [List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at hl
      rw [he,ih hu' hv' hl e h2.symm]

theorem state_K {L : F} (h : State n K B P) (g : State n L B P) : K=L := by
  have hd := dvd_sub g.divides h.divides
  unfold N at hd
  rw [sub_sub_sub_cancel_left,←map_sub] at hd
  by_contra hh
  have e := h.monic.eq_one_of_isUnit
    (isUnit_of_dvd_unit hd ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hh)).map C))
  exact h.pos.ne' (h.monic.natDegree_eq_zero.mpr e)

theorem state_mod (hn : 3 ≤ n) (hm : B.Monic) (hb : B.degree = ↑(n-1))
    (hs : LUFrac.Straight n A B) (h : B ∣ N n K A) : State n K B (A%B) := by
  have hdeg := natDegree_eq_of_degree_eq_some hb
  have hl : (A%B).degree < B.degree := EuclideanDomain.mod_lt A hm.ne_zero
  have hd : B ∣ A-A%B := ⟨_,(eq_sub_iff_add_eq.mpr (EuclideanDomain.div_add_mod A B)).symm⟩
  refine ⟨hm,by omega,by omega,hl,hs.parity.2,?_,?_⟩
  · obtain ⟨z,hz⟩ := hd
    have hh := congrArg (fun p : F[X] => p.comp (-X)) hz
    rw [sub_comp,hs.parity.1,mul_comp,hs.parity.2,pow_succ] at hh
    have he : B ∣ (A%B).comp (-X) - (-1:F[X])^n * (A%B) := by
      refine ⟨(-1:F[X])^n * (z+z.comp (-X)),?_⟩
      linear_combination (-1:F[X])^n * hz - hh
    apply sub_eq_zero.mp
    by_contra e
    apply not_le.mpr _ (degree_le_of_dvd he e)
    apply lt_of_le_of_lt (degree_sub_le _ _) (max_lt _ _)
    · rw [degree_comp (by simp),degree_neg,degree_X,mul_one];exact hl
    · simpa [degree_mul,degree_pow] using hl
  · have he : N n K (A%B) - N n K A = (X^n-A-A%B)*(A%B-A) := by unfold N;ring
    exact (dvd_sub_left h).mp (he ▸ dvd_mul_of_dvd_right (dvd_sub_comm.mp hd) _)

structure Link (n : ℕ) (w : List F) (b : F) (B P : F[X]) : Prop where
  len : w.length=n
  nz : ∀ x ∈ w, x ≠ 0
  bne : b ≠ 0
  mon : B.Monic
  deg : B.degree = ↑(n-1)
  bot : C w.prod⁻¹ * lu_transfer w 1 0 = C b*B
  small : (X^n-C w.prod⁻¹ * lu_transfer w 0 0).degree < B.degree
  rem : (C w.prod⁻¹ * lu_transfer w 0 0)%B = P

theorem Link.single (h : Link n u a B P) (g : Link n u b D Q) :
    a=b ∧ B=D ∧ P=Q := by
  have hh := h.bot.symm.trans g.bot
  have he := congrArg leadingCoeff hh
  rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_C,
    h.mon.leadingCoeff,g.mon.leadingCoeff,mul_one,mul_one] at he
  subst b
  have hd := mul_left_cancel₀ (C_ne_zero.mpr h.bne) hh
  subst D
  exact ⟨rfl,rfl,h.rem.symm.trans g.rem⟩

theorem Link.unique (h : Link n u b B P) (g : Link n v b B P) : u=v := by
  let A := C u.prod⁻¹ * lu_transfer u 0 0
  let D := C v.prod⁻¹ * lu_transfer v 0 0
  have hd : B ∣ A-D := by
    have h1 : B ∣ A-A%B := ⟨_,(eq_sub_iff_add_eq.mpr (EuclideanDomain.div_add_mod A B)).symm⟩
    have h2 : B ∣ D-D%B := ⟨_,(eq_sub_iff_add_eq.mpr (EuclideanDomain.div_add_mod D B)).symm⟩
    have hh := dvd_sub h1 h2
    rwa [show A%B=D%B from h.rem.trans g.rem.symm,sub_sub_sub_cancel_right] at hh
  have eq : X^n-A = X^n-D := short_eq h.mon.ne_zero h.small g.small
    (by rw [sub_sub_sub_cancel_left];exact dvd_sub_comm.mp hd)
  exact column_unique h.nz g.nz (h.len.trans g.len.symm)
    (inv_ne_zero (List.prod_ne_zero fun e => h.nz 0 e rfl))
    (inv_ne_zero (List.prod_ne_zero fun e => g.nz 0 e rfl))
    (sub_right_inj.mp eq) (h.bot.trans g.bot.symm)


theorem of_pure (hn : 3 ≤ n) (h : Pure n u) :
    ∃ (b K : F) (B P : F[X]), K ≠ 0 ∧ State n K B P ∧ Link n u b B P := by
  obtain ⟨hw,h0,d,hd,he⟩ := h
  have hp : u.prod ≠ 0 := List.prod_ne_zero (fun h => h0 0 h rfl)
  let z := u.prod⁻¹
  have hz : z ≠ 0 := inv_ne_zero hp
  have hu : u ≠ [] := by intro e; simp [e] at hw; omega
  have hi : C z * C u.prod = (1:F[X]) := by rw [← map_mul,inv_mul_cancel₀ hp,map_one]
  let A := C z * lu_transfer u 0 0
  have hh : X^n-A = C d * (C z * lu_transfer u 1 1) := by
    dsimp [A];linear_combination -C z * he - X^n * hi
  let R := C z * lu_transfer u 1 0
  have hs : LUFrac.Straight n A R := (lu_linear_fraction ..).mpr ⟨u,z,hw,h0,hz,rfl,rfl⟩
  have hb : R.degree = ↑(n-1) := by rw [← hw];exact LUFrac.size_second u h0 hu z hz
  have hb' : R ≠ 0 := by intro e; simp [e] at hb
  let b := R.leadingCoeff
  let B := C b⁻¹*R
  let K := d*((-1:F)^u.length*z^2)
  have hne : b ≠ 0 := leadingCoeff_ne_zero.mpr hb'
  have hm : B.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hne)
  have hdeg : B.degree = ↑(n-1) := by rw [show B=C b⁻¹*R from rfl,degree_C_mul (inv_ne_zero hne),hb]
  have hR : R=C b*B := by rw [show B=C b⁻¹*R from rfl,←mul_assoc,←map_mul,mul_inv_cancel₀ hne,map_one,one_mul]
  have hl : (X^n-A).degree < B.degree := by rw [hh,hdeg,←hw];exact LUFrac.smallD u hu z d
  have hs' := hs.scale 1 _ one_ne_zero (inv_ne_zero hne)
  rw [map_one,one_mul] at hs'
  have hdv : B ∣ N n K A := by
    rw [N,hh]
    exact (show B ∣ R from ⟨C b,hR.trans (mul_comm _ _)⟩).trans ⟨_,LUFrac.product_eq u z d⟩
  exact ⟨b,K,B,A%B,mul_ne_zero hd (mul_ne_zero (pow_ne_zero _ (by simp)) (pow_ne_zero _ hz)),
    state_mod hn hm hdeg hs' hdv,hw,h0,hne,hm,hdeg,hR,hl,rfl⟩

theorem pure_link (hK : K ≠ 0) (hn : 3 ≤ n) (hm : B.Monic) (hB : B.degree = ↑(n-1))
    (hl : (X^n-A).degree < B.degree) (hdiv : B ∣ A*(X^n-A) - C K)
    (hs : LUFrac.Straight n A B) (hb : b ≠ 0) :
    ∃ w : List F, Pure n w ∧ Link n w b B (A%B) := by
  have hs' := hs.scale 1 b one_ne_zero hb
  rw [map_one,one_mul] at hs'
  obtain ⟨w,z,hw,h0,hz,ha,he⟩ := (lu_linear_fraction ..).mp hs'
  have hu : w ≠ [] := by intro e; simp [e] at hw;omega
  have hp : w.prod ≠ 0 := List.prod_ne_zero (fun h => h0 0 h rfl)
  have hcoeff := (degree_lt_iff_coeff_zero _ _).mp (hl.trans_eq hB) n (by omega)
  rw [coeff_sub,coeff_X_pow,if_pos rfl,←ha,coeff_C_mul,←hw,(LUWalk.top w).1] at hcoeff
  have hez : z=w.prod⁻¹ := by
    apply mul_right_cancel₀ hp
    rw [inv_mul_cancel₀ hp,←sub_eq_zero.mp hcoeff]
  subst z
  let d := K / ((-1:F)^w.length * w.prod⁻¹^2)
  have ht : (-1:F)^w.length * w.prod⁻¹^2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by simp)) (pow_ne_zero _ hz)
  have hd : d ≠ 0 := div_ne_zero hK ht
  have hd' := LUFrac.product_eq w w.prod⁻¹ d
  rw [div_mul_cancel₀ _ ht,ha,he,mul_comm (C b) B,mul_assoc B] at hd'
  have e := LUFrac.cancel_factor hK hd' hdiv (by
    apply lt_of_le_of_lt (degree_sub_le _ _) (max_lt hl _)
    rw [hB,←hw]
    exact LUFrac.smallD w hu w.prod⁻¹ d)
  have hi : C w.prod*C w.prod⁻¹ = (1:F[X]) := by rw [←map_mul,mul_inv_cancel₀ hp,map_one]
  refine ⟨w,⟨hw,h0,d,hd,?_⟩,hw,h0,hb,hm,hB,he,ha.symm ▸ hl,by rw [ha]⟩
  rw [←ha] at e
  linear_combination -C w.prod * e - (lu_transfer w 0 0 + C d * lu_transfer w 1 1)*hi

theorem of_free (h2 : (2:F) ≠ 0) (hK : K ≠ 0) (hn : 3 ≤ n) (h : State n K B P)
    (hB : B.natDegree = n-1) (hf : Free B P (n-1)) (hb : b ≠ 0) :
    ∃ w : List F, Pure n w ∧ Link n w b B P := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
  obtain ⟨u,z,hu,h0,hz,ha,he,hl⟩ := LUShift.construct h2 m hB h hf
  have hdeg : B.degree = ↑(m+1) := by rw [degree_eq_natDegree h.monic.ne_zero,hB];rfl
  have hs : LUFrac.Straight (m+2) (X*B+P) B := (lu_linear_fraction ..).mpr ⟨u,z,hu,h0,hz,ha,he⟩
  have hdiv : B ∣ (X*B+P)*(X^(m+2)-(X*B+P))-C K := by
    obtain ⟨q,hq⟩ := h.divides
    refine ⟨q+X*(X^(m+2)-2*P-X*B),?_⟩
    unfold N at hq
    linear_combination hq
  have hmod : (X*B+P)%B=P := (LUFrac.div_unique h.monic.ne_zero
    (show X*B+P=B*X+P by ring) h.low).2
  have g := pure_link hK hn h.monic hdeg (hl.trans_eq hdeg.symm) hdiv hs hb
  rwa [hmod] at g


variable [Fintype F]

def states (n : ℕ) (K : F) := (total n K (n/2)).image (pack n)

theorem mem_states {w : F[X] × F[X]} (h2 : (2:F) ≠ 0) :
    w ∈ states n K ↔ State n K w.1 w.2 := by
  rw [states,mem_image]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (pack_state _ _ _).mpr (mem_total.mp hv)
  · intro h
    obtain ⟨v,hv⟩ := state_pack h2 h
    refine ⟨v,mem_total.mpr ((pack_state _ _ _).mp ?_),hv⟩
    rw [hv]
    exact h

def regular (n : ℕ) (w : F[X] × F[X]) := w.1.natDegree=n-1 ∧ Free w.1 w.2 (n-1)

def safe (n : ℕ) (K : F) := (states n K).filter (regular n)

theorem count_safe (h2 : (2:F) ≠ 0) (hn : 3 ≤ n) (hk : K ≠ 0) :
    (total n K (n/2)).card ≤ (safe n K).card + n*(total n K (n/2-1)).card := by
  let S := states n K
  let f := shift n K
  let B (j : ℕ) := S.filter fun w => (f^[j] w).1.natDegree ≠ n-1
  have he : (S : Set (F[X] × F[X])) = {s | State n K s.1 s.2} := Set.ext fun _ => mem_states h2
  obtain ⟨hi,hm⟩ := lu_shift_injective n K hk
  rw [←he] at hi hm
  have hB : (B 0).card = (total n K (n/2-1)).card := by
    have h : (total n K (n/2)).filter (fun v => (pack n v).1.natDegree ≠ n-1) =
        total n K (n/2-1) := by ext w;exact below_iff w
    change ((states n K).filter fun v => v.1.natDegree ≠ n-1).card = _
    rw [states,filter_image,h,card_image_of_injective _ (pack_inj n)]
  have hb (j : ℕ) : (B j).card ≤ (total n K (n/2-1)).card := by
    rw [← hB]
    apply card_le_card_of_injOn (f^[j])
    · intro x hx
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hm.iterate j hx,h⟩
    · exact (hi.iterate hm j).mono (filter_subset _ _)
  have hh : ((range n).biUnion B).card ≤ n*(total n K (n/2-1)).card := by
    apply le_trans (card_biUnion_le ..)
    simpa using sum_le_sum (s:=range n) (fun j _ => hb j)
  have hsub : S ⊆ (safe n K ∪ (range n).biUnion B) := by
    intro w hw
    by_cases h : w ∈ (range n).biUnion B
    · exact mem_union_right _ h
    have hg (j : ℕ) (hj : j < n) : (f^[j] w).1.natDegree = n-1 := by
      by_contra hp
      exact h (mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_filter.mpr ⟨hw,hp⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hw,hg 0 (by omega),fun a b ha =>
      LUShift.part hk a b ha (by omega) ((mem_states h2).mp hw) (fun j hj => hg j (by omega))⟩)
  have hc : S.card = (total n K (n/2)).card := card_image_of_injective _ (pack_inj n)
  rw [←hc]
  exact (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add_left hh _))

def box (s : F → Finset (F[X] × F[X])) :=
  (univ.erase (0:F)) ×ˢ ((univ.erase (0:F)).biUnion s)

theorem box_card (s : F → Finset (F[X] × F[X]))
    (hs : ∀ K, ∀ w ∈ s K, State n K w.1 w.2) :
    (box s).card = (Nat.card F-1) * ∑ K ∈ univ.erase (0:F), (s K).card := by
  rw [box,card_product,card_erase_of_mem (mem_univ _),card_univ,Nat.card_eq_fintype_card]
  congr 1
  apply card_biUnion
  intro K _ L _ hKL
  exact disjoint_left.mpr fun w hw hw' => hKL (state_K (hs _ _ hw) (hs _ _ hw'))

theorem bridge (h2 : (2:F) ≠ 0) (hn : 3 ≤ n) :
    (Nat.card F-1)*(∑ K ∈ univ.erase (0:F), (safe n K).card) ≤ Nat.card {w : List F // Pure n w} ∧
    Nat.card {w : List F // Pure n w} ≤ (Nat.card F-1)*
      (∑ K ∈ univ.erase (0:F), (total n K (n/2)).card) := by
  let T := box (states (F:=F) n)
  let U := box (safe (F:=F) n)
  let W := {w : List F // Pure n w}
  have hT : T.card = (Nat.card F-1)*(∑ K ∈ univ.erase (0:F), (total n K (n/2)).card) := by
    rw [show T=_ from rfl,box_card (n:=n) _ (fun _ _ h => (mem_states h2).mp h)]
    simp only [states,card_image_of_injective _ (pack_inj n)]
  have hU : U.card = (Nat.card F-1)*(∑ K ∈ univ.erase (0:F), (safe n K).card) :=
    box_card (n:=n) _ (fun _ _ h => (mem_states h2).mp (mem_filter.mp h).1)
  have upper (w : W) : ∃ t : T, Link n w.val t.val.1 t.val.2.1 t.val.2.2 := by
    obtain ⟨b,K,B,P,hK,hs,h⟩ := of_pure hn w.property
    exact ⟨⟨(b,B,P),mem_product.mpr ⟨mem_erase.mpr ⟨h.bne,mem_univ _⟩,
      mem_biUnion.mpr ⟨K,mem_erase.mpr ⟨hK,mem_univ _⟩,(mem_states h2).mpr hs⟩⟩⟩,h⟩
  choose f hf using upper
  have hi : Function.Injective f := by
    intro w u he
    have h := hf w
    rw [he] at h
    exact Subtype.ext (h.unique (hf u))
  letI : Finite W := Finite.of_injective f hi
  have lower (t : U) : ∃ w : W, Link n w.val t.val.1 t.val.2.1 t.val.2.2 := by
    obtain ⟨hb,ht⟩ := mem_product.mp t.property
    obtain ⟨K,hK,hs⟩ := mem_biUnion.mp ht
    obtain ⟨hw,hd,hf⟩ := mem_filter.mp hs
    obtain ⟨w,hp,h⟩ := of_free h2 (mem_erase.mp hK).1 hn ((mem_states h2).mp hw) hd hf (mem_erase.mp hb).1
    exact ⟨⟨w,hp⟩,h⟩
  choose g hg using lower
  have hj : Function.Injective g := by
    intro t u he
    have h := hg t
    rw [he] at h
    obtain ⟨h1,h2,h3⟩ := h.single (hg u)
    exact Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))
  rw [←hT,←hU]
  have ht : Nat.card T = T.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  have hu : Nat.card U = U.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [←ht,←hu]
  exact ⟨Nat.card_le_card_of_injective g hj,Nat.card_le_card_of_injective f hi⟩


def pop (F : Type) [Field F] [Fintype F] (n m : ℕ) :=
  ∑ K ∈ univ.erase (0:F), (total n K m).card

def pureCard (F : Type) [Field F] (n : ℕ) := Nat.card {w : List F // Pure n w}

theorem sandwich (h2 : (2:F) ≠ 0) (hn : 3 ≤ n) :
    pureCard F n ≤ (Nat.card F-1) * pop F n (n/2) ∧
    (Nat.card F-1) * pop F n (n/2) ≤
      pureCard F n + (Nat.card F-1)*(n*pop F n (n/2-1)) := by
  obtain ⟨h1,h2'⟩ := bridge h2 hn
  refine ⟨h2',?_⟩
  have h := sum_le_sum (s:=univ.erase (0:F)) (fun K hK => count_safe h2 hn (mem_erase.mp hK).1)
  rw [sum_add_distrib,←mul_sum] at h
  apply (Nat.mul_le_mul_left (Nat.card F-1) h).trans
  rw [Nat.mul_add]
  exact Nat.add_le_add_right h1 _


end
end LUEdge

theorem lu_edge_cycle_state_bounds (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (n : ℕ) (hn : 3 ≤ n) :
    let M := (Nat.card F-1) * LUEdge.pop F n (n/2)
    LUEdge.pureCard F n ≤ M ∧ M ≤
      LUEdge.pureCard F n + (Nat.card F-1)*(n*LUEdge.pop F n (n/2-1)) := by
  exact LUEdge.sandwich h2 hn
