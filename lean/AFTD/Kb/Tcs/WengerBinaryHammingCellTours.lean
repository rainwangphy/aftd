import AFTD.Prelude
import AFTD.Kb.Tcs.WengerCoarseTour
import AFTD.Kb.Tcs.WengerLayeredCellTours
import AFTD.Kb.Tcs.BinomialShearCommonComplement
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# wenger_binary_hamming_cell_tours

Topic: graphs   Node: 59f3ee3ca148

Provenance: helper lemma. OP-4398, arXiv:2612.38329, (7) and Conjecture 1. Four-symbol cells for extensions of characteristic two.

In characteristic two, from dimension three up to field order minus one, there is an additive embedding of the four-symbol alphabet and a family of cyclic tours through disjoint 256-word cells. Their sizes are m times all powers of two up to 2^d with m positive, m2^d times 256 equal to the whole space size and eight times 2^d at least the field order. Each consecutive pair admits a jump from the first cell to the second along the moment direction of its source.
-/

namespace WGBinary

lemma find_emb (F : Type*) [Field F] [Fintype F] [CharP F 2] (hq : 4 ≤ Fintype.card F) :
    ∃ (ι : (ZMod 2 × ZMod 2) →+ F) (r : F →+ (ZMod 2 × ZMod 2)),
      (∀ a, r (ι a) = a) ∧ (∃ a, ι a = 1) := by
  classical
  let := ZMod.algebra F 2
  have small : ({0,-1} : Finset F).card < (Finset.univ : Finset F).card := by
    have h := Finset.card_insert_le (0 : F) ({-1} : Finset F)
    rw [Finset.card_singleton] at h
    rw [Finset.card_univ]
    omega
  obtain ⟨c,_,hc⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  have hc0 : c ≠ 0 := fun e => hc (Finset.mem_insert.mpr (Or.inl e))
  have hcn : c ≠ -1 := fun e => hc (Finset.mem_insert.mpr
    (Or.inr (Finset.mem_singleton.mpr e)))
  let f : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] F :=
    { toFun := fun x => x.1 • (1 : F) + x.2 • c
      map_add' := by
        intro x y
        simp only [Prod.fst_add,Prod.snd_add,add_smul]
        abel
      map_smul' := by
        intro a x
        change (a*x.1) • (1 : F) + (a*x.2) • c = a • (x.1 • (1 : F) + x.2 • c)
        rw [smul_add,mul_smul,mul_smul] }
  have bits : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have ker : LinearMap.ker f = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨a,b⟩ h
    change a • (1 : F) + b • c = 0 at h
    rcases bits a with rfl|rfl <;> rcases bits b with rfl|rfl
    · rfl
    · rw [zero_smul,one_smul,zero_add] at h
      exact (hc0 h).elim
    · rw [one_smul,zero_smul,add_zero] at h
      exact (one_ne_zero h).elim
    · rw [one_smul,one_smul] at h
      exact (hcn (eq_neg_of_add_eq_zero_right h)).elim
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective ker
  refine ⟨f.toAddMonoidHom,g.toAddMonoidHom,fun x => DFunLike.congr_fun hg x,⟨(1,0),?_⟩⟩
  change (1 : ZMod 2) • (1 : F) + (0 : ZMod 2) • c = 1
  rw [one_smul,zero_smul,add_zero]

end WGBinary

namespace WGBinary
open WGCoarse (v shear shear_v shear_zero_coord Cell base base_level)

variable {F K : Type*} [Field F] [AddCommGroup K] [Fintype K] {n : ℕ}

noncomputable def encode (ι : K →+ F) (n : ℕ) (b : F) :
    (K → K) →+ (Fin (n+1) → F) where
  toFun w := ∑ t : K, ι (w t) • v n (b + ι t)
  map_zero' := by simp
  map_add' := by
    intro w z
    simp only [Pi.add_apply,map_add,add_smul,Finset.sum_add_distrib]

lemma encode_shear (ι : K →+ F) (n : ℕ) (a b : F) (w : K → K) :
    shear n a (encode ι n b w) = encode ι n (b+a) w := by
  change shear n a (∑ t : K, ι (w t) • v n (b + ι t)) =
    ∑ t : K, ι (w t) • v n (b+a + ι t)
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [map_smul,shear_v,add_right_comm b (ι t) a]

end WGBinary

namespace WGBinary
open WGCoarse (v shear shear_v shear_zero_coord Cell base base_level)
variable {F K : Type*} [Field F] [AddCommGroup K] [Fintype K] {n : ℕ}
  (ι : K →+ F) (r : F →+ K)

def proj : F →+ F := AddMonoidHom.id F - ι.comp r

omit [Fintype K] in
lemma proj_apply (x : F) : proj ι r x = x - ι (r x) := rfl
omit [Fintype K] in
lemma reproject (ret : ∀ a, r (ι a)=a) (x : F) : proj ι r (proj ι r x)=proj ι r x := by
  simp [proj_apply,ret]

lemma encode_coord (n : ℕ) (b : F) (w : K → K) (j : Fin (n+1)) :
    encode ι n b w j = ∑ t, ι (w t) * (b + ι t)^j.val := by
  simp [encode,Finset.sum_apply,v]

lemma encode_level (n : ℕ) (b : F) (w : K → K) :
    encode ι n b w 0 = ι (∑ t, w t) := by
  simp [encode_coord,map_sum]

lemma encode_single [DecidableEq K] (n : ℕ) (b : F) (t c : K) :
    encode ι n b (Pi.single t c) = ι c • v n (b+ι t) := by
  funext j
  simp [encode_coord,Pi.single_apply,v,apply_ite ι,ite_mul]

lemma encoded_range (n : ℕ) (b : F) (a : K) (w : K → K) :
    encode ι n (b+ι a) w ∈ (encode ι n b).range := by
  refine ⟨fun t => w (t-a),?_⟩
  funext j
  rw [encode_coord,encode_coord]
  apply Fintype.sum_equiv (Equiv.subRight a)
  intro t
  simp [add_assoc]

noncomputable def vert (n : ℕ) (b : F) : AddSubgroup (Fin (n+1) → F) :=
  (encode ι n b).range ⊓ (Pi.evalAddMonoidHom (fun _ : Fin (n+1) => F) 0).ker

noncomputable def total (n : ℕ) : AddSubgroup (Fin (n+1) → F) := ⨆ b : F, vert ι n b

lemma vert_le (n : ℕ) (b : F) : vert ι n b ≤ total ι n := le_iSup _ b

lemma normalized (n : ℕ) (b : F) : vert ι n b ≤ vert ι n (proj ι r b) := by
  rintro x ⟨⟨w,rfl⟩,hx⟩
  exact ⟨by simpa [proj_apply] using encoded_range ι n (proj ι r b) (r b) w,hx⟩

lemma total_zero (x : Fin (n+1) → F) (hx : x ∈ total ι n) : x 0=0 := by
  have le : total ι n ≤ (Pi.evalAddMonoidHom (fun _ : Fin (n+1) => F) 0).ker :=
    iSup_le fun _ => inf_le_right
  exact le hx

lemma total_stable (a : F) (x : Fin (n+1) → F) (hx : x ∈ total ι n) :
    shear n a x ∈ total ι n := by
  have le : total ι n ≤ (total ι n).comap (shear n a).toAddMonoidHom := by
    apply iSup_le
    rintro b y ⟨⟨w,rfl⟩,hy⟩
    change shear n a (encode ι n b w) ∈ total ι n
    apply vert_le ι n (b+a)
    exact ⟨⟨w,(encode_shear ι n a b w).symm⟩,by
      change shear n a (encode ι n b w) 0=0
      rw [shear_zero_coord]
      exact hy⟩
  exact le hx

end WGBinary

namespace WGBinary
open WGCoarse (shear shear_zero_coord)
variable {F K : Type*} [Field F] [AddCommGroup K] [Fintype K] {n : ℕ}
    (ι : K →+ F)

open Matrix in
lemma encode_inj (hi : Function.Injective ι) (hp : Fintype.card K ≤ n+1)
    (b : F) : Function.Injective (encode ι n b) := by
  intro w z eq
  have zero : encode ι n b (w-z)=0 := by rw [map_sub,eq,sub_self]
  let e := (Fintype.equivFin K).symm
  let A := vandermonde (fun i => b + ι (e i))
  have unit : IsUnit A.det := isUnit_iff_ne_zero.mpr
    (det_vandermonde_ne_zero_iff.mpr (fun _ _ h => e.injective (hi (add_left_cancel h))))
  let a : Fin (Fintype.card K) → F := fun i => ι ((w-z) (e i))
  have ha : a ᵥ* A = 0 := by
    funext i
    rw [vecMul_apply_eq_sum]
    trans encode ι n b (w-z) (Fin.castLE hp i)
    · rw [encode_coord]
      refine Fintype.sum_equiv e _ _ ?_
      intro j
      simp only [a,A,vandermonde_apply,Fin.val_castLE]
    rw [zero]
    rfl
  have hz : a = 0 := by
    have h := congrArg (fun y => y ᵥ* A⁻¹) ha
    rw [vecMul_vecMul,mul_nonsing_inv A unit,vecMul_one,zero_vecMul] at h
    exact h
  funext t
  obtain ⟨i,rfl⟩ := e.surjective t
  have h : ι ((w-z) (e i)) = 0 := congrFun hz i
  exact sub_eq_zero.mp (hi (h.trans (map_zero ι).symm))

lemma move_vert (n : ℕ) (b : F) (x : Fin (n+1) → F) :
    x ∈ vert ι n b ↔ ∃ y ∈ vert ι n 0, shear n b y=x := by
  constructor
  · rintro ⟨⟨w,rfl⟩,hx⟩
    refine ⟨encode ι n 0 w,⟨⟨w,rfl⟩,?_⟩,by rw [encode_shear,zero_add]⟩
    change encode ι n b w 0=0 at hx
    change encode ι n 0 w 0=0
    rw [encode_level] at hx ⊢
    exact hx
  · rintro ⟨_,⟨⟨w,rfl⟩,hy⟩,rfl⟩
    refine ⟨⟨w,by rw [encode_shear,zero_add]⟩,?_⟩
    change shear n b (encode ι n 0 w) 0=0
    rw [shear_zero_coord]
    exact hy

lemma size_pow [Finite F] [CharP F 2] (D : AddSubgroup (Fin (n+1) → F)) :
    ∃ j : ℕ, Nat.card D=2^j := by
  have hp : IsPGroup 2 (Multiplicative D) := by
    intro g
    refine ⟨1,?_⟩
    rw [pow_one]
    apply Multiplicative.ext
    rw [toAdd_pow,toAdd_one]
    apply Subtype.ext
    change (2:ℕ) • g.toAdd.val = (0 : Fin (n+1) → F)
    funext i
    simp only [Pi.smul_apply,nsmul_eq_mul,CharP.cast_eq_zero F 2,zero_mul,Pi.zero_apply]
  obtain ⟨j,hj⟩ := hp.exists_card_eq
  exact ⟨j,(Nat.card_congr Multiplicative.ofAdd).trans hj⟩

end WGBinary

namespace WGBinary
open WGCoarse (v shear shear_v shear_zero_coord Cell base base_level)
variable {F K : Type*} [Field F] [AddCommGroup K] [Fintype K] {n : ℕ}
  (ι : K →+ F) (r : F →+ K)
  (ret : ∀ a, r (ι a)=a) (hp : Fintype.card K ≤ n+1)


lemma cell_iff (s x : Fin (n+1) → F) (hs : proj ι r (s 0)=s 0)
    (hr : ∀ a, r (ι a)=a) :
    Cell (proj ι r) (vert ι n) s x ↔ ∃ w : K → K, s + encode ι n (s 0) w = x := by
  classical
  constructor
  · intro h
    obtain ⟨w,hw⟩ := h.1
    have he : proj ι r (x 0)=s 0 := by
      have e : (base (proj ι r) x - s) 0=0 := h.2
      rwa [Pi.sub_apply,base_level,sub_eq_zero] at e
    have ha : s 0 + ι (r (x 0))=x 0 := by rw [← he,proj_apply,sub_add_cancel]
    refine ⟨w + Pi.single (r (x 0)) (r (x 0)),?_⟩
    rw [map_add,hw,encode_single,ha,base,he,show x 0-s 0=ι (r (x 0)) from sub_eq_iff_eq_add'.mpr ha.symm]
    abel
  · rintro ⟨w,rfl⟩
    let x := s + encode ι n (s 0) w
    let a := ∑ t, w t
    have e : x 0=s 0+ι a := by rw [show x=s+encode ι n (s 0) w from rfl,Pi.add_apply,encode_level]
    have ex : proj ι r (x 0)=s 0 := by rw [e,map_add,hs,proj_apply ι r (ι a),hr,sub_self,add_zero]
    change base (proj ι r) x - s ∈ vert ι n (s 0)
    refine ⟨⟨w - Pi.single a a,?_⟩,?_⟩
    · rw [map_sub,encode_single,base,ex,show x 0-s 0=ι a by rw [e,add_sub_cancel_left],e]
      unfold x
      abel
    · change (base (proj ι r) x-s) 0=0
      rw [Pi.sub_apply,base_level,ex,sub_self]

include hp ret in
lemma uniform [Finite F] (s : Fin (n+1) → F) (hs : proj ι r (s 0)=s 0) :
    Nat.card {x // Cell (proj ι r) (vert ι n) s x} = (Fintype.card K)^(Fintype.card K) := by
  let f (w : K → K) : {x // Cell (proj ι r) (vert ι n) s x} :=
    ⟨s + encode ι n (s 0) w,(cell_iff ι r s _ hs ret).mpr ⟨w,rfl⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro w z h
      exact encode_inj ι (Function.LeftInverse.injective (show Function.LeftInverse r ι from ret)) hp _ (add_left_cancel (congrArg Subtype.val h))
    · intro x
      obtain ⟨w,hw⟩ := (cell_iff ι r s _ hs ret).mp x.property
      exact ⟨w,Subtype.ext hw⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_fun,Nat.card_eq_fintype_card]

end WGBinary

namespace WGBinary

lemma four_moments {F : Type*} [Field F] [CharP F 2]
    (ι : (ZMod 2 × ZMod 2) →+ F) (hi : Function.Injective ι) :
    ∃ f : ZMod 2 × ZMod 2 → F, ∀ w : (ZMod 2 × ZMod 2) → (ZMod 2 × ZMod 2),
      (∑ a, ι (w a)*ι a) = 0 → (∑ a, ι (w a)*(ι a)^2) = 0 →
      ∃ b, (∑ a, ι (w a)*(ι a)^3) = f b := by
  have four (g : ZMod 2 × ZMod 2 → F) :
      (∑ a, g a) = (g (0,0) + g (0,1)) + (g (1,0) + g (1,1)) := by
    have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := rfl
    rw [Fintype.sum_prod_type]
    simp [hu]
  have hz : ι (0,0) = 0 := ι.map_zero
  have hs : ι (1,1) = ι (1,0) + ι (0,1) := by
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using ι.map_add (1,0) (0,1)
  let x := ι (1,0)
  let y := ι (0,1)
  have hx : x ≠ 0 := fun h => (by decide : (1,0) ≠ ((0,0) : ZMod 2 × ZMod 2))
    (hi (h.trans hz.symm))
  have hy : y ≠ 0 := fun h => (by decide : (0,1) ≠ ((0,0) : ZMod 2 × ZMod 2))
    (hi (h.trans hz.symm))
  have hxy : x ≠ y := fun h => (by decide : (1,0) ≠ ((0,1) : ZMod 2 × ZMod 2)) (hi h)
  have solve (a b c : F) (h₁ : b*y + (a*x + c*(x+y)) = 0)
      (h₂ : b*y^2 + (a*x^2 + c*(x^2+y^2)) = 0) : a = c ∧ b = c := by
    have ha : (a+c) * (x*(x-y)) = 0 := by
      linear_combination h₂ - y * h₁
    have hb : (b+c) * (y*(y-x)) = 0 := by
      linear_combination h₂ - x * h₁
    exact ⟨CharTwo.add_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right
      (mul_ne_zero hx (sub_ne_zero.mpr hxy))),
      CharTwo.add_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right
      (mul_ne_zero hy (sub_ne_zero.mpr hxy.symm)))⟩
  refine ⟨fun b => ι b * y^3 + (ι b * x^3 + ι b * (ι (1,1))^3), ?_⟩
  intro w h₁ h₂
  rw [four, hz, mul_zero, zero_add, hs] at h₁
  rw [four, hz, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, hs, CharTwo.add_sq] at h₂
  obtain ⟨ha, hb⟩ := solve (ι (w (1,0))) (ι (w (0,1))) (ι (w (1,1))) h₁ h₂
  refine ⟨w (1,1), ?_⟩
  rw [four, hz, zero_pow (by decide : 3 ≠ 0), mul_zero, zero_add, ha, hb]

end WGBinary

namespace WGBinary

open WGCoarse (v shear shear_v shear_zero_coord Cell base base_level)

lemma binary_gap {F : Type*} [Field F] [Fintype F] [CharP F 2] {n : ℕ}
    (hn : 3 ≤ n) (V D H : AddSubgroup (Fin (n+1) → F))
    (u : ∀ t : F, v n (t+1)-v n t ∈ V)
    (split : ∀ x ∈ V, ∃ d : D, d.val-x ∈ H)
    (f : ZMod 2 × ZMod 2 → F)
    (low : ∀ x ∈ H, x ⟨1,by omega⟩=0 → x ⟨2,by omega⟩=0 →
      ∃ a : ZMod 2 × ZMod 2, x ⟨3,by omega⟩=f a) :
    Fintype.card F ≤ Nat.card D * 8 := by
  classical
  have hz : (2:F) = 0 := by simpa using CharP.cast_eq_zero F 2
  let w (t : F) := v n (t+1)-v n t
  have c1 (t : F) : w t ⟨1,by omega⟩ = 1 := by
    change (t+1)^1 - t^1 = 1
    ring
  have c2 (t : F) : w t ⟨2,by omega⟩ = 1 := by
    change (t+1)^2 - t^2 = 1
    linear_combination t*hz
  have c3 (t : F) : w t ⟨3,by omega⟩ = t^2+t+1 := by
    change (t+1)^3 - t^3 = t^2+t+1
    linear_combination (t^2+t)*hz
  have ex (t : F) : ∃ d : D, d.val-w t ∈ H := split _ (u t)
  choose d hd using ex
  let r : D → F := Function.invFun d
  have hr (t : F) : d (r (d t)) = d t := Function.invFun_eq ⟨t,rfl⟩
  have rel (t : F) : ∃ a : ZMod 2 × ZMod 2,
      (t^2+t+1) - ((r (d t))^2+r (d t)+1) = f a := by
    have h := H.sub_mem (hd (r (d t))) (hd t)
    rw [hr] at h
    have e : (d t).val-w (r (d t)) - ((d t).val-w t) = w t-w (r (d t)) := by abel
    rw [e] at h
    obtain ⟨a,ha⟩ := low _ h (by rw [Pi.sub_apply,c1,c1,sub_self])
      (by rw [Pi.sub_apply,c2,c2,sub_self])
    rw [Pi.sub_apply,c3,c3] at ha
    exact ⟨a,ha⟩
  choose a ha using rel
  let e := Fintype.equivFin F
  let bit (t : F) := decide (e t < e (t+1))
  let tag (t : F) := (d t,a t,bit t)
  have inj : Function.Injective tag := by
    intro t s eq
    obtain ⟨h1,h2⟩ := Prod.mk.inj eq
    obtain ⟨h3,h4⟩ := Prod.mk.inj h2
    have h := ha t
    rw [h1,h3,← ha s] at h
    have pair : (t-s)*(t+s+1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp pair with hts|hts
    · exact sub_eq_zero.mp hts
    have ts : t+1=s := by linear_combination hts - s*hz
    have st : s+1=t := by linear_combination hts - t*hz
    change decide (e t < e (t+1)) = decide (e s < e (s+1)) at h4
    rw [ts,st] at h4
    rcases lt_trichotomy (e t) (e s) with he|he|he
    · simp [he,not_lt.mpr he.le] at h4
    · exact e.injective he
    · simp [he,not_lt.mpr he.le] at h4
  have h := Nat.card_le_card_of_injective tag inj
  change Nat.card F ≤ Nat.card (D × (ZMod 2 × ZMod 2) × Bool) at h
  simpa only [Nat.card_prod,Nat.card_zmod,Nat.card_eq_fintype_card (α := F),
    Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool] using h

end WGBinary

open WGCoarse in
theorem wenger_binary_hamming_cell_tours (F : Type*) [Field F] [Fintype F]
    [CharP F 2] (n : ℕ) (hb : 4 ≤ n+1) (hn : n+1 ≤ Fintype.card F) :
    let A := ZMod 2 × ZMod 2
    ∃ (ι : A →+ F) (d m : ℕ), Function.Injective ι ∧ 0 < m ∧ Fintype.card F ≤ 2^d*8 ∧
      m * 2^d * 256 = Fintype.card F^(n+1) ∧
      ∀ j ≤ d, ∃ s : ℕ → Fin (n+1) → F,
        let cell (i : ℕ) (u : A → A) :=
          s i + ∑ t : A, ι (u t) • v n (s i 0 + ι t)
        s (m*2^j)=s 0 ∧
        (∀ i < m*2^j, ∀ k < m*2^j, ∀ u w : A → A,
          cell i u = cell k w → i=k ∧ u=w) ∧
        ∀ i < m*2^j, ∃ (u w : A → A) (c : F),
          cell (i+1) w = cell i u + c • v n (cell i u 0) := by
  classical
  let A := ZMod 2 × ZMod 2
  have card : Fintype.card A=4 := by simp [A]
  have le : Fintype.card A ≤ n+1 := card.le.trans hb
  obtain ⟨ι,r,ret,z,hz⟩ := WGBinary.find_emb F (by omega)
  have hi : Function.Injective ι := Function.LeftInverse.injective
    (show Function.LeftInverse r ι from ret)
  let l := WGBinary.proj ι r
  let H := WGBinary.vert ι n
  let V := WGBinary.total ι n
  have hl := WGBinary.reproject ι r ret
  have gen (U : AddSubgroup (Fin (n+1) → F)) (h : ∀ a, l a=a → H a ≤ U) : V ≤ U :=
    iSup_le (fun b => (WGBinary.normalized ι r n b).trans (h _ (hl b)))
  have unif (s : Fin (n+1) → F) (hs : l (s 0)=s 0) : Nat.card {x // Cell l H s x}=256 := by
    rw [WGBinary.uniform ι r ret le s hs]
    rw [show Fintype.card (ZMod 2 × ZMod 2)=4 from card]
    norm_num
  obtain ⟨D,sub,split,dis⟩ := binomial_shear_common_complement 2 V H
    (WGBinary.vert_le ι n) (WGBinary.move_vert ι n)
  obtain ⟨d,hd⟩ := WGBinary.size_pow D
  obtain ⟨m,hm,num,all⟩ := wenger_layered_cell_tours F 2 n hn l hl V D
    (WGBinary.total_zero ι) (WGBinary.total_stable ι) sub H (fun a _ => WGBinary.vert_le ι n a)
    gen (fun a _ => split a) (fun a _ => dis a) 256 unif
  rw [hd] at num all
  have bound : Fintype.card F ≤ Nat.card D*8 := by
    obtain ⟨f,low⟩ := WGBinary.four_moments ι hi
    apply WGBinary.binary_gap (by omega : 3 ≤ n) V D (H 0) _ (split 0) f
    · intro x hx h1 h2
      obtain ⟨w,hw⟩ := hx.1
      have eq (i : Fin (n+1)) : x i=∑ a, ι (w a)*(ι a)^i.val := by
        rw [← hw,WGBinary.encode_coord]
        simp
      rw [eq] at h1 h2 ⊢
      exact low w (by simpa using h1) h2
    · intro t
      apply WGBinary.vert_le ι n t
      refine ⟨⟨Pi.single z z - Pi.single 0 z,?_⟩,?_⟩
      · simp [WGBinary.encode_single,hz]
      · change (v n (t+1)-v n t) 0=0
        simp [v]
  rw [hd] at bound
  refine ⟨ι,d,m,hi,hm,bound,num,?_⟩
  intro j hj
  obtain ⟨s,cl,norm,sep,links⟩ := all j (Nat.pow_le_pow_right (by omega) hj)
  refine ⟨s,cl,?_,?_⟩
  · intro i hi' k hk u w eq
    have e := sep i hi' k hk _ ((WGBinary.cell_iff ι r _ _ (norm i hi') ret).mpr ⟨u,eq⟩)
      ((WGBinary.cell_iff ι r _ _ (norm k hk) ret).mpr ⟨w,rfl⟩)
    subst k
    exact ⟨rfl,WGBinary.encode_inj ι hi le _ (add_left_cancel eq)⟩
  · intro i hi'
    obtain ⟨x,c,hx,hy⟩ := links i hi'
    have normal : l (s (i+1) 0)=s (i+1) 0 := by
      by_cases lt : i+1 < m*2^j
      · exact norm _ lt
      rw [show i+1=m*2^j by omega,cl]
      exact norm 0 (by omega)
    obtain ⟨u,eu⟩ := (WGBinary.cell_iff ι r _ _ (norm i hi') ret).mp hx
    obtain ⟨w,ew⟩ := (WGBinary.cell_iff ι r _ _ normal ret).mp hy
    refine ⟨u,w,c,?_⟩
    change s (i+1) + WGBinary.encode ι n (s (i+1) 0) w =
      s i + WGBinary.encode ι n (s i 0) u + c • v n ((s i + WGBinary.encode ι n (s i 0) u) 0)
    rw [eu,ew]
