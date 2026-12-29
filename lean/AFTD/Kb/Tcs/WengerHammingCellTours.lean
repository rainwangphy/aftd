import AFTD.Prelude
import AFTD.Kb.Tcs.WengerLayeredCellTours
import AFTD.Kb.Tcs.WengerCoarseTour

/-!
# wenger_hamming_cell_tours

Topic: graphs   Node: f98bfe315bfa

Provenance: helper lemma. OP-4398, arXiv:2612.38329, the moment directions in (7).

Over a finite field of odd characteristic p with p at most n+1 and n+1 at most the field order q, there is a prime field embedding and natural numbers m positive and d with q at most p^(d+1) and m times p^d times p^p equal to q^(n+1). For each j at most d there is a cyclic tour of m times p^j disjoint cells. A cell consists of translates of sums of the p moment vectors indexed by the translate of the prime field at its base level, with coefficients from the prime field. Both indices and coefficient words are uniquely represented. Each transition adds a scalar multiple of the moment direction at the current word level.
-/

namespace WGCoarse

variable {F K : Type*} [Field F] [Field K] {n : ℕ}

lemma triangular (ι : K →+* F) (r : F →+ K) (ret : ∀ t, r (ι t) = t)
    (b : F) (x : Fin (n+1) → F) (hx : ∀ j, ∃ a, x j = ι a)
    (p : ℕ) (zero : ∀ j : Fin (n+1), j.val < p → r (shear n b x j) = 0) :
    ∀ j : Fin (n+1), j.val < p → x j = 0 := by
  intro j
  induction j using Fin.strong_induction_on with
  | h j ih =>
    intro hj
    have lower : (∑ k ∈ Finset.range j.val,
        x (Fin.ofNat (n+1) k) * b ^ (j.val-k) * (j.val.choose k : F)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have lt := Finset.mem_range.mp hk
      have h : (Fin.ofNat (n+1) k).val < j.val := by
        simpa only [Fin.ofNat,Nat.mod_eq_of_lt (lt.trans j.isLt)] using lt
      rw [ih (Fin.ofNat (n+1) k) h (h.trans hj),zero_mul,zero_mul]
    have diag : Fin.ofNat (n+1) j.val = j := by
      apply Fin.ext
      simp only [Fin.ofNat,Nat.mod_eq_of_lt j.isLt]
    have eq : shear n b x j = x j := by
      change (∑ k ∈ Finset.range (j.val+1),
        x (Fin.ofNat (n+1) k) * b ^ (j.val-k) * (j.val.choose k : F)) = x j
      rw [Finset.sum_range_succ,lower,diag]
      simp
    obtain ⟨a,ha⟩ := hx j
    have hz := zero j hj
    rw [eq,ha,ret] at hz
    rw [ha,hz,map_zero]

end WGCoarse

namespace WGCoarse

variable {F K : Type*} [Field F] [Field K] [Fintype K] {n : ℕ}

noncomputable def encode (ι : K →+* F) (n : ℕ) (b : F) :
    (K → K) →+ (Fin (n+1) → F) where
  toFun w := ∑ t : K, ι (w t) • v n (b + ι t)
  map_zero' := by simp
  map_add' := by
    intro w z
    simp only [Pi.add_apply,map_add,add_smul,Finset.sum_add_distrib]

lemma encode_shear (ι : K →+* F) (n : ℕ) (a b : F) (w : K → K) :
    shear n a (encode ι n b w) = encode ι n (b+a) w := by
  change shear n a (∑ t : K, ι (w t) • v n (b + ι t)) =
    ∑ t : K, ι (w t) • v n (b+a + ι t)
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [map_smul,shear_v,add_right_comm b (ι t) a]

open Matrix in
lemma low_bij (ι : K →+* F) (r : F →+ K) (ret : ∀ t, r (ι t) = t) (b : F)
    (hp : Fintype.card K ≤ n+1) :
    Function.Bijective (fun w : K → K => fun i : Fin (Fintype.card K) =>
      r (encode ι n b w (Fin.castLE hp i))) := by
  classical
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by simp []⟩
  intro w z eq
  let x := encode ι n 0 (w-z)
  have formula (j : Fin (n+1)) :
      x j = ∑ t : K, ι ((w-z) t) * (ι t) ^ j.val := by
    change (∑ t : K, ι ((w-z) t) • v n (0 + ι t)) j = _
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,v,zero_add]
  have hx (j : Fin (n+1)) : ∃ a, x j = ι a := by
    refine ⟨∑ t : K, (w-z) t * t ^ j.val,?_⟩
    rw [formula,map_sum]
    simp only [map_mul,map_pow]
  have zero (j : Fin (n+1)) (hj : j.val < Fintype.card K) :
      r (shear n b x j) = 0 := by
    let i : Fin (Fintype.card K) := ⟨j.val,hj⟩
    have he : Fin.castLE hp i = j := Fin.ext rfl
    have h : r (encode ι n b w (Fin.castLE hp i)) =
        r (encode ι n b z (Fin.castLE hp i)) := congrFun eq i
    rw [he] at h
    unfold x
    rw [encode_shear,zero_add,map_sub,Pi.sub_apply,map_sub,h,sub_self]
  have low := triangular ι r ret b x hx (Fintype.card K) zero
  let e := (Fintype.equivFin K).symm
  let A := vandermonde (fun i => ι (e i))
  have unit : IsUnit A.det := isUnit_iff_ne_zero.mpr
    (det_vandermonde_ne_zero_iff.mpr (ι.injective.comp e.injective))
  let a : Fin (Fintype.card K) → F := fun i => ι ((w-z) (e i))
  have ha : a ᵥ* A = 0 := by
    funext i
    rw [vecMul_apply_eq_sum]
    trans x (Fin.castLE hp i)
    · rw [formula]
      refine Fintype.sum_equiv e _ _ ?_
      intro j
      simp only [a,A,vandermonde_apply,Fin.val_castLE]
    exact low (Fin.castLE hp i) i.isLt
  have hz : a = 0 := by
    have h := congrArg (fun y => y ᵥ* A⁻¹) ha
    rw [vecMul_vecMul,mul_nonsing_inv A unit,vecMul_one,zero_vecMul] at h
    exact h
  funext t
  obtain ⟨i,rfl⟩ := e.surjective t
  have h : ι ((w-z) (e i)) = 0 := congrFun hz i
  exact sub_eq_zero.mp (ι.injective (h.trans (map_zero ι).symm))

end WGCoarse

namespace WGCoarse
variable {F K : Type*} [Field F] [Field K] [Fintype K] {n : ℕ}
  (ι : K →+* F) (r : F →+ K)

def proj : F →+ F := AddMonoidHom.id F - ι.toAddMonoidHom.comp r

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

end WGCoarse

namespace WGCoarse
variable {F K : Type*} [Field F] [Field K] [Fintype K] {n : ℕ}
  (ι : K →+* F) (r : F →+ K)
  (ret : ∀ a, r (ι a)=a) (hp : Fintype.card K ≤ n+1)

noncomputable def gap (n : ℕ) : AddSubgroup (Fin (n+1) → F) where
  carrier := {x | x ∈ total ι n ∧ ∀ j : Fin (n+1), j.val < Fintype.card K → r (x j)=0}
  zero_mem' := ⟨(total ι n).zero_mem,by simp⟩
  add_mem' := by
    rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
    exact ⟨(total ι n).add_mem hx hy, fun j hj => by simp [ex j hj,ey j hj]⟩
  neg_mem' := by
    rintro x ⟨hx,ex⟩
    exact ⟨(total ι n).neg_mem hx, fun j hj => by simp [ex j hj]⟩

include ret hp
lemma encode_inj (b : F) : Function.Injective (encode ι n b) := by
  intro x y h
  apply (low_bij ι r ret b hp).1
  dsimp only
  rw [h]

lemma split_gap (b : F) (x : Fin (n+1) → F) (hx : x ∈ total ι n) :
    ∃ d : gap ι r n, d.val - x ∈ vert ι n b := by
  obtain ⟨w,hw⟩ := (low_bij ι r ret b hp).2 (fun j => r (x (Fin.castLE hp j)))
  let z := encode ι n b w
  have eq (j : Fin (n+1)) (hj : j.val < Fintype.card K) : r (z j) = r (x j) :=
    congrFun hw ⟨j.val,hj⟩
  have hv : z ∈ vert ι n b := by
    refine ⟨⟨w,rfl⟩,?_⟩
    have e := eq 0 (Fintype.card_pos (α := K))
    unfold z at e
    rw [encode_level,ret,total_zero ι x hx,map_zero] at e
    change encode ι n b w 0=0
    rw [encode_level,e,map_zero]
  have h : x-z ∈ gap ι r n := by
    refine ⟨(total ι n).sub_mem hx (vert_le ι n b hv),?_⟩
    intro j hj
    rw [Pi.sub_apply,map_sub,eq _ hj,sub_self]
  exact ⟨⟨x-z,h⟩,by change x-z-x ∈ vert ι n b; simpa using (vert ι n b).neg_mem hv⟩

lemma disjoint_gap (b : F) (d : gap ι r n) (h : d.val ∈ vert ι n b) : d=0 := by
  obtain ⟨w,hw⟩ := h.1
  have e : w=0 := by
    apply (low_bij ι r ret b hp).1
    funext j
    dsimp only
    rw [hw,map_zero,Pi.zero_apply,map_zero]
    exact d.property.2 _ j.isLt
  apply Subtype.ext
  rw [← hw,e,map_zero]
  rfl

omit hp ret in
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

lemma uniform [Finite F] (s : Fin (n+1) → F) (hs : proj ι r (s 0)=s 0) :
    Nat.card {x // Cell (proj ι r) (vert ι n) s x} = (Fintype.card K)^(Fintype.card K) := by
  let f (w : K → K) : {x // Cell (proj ι r) (vert ι n) s x} :=
    ⟨s + encode ι n (s 0) w,(cell_iff ι r s _ hs ret).mpr ⟨w,rfl⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro w z h
      exact encode_inj ι r ret hp _ (add_left_cancel (congrArg Subtype.val h))
    · intro x
      obtain ⟨w,hw⟩ := (cell_iff ι r s _ hs ret).mp x.property
      exact ⟨w,Subtype.ext hw⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_fun,Nat.card_eq_fintype_card]

end WGCoarse

namespace WGCoarse
variable {F K : Type*} [Field F] [Field K] [Fintype K] {n : ℕ} (ι : K →+* F) (r : F →+ K)

lemma gap_bound [Fintype F] (ret : ∀ a, r (ι a)=a) (hp : Fintype.card K ≤ n+1)
    (hn : 2 ≤ n) (odd : (2:F) ≠ 0) :
    Fintype.card F ≤ Nat.card (gap ι r n) * Fintype.card K := by
  classical
  let j : Fin (n+1) := ⟨2,by omega⟩
  let u (t : F) := v n (t+1)-v n t
  have hu (t : F) : u t ∈ total ι n := by
    apply vert_le ι n t
    refine ⟨⟨Pi.single 1 1 - Pi.single 0 1,?_⟩,?_⟩
    · simp [encode_single,u]
    · change u t 0=0
      simp [u,v]
  have ex (t : F) := split_gap ι r ret hp 0 _ (hu t)
  choose d hd using ex
  have rel (t : F) : ∃ k : K, (d t).val j - (2*t+1) = ι k := by
    obtain ⟨w,hw⟩ := (hd t).1
    refine ⟨∑ a : K, w a * a^2,?_⟩
    have h := congrFun hw j
    rw [encode_coord,Pi.sub_apply] at h
    have hv : u t j=2*t+1 := by simp [u,v,j]; ring
    rw [hv] at h
    rw [← h,map_sum]
    simp [j]
  have hi : Function.Injective (fun t => (d t, r t)) := by
    intro t s eq
    obtain ⟨ht,hr⟩ := Prod.mk.inj eq
    obtain ⟨a,ha⟩ := rel t
    obtain ⟨b,hb⟩ := rel s
    rw [ht] at ha
    have e : 2*t+1+ι a=2*s+1+ι b := by rw [← ha,← hb]; ring
    have ra : a=b := by
      have h := congrArg r e
      simpa only [two_mul,map_add,ret,hr,add_right_inj] using h
    rw [ra] at e
    exact mul_left_cancel₀ odd (add_right_cancel (add_right_cancel e))
  have h := Nat.card_le_card_of_injective _ hi
  rwa [Nat.card_prod,Nat.card_eq_fintype_card (α := F),Nat.card_eq_fintype_card (α := K)] at h

lemma retract (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] :
    ∃ (ι : ZMod p →+* F) (r : F →+ ZMod p), ∀ a, r (ι a)=a := by
  let := ZMod.algebra F p
  let f := Algebra.linearMap (ZMod p) F
  have hi : Function.Injective f := (algebraMap (ZMod p) F).injective
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨algebraMap (ZMod p) F,g.toAddMonoidHom,fun t => DFunLike.congr_fun hg t⟩

lemma gap_power [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p] (n : ℕ) :
    ∃ j : ℕ, Nat.card (gap ι r n)=p^j := by
  let D := gap ι r n
  have hp : IsPGroup p (Multiplicative D) := by
    intro g
    refine ⟨1,?_⟩
    rw [pow_one]
    apply Multiplicative.ext
    rw [toAdd_pow,toAdd_one]
    apply Subtype.ext
    change p • (g.toAdd.val) = (0 : Fin (n+1) → F)
    funext i
    simp [nsmul_eq_mul]
  obtain ⟨j,hj⟩ := hp.exists_card_eq
  exact ⟨j,(Nat.card_congr Multiplicative.ofAdd).trans hj⟩

end WGCoarse

open WGCoarse in
theorem wenger_hamming_cell_tours (F : Type*) [Field F] [Fintype F] (p : ℕ)
    [Fact p.Prime] [CharP F p] (hp : 3 ≤ p) (n : ℕ) (hb : p ≤ n+1)
    (hn : n+1 ≤ Fintype.card F) :
    ∃ (ι : ZMod p →+* F) (d m : ℕ), 0 < m ∧ Fintype.card F ≤ p^d*p ∧
      m * p^d * p^p = (Fintype.card F)^(n+1) ∧
      ∀ j ≤ d, ∃ s : ℕ → Fin (n+1) → F, s (m*p^j)=s 0 ∧
        (∀ i < m*p^j, ∀ k < m*p^j, ∀ u w : ZMod p → ZMod p,
          s i + encode ι n (s i 0) u = s k + encode ι n (s k 0) w → i=k ∧ u=w) ∧
        ∀ i < m*p^j, ∃ (u w : ZMod p → ZMod p) (c : F),
          let y := s i + encode ι n (s i 0) u
          s (i+1) + encode ι n (s (i+1) 0) w = y + c • v n (y 0) := by
  classical
  obtain ⟨ι,r,ret⟩ := retract F p
  have hcard := ZMod.card p
  have le : Fintype.card (ZMod p) ≤ n+1 := hcard.le.trans hb
  have odd : (2 : F) ≠ 0 := by
    intro h
    have h2 : (↑(2 : ℕ) : F)=0 := by simpa using h
    exact (show ¬p ∣ 2 by exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      ((CharP.cast_eq_zero_iff F p 2).mp h2)
  let l := proj ι r
  let H := vert ι n
  let V := total ι n
  let D := gap ι r n
  have hl := reproject ι r ret
  have gen (U : AddSubgroup (Fin (n+1) → F)) (h : ∀ a, l a=a → H a ≤ U) : V ≤ U :=
    iSup_le (fun b => (normalized ι r n b).trans (h _ (hl b)))
  have unif (s : Fin (n+1) → F) (hs : l (s 0)=s 0) : Nat.card {x // Cell l H s x}=p^p := by
    simpa only [hcard] using uniform ι r ret le s hs
  obtain ⟨d,hd⟩ := gap_power ι r p n
  obtain ⟨m,hm,num,all⟩ := wenger_layered_cell_tours F p n hn l hl V D
    (total_zero ι) (total_stable ι) (fun _ h => h.1) H (fun a _ => vert_le ι n a)
    gen (fun a _ => split_gap ι r ret le a) (fun a _ => disjoint_gap ι r ret le a) (p^p) unif
  change Nat.card D=p^d at hd
  rw [hd] at num all
  have bound := gap_bound ι r ret le (by omega) odd
  change Fintype.card F ≤ Nat.card D * _ at bound
  rw [hcard,hd] at bound
  refine ⟨ι,d,m,hm,bound,num,?_⟩
  intro j hj
  obtain ⟨s,cl,norm,sep,links⟩ := all j (Nat.pow_le_pow_right (by omega) hj)
  refine ⟨s,cl,?_,?_⟩
  · intro i hi k hk u w eq
    have e := sep i hi k hk _ ((cell_iff ι r _ _ (norm i hi) ret).mpr ⟨u,eq⟩)
      ((cell_iff ι r _ _ (norm k hk) ret).mpr ⟨w,rfl⟩)
    subst k
    exact ⟨rfl,encode_inj ι r ret le _ (add_left_cancel eq)⟩
  · intro i hi
    obtain ⟨x,c,hx,hy⟩ := links i hi
    have normal : l (s (i+1) 0)=s (i+1) 0 := by
      by_cases lt : i+1 < m*p^j
      · exact norm _ lt
      rw [show i+1=m*p^j by omega,cl]
      exact norm 0 (by omega)
    obtain ⟨u,eu⟩ := (cell_iff ι r _ _ (norm i hi) ret).mp hx
    obtain ⟨w,ew⟩ := (cell_iff ι r _ _ normal ret).mp hy
    exact ⟨u,w,c,by dsimp only; rw [eu]; exact ew⟩
