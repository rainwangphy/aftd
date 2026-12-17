import AFTD.Prelude
import AFTD.Kb.Tcs.LuSplitPrimeCharacterEscape
import AFTD.Kb.Tcs.LuSplitPrimeTwoFifths
import AFTD.Kb.Tcs.LuRoughProgressionBound
import AFTD.Kb.Tcs.LuSplitPrimeSupply
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuDensePositiveProducts
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.C

/-!
# lu_split_prime_group_cover

Topic: graphs   Node: 70b71ee6277c

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Prescribing the leading coefficients of a product of split primes. Experiment 63812. See lu_split_prime_character_escape and the rough sieve in lu_rough_progression_bound.

Over an odd field of order q≥5, take nonzero K, 2≤a, 100(a+r)≤N≤n and 100n≤q^⌊a/2⌋. Let θ on monics be multiplicative with values in a finite abelian group G of odd order, uniform on monics of each degree from r on. Every element of G is a product of the images of at most 2050 monic irreducibles of degrees between a inclusive and N exclusive which have two distinct solutions of H(n,K) modulo them. The empty product is allowed. Apply to the first r coefficients after the constant of a reversed monic normalized by a split linear place.
-/

namespace LUUniform
open Polynomial Finset LUCount LUPoly LUCover Classical LURough
noncomputable section

variable {F G : Type} [Field F] [Finite F] [CommGroup G] [Finite G]
    {m r l : ℕ} {D : F[X]} {S T : Finset F[X]} {θ : F[X] → G}
    (mul : ∀ A B : F[X], A.Monic → B.Monic → θ (A*B)=θ A*θ B)
    (flat : ∀ j, r≤j → ∀ g : G, Nat.card G*((mons F j).filter fun D => θ D=g).card=Nat.card F^j)

def cell (θ : F[X] → G) (g : G) (m : ℕ) := (mons F m).filter (fun Q => θ Q=g)

include mul flat

omit [Finite G] in
theorem count (hd : D.Monic) (space : r+D.natDegree≤ m) (g : G) :
    Nat.card G * ((cell θ g m).filter (D ∣ ·)).card = Nat.card F^(m-D.natDegree) := by
  have eq : (cell θ g m).filter (D ∣ ·) =
      (cell θ ((θ D)⁻¹*g) (m-D.natDegree)).image (D * ·) := by
    ext Q
    simp only [mem_filter,cell,mem_mons,mem_image]
    constructor
    · rintro ⟨⟨⟨hm,he⟩,ha⟩,B,rfl⟩
      have hb := hd.of_mul_monic_left hm
      rw [natDegree_mul hd.ne_zero hb.ne_zero] at he
      rw [mul D B hd hb] at ha
      exact ⟨B,⟨⟨hb,by omega⟩,by rw [←ha,inv_mul_cancel_left]⟩,rfl⟩
    · rintro ⟨B,⟨⟨hb,he⟩,ha⟩,rfl⟩
      refine ⟨⟨⟨hd.mul hb,?_⟩,?_⟩,dvd_mul_right _ _⟩
      · rw [natDegree_mul hd.ne_zero hb.ne_zero,he]; omega
      · rw [mul D B hd hb,ha,mul_inv_cancel_left]
  rw [eq,card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ hd.ne_zero h)]
  exact flat _ (by omega) _

theorem joint_cell (hs : primeSet S) (space : r + ∑ p ∈ S, p.natDegree ≤ m) (g : G) :
    (∑ Q ∈ cell θ g m, if ∀ p ∈ S, p ∣ Q then (1:ℝ) else 0) =
      (Nat.card F:ℝ)^m / Nat.card G * LURough.weight S := by
  let D := ∏ p ∈ S, p
  have hd : D.Monic := monic_prod_of_monic _ _ (fun p h => (hs p h).1)
  have deg : D.natDegree = ∑ p ∈ S, p.natDegree :=
    natDegree_prod_of_monic _ _ (fun p h => (hs p h).1)
  rw [←deg] at space
  simp_rw [←prod_iff hs]
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,LURough.weight,weight_prod hs,w,level,
    ←mul_div_assoc,mul_one]
  have q := card_posR F
  have z : (0:ℝ) < Nat.card G := by exact_mod_cast (Nat.card_pos (α:=G))
  have e : (Nat.card G:ℝ)*((cell θ g m).filter (D ∣ ·)).card =
      (Nat.card F:ℝ)^(m-D.natDegree) := by exact_mod_cast count mul flat hd space g
  rw [eq_div_iff (by positivity),eq_div_iff z.ne']
  change (((cell θ g m).filter (D ∣ ·)).card : ℝ) * (Nat.card F:ℝ)^D.natDegree *
    Nat.card G = (Nat.card F:ℝ)^m
  rw [mul_comm _ (Nat.card G:ℝ),←mul_assoc,e,←pow_add,Nat.sub_add_cancel (by omega)]

theorem independent_cell (hs : primeSet S)
    (space : r + ∑ p ∈ S, p.natDegree ≤ m) (g : G) (f : F[X] → ℝ → ℝ) :
    (∑ Q ∈ cell θ g m, ∏ p ∈ S, f p (if p ∣ Q then 1 else 0)) =
      (Nat.card F:ℝ)^m / Nat.card G * ∏ p ∈ S, ((f p 1-f p 0)*w p + f p 0) := by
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
  have h : r + ∑ p ∈ t, p.natDegree ≤ m := by
    exact le_trans (Nat.add_le_add_left (sum_le_sum_of_subset sub) _) space
  rw [←sum_mul,joint_cell mul flat (fun p u => hs p (sub u)) h g,
    prod_mul_distrib,LURough.weight]
  ring

theorem overlap_cell (space : 2*l+r ≤ m)
    (hs : S ∈ supports (1:F[X]) l) (ht : T ∈ supports (1:F[X]) l) (g : G) :
    (∑ Q ∈ cell θ g m, psi S Q * psi T Q) ≤
      (Nat.card F:ℝ)^m / Nat.card G * (if S=T then LURough.weight S else 0) := by
  obtain ⟨a,b,c⟩ := sup_data hs
  obtain ⟨d,e,f⟩ := sup_data ht
  have q : primeSet (S ∪ T) := fun p h =>
    (mem_union.mp h).elim (a p) (d p)
  have t : r + ∑ p ∈ S ∪ T, p.natDegree ≤ m := by
    have u := sum_union_inter (s₁:=S) (s₂:=T) (f := natDegree)
    omega
  simp_rw [pair_eq]
  rw [independent_cell mul flat q t g (pair S T)]
  exact mul_le_mul_of_nonneg_left (beta S T) (by positivity)

theorem second_cell (space : 2*l+r ≤ m) (g : G) :
    (∑ Q ∈ cell θ g m, (∑ S ∈ supports (1:F[X]) l, psi S Q)^2) ≤
      (Nat.card F:ℝ)^m / Nat.card G * LURough.mass (1:F[X]) l := by
  simp only [_root_.sq,Finset.sum_mul_sum]
  rw [sum_comm,LURough.mass,mul_sum]
  refine sum_le_sum fun S hs => ?_
  rw [sum_comm]
  apply (sum_le_sum (fun T ht => overlap_cell mul flat space hs ht g)).trans
  rw [←mul_sum,sum_ite_eq,if_pos hs]

theorem budget_cell (hq : 5 ≤ Nat.card F) (space : 2*l+r ≤ m)
    (g : G)
    (U : Finset F[X]) (sub : U ⊆ cell θ g m)
    (rough : ∀ Q ∈ U, ∀ p ∈ allP F l, ¬p ∣ Q) :
    (l+1)*U.card*Nat.card G ≤ 2*Nat.card F^m := by
  have const (Q) (hQ : Q ∈ U) : (∑ S ∈ supports (1:F[X]) l, psi S Q)^2 = LURough.mass (1:F[X]) l^2 := by
    unfold LURough.mass
    congr 1
    refine sum_congr rfl fun S hs => ?_
    unfold psi LURough.weight
    refine prod_congr rfl fun p hp => ?_
    rw [if_neg (rough Q hQ p (mem_powerset.mp (mem_filter.mp hs).1 hp)),sub_zero]
  have up : (∑ _Q ∈ U, LURough.mass (1:F[X]) l^2) ≤ (Nat.card F:ℝ)^m / Nat.card G * LURough.mass (1:F[X]) l := by
    rw [←sum_congr rfl const]
    apply le_trans _ (second_cell mul flat space g)
    exact sum_le_sum_of_subset_of_nonneg sub (fun Q _ _ => sq_nonneg _)
  rw [sum_const,nsmul_eq_mul,_root_.sq,←mul_assoc] at up
  have a := mass_lower hq (monic_one (R:=F)) (by simp) l
  have b := (mul_le_mul_iff_left₀ (by linarith [Nat.cast_nonneg (α:=ℝ) l] : 0 < LURough.mass (1:F[X]) l)).mp up
  have t : ((l:ℝ)+1)*U.card ≤ 2*(Nat.card F:ℝ)^m / Nat.card G := by
    rw [mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) U.card)]

  exact_mod_cast (le_div_iff₀ (by exact_mod_cast (Nat.card_pos (α:=G)) : (0:ℝ)<Nat.card G)).mp t

theorem spread {K : F} (h2 : (2:F)≠0) (hq : 5≤Nat.card F) (hk : K≠0) {a N n : ℕ}
    (ha : 2≤a) (hl : 100*(a+r)≤N) (hn : N≤n) (field : 100*n≤Nat.card F^(a/2))
    (A : Finset G) (inside : ∀ j ∈ Ico a N, ∀ P ∈ splitPrimes n K j, θ P ∈ A) :
    Nat.card G ≤ 16*A.card := by
  let j := N-1
  let l := (j-r)/2
  have space : 2*l+r ≤ j := by unfold l j; omega
  have small : l<j := by unfold l j; omega
  have mem : j ∈ Ico a N := mem_Ico.mpr (by unfold j; omega)
  have low := (mem_Ico.mp mem).1
  let U := splitPrimes n K j
  have supply : 2*Nat.card F^j ≤ 5*j*U.card := lu_split_prime_two_fifths h2 hk
    (ha.trans low) ((mem_Ico.mp mem).2.le.trans hn)
    (field.trans (Nat.pow_le_pow_right Nat.card_pos (by omega)))
  have piece (g : G) : (l+1)*((U.filter fun Q => θ Q=g).card)*Nat.card G ≤ 2*Nat.card F^j := by
    apply budget_cell mul flat hq space g
    · intro Q h
      obtain ⟨v,w⟩ := mem_filter.mp h
      obtain ⟨m,_,d⟩ := mem_primes.mp (mem_filter.mp v).1
      exact mem_filter.mpr ⟨mem_mons.mpr ⟨m,d⟩,w⟩
    intro Q h p hp dvd
    obtain ⟨mq,iq,d⟩ := mem_primes.mp (mem_filter.mp (mem_filter.mp h).1).1
    obtain ⟨⟨mp,ip⟩,dp⟩ := mem_allP.mp hp
    rw [eq_of_monic_of_associated mp mq (ip.associated_of_dvd iq dvd),d] at dp
    exact small.not_ge dp
  have e : (U.filter fun Q => θ Q ∈ A) = U :=
    filter_true_of_mem (fun p h => inside j mem p h)
  have sum := sum_le_sum (s:=A) (fun g _ => piece g)
  rw [←sum_mul,←mul_sum,sum_card_fiberwise_eq_card_filter U A θ,e,sum_const,smul_eq_mul] at sum
  have bound : (l+1)*Nat.card G ≤ A.card*(5*j) := by
    have pos : 0 < U.card := by
      have q : 0 < 2*Nat.card F^j := by have := Nat.card_pos (α:=F); positivity
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,mul_zero] at supply; omega
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      _ = (l+1)*U.card*Nat.card G := by ring
      _ ≤ A.card*(2*Nat.card F^j) := sum
      _ ≤ A.card*(5*j*U.card) := Nat.mul_le_mul_left _ supply
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (show 0<l+1 by omega)
  refine bound.trans ?_
  calc
    _ ≤ A.card*(16*(l+1)) := Nat.mul_le_mul_left _ (by unfold l j; omega)
    _ = _ := by ring

end
end LUUniform

open Polynomial Finset LUPoly LUCover Classical in
theorem lu_split_prime_group_cover {F G : Type} [Field F] [Finite F]
    [CommGroup G] [Finite G] (odd : Odd (Nat.card G)) {K : F}
    (h2 : (2:F)≠0) (hq : 5≤Nat.card F) (hk : K≠0) {a r N n : ℕ}
    (ha : 2≤a) (hl : 100*(a+r)≤N) (hn : N≤n) (field : 100*n≤Nat.card F^(a/2))
    (θ : F[X] → G) (one : θ 1=1)
    (mul : ∀ A B : F[X], A.Monic → B.Monic → θ (A*B)=θ A*θ B)
    (flat : ∀ j, r≤j → ∀ g : G, Nat.card G*((mons F j).filter fun D => θ D=g).card=Nat.card F^j)
    (g : G) :
    ∃ w : List F[X], w.length≤2050 ∧
      (∀ P ∈ w, ∃ j ∈ Ico a N, P ∈ splitPrimes n K j) ∧ (w.map θ).prod=g := by
  let U := (Ico a N).biUnion (splitPrimes n K)
  let A := insert 1 (U.image θ)
  have inside (j) (hj : j ∈ Ico a N) (P) (hp : P ∈ splitPrimes n K j) : θ P ∈ A :=
    mem_insert_of_mem (mem_image_of_mem θ (mem_biUnion.mpr ⟨j,hj,hp⟩))
  have gen : Subgroup.closure (↑A : Set G) = ⊤ := by
    let H := Subgroup.closure (↑A : Set G)
    change H = ⊤
    rw [Subgroup.eq_top_iff']
    by_contra! bad
    obtain ⟨t,ht⟩ := bad
    have nz : QuotientGroup.mk' H t ≠ 1 :=
      fun e => ht ((QuotientGroup.eq_one_iff t).mp e)
    obtain ⟨χ,hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (G ⧸ H) ℂ nz
    let z : G →* ℂ := (Units.coeHom ℂ).comp (χ.comp (QuotientGroup.mk' H))
    have nt : z t ≠ 1 := fun h => hχ (Units.ext h)
    have pow (u : G) : z u ^ Nat.card G = 1 := by rw [←map_pow,pow_card_eq_one',map_one]
    have ns : z t ^ 2 ≠ 1 := by
      intro h
      obtain ⟨k,hk⟩ := odd
      have he := pow t
      rw [hk,pow_succ,pow_mul,h,one_pow,one_mul] at he
      exact nt he
    have zero (j : ℕ) (hj : r ≤ j) (f : G →* ℂ) (hf : f t ≠ 1) :
        (∑ D ∈ mons F j, f (θ D)) = 0 := by
      let _ := Fintype.ofFinite G
      have v : f t * ∑ u : G, f u = ∑ u : G, f u := by
        rw [mul_sum]
        simp_rw [←map_mul]
        exact Equiv.sum_comp (Equiv.mulLeft t) f
      have van : ∑ u : G, f u = 0 := by
        apply (mul_eq_zero.mp (show (f t - 1) * ∑ u : G, f u = 0 from by
          rw [sub_mul,v,one_mul,sub_self])).resolve_left
        exact sub_ne_zero.mpr hf
      let c := ((mons F j).filter fun D => θ D=1).card
      rw [←sum_fiberwise (mons F j) θ (fun D => f (θ D))]
      calc
        _ = ∑ u : G, (c:ℂ)*f u := by
          refine sum_congr rfl fun u _ => ?_
          have same : ((mons F j).filter fun D => θ D=u).card = c :=
            Nat.eq_of_mul_eq_mul_left Nat.card_pos ((flat j hj u).trans (flat j hj 1).symm)
          rw [sum_congr rfl (g:=fun _ => f u) (fun D hd => congrArg f (mem_filter.mp hd).2),
            sum_const,nsmul_eq_mul,same]
        _ = 0 := by rw [←mul_sum,van,mul_zero]
    obtain ⟨j,hj,D,hd,ne⟩ := lu_split_prime_character_escape h2 hk ha hl hn field
      (fun P => z (θ P)) (by rw [one,map_one]) (fun B C hb hc => by rw [mul B C hb hc,map_mul])
      (fun P _ => Complex.norm_eq_one_of_pow_eq_one (pow (θ P)) Nat.card_pos.ne')
      (fun i hi => ⟨zero i hi z nt,zero i hi (z^2) ns⟩)
    have mem : θ D ∈ H := Subgroup.subset_closure (inside j hj D hd)
    have eq : QuotientGroup.mk' H (θ D) = 1 := (QuotientGroup.eq_one_iff _).mpr mem
    exact ne (by simp only [z,MonoidHom.comp_apply,eq,map_one])
  have big := LUUniform.spread mul flat h2 hq hk ha hl hn field A inside
  obtain ⟨w,len,letters,prod⟩ := lu_dense_positive_products A (mem_insert_self _ _) big gen g
  have lift (v : List G) (hv : ∀ t ∈ v, t ∈ A) :
      ∃ l : List F[X], l.length ≤ v.length ∧ (∀ p ∈ l, p ∈ U) ∧ (l.map θ).prod=v.prod := by
    induction v with
    | nil => exact ⟨[],by simp⟩
    | cons t v ih =>
      obtain ⟨l,h,c,e⟩ := ih (fun d hd => hv _ (List.mem_cons_of_mem _ hd))
      rcases mem_insert.mp (hv t List.mem_cons_self) with rfl | u
      · exact ⟨l,by simp only [List.length_cons]; omega,c,by simp [e]⟩
      obtain ⟨p,hp,rfl⟩ := mem_image.mp u
      exact ⟨p::l,by simpa using h,by simp only [List.forall_mem_cons]; exact ⟨hp,c⟩,by simp [e]⟩
  obtain ⟨l,h,c,e⟩ := lift w letters
  exact ⟨l,h.trans len,fun p hp => mem_biUnion.mp (c p hp),e.trans prod⟩
