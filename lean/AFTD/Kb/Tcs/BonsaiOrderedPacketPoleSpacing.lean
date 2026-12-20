import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiPrimeForestInjective
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.BonsaiLeafHiddenFringe
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiPacketPoleSpacing
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_ordered_packet_pole_spacing

Topic: combinatorics   Node: 0076767bf748

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2386. Ordered terminal contexts of experiments 67459, 67502 and 69715. Generalization of bonsai_packet_pole_spacing.

Take two lists of induced side forests of the same sizes term by term, listed in reverse depth order. Start with size s and code Z both zero and process from the end. On a forest of size m with sample polynomial F, replace Z by F times (X^s+YZ) and increase s by m. Multiply the code difference by any monic polynomial in Y and divide exactly by a nonnegative power of Y−X. If the result W is nonzero, then for every prime p some Y coefficient has two nonzero terms in X with different exponents modulo p.
-/

namespace BonsaiRun
open Polynomial Finset BonsaiPrime
noncomputable section
set_option maxHeartbeats 150000
variable {S : Type} [CommRing S] [IsDomain S] [IsIntegrallyClosed S] {w : S}
variable {n : ℕ} {A B : Fin n → Fin n → Prop} {U V : Finset (Fin n)}
variable {L M : List (Finset (Fin n))}
local notation "ι" => algebraMap S (FractionRing S)
local notation "E" => eval₂RingHom (Int.castRingHom S) w

def scan (D : Fin n → Fin n → Prop) (L : List (Finset (Fin n))) :=
  L.foldr (fun T (s : ℕ × Polynomial (Polynomial ℤ)) =>
    (T.card + s.1, BonsaiLeaf.form D T * (C (X^s.1) + X*s.2))) (0,0)

def code (D : Fin n → Fin n → Prop) (L : List (Finset (Fin n))) := (scan D L).2

lemma empty (D : Fin n → Fin n → Prop) : code D [] = 0 := by
  simp only [code,scan,List.foldr_nil]

lemma drop (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) (L : List (Finset (Fin n))) :
    code A (U::L) = BonsaiLeaf.form A U * (C (X^(scan A L).1) + X * code A L) := rfl

lemma total (A : Fin n → Fin n → Prop) (L : List (Finset (Fin n))) :
    (scan A L).1 = (L.map Finset.card).sum := by
  induction L with
  | nil => rfl
  | cons U L ih => change U.card+(scan A L).1 = _; rw [ih]; simp

lemma same (h : L.map Finset.card = M.map Finset.card) :
    BonsaiChain.collapse (code A L) = BonsaiChain.collapse (code B M) := by
  induction L generalizing M with
  | nil => cases M with
    | nil => rw [empty,empty]
    | cons => simp at h
  | cons U L ih =>
    cases M with
    | nil => simp at h
    | cons V M =>
      obtain ⟨c,d⟩ := List.cons.inj h
      rw [drop,drop,map_mul,map_mul,BonsaiChain.lowForm,BonsaiChain.lowForm,c,
        total,total,d,map_add,map_add,map_mul,map_mul,ih d]

omit [IsDomain S] [IsIntegrallyClosed S] in
lemma constantNot (h : Prime (w-1)) (d : ℕ) (q : S[X]) :
    ¬ w-1 ∣ (C (w^d)+X*q).coeff 0 := by
  rw [coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero]
  intro b
  exact h.not_dvd_one (by simpa using dvd_sub (h.dvd_of_dvd_pow b) (dvd_refl (w-1)))

lemma separate (h : Prime (w-1)) (ha : is_bonsai_ancestor_order A)
    (U : Finset (Fin n)) (d : ℕ) (q : S[X]) :
    IsCoprime (liftF w A U) ((C (w^d)+X*q).map ι) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|hu
    · have v : liftF w A ∅ = 1 := by simp [liftF,imageForm,BonsaiLeaf.empty]
      rw [v]
      exact isCoprime_one_left
    obtain ⟨W,hw⟩ := BonsaiLeaf.peel ha hu
    rw [productF w hw]
    obtain ⟨r,hr,hh⟩ := hw.2.1
    have lt : U \ W ⊂ U := ⟨sdiff_subset,fun g => (mem_sdiff.mp (g (hw.1 hr))).2 hr⟩
    refine IsCoprime.mul_left ?_ (ih _ lt)
    apply (irred h ha hw.2.1).coprime_iff_not_dvd.mpr
    intro bad
    have b := (Polynomial.map_dvd_map ι (IsFractionRing.injective S (FractionRing S))
      (basic w ha W).1).mp bad
    obtain ⟨t,ht⟩ := b
    apply constantNot h d q
    rw [ht,mul_coeff_zero,graft w ha hr hh,coeff_add,coeff_C_zero,coeff_X_mul_zero,zero_add]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

omit [IsDomain S] [IsIntegrallyClosed S] in
lemma step (w : S) (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) (L : List (Finset (Fin n))) :
    (code A (U::L)).map (eval₂RingHom (Int.castRingHom S) w) = imageForm w A U *
    (C (w^(scan A L).1) + X * (code A L).map (eval₂RingHom (Int.castRingHom S) w)) := by
  rw [drop,Polynomial.map_mul,Polynomial.map_add,map_C,Polynomial.map_mul,map_X]
  simp [imageForm]

lemma recognize (h : Prime (w-1)) (ha : is_bonsai_ancestor_order A)
    (hb : is_bonsai_ancestor_order B) (d e : ℕ) (q r : S[X])
    (eq : imageForm w A U * (C (w^d)+X*q) = imageForm w B V * (C (w^e)+X*r)) :
    imageForm w A U = imageForm w B V ∧ q = r := by
  have f := congrArg (Polynomial.map ι) eq
  rw [Polynomial.map_mul,Polynomial.map_mul] at f
  have a : liftF w A U ∣ liftF w B V := by
    apply (separate h ha U e r).dvd_of_dvd_mul_right
    rw [liftF,← f]
    exact dvd_mul_right _ _
  have b : liftF w B V ∣ liftF w A U := by
    apply (separate h hb V d q).dvd_of_dvd_mul_right
    rw [liftF,f]
    exact dvd_mul_right _ _
  have g := lower (eq_of_monic_of_associated (mono w ha U) (mono w hb V)
    (associated_of_dvd_dvd a b))
  refine ⟨g,?_⟩
  rw [g] at eq
  have t := mul_left_cancel₀ (basic w hb V).1.ne_zero eq
  have l := congrArg (fun f : S[X] => f.coeff 0) t
  simp only [coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero] at l
  rw [l] at t
  exact mul_left_cancel₀ X_ne_zero (add_left_cancel t)

omit [IsIntegrallyClosed S] in
lemma nonempty (h : Prime (w-1)) (ha : is_bonsai_ancestor_order A)
    (U : Finset (Fin n)) (L : List (Finset (Fin n))) :
    (code A (U::L)).map E ≠ 0 := by
  rw [step]
  apply mul_ne_zero (basic w ha U).1.ne_zero
  intro e
  apply constantNot h (scan A L).1 ((code A L).map E)
  rw [e,coeff_zero]
  exact dvd_zero _

lemma readBack (h : Prime (w-1)) (ha : is_bonsai_ancestor_order A)
    (hb : is_bonsai_ancestor_order B) (eq : (code A L).map E = (code B M).map E) :
    L.map (BonsaiLeaf.form A) = M.map (BonsaiLeaf.form B) := by
  induction L generalizing M with
  | nil => cases M with
    | nil => simp
    | cons V M =>
      rw [empty,Polynomial.map_zero] at eq
      exact (nonempty h hb V M eq.symm).elim
  | cons U L ih =>
    cases M with
    | nil =>
      rw [empty,Polynomial.map_zero] at eq
      exact (nonempty h ha U L eq).elim
    | cons V M =>
      rw [step,step] at eq
      obtain ⟨a,b⟩ := recognize h ha hb _ _ _ _ eq
      rw [List.map_cons,List.map_cons,recover h ha hb a,ih b]

lemma rebuild (h : L.map (BonsaiLeaf.form A) = M.map (BonsaiLeaf.form B))
    (c : L.map Finset.card = M.map Finset.card) : code A L = code B M := by
  induction L generalizing M with
  | nil => cases M with
    | nil => rw [empty,empty]
    | cons => simp at h
  | cons U L ih =>
    cases M with
    | nil => simp at h
    | cons V M =>
      obtain ⟨v,t⟩ := List.cons.inj h
      have j := (List.cons.inj c).2
      rw [drop,drop,v,total,total,j,ih t j]

end
end BonsaiRun

open Polynomial in
theorem bonsai_ordered_packet_pole_spacing
    {n : ℕ} {A B : Fin n → Fin n → Prop} (ha : is_bonsai_ancestor_order A)
    (hb : is_bonsai_ancestor_order B) (L M : List (Finset (Fin n)))
    (size : L.map Finset.card = M.map Finset.card)
    (W H : Polynomial (Polynomial ℤ)) (nz : W ≠ 0) (mon : H.Monic)
    (k : ℕ) (p : ℕ) (hp : p.Prime) :
    let code := fun (D : Fin n → Fin n → Prop) (L : List (Finset (Fin n))) =>
      (L.foldr (fun T (s : ℕ × Polynomial (Polynomial ℤ)) =>
        (T.card + s.1, BonsaiLeaf.form D T * (C (X^s.1) + X*s.2))) (0,0)).2
    (X-C X)^k * W = H * (code A L - code B M) →
    ∃ i j r : ℕ, j ∈ (W.coeff i).support ∧ r ∈ (W.coeff i).support ∧ j % p ≠ r % p := by
  intro code fac
  change (X-C X)^k * W = H * (BonsaiRun.code A L - BonsaiRun.code B M) at fac
  have c := congrArg BonsaiChain.collapse fac
  rw [map_mul,map_mul,map_sub,BonsaiRun.same (A:=A) (B:=B) size,sub_self,mul_zero,map_pow] at c
  have h : BonsaiChain.collapse (X - C X) ≠ 0 := by
    simp only [BonsaiChain.collapse,coe_mapRingHom,Polynomial.map_sub,map_X,map_C]
    exact X_sub_C_ne_zero _
  have cw := (mul_eq_zero.mp c).resolve_left (pow_ne_zero _ h)
  let : Fact p.Prime := ⟨hp⟩
  let K := CyclotomicField p ℚ
  have cy (F : Type) [Field F] [CharZero F] :
      IsCyclotomicExtension {p} F (CyclotomicField p F) := inferInstance
  have : IsCyclotomicExtension {p} ℚ K := by
    convert! cy ℚ using 1
  have hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  have pw : hζ.toInteger ^ p = 1 := hζ.toInteger_isPrimitiveRoot.pow_eq_one
  let φ := eval₂RingHom (Int.castRingHom _) hζ.toInteger
  by_contra! bad
  have wz : W.map φ = 0 := by
    apply Polynomial.ext
    intro i
    rw [coeff_map,coeff_zero]
    have e := congrArg (fun f : ℤ[X] => f.coeff i) cw
    change (Polynomial.map (evalRingHom (1:ℤ)) W).coeff i = (0:ℤ[X]).coeff i at e
    rw [coeff_map,coeff_zero] at e
    exact BonsaiPrime.residue pw _ e (fun j hj k hk => bad i j k hj hk)
  have f := congrArg (Polynomial.map φ) fac
  rw [Polynomial.map_mul,wz,mul_zero,Polynomial.map_mul,Polynomial.map_sub] at f
  have v := sub_eq_zero.mp ((mul_eq_zero.mp f.symm).resolve_left (mon.map φ).ne_zero)
  have t := BonsaiRun.readBack hζ.zeta_sub_one_prime' ha hb v
  rw [BonsaiRun.rebuild t size,sub_self,mul_zero] at fac
  exact nz ((mul_eq_zero.mp fac).resolve_left (pow_ne_zero _ (X_sub_C_ne_zero _)))
