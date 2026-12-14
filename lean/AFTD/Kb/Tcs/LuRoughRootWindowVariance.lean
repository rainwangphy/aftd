import AFTD.Prelude
import AFTD.Kb.Tcs.LuRoughProgressionBound
import AFTD.Kb.Tcs.LuPrescribedRootWindow
import AFTD.Kb.Tcs.LuSeparatedTailCollision
import AFTD.Kb.Tcs.LuCollisionCover
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.C

/-!
# lu_rough_root_window_variance

Topic: graphs   Node: afdd42ba5940

Provenance: helper lemma. Helper for the OP-3475 campaign, arXiv:2612.15984, Conjecture 1. Averaged coefficient estimate following lu_prescribed_root_window and lu_rough_progression_bound.

Let F have order q≥5. Take natural n,m,r,l, K in F, P monic of degree d≥r with each prime factor of degree ≥r and norm ≥4d, R nonzero and 2l+d≤m. Let S consist of monic Q of degree m with all prime factors of degree >l and RQ coprime to P. For each Q in S fix any root V(Q) of H(n,K) modulo RQ. Write W for the number of reduced roots modulo P. Let N(Q,b) count reduced roots modulo P R Q with residue V(Q) modulo RQ and prescribed r leading coefficient slots b. Then (l+1) times the sum of (q^r N(Q,b)−W)^2 over S and b in F^r is at most 2 q^(m+2r) W.
-/

namespace LUWindow
open Polynomial Finset LUCount LUPoly LUCover Classical
noncomputable section

variable {G I J U : Type} [Fintype G]
def variance (W : Finset I) (f : I → G) : ℝ :=
  ∑ b : G, ((Fintype.card G:ℝ) * ((W.filter fun i => f i=b).card:ℝ) - (W.card:ℝ))^2

lemma positive (W : Finset I) (f : I → G) : 0 ≤ variance W f :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma exact_energy (W : Finset I) (f : I → G) :
    variance W f = Fintype.card G * ((Fintype.card G:ℝ) * energy W f - (W.card:ℝ)^2) := by
  let v (b : G) := (W.filter fun i => f i=b).card
  have size : ∑ b : G, v b = W.card := by
    simpa [v] using sum_fiberwise W f (fun _ => (1:ℕ))
  have sq : ∑ b : G, v b^2 = energy W f := by
    have a : energy W f = ∑ i ∈ W, v (f i) := by simp [energy,v]
    rw [a,←sum_fiberwise W f]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_congr rfl (g:=fun _ => v b) (fun i hi => congrArg v (mem_filter.mp hi).2),
      sum_const,smul_eq_mul,pow_two]
  have u : (∑ b : G, (v b:ℝ)) = W.card := by exact_mod_cast size
  have e : (∑ b : G, (v b:ℝ)^2) = energy W f := by exact_mod_cast sq
  let q := (Fintype.card G:ℝ)
  have a (b : G) : (q*(v b:ℝ) - (W.card:ℝ))^2 =
      q^2*(v b:ℝ)^2 - 2*q*W.card*(v b:ℝ) + (W.card:ℝ)^2 := by ring
  change (∑ b : G, (q*(v b:ℝ) - (W.card:ℝ))^2) = _
  simp_rw [a]
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,e,u,sum_const,card_univ,nsmul_eq_mul]
  unfold q; ring

lemma uniform (T : Finset U) (W : Finset I) (f : U → I → G) (h : Balanced T W f) :
    ∑ u ∈ T, variance W (f u) ≤ (T.card:ℝ)*(Fintype.card G:ℝ)^2*W.card := by
  have a : ∑ u ∈ T, (Fintype.card G:ℝ)*energy W (f u) ≤
      (T.card:ℝ)*(W.card:ℝ)^2+(T.card:ℝ)*W.card*Fintype.card G := by
    exact_mod_cast LUCover.total T W f h
  simp_rw [exact_energy]
  rw [←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) (Fintype.card G))]

lemma no_more [DecidableEq I] (T : Finset J) (W : Finset I) (a : J → I) (one : Set.InjOn a T) (onto : T.image a = W)
    (g : J → G) (f : I → G) (same : ∀ b ∈ T, ∀ c ∈ T, g c=g b → f (a c)=f (a b)) :
    variance T g ≤ variance W f := by
  subst W
  have h : energy T g ≤ energy (T.image a) f := by
    unfold energy
    rw [sum_image one]
    refine sum_le_sum fun b hb => ?_
    rw [sum_image one]
    refine sum_le_sum fun c hc => ?_
    by_cases eq : g c=g b
    · rw [if_pos eq,if_pos (same b hb c hc eq)]
    rw [if_neg eq]
    exact Nat.zero_le _
  rw [exact_energy,exact_energy,card_image_of_injOn one]
  gcongr

end
end LUWindow

namespace LUWindow
open Polynomial Finset LUCount LUPoly LUCover Classical
noncomputable section
variable {F : Type} [Field F] {P D R A B U V : F[X]} {r : ℕ}
lemma gcd_inj (hp : P=D*R) {W : F[X]} (hw : A-B=D*W) (hc : IsCoprime W R)
    (p0 : P ≠ 0)
    (e : ((U*(A-B))%P)/D=((V*(A-B))%P)/D) (h : U/R=V/R) : U=V := by
  have d0 : D ≠ 0 := fun z => p0 (by simp [hp,z])
  have r0 : R ≠ 0 := fun z => p0 (by simp [hp,z])
  have hd : D ∣ A-B := ⟨W,hw⟩
  have dv (Z : F[X]) : D ∣ (Z*(A-B))%P := by
    have v := (show D ∣ P from ⟨R,hp⟩).trans (LUPoly.rem (Z*(A-B)) P)
    exact (dvd_sub_right (hd.trans (dvd_mul_left _ Z))).mp v
  have eq := congrArg (D*·) e
  rw [EuclideanDomain.mul_div_cancel' d0 (dv U),EuclideanDomain.mul_div_cancel' d0 (dv V)] at eq
  have f : P ∣ (U-V)*(A-B) := by
    have t := dvd_sub (LUPoly.rem (U*(A-B)) P) (LUPoly.rem (V*(A-B)) P)
    rw [eq,sub_sub_sub_cancel_right,←sub_mul] at t
    exact t
  have g : R ∣ U-V := by
    apply hc.symm.dvd_of_dvd_mul_right
    rw [hp,hw,mul_left_comm] at f
    exact (mul_dvd_mul_iff_left d0).mp f
  have t := Polynomial.mod_eq_of_dvd_sub g
  exact (EuclideanDomain.div_add_mod U R).symm.trans
    (by rw [h,t];exact EuclideanDomain.div_add_mod _ _)

variable [Fintype F]

lemma balanced (p0 : P ≠ 0) (hr : r ≤ P.natDegree)
    (rough : ∀ p : F[X], p.Monic → Irreducible p → p ∣ P → r ≤ p.natDegree)
    (W : Finset F[X]) (reduced : ∀ A ∈ W, A.degree < P.degree) :
    Balanced (small F P.natDegree) W (fun U A => LUCover.hash P r A U) := by
  intro A ha B hb ne
  let D := GCDMonoid.gcd (A-B) P
  let R := P/D
  have d0 : D ≠ 0 := gcd_ne_zero_of_right p0
  have hp : P=D*R := (EuclideanDomain.mul_div_cancel' d0 (gcd_dvd_right (A-B) P)).symm
  have hw : A-B=D*((A-B)/D) := (EuclideanDomain.mul_div_cancel' d0 (gcd_dvd_left (A-B) P)).symm
  have hc : IsCoprime ((A-B)/D) R := isCoprime_div_gcd_div_gcd p0
  have rr : r ≤ R.natDegree := by
    have b : ¬ IsUnit R := by
      intro z
      have dv : P ∣ A-B := by
        have a : P ∣ D := by
          rw [hp]
          simpa only [mul_one] using mul_dvd_mul (dvd_refl D) (isUnit_iff_dvd_one.mp z)
        exact a.trans ⟨_,hw⟩
      exact (not_le.mpr ((degree_sub_le A B).trans_lt
        (max_lt (reduced A ha) (reduced B hb)))) (degree_le_of_dvd dv (sub_ne_zero.mpr ne))
    obtain ⟨p,pm,pi,T,e⟩ := exists_monic_irreducible_factor R b
    have dv : p ∣ R := ⟨T,e⟩
    exact (rough p pm pi (dv.trans (by rw [hp];exact dvd_mul_left ..))).trans
      (natDegree_le_of_dvd dv (right_div_gcd_ne_zero (p:=A-B) p0))
  rw [Fintype.card_fun,Fintype.card_fin,←Nat.card_eq_fintype_card,small_card]
  apply le_trans _ (le_of_eq (show Nat.card F^r * Nat.card F^(P.natDegree-r) =
      Nat.card F^P.natDegree from by rw [←pow_add,Nat.add_sub_of_le hr]))
  apply Nat.mul_le_mul_left
  have r0 : R ≠ 0 := fun z => p0 (by simp [hp,z])
  have e : P.natDegree=D.natDegree+R.natDegree := by rw [hp,natDegree_mul d0 r0]
  have sz : (small F (R.natDegree-r) ×ˢ small F D.natDegree).card =
      Nat.card F ^ (P.natDegree-r) := by
    rw [card_product,small_card,small_card,←pow_add]
    congr 1
    omega
  rw [←sz]
  apply card_le_card_of_injOn (fun U => (((U*(A-B))%P)/D,U/R))
  · intro U hu
    rw [filter_congr_decidable _ (fun U => LUCover.hash P r A U = LUCover.hash P r B U)
      (fun _ => Classical.propDecidable _)] at hu
    obtain ⟨hm,hh⟩ := mem_filter.mp hu
    refine mem_product.mpr ⟨mem_small.mpr (div_lt d0 ?_),mem_small.mpr (div_lt r0 ?_)⟩
    · have l (X : F[X]) : (X%P).degree < ↑P.natDegree := by
        rw [←degree_eq_natDegree p0]
        exact degree_mod_lt _ p0
      have w := head_diff (l (U*A)) (l (U*B)) hh
      rw [mul_sub,Polynomial.sub_mod,show D.natDegree+(R.natDegree-r)=P.natDegree-r by omega]
      exact w
    · rw [←Nat.add_comm,←e]
      exact mem_small.mp hm
  · intro U _ V _ eq
    exact gcd_inj hp hw hc p0 (congrArg Prod.fst eq) (congrArg Prod.snd eq)

end
end LUWindow

namespace LUWindow
open Polynomial Finset LUCount LUPoly LUCover Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] {n r : ℕ} {K : F}
    {P M U V : F[X]}

def localRoots (n : ℕ) (K : F) (P M V : F[X]) :=
  (solutions n K (P*M)).filter (fun Y => M ∣ Y-V)

lemma components (p0 : P ≠ 0) (m0 : M ≠ 0) (hc : IsCoprime P M)
    (v : M ∣ H n K V) :
    Set.InjOn (fun Y => Y%P) (localRoots n K P M V) ∧
      (localRoots n K P M V).image (fun Y => Y%P) = solutions n K P := by
  have pm := mul_ne_zero p0 m0
  constructor
  · intro Y hY Z hZ e
    obtain ⟨u,t⟩ := mem_filter.mp hY
    obtain ⟨a,b⟩ := mem_filter.mp hZ
    have dv : M ∣ Y-Z := by simpa using dvd_sub t b
    exact short_eq pm ((mem_sol pm).mp u).1 ((mem_sol pm).mp a).1 (hc.mul_dvd (rem_same e) dv)
  ext A
  rw [mem_image]
  constructor
  · rintro ⟨Y,hY,rfl⟩
    obtain ⟨u,t⟩ := mem_filter.mp hY
    exact (mem_sol p0).mpr ⟨degree_mod_lt _ p0,
      LUCount.H_dvd ((dvd_mul_right P M).trans ((mem_sol pm).mp u).2)
        (dvd_sub_comm.mp (LUPoly.rem Y P))⟩
  · intro h
    obtain ⟨ha,da⟩ := (mem_sol p0).mp h
    obtain ⟨Y,hY,dY,p,m⟩ := LUPoly.crt p0 m0 hc da v
    exact ⟨Y,mem_filter.mpr ⟨(mem_sol pm).mpr ⟨hY,dY⟩,dvd_sub_comm.mp m⟩,eq_rem p0 ha p⟩

lemma change_head {Y Z : F[X]} (p0 : P ≠ 0) (m0 : M ≠ 0) (hu : P ∣ M*U-1)
    (y : Y ∈ localRoots n K P M V) (z : Z ∈ localRoots n K P M V)
    (e : headVec (M.natDegree+P.natDegree) r Y = headVec (M.natDegree+P.natDegree) r Z) :
    LUCover.hash P r (Y%P) U = LUCover.hash P r (Z%P) U := by
  have pm := mul_ne_zero p0 m0
  have d : (P*M).degree = ↑(M.natDegree + P.natDegree) := by
    rw [degree_eq_natDegree pm,natDegree_mul p0 m0,add_comm]
  obtain ⟨ay,by'⟩ := mem_filter.mp y
  obtain ⟨az,bz⟩ := mem_filter.mp z
  have le := head_diff (((mem_sol pm).mp ay).1.trans_eq d) (((mem_sol pm).mp az).1.trans_eq d) e
  have dy := ((mem_sol pm).mp ay).1.trans_eq d
  have dz := ((mem_sol pm).mp az).1.trans_eq d
  have h : (Y-Z).degree < ↑(M.natDegree+P.natDegree) :=
    (degree_sub_le ..).trans_lt (max_lt dy dz)
  let W := (Y-Z)/M
  have hw : W.degree < P.degree := by
    rw [degree_eq_natDegree p0]
    exact div_lt m0 h
  have l : W.degree < ↑(P.natDegree-r) := by
    apply div_lt m0
    exact le.trans_le (by exact_mod_cast (show M.natDegree+P.natDegree-r ≤
      M.natDegree+(P.natDegree-r) by omega))
  have g : M*W = Y-Z := EuclideanDomain.mul_div_cancel' m0 (by simpa using dvd_sub by' bz)
  have a : P ∣ W - (U*(Y%P)-U*(Z%P)) := by
    have u := dvd_mul_of_dvd_left hu W
    have v := dvd_mul_of_dvd_left (dvd_sub (LUPoly.rem Y P) (LUPoly.rem Z P)) U
    convert dvd_sub v u using 1
    linear_combination U*g
  have b := eq_rem p0 hw a
  rw [Polynomial.sub_mod] at b
  ext i
  unfold LUCover.hash headVec
  rw [←sub_eq_zero,←coeff_sub,b]
  exact (degree_lt_iff_coeff_zero _ _).mp l _ (by omega)

lemma reduce (p0 : P ≠ 0) (m0 : M ≠ 0) (hc : IsCoprime P M)
    (v : M ∣ H n K V) (hu : P ∣ M*U-1) (r : ℕ) :
    variance (localRoots n K P M V) (headVec (M.natDegree+P.natDegree) r) ≤
      variance (solutions n K P) (fun A => LUCover.hash P r A U) := by
  obtain ⟨a,b⟩ := components p0 m0 hc v
  exact no_more _ _ _ a b _ _ (fun _ h _ h' => change_head p0 m0 hu h' h)

end
end LUWindow

namespace LUWindow
open Polynomial Finset LUCount LUPoly LUCover Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] {P R : F[X]} {m l : ℕ} {S : Finset F[X]}

lemma pick (hp : P.Monic) (M : F[X]) (hc : IsCoprime P M) :
    ∃ U ∈ small F P.natDegree, P ∣ M*U-1 := by
  obtain ⟨a,b,e⟩ := hc
  refine ⟨b%P,mem_small.mpr ?_,?_⟩
  · rw [←degree_eq_natDegree hp.ne_zero];exact degree_mod_lt _ hp.ne_zero
  obtain ⟨d,hd⟩ := LUPoly.rem b P
  refine ⟨-a-M*d,?_⟩
  linear_combination e-M*hd

lemma pull (hq : 5 ≤ Nat.card F) (hp : P.Monic) (space : 2*l+P.natDegree ≤ m)
    (light : ∀ p : F[X], p.Monic → Irreducible p → p ∣ P →
      4*P.natDegree ≤ Nat.card F^p.natDegree)
    (s : ∀ Q ∈ S, Q ∈ mons F m ∧
      ∀ p : F[X], p.Monic → Irreducible p → p ∣ Q → l < p.natDegree)
    (inv : F[X] → F[X]) (hi : ∀ Q ∈ S, inv Q ∈ small F P.natDegree ∧ P ∣ R*Q*inv Q-1)
    (f : F[X] → ℝ) (nn : ∀ U, 0 ≤ f U) :
    ((l:ℝ)+1)*(∑ Q ∈ S, f (inv Q)) ≤
      2*(Nat.card F:ℝ)^(m-P.natDegree) * ∑ U ∈ small F P.natDegree, f U := by
  have c (U : F[X]) :
      (l+1)*(S.filter fun Q => inv Q=U).card ≤ 2*Nat.card F^(m-P.natDegree) := by
    by_cases h : (S.filter fun Q => inv Q=U).Nonempty
    · obtain ⟨A,u⟩ := h
      obtain ⟨ha,a⟩ := mem_filter.mp u
      apply le_trans _ (lu_rough_progression_bound hq hp space light A)
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro Q hQ
      obtain ⟨v,b⟩ := mem_filter.mp hQ
      refine mem_filter.mpr ⟨(s Q v).1,?_,(s Q v).2⟩
      obtain ⟨B,hB⟩ := (hi A ha).2
      obtain ⟨C,hC⟩ := (hi Q v).2
      rw [a] at hB
      rw [b] at hC
      refine ⟨A*C-Q*B,?_⟩
      linear_combination A*hC-Q*hB
    · rw [not_nonempty_iff_eq_empty.mp h,card_empty,mul_zero];exact Nat.zero_le _
  have a := sum_fiberwise_of_maps_to (s:=S) (t:=small F P.natDegree) (g:=inv)
    (fun Q h => (hi Q h).1) (fun Q => f (inv Q))
  rw [←a,mul_sum,mul_sum]
  refine sum_le_sum fun U _ => ?_
  rw [sum_congr rfl (g:=fun _ => f U) (fun Q h => congrArg f (mem_filter.mp h).2),
    sum_const,nsmul_eq_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast c U) (nn U)

end
end LUWindow

open Polynomial Finset LUPoly LUCount LUCover Classical in
theorem lu_rough_root_window_variance {F : Type} [Field F] [Fintype F]
    {n m r l : ℕ} {K : F} {P R : F[X]}
    (hq : 5 ≤ Nat.card F) (hp : P.Monic) (hR : R ≠ 0)
    (hr : r ≤ P.natDegree) (space : 2*l+P.natDegree ≤ m)
    (medium : ∀ p : F[X], p.Monic → Irreducible p → p ∣ P →
      r ≤ p.natDegree ∧ 4*P.natDegree ≤ Nat.card F^p.natDegree)
    (S : Finset F[X]) (V : F[X] → F[X])
    (s : ∀ Q ∈ S, Q ∈ mons F m ∧ IsCoprime P (R*Q) ∧ R*Q ∣ H n K (V Q) ∧
      ∀ p : F[X], p.Monic → Irreducible p → p ∣ Q → l < p.natDegree) :
    ((l:ℝ)+1) * (∑ Q ∈ S, ∑ b : Fin r → F,
      ((Nat.card F:ℝ)^r * (((solutions n K (P*(R*Q))).filter fun Y =>
        R*Q ∣ Y-V Q ∧ headVec ((R*Q).natDegree+P.natDegree) r Y = b).card:ℝ) -
        ((solutions n K P).card:ℝ))^2) ≤
      2 * (Nat.card F:ℝ)^(m+2*r) * (solutions n K P).card := by
  classical
  let W := solutions n K P
  let A := small F P.natDegree
  let g := fun U i => LUCover.hash P r i U
  let f := fun U => LUWindow.variance W (g U)
  have a : Balanced A W g := LUWindow.balanced hp.ne_zero hr
    (fun p u v t => (medium p u v t).1) W
    (fun i h => ((mem_sol hp.ne_zero).mp h).1)
  let inv := fun Q => if h : Q ∈ S then (LUWindow.pick hp (R*Q) (s Q h).2.1).choose else 0
  have hi : ∀ Q ∈ S, inv Q ∈ A ∧ P ∣ R*Q*inv Q-1 := by
    intro Q h
    unfold inv
    rw [dif_pos h]
    exact (LUWindow.pick hp (R*Q) (s Q h).2.1).choose_spec
  have c := LUWindow.pull hq hp space (fun p u v t => (medium p u v t).2)
    (fun Q h => ⟨(s Q h).1,(s Q h).2.2.2⟩) inv hi f (fun _ => LUWindow.positive _ _)
  refine le_trans ?_ (c.trans ?_)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine sum_le_sum fun Q hQ => ?_
    obtain ⟨d,cp,hv,_⟩ := s Q hQ
    have u := mul_ne_zero hR (mem_mons.mp d).1.ne_zero
    have p := LUWindow.reduce hp.ne_zero u cp hv (hi Q hQ).2 r
    have e : (LUWindow.localRoots n K P (R*Q) (V Q)).card = (solutions n K P).card := by
      obtain ⟨inj,onto⟩ := LUWindow.components hp.ne_zero u cp hv
      rw [←onto,card_image_of_injOn inj]
    unfold f W g
    rw [LUWindow.variance,e] at p
    simp only [LUWindow.variance,LUWindow.localRoots,filter_filter,Nat.cast_pow,Fintype.card_fun,
      Fintype.card_fin,←Nat.card_eq_fintype_card (α:=F)] at p ⊢
    apply le_trans _ p
    apply le_of_eq
    refine sum_congr rfl fun b _ => ?_
    congr 5
    exact (filter_congr_decidable _ _ _).symm
  · apply (mul_le_mul_of_nonneg_left (LUWindow.uniform A W g a) (by positivity)).trans
    unfold A W
    rw [small_card,Fintype.card_fun,Fintype.card_fin,←Nat.card_eq_fintype_card,
      Nat.cast_pow,Nat.cast_pow,pow_add,mul_comm 2 r,pow_mul]
    have eq : (Nat.card F:ℝ)^(m-P.natDegree) * (Nat.card F:ℝ)^P.natDegree =
        (Nat.card F:ℝ)^m := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
    rw [←eq]
    ring_nf
    exact le_rfl
