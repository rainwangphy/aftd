import AFTD.Prelude
import AFTD.Kb.NumberTheory.DavenportBoxFiveSupportUpperBound
import AFTD.Kb.NumberTheory.ExtremalFiveSquareAtomPointOnMaximalTriangle
import AFTD.Kb.NumberTheory.RadiusTwoFiveMaximalTrianglesShareCornerFamily
import AFTD.Kb.NumberTheory.CanonicalFiveCountsAtBoxMaximumHaveShortDiagonal
import AFTD.Kb.NumberTheory.SharpPrimeDeficitTriangleHasCornerOffsetFamily
import AFTD.Kb.NumberTheory.PlanarIntegerCountsOfMinimalMultiset
import AFTD.Kb.NumberTheory.DavenportBoxRankOneMinimalZeroSumBound
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvdSpecAndBounds
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.NumberTheory.CornerOppositeOffsetFamily
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvd
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.PlanarFiveIntegralKernel
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.Tcs.C

/-!
# davenport_box_five_support_strict_bound

Topic: elementary_number_theory   Node: f6d509ed54e0

Provenance: original. Related work: AFTD research on arXiv:2610.16562, Conjecture 1.

For every radius m≥2 a minimal zero-sum multiset with exactly five distinct vectors in the centered integer square has cardinality strictly below 4m²−q(m), with q(m) the least prime not dividing m.
-/

set_option maxHeartbeats 1800000

set_option maxRecDepth 12000

open Multiset

private theorem corner_offset_family_unique_at_point (m q e f g h : ℤ) (hp : 1 ≤ q) (small : q < m)
    (se : e = 1 ∨ e = -1) (sf : f = 1 ∨ f = -1) (sg : g = 1 ∨ g = -1) (sh : h = 1 ∨ h = -1)
    (p : ℤ×ℤ) (mem₁ : corner_opposite_offset_family m q e f p) (mem₂ : corner_opposite_offset_family m q g h p) :
    e = g ∧ f = h := by
  rcases p with ⟨x,y⟩
  rcases mem₁ with c₁|⟨x₁,y₁|y₁⟩|⟨y₁,x₁|x₁⟩ <;>
    rcases mem₂ with c₂|⟨x₂,y₂|y₂⟩|⟨y₂,x₂|x₂⟩ <;>
    rcases se with rfl|rfl <;> rcases sf with rfl|rfl <;>
    rcases sg with rfl|rfl <;> rcases sh with rfl|rfl <;>
    first | exact ⟨rfl,rfl⟩ | (norm_num [Prod.mk.injEq] at * <;> omega)

private theorem prime_deficit_box_length_coprime_pred (m : ℕ) (hm : 2 ≤ m) :
    (4*m^2-nat_least_prime_not_dvd m).Coprime (nat_least_prime_not_dvd m-1) := by
  let q := nat_least_prime_not_dvd m
  change (4*m^2-q).Coprime (q-1)
  obtain ⟨pq,_,_,cap⟩ := nat_least_prime_not_dvd_spec_and_bounds m hm
  change Nat.Prime q at pq
  change q ≤ m^2 at cap
  apply Nat.coprime_of_dvd
  intro p pp hB hq
  have lt : p < q := lt_of_le_of_lt (Nat.le_of_dvd (by have := pq.two_le;omega) hq) (by have := pq.two_le;omega)
  have pm : p ∣ m := by
    by_contra no
    exact lt.not_ge (Nat.sInf_le (s:={i:ℕ | i.Prime ∧ ¬i ∣ m}) (show p.Prime ∧ ¬p ∣ m from ⟨pp,no⟩))
  have div : p ∣ 4*m^2 := dvd_mul_of_dvd_right (pm.trans (by exact ⟨m,by ring⟩ : m ∣ m^2)) _
  have dq : p ∣ q := by
    have d := Nat.dvd_sub div hB
    rwa [Nat.sub_sub_self (by omega : q ≤ 4*m^2)] at d
  exact (ne_of_lt lt) ((Nat.dvd_prime pq).mp dq |>.resolve_left pp.ne_one)

private theorem least_nondividing_prime_lt_radius (m : ℕ) (hm : 3 ≤ m) : nat_least_prime_not_dvd m < m := by
  let p := (m-1).minFac
  have pp : Nat.Prime p := Nat.minFac_prime (by omega)
  have d : p ∣ m-1 := Nat.minFac_dvd _
  have dm : ¬p ∣ m := by
    intro h
    have diff := Nat.dvd_sub h d
    have eq : m-(m-1) = 1 := by omega
    exact pp.not_dvd_one (eq ▸ diff)
  exact lt_of_le_of_lt ((Nat.sInf_le (s:={k:ℕ | k.Prime ∧ ¬k ∣ m}) ⟨pp,dm⟩).trans
    (Nat.le_of_dvd (by omega : 0 < m-1) d)) (by omega)

private theorem canonical_five_single_parent (m : ℕ) (hm : 3 ≤ m) (P : Fin 5 → ℤ×ℤ) (inj : Function.Injective P)
    (box : ∀ i,P i ∈ int_box_two m) (c : Fin 5 → ℕ) (cp : ∀ i,0 < c i)
    (zero : (fun i => (c i:ℤ)) ∈ planar_five_integral_kernel P)
    (minimal : ∀ y ∈ planar_five_integral_kernel P,(∀ i,0 ≤ y i ∧ y i ≤ c i) → y = 0 ∨ y = (fun i => (c i:ℤ)))
    (r s : Fin 5) (rank : davenport_det (P r) (P s) ≠ 0)
    (len : ∑ i,c i = 4*m^2-nat_least_prime_not_dvd m) :
    ∃ e f : ℤ,(e = 1 ∨ e = -1) ∧ (f = 1 ∨ f = -1) ∧ ∀ i,corner_opposite_offset_family m (nat_least_prime_not_dvd m) e f (P i) := by
  classical
  let q := nat_least_prime_not_dvd m
  have hp : q.Prime := (nat_least_prime_not_dvd_spec_and_bounds m (by omega)).1
  have small : q < m := least_nondividing_prime_lt_radius m hm
  let good (e f : ℤ) (i : Fin 5) := corner_opposite_offset_family m q e f (P i)
  have triangle (j : Fin 5) : ∃ e f : ℤ,(e = 1 ∨ e = -1) ∧ (f = 1 ∨ f = -1) ∧
      ∃ T : Finset (Fin 5), T.card = 3 ∧ j ∈ T ∧ ∀ i ∈ T,good e f i := by
    obtain ⟨a,b,i,J,det,ia,ib,_,ar⟩ := extremal_five_square_atom_point_on_maximal_triangle m (by omega)
      P inj box c cp zero minimal r s rank len j
    have ab : a ≠ b := by rintro rfl;simp [davenport_det,mul_comm] at det
    have eq : |((P b).1-(P a).1)*((P i).2-(P a).2)-((P b).2-(P a).2)*((P i).1-(P a).1)| = 4*(m:ℤ)^2-q := by
      rw [ar,abs_of_nonneg (Nat.cast_nonneg _),Nat.cast_sub (by dsimp [q] at small; nlinarith : nat_least_prime_not_dvd m ≤ 4*m^2)]
      push_cast;rfl
    obtain ⟨e,f,he,hf,A,B,I⟩ := sharp_prime_deficit_triangle_has_corner_offset_family m q (by omega) hp (by omega) _ _ _
      (box a) (box b) (box i) eq
    refine ⟨e,f,he,hf,{a,b,i},by simp [ab,Ne.symm ia,Ne.symm ib],by simpa using J,?_⟩
    intro k h;simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact A
    · exact B
    · exact I
  obtain ⟨e,f,he,hf,T,ct,_,within⟩ := triangle 0
  refine ⟨e,f,he,hf,?_⟩
  intro j
  obtain ⟨g,h,hg,hh,U,cu,jU,other⟩ := triangle j
  have card := Finset.card_union_add_card_inter T U
  have bound := Finset.card_le_univ (T∪U)
  simp only [Fintype.card_fin] at bound
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (T∩U).card by omega)
  obtain ⟨vT,vU⟩ := Finset.mem_inter.mp hv
  obtain ⟨rfl,rfl⟩ := corner_offset_family_unique_at_point m q e f g h (by exact_mod_cast (show 1 ≤ q by have := hp.two_le;omega))
      (by exact_mod_cast small) he hf hg hh _ (within v vT) (other v vU)
  exact other j jU

private def canonical_five_points (m q : ℕ) (e f : ℤ) : Fin 5 → ℤ×ℤ :=
  ![(e*m,f*m),(-e*m,f*(m-1)),(-e*m,f*(m-q)),(e*(m-1),-f*m),(e*(m-q),-f*m)]

private theorem canonical_five_reindex (m q : ℕ) (e f : ℤ) (P : Fin 5 → ℤ×ℤ)
    (inj : Function.Injective P) (all : ∀ i,corner_opposite_offset_family m q e f (P i)) :
    ∃ E : Fin 5 ≃ Fin 5,∀ i,P (E i) = canonical_five_points m q e f i := by
  classical
  have ex (i : Fin 5) : ∃ j : Fin 5,P i = canonical_five_points m q e f j := by
    rcases all i with corner|left|right
    · exact ⟨0,corner⟩
    · rcases left with ⟨a,b|b⟩
      · exact ⟨1,Prod.ext a b⟩
      · exact ⟨2,Prod.ext a b⟩
    · rcases right with ⟨b,a|a⟩
      · exact ⟨3,Prod.ext a b⟩
      · exact ⟨4,Prod.ext a b⟩
  choose j eq using ex
  have ji : Function.Injective j := fun a b h => inj ((eq a).trans ((congrArg (canonical_five_points m q e f) h).trans (eq b).symm))
  let E := Equiv.ofBijective j ⟨ji,(Finite.injective_iff_surjective.mp ji)⟩
  exact ⟨E.symm,fun i => (eq (E.symm i)).trans (congrArg _ (E.apply_symm_apply i))⟩

private theorem canonical_five_weight_transport (m q : ℕ) (qp : 0 < q) (e f : ℤ) (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1)
    (P : Fin 5 → ℤ×ℤ) (c : Fin 5 → ℕ) (E : Fin 5 ≃ Fin 5) (eq : ∀ i,P (E i) = canonical_five_points m q e f i)
    (zero : (fun i => (c i:ℤ)) ∈ planar_five_integral_kernel P)
    (minimal : ∀ y ∈ planar_five_integral_kernel P,(∀ i,0 ≤ y i ∧ y i ≤ c i) → y = 0 ∨ y = (fun i => (c i:ℤ))) :
    let k := c (E 0)
    let x := c (E 1)
    let y := c (E 2)
    let z := c (E 3)
    let t := c (E 4)
    let L := k+x+y+z+t
    m*L = 2*m*(x+y)+z+q*t ∧ m*L = 2*m*(z+t)+x+q*y ∧
    ∀ d : ℕ, (d = 1 ∨ d = q) → d ≤ k → (if d = 1 then m ≤ x ∧ m ≤ z else m ≤ y ∧ m ≤ t) → L = d+2*m := by
  classical
  dsimp only
  let C (i : Fin 5) := c (E i)
  let A := canonical_five_points m q e f
  have kernel (v : Fin 5 → ℤ) : (fun i => v (E.symm i)) ∈ planar_five_integral_kernel P ↔
        (∑ i,v i*(A i).1) = 0 ∧ (∑ i,v i*(A i).2) = 0 := by
    change ((∑ i,v (E.symm i)*(P i).1) = 0 ∧ (∑ i,v (E.symm i)*(P i).2) = 0) ↔ _
    rw [← E.sum_comp (fun i => v (E.symm i)*(P i).1),← E.sum_comp (fun i => v (E.symm i)*(P i).2)]
    simp only [E.symm_apply_apply,eq,A]
  have full := (kernel (fun i => (C i:ℤ))).mp (by simpa [C] using zero)
  have xcoord : (∑ i,(C i:ℤ)*(canonical_five_points m q 1 1 i).1) = 0 := by
    have hh := full.1
    rcases he with rfl|rfl <;> simp [A,canonical_five_points,Fin.sum_univ_succ] at hh ⊢ <;> nlinarith only [hh]
  have ycoord : (∑ i,(C i:ℤ)*(canonical_five_points m q 1 1 i).2) = 0 := by
    have hh := full.2
    rcases hf with rfl|rfl <;> simp [A,canonical_five_points,Fin.sum_univ_succ] at hh ⊢ <;> nlinarith only [hh]
  simp [canonical_five_points,Fin.sum_univ_succ] at xcoord ycoord
  change _ ∧ _ ∧ _
  constructor
  · change m*(C 0+C 1+C 2+C 3+C 4) = 2*m*(C 1+C 2)+C 3+q*C 4
    zify;nlinarith only [xcoord]
  constructor
  · change m*(C 0+C 1+C 2+C 3+C 4) = 2*m*(C 3+C 4)+C 1+q*C 2
    zify;nlinarith only [ycoord]
  intro d sub dk count
  let v : Fin 5 → ℤ := if d = 1 then ![1,m,0,m,0] else ![q,0,m,0,m]
  have nz : v 0 = (d:ℤ) := by rcases sub with rfl|rfl <;> simp [v] <;> split <;> simp_all
  have feasible : (fun i => v (E.symm i)) ∈ planar_five_integral_kernel P := by
    apply (kernel v).mpr
    by_cases d1 : d = 1 <;> constructor <;> simp [v,d1,A,canonical_five_points,Fin.sum_univ_succ] <;> ring
  have bounds (i) : 0 ≤ v (E.symm i) ∧ v (E.symm i) ≤ c i := by
    obtain ⟨h,rfl⟩ := E.surjective i
    rw [E.symm_apply_apply]
    change 0 ≤ v h ∧ v h ≤ C h
    change d ≤ C 0 at dk
    change (if d = 1 then m ≤ C 1 ∧ m ≤ C 3 else m ≤ C 2 ∧ m ≤ C 4) at count
    by_cases e : d = 1 <;> simp [e] at count <;> fin_cases h <;> simp [v,e] <;> omega
  have result := minimal _ feasible bounds
  rcases result with empty|full
  · have e := congrFun empty (E 0)
    simp only [E.symm_apply_apply,Pi.zero_apply,nz] at e
    rcases sub with rfl|rfl <;> simp_all
  · have vals (i) : v i = (C i:ℤ) := by simpa [C] using congrFun full (E i)
    change C 0+C 1+C 2+C 3+C 4 = d+2*m
    zify
    simp only [← vals]
    by_cases d1 : d = 1 <;> simp [v,d1] <;> omega

private theorem no_full_canonical_five_extremizer (m : ℕ) (hm : 2 ≤ m) (q : ℕ) (hq : q = nat_least_prime_not_dvd m)
    (P : Fin 5 → ℤ×ℤ) (inj : Function.Injective P) (c : Fin 5 → ℕ) (cp : ∀ i,0 < c i)
    (zero : (fun i => (c i:ℤ)) ∈ planar_five_integral_kernel P)
    (minimal : ∀ y ∈ planar_five_integral_kernel P,(∀ i,0 ≤ y i ∧ y i ≤ c i) → y = 0 ∨ y = (fun i => (c i:ℤ)))
    (len : ∑ i,c i = 4*m^2-q) (e f : ℤ) (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1)
    (all : ∀ i,corner_opposite_offset_family m q e f (P i)) : False := by
  classical
  obtain ⟨E,eq⟩ := canonical_five_reindex m q e f P inj all
  let k := c (E 0);let x := c (E 1);let y := c (E 2);let z := c (E 3);let t := c (E 4)
  let B := k+x+y+z+t
  have b : B = 4*m^2-q := by
    have sum := (E.sum_comp c).trans len
    simpa [B,k,x,y,z,t,Fin.sum_univ_succ,add_assoc] using sum
  have pos : 0 < k ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < t := ⟨cp _,cp _,cp _,cp _,cp _⟩
  have qs := nat_least_prime_not_dvd_spec_and_bounds m hm
  rw [←hq] at qs
  have qp := qs.1.two_le
  obtain ⟨xx,yy,short⟩ := canonical_five_weight_transport m q (by omega) e f he hf P c E eq zero minimal
  change m*B = 2*m*(x+y)+z+q*t at xx
  change m*B = 2*m*(z+t)+x+q*y at yy
  change ∀ d : ℕ,(d = 1 ∨ d = q) → d ≤ k → (if d = 1 then m ≤ x ∧ m ≤ z else m ≤ y ∧ m ≤ t) → B = d+2*m at short
  by_cases two : m = 2
  · subst m
    have qt : q ≤ 3 := hq ▸ Nat.sInf_le (s:={i:ℕ | i.Prime ∧ ¬i ∣ 2}) (show (3:ℕ).Prime ∧ ¬3 ∣ 2 by decide)
    have qne : q ≠ 2 := by rintro rfl;exact qs.2.1 (dvd_refl _)
    have q3 : q = 3 := by omega
    rw [q3] at b xx yy short
    norm_num at b
    have small := short 3 (Or.inr rfl) (by omega) (by simp;omega)
    omega
  have qm : q < m := hq ▸ least_nondividing_prime_lt_radius m (by omega)
  have cap : q ≤ 4*m^2 := by omega
  have eqB : B+q = 4*m^2 := by rw [b,Nat.sub_add_cancel cap]
  have cop : B.Coprime (q-1) := by rw [b,hq];exact prime_deficit_box_length_coprime_pred m hm
  have large : 8*m ≤ B := by nlinarith only [eqB,qm,Nat.mul_le_mul_left m (show 3 ≤ m by omega)]
  have corner : q ≤ k := by
    have mass : 2*m*k = x+q*y+z+q*t := by dsimp [B] at xx yy;nlinarith only [xx,yy]
    have lo : B ≤ (2*m+1)*k := by
      have my := Nat.mul_le_mul_right y (show 1 ≤ q by omega)
      have mt := Nat.mul_le_mul_right t (show 1 ≤ q by omega)
      dsimp [B];nlinarith only [mass,my,mt]
    by_contra! bad
    have hi := Nat.mul_le_mul_left (2*m+1) (show k+1 ≤ m by omega)
    nlinarith only [hi,lo,eqB,qm,sq_nonneg (m:ℤ)]
  rcases canonical_five_counts_at_box_maximum_have_short_diagonal m q B x y z t (by omega) qp qm.le eqB cop pos.2 xx yy with ones|qs'
  · have small := short 1 (Or.inl rfl) (by omega) (by simpa using ones)
    omega
  · have small := short q (Or.inr rfl) corner (by simpa [show q ≠ 1 by omega] using qs')
    omega

private theorem canonical_five_radius_two_parent (P : Fin 5 → ℤ×ℤ) (inj : Function.Injective P)
    (box : ∀ i,P i ∈ int_box_two 2) (c : Fin 5 → ℕ) (cp : ∀ i,0 < c i)
    (zero : (fun i => (c i:ℤ)) ∈ planar_five_integral_kernel P)
    (minimal : ∀ y ∈ planar_five_integral_kernel P,(∀ i,0 ≤ y i ∧ y i ≤ c i) → y = 0 ∨ y = (fun i => (c i:ℤ)))
    (r s : Fin 5) (rank : davenport_det (P r) (P s) ≠ 0)
    (len : ∑ i,c i = 4*2^2-nat_least_prime_not_dvd 2) :
    ∃ e f : ℤ,(e = 1 ∨ e = -1) ∧ (f = 1 ∨ f = -1) ∧ ∀ i,corner_opposite_offset_family 2 (nat_least_prime_not_dvd 2) e f (P i) := by
  classical
  let S := Finset.univ.image P
  have mem (p) : p ∈ S ↔ ∃ i,P i = p := by simp [S]
  have sz : S.card = 5 := by simp [S,Finset.card_image_of_injective _ inj]
  have no (p) (hp : p ∈ S) : -p ∉ S := by
    intro neg
    obtain ⟨i,hi⟩ := (mem p).mp hp
    obtain ⟨j,hj⟩ := (mem (-p)).mp neg
    by_cases same : i = j
    · subst j
      have nul : p = 0 := by
        have nn : p = -p := hi.symm.trans hj
        apply Prod.ext <;> first | have := congrArg Prod.fst nn;dsimp at this ⊢;omega | have := congrArg Prod.snd nn;dsimp at this ⊢;omega
      let y (k : Fin 5) : ℤ := if k = i then 1 else 0
      have ker : y ∈ planar_five_integral_kernel P := by constructor <;> simp [y,ite_mul,hi,nul]
      have ret := minimal y ker (fun k => by
        have pk : (1:ℤ) ≤ c k := by exact_mod_cast cp k
        have z : 0 ≤ y k ∧ y k ≤ 1 := by by_cases h : k=i <;> simp [y,h]
        exact ⟨z.1,z.2.trans pk⟩)
      rcases ret with bad|bad
      · have h := congrFun bad i;simp [y] at h
      · have h := congrArg (fun v : Fin 5 → ℤ => ∑ k,v k) bad
        simp [y,←Nat.cast_sum,len] at h
        have := (nat_least_prime_not_dvd_spec_and_bounds 2 (by decide)).2.2.1
        omega
    · let y (k : Fin 5) : ℤ := (if k = i then 1 else 0)+(if k = j then 1 else 0)
      have ker : y ∈ planar_five_integral_kernel P := by constructor <;> simp [y,add_mul,ite_mul,Finset.sum_add_distrib,hi,hj]
      have ret := minimal y ker (fun k => by
        have pk : (1:ℤ) ≤ c k := by exact_mod_cast cp k
        have z : 0 ≤ y k ∧ y k ≤ 1 := by
          by_cases h : k=i
          · have t : k≠j := fun e => same (h.symm.trans e)
            simp [y,h,t,same]
          · by_cases t : k=j <;> simp [y,h,t,Ne.symm same]
        exact ⟨z.1,z.2.trans pk⟩)
      rcases ret with bad|bad
      · have h := congrFun bad i;simp [y,same] at h
      · have h := congrArg (fun v : Fin 5 → ℤ => ∑ k,v k) bad
        simp [y,Finset.sum_add_distrib,←Nat.cast_sum,len] at h
        have := (nat_least_prime_not_dvd_spec_and_bounds 2 (by decide)).2.2.1
        omega
  have q3 : nat_least_prime_not_dvd 2 = 3 := by
    have ha := nat_least_prime_not_dvd_spec_and_bounds 2 (by decide)
    have up : nat_least_prime_not_dvd 2 ≤ 3 := Nat.sInf_le (s:={p:ℕ | p.Prime ∧ ¬p ∣ 2}) (show (3:ℕ).Prime ∧ ¬3 ∣ 2 by decide)
    have two := ha.1.two_le
    have ne : nat_least_prime_not_dvd 2 ≠ 2 := fun h => ha.2.1 (by rw [h])
    omega
  obtain ⟨e,f,he,hf,all⟩ := radius_two_five_maximal_triangles_share_corner_family S sz no
    (fun p hp => by obtain ⟨i,rfl⟩ := (mem p).mp hp;exact box i) (by
      intro p hp
      obtain ⟨j,rfl⟩ := (mem p).mp hp
      obtain ⟨a,b,i,J,_,_,_,_,ar⟩ := extremal_five_square_atom_point_on_maximal_triangle 2 (by decide)
        P inj box c cp zero minimal r s rank len j
      rw [q3] at ar
      norm_num at ar
      have within (i) : P i ∈ S := (mem _).mpr ⟨i,rfl⟩
      rcases J with eqj|eqj|eqj <;> subst j
      · exact ⟨P b,within b,P i,within i,by rw [ar];norm_num⟩
      · refine ⟨P i,within i,P a,within a,?_⟩
        rw [show ((P i).1-(P b).1)*((P a).2-(P b).2)-((P i).2-(P b).2)*((P a).1-(P b).1) = 13 by linear_combination ar];norm_num
      · refine ⟨P a,within a,P b,within b,?_⟩
        rw [show ((P a).1-(P i).1)*((P b).2-(P i).2)-((P a).2-(P i).2)*((P b).1-(P i).1) = 13 by linear_combination ar];norm_num)
  rw [q3];exact ⟨e,f,he,hf,fun i => all _ ((mem _).mpr ⟨i,rfl⟩)⟩

theorem davenport_box_five_support_strict_bound (m : ℕ) (hm : 2 ≤ m)
    (s : Multiset (ℤ×ℤ)) (minimal : multiset_is_minimal_zero_sum s)
    (box : ∀ v ∈ s,v ∈ int_box_two m) (support : s.toFinset.card = 5) :
    s.card < 4*m^2-nat_least_prime_not_dvd m := by
  classical
  by_contra! notlt
  have upper := davenport_box_five_support_upper_bound m hm s minimal box support
  have len := le_antisymm upper notlt
  by_cases line : ∀ u ∈ s,∀ v ∈ s,u.1*v.2-u.2*v.1 = 0
  · have h := davenport_box_rank_one_minimal_zero_sum_bound m (by omega) s minimal box line
    have q := (nat_least_prime_not_dvd_spec_and_bounds m hm).2.2.1
    have : 4*m ≤ 4*m^2 := by nlinarith
    omega
  push_neg at line
  obtain ⟨u,hu,v,hv,d⟩ := line
  let e : Fin 5 ≃ s.toFinset := (Finset.equivFinOfCardEq support).symm
  let P : Fin 5 → ℤ×ℤ := fun i => (e i).val
  let c : Fin 5 → ℕ := fun i => s.count (P i)
  have mem (i) : P i ∈ s := Multiset.mem_toFinset.mp (e i).property
  have orig : s = ∑ i,Multiset.replicate (c i) (P i) := by
    conv_lhs => rw [← Multiset.toFinset_sum_count_nsmul_eq s]
    rw [← Finset.sum_coe_sort]
    simpa only [Multiset.nsmul_singleton,c,P] using
      (e.sum_comp (fun p : s.toFinset => s.count p.val • ({p.val} : Multiset (ℤ×ℤ)))).symm
  obtain ⟨xx,yy,minimal'⟩ := planar_integer_counts_of_minimal_multiset P c s minimal orig
  let r := e.symm ⟨u,Multiset.mem_toFinset.mpr hu⟩
  let t := e.symm ⟨v,Multiset.mem_toFinset.mpr hv⟩
  have duv : davenport_det (P r) (P t) ≠ 0 := by simpa [P,r,t,davenport_det] using d
  have sz : ∑ i,c i = 4*m^2-nat_least_prime_not_dvd m := by simpa only [orig,Multiset.card_sum,Multiset.card_replicate] using len
  have cp (i) : 0 < c i := Multiset.count_pos.mpr (mem i)
  have inj : Function.Injective P := Subtype.val_injective.comp e.injective
  have mm := fun (y : Fin 5 → ℤ) (hy : y ∈ planar_five_integral_kernel P) (h : ∀ i,0 ≤ y i ∧ y i ≤ c i) =>
    minimal' y (fun i => (h i).1) (fun i => (h i).2) hy.1 hy.2
  have parent : ∃ e f : ℤ,(e = 1 ∨ e = -1) ∧ (f = 1 ∨ f = -1) ∧ ∀ i,corner_opposite_offset_family m (nat_least_prime_not_dvd m) e f (P i) := by
    by_cases eq : m = 2
    · subst m;exact canonical_five_radius_two_parent P inj (fun i => box _ (mem i)) c cp ⟨xx,yy⟩ mm r t duv sz
    · exact canonical_five_single_parent m (by omega) P inj (fun i => box _ (mem i)) c cp ⟨xx,yy⟩ mm r t duv sz
  obtain ⟨g,h,hg,hh,all⟩ := parent
  exact no_full_canonical_five_extremizer m (by omega) _ rfl P inj c cp ⟨xx,yy⟩ mm sz g h hg hh all
