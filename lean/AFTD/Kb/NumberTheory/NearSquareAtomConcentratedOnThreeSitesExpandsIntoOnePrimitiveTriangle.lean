import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.SquareAtomTwoSiteConcentrationThresholdIsSharp
import AFTD.Kb.NumberTheory.SquareAtomHeavyTriangleHasNoOutwardSide
import AFTD.Kb.NumberTheory.LengthOfASquareAtomWithFewOccurrencesOffALineThroughZero
import AFTD.Kb.NumberTheory.DavenportTriangleWeight
import AFTD.Kb.NumberTheory.SquareSwapRep
import AFTD.Kb.NumberTheory.DavenportTriangleWeightDvdThirdCoefficient
import AFTD.Kb.NumberTheory.PrimitiveTrianglePositiveLatticeRepresentatives
import AFTD.Kb.NumberTheory.IntegerSquareTriangleDeterminantBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.M

/-!
# near_square_atom_concentrated_on_three_sites_expands_into_one_primitive_triangle

Topic: elementary_number_theory   Node: b390912a0c42

Provenance: original. Related work: OP-197, arXiv:2610.16562, Theorem 1 and Conjecture 1. Concentration of minimal zero-sum sequences in the planar square.

Let m ≥ 3 be a natural number and let P₀,P₁,P₂ be distinct sites of the closed integer square [−m,m]², listed with nonnegative oriented doubled area. Take positive natural multiplicities Nᵢ of these three sites and also a finite indexed family Q of h further terms in the same square. The further terms can repeat, including repetitions of the three sites. Suppose h ≥ 2 and 128(h+1)² ≤ m. Assume the resulting multiset S is minimal zero-sum and has length at least 4m²−2m. Write Cᵢ = det(Pᵢ₊₁,Pᵢ₊₂) with subscripts read modulo three. Then all Cᵢ are strictly positive and their gcd is one. Moreover each Qⱼ can be written as a nonempty sum of the three sites with nonnegative integer coefficients wⱼᵢ such that for each site i the sum of its Nᵢ original copies and all its coefficients wⱼᵢ is exactly Cᵢ.
-/

open Multiset

open scoped BigOperators

set_option maxHeartbeats 2200000

set_option maxRecDepth 15000

namespace AftdHeavyTriangleArea

private def planar_three_block_value (P : Fin 3 → ℤ × ℤ) (u : Fin 3 → ℤ) : ℤ × ℤ :=
  (u 0 * (P 0).1 + u 1 * (P 1).1 + u 2 * (P 2).1,
   u 0 * (P 0).2 + u 1 * (P 1).2 + u 2 * (P 2).2)

private def planar_three_cofactor (P : Fin 3 → ℤ × ℤ) (i : Fin 3) : ℤ :=
  davenport_det (P (i+1)) (P (i+2))

private theorem few_cofactor_vanishes (P : Fin 3 → ℤ × ℤ) :
    planar_three_block_value P (planar_three_cofactor P) = 0 := by
  apply Prod.ext <;> dsimp [planar_three_block_value,planar_three_cofactor,davenport_det] <;> ring

private theorem few_cofactor_multiple (P : Fin 3 → ℤ × ℤ) (u : Fin 3 → ℤ)
    (hD : 0 < planar_three_cofactor P 2)
    (prim : davenport_triangle_weight (P 0) (P 1) (P 2) = 1)
    (eq : planar_three_block_value P u = 0) :
    ∃ n : ℤ, ∀ i, u i=n*planar_three_cofactor P i := by
  let a := P 0
  let b := P 1
  let c := P 2
  let D := davenport_det a b
  change 0 < D at hD
  have e1 : u 0*a.1+u 1*b.1+u 2*c.1=0 := congrArg Prod.fst eq
  have e2 : u 0*a.2+u 1*b.2+u 2*c.2=0 := congrArg Prod.snd eq
  have dv := davenport_triangle_weight_dvd_third_coefficient a b c (0,0) (u 0) (u 1) (u 2) e1.symm e2.symm
  have w0 : davenport_triangle_weight a b (0,0)=D.natAbs := by simp [davenport_triangle_weight,davenport_det,D]
  change davenport_triangle_weight a b c=1 at prim
  rw [w0,prim,mul_one] at dv
  have dc : (D.natAbs:ℤ) ∣ ((u 2).natAbs:ℤ) := by exact_mod_cast dv
  rw [Int.natCast_natAbs,Int.natCast_natAbs,abs_of_pos hD] at dc
  obtain ⟨n,hn⟩ := (dvd_abs D (u 2)).mp dc
  refine ⟨n,?_⟩
  intro i
  fin_cases i
  · change u 0=n*davenport_det b c
    apply mul_left_cancel₀ hD.ne'
    rw [hn] at e1 e2
    dsimp [D,davenport_det] at *
    linear_combination b.2*e1-b.1*e2
  · change u 1=n*davenport_det c a
    apply mul_left_cancel₀ hD.ne'
    rw [hn] at e1 e2
    dsimp [D,davenport_det] at *
    linear_combination a.1*e2-a.2*e1
  · change u 2=n*D
    rw [hn,mul_comm]

private theorem few_box {m : ℕ} (p : ℤ×ℤ) (inside : p∈int_box_two m) :
    -(m:ℤ)≤p.1 ∧ p.1≤ m ∧ -(m:ℤ)≤p.2 ∧ p.2≤ m := by
  simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at inside
  exact ⟨inside.1.1,inside.1.2,inside.2⟩

private theorem few_error {m : ℕ} (b c p : ℤ×ℤ) (bb : b∈int_box_two m)
    (bc : c∈int_box_two m) (bp : p∈int_box_two m) :
    |davenport_det p (b-c)|≤4*(m:ℤ)^2 := by
  have x:=few_box b bb;have y:=few_box c bc;have z:=few_box p bp
  have x1 : |p.1| ≤ (m:ℤ) := abs_le.mpr ⟨z.1,z.2.1⟩
  have x2 : |p.2| ≤ (m:ℤ) := abs_le.mpr z.2.2
  have y1 : |b.1-c.1| ≤ 2*(m:ℤ) := abs_le.mpr (by constructor <;> omega)
  have y2 : |b.2-c.2| ≤ 2*(m:ℤ) := abs_le.mpr (by constructor <;> omega)
  have r:=mul_le_mul x1 y2 (abs_nonneg _) (by positivity)
  have s:=mul_le_mul x2 y1 (abs_nonneg _) (by positivity)
  have t:=abs_sub (p.1*(b.2-c.2)) (p.2*(b.1-c.1));rw [abs_mul,abs_mul] at t
  change |p.1*(b.2-c.2)-p.2*(b.1-c.1)|≤_
  nlinarith only [r,s,t]

private theorem few_weight (a b c p : ℤ×ℤ) (u v k W : ℤ)
    (area : davenport_det a b+davenport_det b c+davenport_det c a=W)
    (rep : square_swap_rep a b c p u v k) :
    W*u=davenport_det b c*(u+v+k)+davenport_det p (b-c) := by
  obtain ⟨x,y⟩:=rep
  dsimp [davenport_det] at area ⊢
  linear_combination -u*area+(c.2-b.2)*x+(b.1-c.1)*y

private theorem few_aff (b c p : ℤ×ℤ) :
    davenport_det (b-p) (c-p)=davenport_det b c+p.1*(b.2-c.2)-p.2*(b.1-c.1) := by
  dsimp [davenport_det];ring

private theorem few_reserve {ι : Type*} [Fintype ι] (m : ℕ) (a b c : ℤ×ℤ) (Q : ι → ℤ×ℤ)
    (bb : b∈int_box_two m) (bc : c∈int_box_two m) (box : ∀ j,Q j∈int_box_two m)
    (A B C W : ℤ) (area : davenport_det a b+davenport_det b c+davenport_det c a=W)
    (x : A*a.1+B*b.1+C*c.1+∑ j,(Q j).1=0) (y : A*a.2+B*b.2+C*c.2+∑ j,(Q j).2=0) :
    (A+B+C+Fintype.card ι)*davenport_det b c≤W*A+Fintype.card ι*(4*(m:ℤ)^2) := by
  have each (j) : davenport_det (b-Q j) (c-Q j)≤4*(m:ℤ)^2 :=
    (le_abs_self _).trans (integer_square_triangle_determinant_bound m (by positivity) (Q j) b c
      (few_box _ (box j)) (few_box _ bb) (few_box _ bc))
  have agg:=Finset.sum_le_sum (s:=Finset.univ) (fun j _ => each j)
  simp only [few_aff,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at agg
  dsimp [davenport_det] at agg area ⊢
  linear_combination agg+A*area-(b.2-c.2)*x+(b.1-c.1)*y

private theorem heavy_reverse_reserve {ι : Type*} [Fintype ι] (m : ℕ) (a b c : ℤ×ℤ) (Q : ι → ℤ×ℤ)
    (bb : b∈int_box_two m) (bc : c∈int_box_two m) (box : ∀ j,Q j∈int_box_two m)
    (A B C W : ℤ) (area : davenport_det a b+davenport_det b c+davenport_det c a=W)
    (x : A*a.1+B*b.1+C*c.1+∑ j,(Q j).1=0) (y : A*a.2+B*b.2+C*c.2+∑ j,(Q j).2=0) :
    W*A≤(A+B+C+Fintype.card ι)*davenport_det b c+Fintype.card ι*(4*(m:ℤ)^2) := by
  have each (j) : -davenport_det (b-Q j) (c-Q j)≤4*(m:ℤ)^2 :=
    (neg_le_abs _).trans (integer_square_triangle_determinant_bound m (by positivity) (Q j) b c
      (few_box _ (box j)) (few_box _ bb) (few_box _ bc))
  have agg:=Finset.sum_le_sum (s:=Finset.univ) (fun j _ => each j)
  simp only [Finset.sum_neg_distrib,few_aff,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at agg
  dsimp [davenport_det] at agg area ⊢
  linear_combination agg-A*area+(b.2-c.2)*x-(b.1-c.1)*y

private theorem heavy_lift (P : Fin 3 → ℤ×ℤ) (p : ℤ×ℤ) (C : Fin 3 → ℤ)
    (pos : ∀ i,0<C i) (co : C=planar_three_cofactor P)
    (prim : davenport_triangle_weight (P 0) (P 1) (P 2)=1) :
    ∃ u v k : ℤ,(∀ i, (![u,v,k] : Fin 3 → ℤ) i≤C i) ∧
      (∃ i,0<(![u,v,k] : Fin 3 → ℤ) i) ∧ square_swap_rep (P 0) (P 1) (P 2) p u v k := by
  classical
  obtain ⟨a,b,c,_,_,hx,hy⟩:=primitive_triangle_positive_lattice_representatives (P 0) (P 1) (P 2) p
    (by change 0<planar_three_cofactor P 2;rw [←co];exact pos 2) prim
  let V : Fin 3 → ℤ:=![a,b,c]
  let h (i) := (V i-1)/C i
  let j:=max (h 0) (max (h 1) (h 2))
  have le (i) : h i≤j := by
    fin_cases i
    · exact le_max_left .. 
    · exact (le_max_left ..).trans (le_max_right ..)
    · exact (le_max_right ..).trans (le_max_right ..)
  obtain ⟨l,hl⟩ : ∃ l,j=h l := by
    by_cases e : max (h 1) (h 2)≤h 0
    · exact ⟨0,max_eq_left e⟩
    · by_cases v : h 2≤h 1
      · exact ⟨1,(max_eq_right (by omega)).trans (max_eq_left v)⟩
      · exact ⟨2,(max_eq_right (by omega)).trans (max_eq_right (by omega))⟩
  let F (i) := V i-j*C i
  have cap (i) : F i≤C i := by
    have e:=Int.emod_add_mul_ediv (V i-1) (C i)
    have r:=Int.emod_lt_of_pos (V i-1) (pos i)
    have g:=mul_le_mul_of_nonneg_left (le i) (pos i).le
    dsimp [h] at g;dsimp [F];nlinarith only [e,r,g]
  have alive : 0<F l := by
    have e:=Int.emod_add_mul_ediv (V l-1) (C l)
    have q:=Int.emod_nonneg (V l-1) (pos l).ne'
    dsimp [F];rw [hl];dsimp [h];nlinarith only [e,q]
  have same : (![F 0,F 1,F 2]:Fin 3 → ℤ)=F := by funext i;fin_cases i <;> rfl
  have z:=few_cofactor_vanishes P
  have zx:=congrArg Prod.fst z;have zy:=congrArg Prod.snd z
  change planar_three_block_value P (planar_three_cofactor P)=0 at z
  rw [←co] at zx zy
  dsimp [planar_three_block_value] at zx zy
  refine ⟨F 0,F 1,F 2,by rw [same];exact cap,⟨l,by rw [same];exact alive⟩,?_,?_⟩
  · dsimp [F,V];linear_combination hx+j*zx
  · dsimp [F,V];linear_combination hy+j*zy


end AftdHeavyTriangleArea

namespace AftdHeavyTriangleArea
private theorem positive_heavy_triangle_has_primitive_large_area
    (m h W L g : ℤ) (C N : Fin 3 → ℤ)
    (hp : 1 ≤ h) (size : 128*(h+1)^2 ≤ m)
    (gp : 1 ≤ g) (wp : 0< W) (cap : W ≤ 4*m^2)
    (lo : 4*m^2-2*m ≤ L)
    (pos : ∀ i,0≤ C i) (heavy : ∀ i,m-h ≤ N i)
    (short : ∃ i,g*N i< C i)
    (reserve : ∀ i,L*C i ≤ W*N i+h*(4*m^2))
    (reverse : ∀ i,W*N i ≤ L*C i+h*(4*m^2)) :
    g=1 ∧ L≤4*m^2+8*h*m ∧ 4*m^2-(8*h+2)*m ≤ W ∧ ∀ i,m ≤ 2*C i := by
  let M:=4*m^2
  have mh : 64*(h+1) ≤ m := by nlinarith only [size,sq_nonneg h,hp]
  have mp : 0< m := by omega
  obtain ⟨i,miss⟩:=short
  have ni:=heavy i
  have non:=mul_nonneg (show 0 ≤ g-1 by omega) (show 0 ≤ N i by omega)
  have c : m ≤ 2*C i := by nlinarith only [miss,non,ni,mh,hp]
  have e:=reserve i
  have gap (n : ℤ) (np : 1 ≤ n) (nmiss : n*N i< C i) : n*(L-8*h*m) ≤ W := by
    by_contra! no
    have pr:=mul_le_mul_of_nonneg_left (show W+1 ≤ n*(L-8*h*m) by omega) (show 0 ≤ C i by have a:=pos i;omega)
    have a:=mul_le_mul_of_nonneg_left (show n*N i+1 ≤ C i by omega) wp.le
    have b:=mul_le_mul_of_nonneg_left e (show 0 ≤ n by omega)
    have aux:=mul_le_mul_of_nonneg_left c (show 0 ≤ 4*n*h*m by positivity)
    nlinarith only [pr,a,b,aux,wp,pos i]
  have g1 : g=1 := by
    by_contra! bad
    have q:=gap g gp miss
    have f:=mul_nonneg (show 0 ≤ m-32*h-8 by omega) mp.le
    have u : 0 ≤ L-8*h*m := by nlinarith only [lo,f,mp]
    have t:=mul_le_mul_of_nonneg_right (show 2 ≤ g by omega) u
    nlinarith only [t,q,lo,cap,f,mp]
  subst g
  have lower:=gap 1 (by omega) (by simpa using miss)
  have Wlow : M-(8*h+2)*m ≤ W := by dsimp [M];nlinarith only [lower,lo,mp]
  have hu : L≤4*m^2+8*h*m := by linarith only [lower,cap]
  have hi : L≤5*m^2 := by
    nlinarith only [hu,mul_nonneg mp.le (show 0≤ m-8*h by omega)]
  refine ⟨rfl,hu,Wlow,?_⟩
  intro j
  by_contra! small
  have r:=reverse j
  have a:=mul_le_mul_of_nonneg_left (heavy j) wp.le
  have b:=mul_le_mul_of_nonneg_right hi (pos j)
  have c:=mul_le_mul_of_nonneg_left (show 2*C j+1 ≤ m by omega) (show 0 ≤ 5*m^2 by positivity)
  have d:=mul_le_mul_of_nonneg_right Wlow (show 0 ≤ m-h by omega)
  have v:=mul_nonneg (show 0 ≤ m-32*h-8 by omega) (sq_nonneg m)
  have z:=mul_nonneg (show 0 ≤ h by omega) (show 0 ≤ (8*h+2)*m by positivity)
  dsimp [M] at *
  nlinarith only [r,a,b,c,d,v,z,mp]

private theorem lifts_of_few_outsiders_force_area_above_near_threshold
    {ι : Type*} [Fintype ι] (m W L : ℤ) (C : Fin 3 → ℤ) (r : ι → ℤ)
    (hp : 1 ≤ (Fintype.card ι:ℤ)) (size : 128*((Fintype.card ι:ℤ)+1)^2 ≤ m)
    (area : 4*m^2-(8*(Fintype.card ι:ℤ)+2)*m ≤ W) (cap : W ≤ 4*m^2)
    (lo : 4*m^2-2*m ≤ L) (hi : L ≤ 4*m^2+8*(Fintype.card ι:ℤ)*m)
    (heavy : ∀ i,m ≤ 2*C i)
    (lower : ∀ k,∃ i,W-4*m^2 ≤ C i*r k)
    (upper : ∀ k,∃ i,C i*(r k-(W-L)) ≤ ((Fintype.card ι:ℤ)+1)*(4*m^2)-W)
    (dvd : W ∣ L-(Fintype.card ι:ℤ)+∑ k,r k) :
    16*m^2-9*m < 4*W ∧ W=L-(Fintype.card ι:ℤ)+∑ k,r k := by
  let h : ℤ:=Fintype.card ι
  change 1 ≤ h at hp
  change 128*(h+1)^2 ≤ m at size
  change 4*m^2-(8*h+2)*m ≤ W at area
  have strong : 64*h^2+48*h+12 ≤ m := by nlinarith only [size,sq_nonneg h,hp]
  have wide : 32*h+12 ≤ m := by nlinarith only [strong,sq_nonneg h,hp]
  have mp : 0< m := by omega
  have wp : 0< W := by
    have e:=mul_nonneg mp.le (show 0 ≤ m-8*h-2 by omega)
    nlinarith only [area,e,sq_pos_of_pos mp]
  have eachLo (k) : -(16*h+4) ≤ r k := by
    by_contra! no
    obtain ⟨i,z⟩:=lower k
    have v:=mul_le_mul_of_nonpos_right (heavy i) (show r k ≤ 0 by omega)
    have e:=mul_lt_mul_of_pos_left no mp
    nlinarith only [area,z,e,v]
  have eachHi (k) : r k ≤ (8*h+10)*m := by
    by_contra! no
    obtain ⟨i,z⟩:=upper k
    change C i*(r k-(W-L)) ≤ (h+1)*(4*m^2)-W at z
    have t:=mul_nonneg (show 0 ≤ 8*h+8 by omega) mp.le
    have pos : 0 ≤ r k-(W-L) := by nlinarith only [no,lo,cap,t,mp]
    have a:=mul_le_mul_of_nonneg_right (heavy i) pos
    have b:=mul_lt_mul_of_pos_left no mp
    have e:=mul_le_mul_of_nonneg_right (show W-L ≤ 2*m by nlinarith only [lo,cap,mp]) mp.le
    nlinarith only [a,b,e,z,wp]
  have low:=Finset.sum_le_sum (s:=Finset.univ) (fun k _ => eachLo k)
  have high:=Finset.sum_le_sum (s:=Finset.univ) (fun k _ => eachHi k)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at low high
  change h* -(16*h+4) ≤ ∑ k,r k at low
  change (∑ k,r k) ≤ h*((8*h+10)*m) at high
  let R:=L-h+∑ k,r k
  have first : 16*m^2-9*m< 4*R := by dsimp [R];nlinarith only [low,lo,strong,sq_nonneg h,hp]
  have second : R< 2*W := by
    have a:=mul_nonneg (show 0 ≤ m-(8*h^2+34*h+4) by nlinarith only [strong,sq_nonneg h,hp]) mp.le
    dsimp [R];nlinarith only [area,hi,high,a,sq_pos_of_pos mp,hp]
  obtain ⟨k,ke⟩:=dvd
  change R=W*k at ke
  have rp : 0< R := by
    have e:=mul_nonneg mp.le (show 0 ≤ m-1 by omega)
    nlinarith only [first,e,mp]
  have kpos : 0< k := by
    by_contra! bad
    have e:=mul_nonpos_of_nonneg_of_nonpos wp.le bad;omega
  have klt : k< 2 := by
    by_contra! bad
    have e:=mul_le_mul_of_nonneg_left bad wp.le
    nlinarith only [e,ke,second]
  have eq : k=1 := by omega
  rw [eq,mul_one] at ke
  exact ⟨ke ▸ first,ke.symm⟩


end AftdHeavyTriangleArea

namespace AftdHeavyTriangleArea
private theorem proper_positive_triangle_in_a_planar_atom_has_a_deficient_cofactor
    (P : Fin 3 → ℤ×ℤ) (N : Fin 3 → ℤ) (pos : ∀ i,0≤planar_three_cofactor P i) (wide : 0<planar_three_cofactor P 0+planar_three_cofactor P 1+planar_three_cofactor P 2)
    (pure : ∀ u : Fin 3 → ℤ,(∀ i,0≤u i ∧ u i≤N i) → planar_three_block_value P u=0 → u=0) :
    ∃ i,(davenport_triangle_weight (P 0) (P 1) (P 2):ℤ)*N i<planar_three_cofactor P i := by
  let C:=planar_three_cofactor P
  let g:=davenport_triangle_weight (P 0) (P 1) (P 2)
  have gp : 0<g := by
    change 0 < C 0+C 1+C 2 at wide
    change 0 < ((C 0).natAbs.gcd (C 1).natAbs).gcd (C 2).natAbs
    by_contra! h
    have z:=Nat.eq_zero_of_le_zero h
    simp [Nat.gcd_eq_zero_iff] at z
    omega
  have gpZ : 0<(g:ℤ) := by exact_mod_cast gp
  have dn (i) : g∣(C i).natAbs := by
    have h:=Nat.gcd_dvd_left ((C 0).natAbs.gcd (C 1).natAbs) (C 2).natAbs
    fin_cases i
    · exact h.trans (Nat.gcd_dvd_left ..)
    · exact h.trans (Nat.gcd_dvd_right ..)
    · exact Nat.gcd_dvd_right .. 
  have dv (i) : (g:ℤ)∣C i := by
    have z : (g:ℤ) ∣ (((C i).natAbs:ℕ):ℤ) := by exact_mod_cast dn i
    rwa [Int.natCast_natAbs,abs_of_nonneg (pos i)] at z
  choose u hu using dv
  have up (i) : 0≤u i := by
    have e:=hu i;have p:=pos i
    change 0≤C i at p
    rw [e] at p;exact (mul_nonneg_iff_of_pos_left gpZ).mp p
  by_contra! full
  have fit (i) : 0≤u i ∧ u i≤N i := by
    refine ⟨up i,?_⟩
    apply (mul_le_mul_iff_right₀ gpZ).mp
    rw [←hu];exact full i
  have zero : planar_three_block_value P C=0 := by
    apply Prod.ext <;> dsimp [C,planar_three_block_value,planar_three_cofactor,davenport_det] <;> ring
  have z : planar_three_block_value P u=0 := by
    have x:=congrArg Prod.fst zero;have y:=congrArg Prod.snd zero
    change C 0*(P 0).1+C 1*(P 1).1+C 2*(P 2).1=0 at x
    change C 0*(P 0).2+C 1*(P 1).2+C 2*(P 2).2=0 at y
    rw [hu 0,hu 1,hu 2] at x y
    apply Prod.ext
    · change u 0*(P 0).1+u 1*(P 1).1+u 2*(P 2).1=0
      apply mul_left_cancel₀ gpZ.ne';linear_combination x
    · change u 0*(P 0).2+u 1*(P 1).2+u 2*(P 2).2=0
      apply mul_left_cancel₀ gpZ.ne';linear_combination y
  have all:=pure u fit z
  change 0 < C 0+C 1+C 2 at wide
  simp [hu,all] at wide


end AftdHeavyTriangleArea

namespace AftdHeavyTriangleArea
private def ha_sequence {ι : Type*} (P : Fin 3 → ℤ×ℤ) (N : Fin 3 → ℕ) (Q : ι → ℤ×ℤ) (Z : Finset ι) :=
  replicate (N 0) (P 0)+replicate (N 1) (P 1)+replicate (N 2) (P 2)+Z.val.map Q

private theorem ha_card {ι : Type*} (P : Fin 3 → ℤ×ℤ) (N : Fin 3 → ℕ) (Q : ι → ℤ×ℤ) (Z : Finset ι) :
    (ha_sequence P N Q Z).card=N 0+N 1+N 2+Z.card := by simp [ha_sequence]

private theorem ha_coords {ι : Type*} (P : Fin 3 → ℤ×ℤ) (N : Fin 3 → ℕ) (Q : ι → ℤ×ℤ) (Z : Finset ι) :
    (ha_sequence P N Q Z).sum=((planar_three_block_value P (fun i => (N i:ℤ))).1+∑ j∈Z,(Q j).1,
      (planar_three_block_value P (fun i => (N i:ℤ))).2+∑ j∈Z,(Q j).2) := by
  have x : (Z.val.map Q).sum.1=∑ j∈Z,(Q j).1 := map_sum (AddMonoidHom.fst ℤ ℤ) Q Z
  have y : (Z.val.map Q).sum.2=∑ j∈Z,(Q j).2 := map_sum (AddMonoidHom.snd ℤ ℤ) Q Z
  simp only [ha_sequence,sum_add,sum_replicate]
  apply Prod.ext <;> simp [planar_three_block_value,nsmul_eq_mul] <;> first | exact x | exact y

private theorem ha_min {ι : Type*} [Fintype ι] (P : Fin 3 → ℤ×ℤ) (N : Fin 3 → ℕ) (Q : ι → ℤ×ℤ)
    (amin : multiset_is_minimal_zero_sum (ha_sequence P N Q Finset.univ))
    (y : Fin 3 → ℤ) (Z : Finset ι) (bounds : ∀ i,0≤y i ∧ y i≤N i)
    (sx : (planar_three_block_value P y).1+(∑ j∈Z,(Q j).1)=0)
    (sy : (planar_three_block_value P y).2+(∑ j∈Z,(Q j).2)=0) :
    (y=0 ∧ Z=∅) ∨ (y=(fun i => (N i:ℤ)) ∧ Z=Finset.univ) := by
  classical
  let n (i) := (y i).toNat
  have back (i) : (n i:ℤ)=y i:=Int.toNat_of_nonneg (bounds i).1
  have nn (i) : n i≤N i := by have b:=bounds i;have z:=back i;omega
  have sub : ha_sequence P n Q Z≤ha_sequence P N Q Finset.univ := by
    dsimp only [ha_sequence];apply add_le_add
    · exact add_le_add (add_le_add ((replicate_le_replicate _).mpr (nn 0)) ((replicate_le_replicate _).mpr (nn 1))) ((replicate_le_replicate _).mpr (nn 2))
    · exact map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ Z))
  have bal : (ha_sequence P n Q Z).sum=0 := by rw [ha_coords,funext back];exact Prod.ext sx sy
  have h0:=nn 0;have h1:=nn 1;have h2:=nn 2
  by_cases empty : ha_sequence P n Q Z=0
  · have c:=congrArg card empty;rw [ha_card,card_zero] at c
    refine Or.inl ⟨?_,Finset.card_eq_zero.mp (by omega)⟩
    funext i
    have v0:=back 0; have v1:=back 1; have v2:=back 2
    fin_cases i <;> first | change y 0=0 | change y 1=0 | change y 2=0
    all_goals omega
  · have c:=congrArg card (amin.2.2 _ sub empty bal)
    rw [ha_card,ha_card] at c
    have less : Z.card≤(Finset.univ : Finset ι).card:=Finset.card_le_card (Finset.subset_univ _)
    refine Or.inr ⟨?_,Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by omega)⟩
    funext i
    have v0:=back 0; have v1:=back 1; have v2:=back 2
    fin_cases i <;> first | change y 0=(N 0:ℤ) | change y 1=(N 1:ℤ) | change y 2=(N 2:ℤ)
    all_goals omega

private theorem near_square_atom_has_at_least_radius_occurrences_outside_any_two_support_sites
    (m : ℕ) (hm : 2≤ m) (S : Multiset (ℤ×ℤ)) (box : ∀ p∈S,p∈int_box_two m)
    (atom : multiset_is_minimal_zero_sum S) (near : 4*(m:ℤ)^2-2*m≤S.card)
    (a b : ℤ×ℤ) (av : a∈S) (bv : b∈S) (ne : a≠b) :
    m ≤ (S.filter (fun p => p≠a ∧ p≠b)).card := by
  by_contra! low
  have b:=(square_atom_two_site_concentration_threshold_is_sharp m hm).1 S box atom a av b bv ne low
  have ml : 2*m+1 ≤ 4*m^2 := by nlinarith [Nat.mul_le_mul_right m hm]
  have h : (S.card:ℤ)≤((4*m^2-2*m-1:ℕ):ℤ) := by exact_mod_cast b
  rw [Nat.cast_sub (by omega : 1≤4*m^2-2*m),Nat.cast_sub (by omega : 2*m≤4*m^2)] at h
  push_cast at h
  omega


end AftdHeavyTriangleArea

namespace AftdHeavyTriangleArea
private theorem grid_det {m : ℕ} {b c p : ℤ×ℤ}
    (bb : b∈int_box_two m) (bc : c∈int_box_two m) (bp : p∈int_box_two m)
    (mp : 2≤ m) (big : 4*(m:ℤ)^2-2*m < |davenport_det p (b-c)|) :
    m ∣ davenport_triangle_weight b c p := by
  have bx:=few_box b bb
  have cx:=few_box c bc
  have px:=few_box p bp
  have mx : 0<(m:ℤ) := by omega
  have x : |b.1-c.1|≤2*(m:ℤ) := abs_le.mpr (by omega)
  have y : |b.2-c.2|≤2*(m:ℤ) := abs_le.mpr (by omega)
  have u : |p.1|≤(m:ℤ) := abs_le.mpr (by omega)
  have v : |p.2|≤(m:ℤ) := abs_le.mpr (by omega)
  have t:=abs_sub (p.1*(b.2-c.2)) (p.2*(b.1-c.1))
  rw [abs_mul,abs_mul] at t
  change 4*(m:ℤ)^2-2*m < |p.1*(b.2-c.2)-p.2*(b.1-c.1)| at big
  have z:=big.trans_le t
  have q : 2*(m:ℤ) ≤ |p.1|+|p.2| := by
    by_contra! h
    linarith only [z,mul_le_mul_of_nonneg_left y (abs_nonneg p.1),
      mul_le_mul_of_nonneg_left x (abs_nonneg p.2),
      mul_le_mul_of_nonneg_left (show |p.1|+|p.2|≤2*(m:ℤ)-1 by omega) mx.le]
  have s : 4*(m:ℤ)-1 ≤ |b.1-c.1|+|b.2-c.2| := by
    by_contra! h
    linarith only [z,mul_le_mul_of_nonneg_right u (abs_nonneg (b.2-c.2)),
      mul_le_mul_of_nonneg_right v (abs_nonneg (b.1-c.1)),
      mul_le_mul_of_nonneg_left (show |b.1-c.1|+|b.2-c.2|≤4*(m:ℤ)-2 by omega) mx.le]
  have fact (a : ℤ) (e : |a|=(m:ℤ)) : (m:ℤ) ∣ a := (dvd_abs _ _).mp (e ▸ dvd_refl _)
  have one : (m:ℤ)∣p.1:=fact _ (by omega)
  have two : (m:ℤ)∣p.2:=fact _ (by omega)
  have axis : ((m:ℤ)∣b.1 ∧ (m:ℤ)∣c.1) ∨ ((m:ℤ)∣b.2 ∧ (m:ℤ)∣c.2) := by
    rcases (show |b.1-c.1|=2*(m:ℤ) ∨ |b.2-c.2|=2*(m:ℤ) by omega) with h|h
    · have f:=abs_sub b.1 c.1
      have k:=abs_le.mpr (show -(m:ℤ)≤b.1 ∧ b.1≤(m:ℤ) by omega)
      have l:=abs_le.mpr (show -(m:ℤ)≤c.1 ∧ c.1≤(m:ℤ) by omega)
      exact Or.inl ⟨fact _ (by omega),fact _ (by omega)⟩
    · have f:=abs_sub b.2 c.2
      have k:=abs_le.mpr bx.2.2
      have l:=abs_le.mpr cx.2.2
      exact Or.inr ⟨fact _ (by omega),fact _ (by omega)⟩
  have cast (z : ℤ) (h : (m:ℤ) ∣ z) : m ∣ z.natAbs := by
    have a : (m:ℤ) ∣ (z.natAbs:ℤ) := by rw [Int.natCast_natAbs];exact (dvd_abs _ _).mpr h
    exact_mod_cast a
  apply Nat.dvd_gcd
  · exact Nat.dvd_gcd (cast _ (dvd_sub (dvd_mul_of_dvd_right two _) (dvd_mul_of_dvd_right one _)))
      (cast _ (dvd_sub (dvd_mul_of_dvd_left one _) (dvd_mul_of_dvd_left two _)))
  · apply cast
    rcases axis with ⟨r,t⟩|⟨r,t⟩
    · exact dvd_sub (dvd_mul_of_dvd_left r _) (dvd_mul_of_dvd_right t _)
    · exact dvd_sub (dvd_mul_of_dvd_right t _) (dvd_mul_of_dvd_left r _)

private theorem good_sign {m : ℕ} {a b c p : ℤ×ℤ} {W u v k : ℤ}
    (bb : b∈int_box_two m) (bc : c∈int_box_two m) (bp : p∈int_box_two m)
    (mp : 2≤ m) (area : davenport_det a b+davenport_det b c+davenport_det c a=W)
    (wide : 16*(m:ℤ)^2-9*m < 4*W) (heavy : (m:ℤ) ≤ 2*davenport_det b c)
    (prim : davenport_triangle_weight a b c=1)
    (rep : square_swap_rep a b c p u v k) :
    (0<u → 0≤u+v+k) ∧ (0<u+v+k → 0≤u) := by
  have mx : 2≤(m:ℤ):=by omega
  have half : 2*(m:ℤ)^2<W := by nlinarith only [wide,mx]
  have wp : 0<W:=by nlinarith only [half,sq_nonneg (m:ℤ)]
  have eq:=few_weight a b c p u v k W area rep
  have err:=abs_le.mp (few_error b c p bb bc bp)
  have div (large : 4*(m:ℤ)^2-2*m < |davenport_det p (b-c)|) : m ∣ u.natAbs := by
    have cyc : davenport_triangle_weight b c a=1 := by
      unfold davenport_triangle_weight at prim ⊢
      rwa [Nat.gcd_assoc,Nat.gcd_comm] at prim
    have w:=davenport_triangle_weight_dvd_third_coefficient b c a p v k u
      (by linear_combination rep.1) (by linear_combination rep.2)
    rw [cyc,mul_one] at w
    exact (grid_det bb bc bp mp large).trans w
  constructor
  · intro pos
    by_contra! bad
    have neg:=mul_nonpos_of_nonneg_of_nonpos (show 0≤davenport_det b c by omega) bad.le
    have e : u=1 := by
      by_contra! h
      linarith only [err.2,neg,eq,half,mul_le_mul_of_nonneg_left (show 2≤u by omega) wp.le]
    have dvd:=div (by
      linarith only [eq,wide,heavy,mx,le_abs_self (davenport_det p (b-c)),
        mul_le_mul_of_nonneg_left (show u+v+k≤ -1 by omega) (show 0≤davenport_det b c by omega),
        mul_le_mul_of_nonneg_left (show 1≤u from pos) wp.le])
    rw [e,Int.natAbs_one] at dvd
    have:=Nat.le_of_dvd (by decide : 0<(1:ℕ)) dvd;omega
  · intro pos
    by_contra! bad
    have good:=mul_nonneg (show 0≤davenport_det b c by omega) pos.le
    have e : u= -1 := by
      by_contra! h
      linarith only [err.1,good,eq,half,mul_le_mul_of_nonneg_left (show u≤ -2 by omega) wp.le]
    have dvd:=div (by
      linarith only [eq,wide,heavy,mx,neg_le_abs (davenport_det p (b-c)),
        mul_le_mul_of_nonneg_left (show 1≤u+v+k from pos) (show 0≤davenport_det b c by omega),
        mul_le_mul_of_nonneg_left (show u≤ -1 by omega) wp.le])
    rw [e,Int.natAbs_neg,Int.natAbs_one] at dvd
    have:=Nat.le_of_dvd (by decide : 0<(1:ℕ)) dvd;omega
end AftdHeavyTriangleArea

namespace AftdHeavyTriangleArea
private theorem short_pair {m : ℤ} {a b : ℤ×ℤ}
    (mp : 0≤ m) (aa : |a.1|≤ m ∧ |a.2|≤ m) (bb : |b.1|≤ m ∧ |b.2|≤ m)
    (p : |a.1-b.1|≤ m ∧ |a.2-b.2|≤ m) : |davenport_det a b|≤ m^2 := by
  have aux (x y : ℤ) (hx : |x|≤ m) (hy : |y|≤ m) : |x*y|≤ m^2 := by
    rw [abs_mul,pow_two];exact mul_le_mul hx hy (abs_nonneg _) mp
  have l:=aux _ _ aa.1 bb.2
  have r:=aux _ _ aa.2 bb.1
  have basic (x y : ℤ) (dif : |x-y|≤ m) (op : x*y≤0) : |x|+|y|≤ m := by
    rcases mul_nonpos_iff.mp op with ⟨u,v⟩|⟨u,v⟩
    · rw [abs_of_nonneg u,abs_of_nonpos v];linarith only [(abs_le.mp dif).2]
    · rw [abs_of_nonpos u,abs_of_nonneg v];linarith only [(abs_le.mp dif).1]
  unfold davenport_det
  have t:=abs_sub (a.1*b.2) (a.2*b.1)
  rw [abs_mul,abs_mul] at t
  by_cases x : a.1*b.1≤0
  · linarith only [t,mul_le_mul_of_nonneg_right (basic _ _ p.1 x) mp,
      mul_le_mul_of_nonneg_left bb.2 (abs_nonneg a.1),mul_le_mul_of_nonneg_right aa.2 (abs_nonneg b.1)]
  by_cases y : a.2*b.2≤0
  · linarith only [t,mul_le_mul_of_nonneg_right (basic _ _ p.2 y) mp,
      mul_le_mul_of_nonneg_left bb.1 (abs_nonneg a.2),mul_le_mul_of_nonneg_right aa.1 (abs_nonneg b.2)]
  have z : 0<(a.1*b.2)*(a.2*b.1) := by
    nlinarith only [mul_pos (lt_of_not_ge x) (lt_of_not_ge y)]
  rw [abs_le] at l r ⊢
  rcases mul_pos_iff.mp z with ⟨u,v⟩|⟨u,v⟩ <;> omega

private theorem zero_mass {m : ℕ} {a b c p : ℤ×ℤ} {W u v k : ℤ}
    (ba : a∈int_box_two m) (bb : b∈int_box_two m) (bc : c∈int_box_two m) (bp : p∈int_box_two m)
    (area : davenport_det a b+davenport_det b c+davenport_det c a=W)
    (wide : 3*(m:ℤ)^2<W) (rep : square_swap_rep a b c p u v k)
    (alive : 0<u ∨ 0<v ∨ 0<k) (mass : u+v+k=0) : False := by
  have m0 : 0≤(m:ℤ):=by positivity
  have box (z : ℤ×ℤ) (h : z∈int_box_two m) : |z.1|≤(m:ℤ) ∧ |z.2|≤(m:ℤ) :=
    ⟨abs_le.mpr ⟨(few_box _ h).1,(few_box _ h).2.1⟩,abs_le.mpr (few_box _ h).2.2⟩
  have big (a b c : ℤ×ℤ) (A : a∈int_box_two m) (B : b∈int_box_two m) (C : c∈int_box_two m)
      (e : davenport_det a b+davenport_det b c+davenport_det c a=W)
      (x : ℤ) (x1 : |x|=1) (px : p.1=x*(a.1-b.1)) (py : p.2=x*(a.2-b.2)) : False := by
    have f:=box _ bp
    rw [px,py,abs_mul,abs_mul,x1,one_mul,one_mul] at f
    have d:=(abs_le.mp (short_pair m0 (box a A) (box b B) f)).2
    have h : davenport_det b c+davenport_det c a≤2*(m:ℤ)^2 := by
      have z:=abs_sub ((a.2-b.2)*c.1) ((a.1-b.1)*c.2)
      rw [abs_mul,abs_mul] at z
      have t:=(le_abs_self _).trans z
      unfold davenport_det
      linarith only [t,mul_le_mul f.2 (box _ C).1 (abs_nonneg _) m0,
        mul_le_mul f.1 (box _ C).2 (abs_nonneg _) m0]
    omega
  have bound (a b c : ℤ×ℤ) (B : b∈int_box_two m) (C : c∈int_box_two m)
      (e : davenport_det a b+davenport_det b c+davenport_det c a=W)
      (x y z : ℤ) (s : x+y+z=0) (h : square_swap_rep a b c p x y z) : |x|≤1 := by
    have f:=few_weight a b c p x y z W e h
    rw [s,mul_zero,zero_add] at f
    have r:=few_error b c p B C bp
    rw [←f,abs_mul,abs_of_nonneg (show 0≤W by nlinarith only [wide,sq_nonneg (m:ℤ)])] at r
    by_contra! no
    linarith only [r,wide,sq_nonneg (m:ℤ),
      mul_le_mul_of_nonneg_left (show 2≤|x| by omega) (show 0≤W by nlinarith only [wide,sq_nonneg (m:ℤ)])]
  have bc' : davenport_det b c+davenport_det c a+davenport_det a b=W:=by omega
  have ca' : davenport_det c a+davenport_det a b+davenport_det b c=W:=by omega
  obtain ⟨hx,hy⟩:=rep
  have ru:=bound a b c bb bc area u v k mass ⟨hx,hy⟩
  have rv:=bound b c a bc ba bc' v k u (by omega) ⟨by linear_combination hx,by linear_combination hy⟩
  have rk:=bound c a b ba bb ca' k u v (by omega) ⟨by linear_combination hx,by linear_combination hy⟩
  rw [abs_le] at ru rv rk
  by_cases kn : k=0
  · have ve : v= -u := by omega
    rw [kn,ve] at hx hy
    exact big a b c ba bb bc area u (by rcases le_total 0 u with h|h; rw [abs_of_nonneg h];omega;rw [abs_of_nonpos h];omega) (by linear_combination hx) (by linear_combination hy)
  by_cases un : u=0
  · have ke : k= -v := by omega
    rw [un,ke] at hx hy
    exact big b c a bb bc ba bc' v (by rcases le_total 0 v with h|h; rw [abs_of_nonneg h];omega;rw [abs_of_nonpos h];omega) (by linear_combination hx) (by linear_combination hy)
  have vn : v=0:=by omega
  have ue : u= -k:=by omega
  rw [vn,ue] at hx hy
  exact big c a b bc ba bb ca' k (by rcases le_total 0 k with h|h; rw [abs_of_nonneg h];omega;rw [abs_of_nonpos h];omega) (by linear_combination hx) (by linear_combination hy)
end AftdHeavyTriangleArea

namespace AftdHeavyTriangleArea
private theorem heavy_nonnegative {m : ℕ} {a b c p : ℤ×ℤ} {W u v k : ℤ}
    (ba : a∈int_box_two m) (bb : b∈int_box_two m) (bc : c∈int_box_two m) (bp : p∈int_box_two m)
    (mp : 3≤ m) (area : davenport_det a b+davenport_det b c+davenport_det c a=W)
    (wide : 16*(m:ℤ)^2-9*m < 4*W)
    (ha : (m:ℤ) ≤ 2*davenport_det b c) (hb : (m:ℤ) ≤ 2*davenport_det c a)
    (hc : (m:ℤ) ≤ 2*davenport_det a b)
    (prim : davenport_triangle_weight a b c=1)
    (rep : square_swap_rep a b c p u v k) (alive : 0<u ∨ 0<v ∨ 0<k) :
    0<u+v+k ∧ 0≤u ∧ 0≤v ∧ 0≤k := by
  have cyc (a b c : ℤ×ℤ) (e : davenport_triangle_weight a b c=1) :
      davenport_triangle_weight b c a=1 := by
    unfold davenport_triangle_weight at e ⊢
    rwa [Nat.gcd_assoc,Nat.gcd_comm] at e
  have bc' : davenport_det b c+davenport_det c a+davenport_det a b=W:=by omega
  have ca' : davenport_det c a+davenport_det a b+davenport_det b c=W:=by omega
  have ru:=good_sign bb bc bp (by omega) area wide ha prim rep
  have rv:=good_sign bc ba bp (by omega) bc' wide hb (cyc _ _ _ prim) (u:=v) (v:=k) (k:=u)
    ⟨by linear_combination rep.1,by linear_combination rep.2⟩
  have rk:=good_sign ba bb bp (by omega) ca' wide hc (cyc _ _ _ (cyc _ _ _ prim)) (u:=k) (v:=u) (k:=v)
    ⟨by linear_combination rep.1,by linear_combination rep.2⟩
  have small : 3*(m:ℤ)^2<W := by nlinarith only [wide,show 3≤(m:ℤ) by omega]
  have ne : u+v+k≠0:=zero_mass ba bb bc bp area small rep alive
  omega
end AftdHeavyTriangleArea

namespace AftdHeavyTriangleArea
private theorem heavy_expansion
    {ι : Type*} [Fintype ι] (m : ℕ) (hm : 3≤ m) (P : Fin 3 → ℤ×ℤ) (N : Fin 3 → ℤ)
    (Q : ι → ℤ×ℤ) (pb : ∀ i,P i∈int_box_two m) (qb : ∀ j,Q j∈int_box_two m)
    (n : ∀ i,0≤N i)
    (nonneg : ∀ i,0≤planar_three_cofactor P i)
    (heavy : ∀ i,(m:ℤ)-Fintype.card ι≤N i)
    (short : ∃ i,(davenport_triangle_weight (P 0) (P 1) (P 2):ℤ)*N i<planar_three_cofactor P i)
    (W : ℤ) (wp : 0<W) (area : davenport_det (P 0) (P 1)+davenport_det (P 1) (P 2)+davenport_det (P 2) (P 0)=W)
    (many : 2≤Fintype.card ι) (few : 128*(Fintype.card ι+1)^2≤ m)
    (lo : 4*(m:ℤ)^2-2*m≤(∑ i,N i)+Fintype.card ι)
    (sx : (planar_three_block_value P N).1+∑ j,(Q j).1=0)
    (sy : (planar_three_block_value P N).2+∑ j,(Q j).2=0)
    (minimal : ∀ y : Fin 3 → ℤ,∀ S : Finset ι,(∀ i,0≤y i ∧ y i≤N i) →
      (planar_three_block_value P y).1+(∑ j∈S,(Q j).1)=0 →
      (planar_three_block_value P y).2+(∑ j∈S,(Q j).2)=0 → S=∅ ∨ S=Finset.univ) :
    davenport_triangle_weight (P 0) (P 1) (P 2)=1 ∧
      (∀ i,0<planar_three_cofactor P i) ∧
      ∃ w : ι → Fin 3 → ℤ, (∀ j,(∀ i,0≤w j i) ∧ 0<∑ i,w j i ∧
         planar_three_block_value P (w j)=Q j) ∧
        ∀ i,N i+∑ j,w j i=planar_three_cofactor P i := by
  classical
  let a:=P 0;let b:=P 1;let c:=P 2
  let C:=planar_three_cofactor P
  let L:=(∑ i,N i)+(Fintype.card ι:ℤ)
  have e1 : davenport_det b c+davenport_det c a+davenport_det a b=W := by
    change davenport_det a b+davenport_det b c+davenport_det c a=W at area;omega
  have e2 : davenport_det c a+davenport_det a b+davenport_det b c=W := by omega
  have ident : (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)=W := by rw [←e1];dsimp [davenport_det];ring
  have cap : W≤4*(m:ℤ)^2 := by
    have z:=integer_square_triangle_determinant_bound m (by positivity) a b c (few_box _ (pb 0)) (few_box _ (pb 1)) (few_box _ (pb 2))
    rw [ident,abs_of_pos wp] at z;exact z
  have re (i) : L*C i ≤ W*N i+(Fintype.card ι:ℤ)*(4*(m:ℤ)^2) := by
    dsimp [L];rw [Fin.sum_univ_three]
    fin_cases i
    · exact few_reserve m a b c Q (pb 1) (pb 2) qb _ _ _ W area sx sy
    · have v:=few_reserve m b c a Q (pb 2) (pb 0) qb (N 1) (N 2) (N 0) W e1
        (by dsimp [planar_three_block_value] at sx;change N 1*b.1+N 2*c.1+N 0*a.1+_=0;linear_combination sx)
        (by dsimp [planar_three_block_value] at sy;change N 1*b.2+N 2*c.2+N 0*a.2+_=0;linear_combination sy)
      change (N 0+N 1+N 2+_)*davenport_det c a≤W*N 1+_;convert v using 1 <;> ring
    · have v:=few_reserve m c a b Q (pb 0) (pb 1) qb (N 2) (N 0) (N 1) W e2
        (by dsimp [planar_three_block_value] at sx;change N 2*c.1+N 0*a.1+N 1*b.1+_=0;linear_combination sx)
        (by dsimp [planar_three_block_value] at sy;change N 2*c.2+N 0*a.2+N 1*b.2+_=0;linear_combination sy)
      change (N 0+N 1+N 2+_)*davenport_det a b≤W*N 2+_;convert v using 1 <;> ring
  have reverse (i) : W*N i ≤ L*C i+(Fintype.card ι:ℤ)*(4*(m:ℤ)^2) := by
    dsimp [L];rw [Fin.sum_univ_three]
    fin_cases i
    · exact heavy_reverse_reserve m a b c Q (pb 1) (pb 2) qb _ _ _ W area sx sy
    · have v:=heavy_reverse_reserve m b c a Q (pb 2) (pb 0) qb (N 1) (N 2) (N 0) W e1
        (by dsimp [planar_three_block_value] at sx;change N 1*b.1+N 2*c.1+N 0*a.1+_=0;linear_combination sx)
        (by dsimp [planar_three_block_value] at sy;change N 1*b.2+N 2*c.2+N 0*a.2+_=0;linear_combination sy)
      change W*N 1≤(N 0+N 1+N 2+_)*davenport_det c a+_;convert v using 1 <;> ring
    · have v:=heavy_reverse_reserve m c a b Q (pb 0) (pb 1) qb (N 2) (N 0) (N 1) W e2
        (by dsimp [planar_three_block_value] at sx;change N 2*c.1+N 0*a.1+N 1*b.1+_=0;linear_combination sx)
        (by dsimp [planar_three_block_value] at sy;change N 2*c.2+N 0*a.2+N 1*b.2+_=0;linear_combination sy)
      change W*N 2≤(N 0+N 1+N 2+_)*davenport_det a b+_;convert v using 1 <;> ring


  have gn : 0<davenport_triangle_weight a b c := by
    by_contra! h
    have z:=Nat.eq_zero_of_le_zero h
    simp [davenport_triangle_weight,Nat.gcd_eq_zero_iff] at z
    omega
  have hpos : 1≤(Fintype.card ι:ℤ) := by exact_mod_cast (show 1≤Fintype.card ι by omega)
  have size : 128*((Fintype.card ι:ℤ)+1)^2≤ m := by exact_mod_cast few
  obtain ⟨one,hi,pre,weights⟩:=positive_heavy_triangle_has_primitive_large_area m (Fintype.card ι) W L
    (davenport_triangle_weight a b c) C N hpos size (by exact_mod_cast gn) wp cap lo nonneg heavy short re reverse

  have positive (i) : 0<planar_three_cofactor P i := by
    have hi : (m:ℤ)≤2*planar_three_cofactor P i := weights i
    omega
  have ab : 0<davenport_det a b:=positive 2
  have prim : davenport_triangle_weight a b c=1 := by exact_mod_cast one
  choose u v k ranges alive rep using fun j => heavy_lift P (Q j) C positive rfl prim
  let w : ι → Fin 3 → ℤ:=fun j => ![u j,v j,k j]
  let r:=fun j => u j+v j+k j
  have ex (j) : (planar_three_block_value P (w j)).1=(Q j).1 := (rep j).1.symm
  have ey (j) : (planar_three_block_value P (w j)).2=(Q j).2 := (rep j).2.symm
  have cz:=few_cofactor_vanishes P
  have shortage (j) : ∃ i,N i+w j i<C i := by
    by_contra! no
    let y:=fun i => C i-w j i
    have fits (i) : 0≤y i ∧ y i≤N i := by
      have f:=no i;have z : w j i≤C i:=ranges j i;dsimp only [y];omega
    have val : planar_three_block_value P y+Q j=0 := by
      change planar_three_block_value P C=0 at cz
      have g:=congrArg Prod.fst cz;have h:=congrArg Prod.snd cz
      apply Prod.ext
      · change (planar_three_block_value P y).1+(Q j).1=0
        rw [←ex];dsimp [planar_three_block_value,y] at g ⊢;linear_combination g
      · change (planar_three_block_value P y).2+(Q j).2=0
        rw [←ey];dsimp [planar_three_block_value,y] at h ⊢;linear_combination h
    have alt:=minimal y {j} fits (by simpa using congrArg Prod.fst val) (by simpa using congrArg Prod.snd val)
    have size:=alt.imp (congrArg Finset.card) (congrArg Finset.card);simp at size;omega
  let t:=fun i => N i+∑ j,w j i
  have zt : planar_three_block_value P t=0 := by
    have xx := congrArg (fun f : ι→ℤ => ∑ j,f j) (funext ex)
    have yy := congrArg (fun f : ι→ℤ => ∑ j,f j) (funext ey)
    dsimp only [planar_three_block_value] at xx yy sx sy
    simp only [Finset.sum_add_distrib,←Finset.sum_mul] at xx yy
    apply Prod.ext <;> dsimp [planar_three_block_value,t] <;> first | linear_combination sx+xx | linear_combination sy+yy
  obtain ⟨layer,proportional⟩:=few_cofactor_multiple P t ab prim zt
  have layerSum : W ∣ L-(Fintype.card ι:ℤ)+∑ j,r j := by
    refine ⟨layer,?_⟩
    have p0:=proportional 0;have p1:=proportional 1;have p2:=proportional 2
    change t 0=layer*davenport_det b c at p0
    change t 1=layer*davenport_det c a at p1
    change t 2=layer*davenport_det a b at p2
    dsimp [L,r];rw [Fin.sum_univ_three,Finset.sum_add_distrib,Finset.sum_add_distrib]
    change N 0+∑ j,u j=layer*davenport_det b c at p0
    change N 1+∑ j,v j=layer*davenport_det c a at p1
    change N 2+∑ j,k j=layer*davenport_det a b at p2
    change davenport_det a b+davenport_det b c+davenport_det c a=W at area
    linear_combination p0+p1+p2+layer*area
  have sp (j i) : C i*r j≤W*w j i+4*(m:ℤ)^2 := by
    have base (a b c : ℤ×ℤ) (bb : b∈int_box_two m) (bc : c∈int_box_two m)
        (u v k : ℤ) (e : davenport_det a b+davenport_det b c+davenport_det c a=W)
        (rep : square_swap_rep a b c (Q j) u v k) : davenport_det b c*(u+v+k)≤W*u+4*(m:ℤ)^2 := by
      have eq:=few_weight a b c (Q j) u v k W e rep
      have bound:=(abs_le.mp (few_error b c (Q j) bb bc (qb j))).1
      linarith only [eq,bound]
    obtain ⟨ex,ey⟩:=rep j
    fin_cases i
    · exact base a b c (pb 1) (pb 2) _ _ _ area (rep j)
    · have z:=base b c a (pb 2) (pb 0) (v j) (k j) (u j) e1
        ⟨by linear_combination ex,by linear_combination ey⟩
      change davenport_det c a*(u j+v j+k j)≤W*v j+_;convert z using 1 <;> ring
    · have z:=base c a b (pb 0) (pb 1) (k j) (u j) (v j) e2
        ⟨by linear_combination ex,by linear_combination ey⟩
      change davenport_det a b*(u j+v j+k j)≤W*k j+_;convert z using 1 <;> ring
  have spNeg (j i) : W*w j i≤C i*r j+4*(m:ℤ)^2 := by
    have base (a b c : ℤ×ℤ) (bb : b∈int_box_two m) (bc : c∈int_box_two m)
        (u v k : ℤ) (e : davenport_det a b+davenport_det b c+davenport_det c a=W)
        (rep : square_swap_rep a b c (Q j) u v k) : W*u≤davenport_det b c*(u+v+k)+4*(m:ℤ)^2 := by
      have eq:=few_weight a b c (Q j) u v k W e rep
      have bound:=(abs_le.mp (few_error b c (Q j) bb bc (qb j))).2
      linarith only [eq,bound]
    obtain ⟨ex,ey⟩:=rep j
    fin_cases i
    · exact base a b c (pb 1) (pb 2) _ _ _ area (rep j)
    · have z:=base b c a (pb 2) (pb 0) (v j) (k j) (u j) e1
        ⟨by linear_combination ex,by linear_combination ey⟩
      change W*v j≤davenport_det c a*(u j+v j+k j)+_;convert z using 1 <;> ring
    · have z:=base c a b (pb 0) (pb 1) (k j) (u j) (v j) e2
        ⟨by linear_combination ex,by linear_combination ey⟩
      change W*k j≤davenport_det a b*(u j+v j+k j)+_;convert z using 1 <;> ring

  have bot (j) : ∃ i,W-4*(m:ℤ)^2≤C i*r j := by
    obtain ⟨i,hp⟩:=alive j
    have one : 1≤w j i := by change 0<w j i at hp;omega
    have z:=mul_le_mul_of_nonneg_left one wp.le
    have e:=spNeg j i
    exact ⟨i,by nlinarith only [z,e]⟩
  have top (j) : ∃ i,C i*(r j-(W-L))≤((Fintype.card ι:ℤ)+1)*(4*(m:ℤ)^2)-W := by
    obtain ⟨i,h⟩:=shortage j
    have z:=mul_le_mul_of_nonneg_left (show N i+w j i+1≤C i by omega) wp.le
    refine ⟨i,?_⟩
    nlinarith only [z,re i,sp j i]

  obtain ⟨wide,total⟩:=lifts_of_few_outsiders_force_area_above_near_threshold m W L C r hpos size pre cap lo hi weights bot top layerSum
  have single : layer=1 := by
    apply mul_left_cancel₀ wp.ne'
    have p0:=proportional 0;have p1:=proportional 1;have p2:=proportional 2
    change N 0+∑ j,u j=layer*davenport_det b c at p0
    change N 1+∑ j,v j=layer*davenport_det c a at p1
    change N 2+∑ j,k j=layer*davenport_det a b at p2
    dsimp [L,r] at total
    rw [Fin.sum_univ_three,Finset.sum_add_distrib,Finset.sum_add_distrib] at total
    linear_combination -p0-p1-p2-layer*e1-total
  refine ⟨prim,positive,w,?_,?_⟩
  · intro j
    have live : 0<u j ∨ 0<v j ∨ 0<k j := by
      obtain ⟨i,q⟩:=alive j
      fin_cases i
      · exact Or.inl q
      · exact Or.inr (Or.inl q)
      · exact Or.inr (Or.inr q)
    obtain ⟨pos,un,vn,kn⟩:=heavy_nonnegative (pb 0) (pb 1) (pb 2) (qb j) hm area wide
      (weights 0) (weights 1) (weights 2) prim (rep j) live
    refine ⟨?_,?_,Prod.ext (ex j) (ey j)⟩
    · intro i
      fin_cases i
      · exact un
      · exact vn
      · exact kn
    · rw [Fin.sum_univ_three];exact pos
  · intro i
    have q:=proportional i
    rw [single,one_mul] at q
    exact q

end AftdHeavyTriangleArea

open AftdHeavyTriangleArea

theorem near_square_atom_concentrated_on_three_sites_expands_into_one_primitive_triangle
    {ι : Type*} [Fintype ι] (m : ℕ) (hm : 3 ≤ m) (P : Fin 3 → ℤ×ℤ) (N : Fin 3 → ℕ)
    (Q : ι → ℤ×ℤ) (pb : ∀ i,P i∈int_box_two m) (qb : ∀ j,Q j∈int_box_two m)
    (n : ∀ i,0<N i)
    (inj : Function.Injective P) 
    (many : 2≤Fintype.card ι) (few : 128*(Fintype.card ι+1)^2 ≤ m)
    (S : Multiset (ℤ×ℤ)) (form : S=replicate (N 0) (P 0)+replicate (N 1) (P 1)+replicate (N 2) (P 2)+(Finset.univ : Finset ι).val.map Q)
    (amin : multiset_is_minimal_zero_sum S) (near : 4*(m:ℤ)^2-2*m≤S.card)
    (oriented : 0≤davenport_det (P 0) (P 1)+davenport_det (P 1) (P 2)+davenport_det (P 2) (P 0)) :
    davenport_triangle_weight (P 0) (P 1) (P 2)=1 ∧
      (∀ i : Fin 3,0<davenport_det (P (i+1)) (P (i+2))) ∧
      ∃ w : ι → Fin 3 → ℤ, (∀ j,(∀ i,0≤w j i) ∧ 0<∑ i,w j i ∧
         (Q j).1=∑ i,w j i*(P i).1 ∧ (Q j).2=∑ i,w j i*(P i).2) ∧
        ∀ i,(N i:ℤ)+∑ j,w j i=davenport_det (P (i+1)) (P (i+2)) := by
  classical
  let O:=(Finset.univ : Finset ι).val.map Q
  have oc : O.card=Fintype.card ι := by simp [O]
  have sform : S=ha_sequence P N Q Finset.univ := form
  have nat : S.card=N 0+N 1+N 2+Fintype.card ι := by rw [sform,ha_card];simp
  have atom : multiset_is_minimal_zero_sum (ha_sequence P N Q Finset.univ):=sform ▸ amin
  have z:=atom.2.1
  rw [ha_coords] at z
  have sx:=congrArg Prod.fst z;have sy:=congrArg Prod.snd z
  have g : ∀ p∈S,p∈int_box_two m := by
    intro p pv
    rw [form] at pv
    simp only [mem_add,mem_replicate,mem_map] at pv
    rcases pv with (((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩)|⟨j,_,rfl⟩)
    exact pb 0
    exact pb 1
    exact pb 2
    exact qb j
  have mv (i) : P i∈S := by
    rw [form]
    fin_cases i <;> simp [Multiset.mem_replicate,(n _).ne']
  have bound (a b : Fin 3) (ne : a≠b) := near_square_atom_has_at_least_radius_occurrences_outside_any_two_support_sites m (by omega) S g amin near (P a) (P b) (mv a) (mv b) (inj.ne ne)
  have filt (p : ℤ×ℤ → Prop) [DecidablePred p] : (O.filter p).card≤Fintype.card ι := oc ▸ card_le_card (filter_le p O)
  have frep (p : ℤ×ℤ → Prop) [DecidablePred p] (k : ℕ) (v : ℤ×ℤ) :
      (replicate k v).filter p = if p v then replicate k v else 0 := by
    by_cases h : p v
    · rw [if_pos h,filter_eq_self]
      intro x hx
      exact (mem_replicate.mp hx).2.symm ▸ h
    · rw [if_neg h,filter_eq_nil]
      intro x hx
      exact (mem_replicate.mp hx).2.symm ▸ h
  have heavy (i) : (m:ℤ)-Fintype.card ι≤N i := by
    have e01:=inj.ne (by decide : (0:Fin 3)≠1);have e02:=inj.ne (by decide : (0:Fin 3)≠2)
    have e12:=inj.ne (by decide : (1:Fin 3)≠2)
    have bh (a b : Fin 3) (ab : a≠b) := bound a b ab
    change S=replicate (N 0) (P 0)+replicate (N 1) (P 1)+replicate (N 2) (P 2)+O at form
    fin_cases i
    · have b:=bh 1 2 (by decide);have f:=filt (fun p => p≠P 1 ∧ p≠P 2)
      simp [form,filter_add,frep,e01,e02,e12] at b
      have c : m≤N 0+Fintype.card ι := b.trans (Nat.add_le_add_left f _)
      change (m:ℤ)-Fintype.card ι ≤ (N 0:ℤ)
      omega
    · have b:=bh 0 2 (by decide);have f:=filt (fun p => p≠P 0 ∧ p≠P 2)
      simp [form,filter_add,frep,e01.symm,e02,e12] at b
      have c : m≤N 1+Fintype.card ι := b.trans (Nat.add_le_add_left f _)
      change (m:ℤ)-Fintype.card ι ≤ (N 1:ℤ)
      omega
    · have b:=bh 0 1 (by decide);have f:=filt (fun p => p≠P 0 ∧ p≠P 1)
      simp [form,filter_add,frep,e01,e02.symm,e12.symm] at b
      have c : m≤N 2+Fintype.card ι := b.trans (Nat.add_le_add_left f _)
      change (m:ℤ)-Fintype.card ι ≤ (N 2:ℤ)
      omega
  let W:=davenport_det (P 0) (P 1)+davenport_det (P 1) (P 2)+davenport_det (P 2) (P 0)
  have hsize : 128*((Fintype.card ι:ℤ)+1)^2 ≤ (m:ℤ) := by exact_mod_cast few
  have hnon : 0≤(Fintype.card ι:ℤ) := by positivity
  have small : 4*(Fintype.card ι:ℤ) ≤ (m:ℤ) := by nlinarith only [hsize,hnon,sq_nonneg (Fintype.card ι:ℤ)]
  have count (i) : m≤2*N i := by have r:=heavy i;omega
  have obox (p) (pv : p∈O) : p ∈ int_box_two m := by
    obtain ⟨j,_,rfl⟩:=mem_map.mp pv
    exact qb j
  have side (i j k : Fin 3) (ki : k≠i) (kj : k≠j)
      (order : S=replicate (N i) (P i)+replicate (N j) (P j)+replicate (N k) (P k)+O)
      (rev : davenport_det (P i) (P j)+davenport_det (P j) (P k)+davenport_det (P k) (P i)= -W) :
      0≤davenport_det (P j) (P i) := by
    by_contra! neg
    have d : 0<davenport_det (P i) (P j) := by unfold davenport_det at neg ⊢;linarith only [neg]
    have L : 4*m^2-2*m≤N i+N j+N k+O.card := by
      have len : S.card=N i+N j+N k+O.card:=by rw [order];simp
      have aux : 4*m^2≤S.card+2*m := by exact_mod_cast (show 4*(m:ℤ)^2≤(S.card:ℤ)+2*m by omega)
      omega
    have big:=square_atom_heavy_triangle_has_no_outward_side m _ _ _ _ _ _ O (pb i) (pb j) (pb k) obox
      (inj.ne ki) (inj.ne kj) d (by rw [oc];exact few) (count i) (count j) (count k) (order ▸ amin) L
    change 0≤W at oriented
    omega
  change S=replicate (N 0) (P 0)+replicate (N 1) (P 1)+replicate (N 2) (P 2)+O at form
  have ab:=side 1 0 2 (by decide) (by decide) (by rw [form];ac_rfl) (by dsimp [W,davenport_det];ring)
  have bc:=side 2 1 0 (by decide) (by decide) (by rw [form];ac_rfl) (by dsimp [W,davenport_det];ring)
  have ca:=side 0 2 1 (by decide) (by decide) (by rw [form];ac_rfl) (by dsimp [W,davenport_det];ring)
  have nonneg (i) : 0≤planar_three_cofactor P i := by
    fin_cases i
    · exact bc
    · exact ca
    · exact ab
  have wp : 0<W := by
    by_contra! no
    dsimp [W] at no
    let R:=replicate (N 0) (P 0)+replicate (N 1) (P 1)+replicate (N 2) (P 2)
    change S=R+O at form
    have ab0 : davenport_det (P 0) (P 1)=0:=by omega
    have bc0 : davenport_det (P 1) (P 2)=0:=by omega
    have ca0 : davenport_det (P 2) (P 0)=0:=by omega
    have get : ∃ v : ℤ×ℤ, v≠0 ∧ ∀ i,davenport_det v (P i)=0 := by
      unfold davenport_det at ab0 bc0 ca0
      by_cases nz : P 0=0
      · refine ⟨P 1,fun z => inj.ne (by decide : (1:Fin 3)≠0) (z.trans nz.symm),?_⟩
        intro i;fin_cases i <;> dsimp [davenport_det] <;> linarith only [ab0,bc0,ca0]
      · refine ⟨P 0,nz,?_⟩
        intro i;fin_cases i <;> dsimp [davenport_det] <;> linarith only [ab0,bc0,ca0]
    obtain ⟨v,nv,hv⟩:=get
    have line (p) (pv : p∈R) : davenport_det v p=0 := by
      simp only [R,mem_add,mem_replicate] at pv
      rcases pv with ((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩) <;> exact hv _
    have short:=length_of_a_square_atom_with_few_occurrences_off_a_line_through_zero
      m (by omega) v nv R O (form ▸ g) (form ▸ amin) line (by omega)
    rw [←form,oc] at short
    have hi : (S.card:ℤ)≤((m:ℤ)+1)*Fintype.card ι:=by exact_mod_cast short
    nlinarith only [near,hi,small,show 3≤(m:ℤ) by omega,
      mul_le_mul_of_nonneg_left small (Nat.cast_nonneg m : 0≤(m:ℤ))]
  let M:=fun i => (N i:ℤ)
  have pure (y) (bounds : ∀ i,0≤y i ∧ y i≤M i) (zero : planar_three_block_value P y=0) : y=0 := by
    have h:=ha_min P N Q atom y ∅ bounds (by simpa using congrArg Prod.fst zero) (by simpa using congrArg Prod.snd zero)
    rcases h with h|h
    · exact h.1
    · have e:=congrArg Finset.card h.2;simp at e;omega
  have short:=proper_positive_triangle_in_a_planar_atom_has_a_deficient_cofactor P M nonneg
    (by change 0<davenport_det (P 1) (P 2)+davenport_det (P 2) (P 0)+davenport_det (P 0) (P 1)
        dsimp [W] at wp;omega) pure
  have lo : 4*(m:ℤ)^2-2*m≤(∑ i,M i)+Fintype.card ι := by
    rw [nat] at near
    push_cast at near
    rw [Fin.sum_univ_three];exact near
  obtain ⟨prim,pos,w,good,fill⟩:=heavy_expansion m hm P M Q pb qb (fun i => Nat.cast_nonneg _) nonneg
    heavy short W wp rfl many few lo sx sy (fun y Z b x z => (ha_min P N Q atom y Z b x z).imp And.right And.right)
  refine ⟨prim,pos,w,?_,fill⟩
  intro j
  obtain ⟨u,v,e⟩:=good j
  rw [Fin.sum_univ_three] at v
  simp only [Fin.sum_univ_three]
  exact ⟨u,v,congrArg Prod.fst e.symm,congrArg Prod.snd e.symm⟩
