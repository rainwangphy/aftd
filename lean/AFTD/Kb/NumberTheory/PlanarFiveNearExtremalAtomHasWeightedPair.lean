import AFTD.Prelude
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.SquareSwapRep
import AFTD.Kb.NumberTheory.PlanarFiveIntegralKernel
import AFTD.Kb.NumberTheory.FivePointAtomHasTwoRemovableCoordinateIntervals
import AFTD.Kb.NumberTheory.PlanarTriangleCoarseningHasWeightedPair
import AFTD.Kb.NumberTheory.SubmultisetLiftsThroughMap
import AFTD.Kb.NumberTheory.PlanarNearSignedGapImpliesRetainedTriangleCoarsening
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.NumberTheory.DavenportTriangleWeight
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.F

/-!
# planar_five_near_extremal_atom_has_weighted_pair

Topic: elementary_number_theory   Node: 28d1fa9d1853

Provenance: original. Related work: arXiv:2610.16562, Conjecture 1. Proposed sufficient condition for the five-support case, tested on all atoms through radius three (experiments 55337 and the radius-three weighted pair census).

Fix natural m≥2, an injective array P : Fin 5 → ℤ × ℤ of five integer vectors all belonging to the radius-m integer square int_box_two m, and a strictly positive integer multiplicity x(i) for every index. Assume at least one pair of columns has nonzero determinant. Both coordinate sums of ∑ x(i) P(i) vanish. Every nonnegative integer vector y≤x componentwise with both coordinate sums zero is either 0 or x. Suppose ∑ x(i)≥4m²−2m in the integers. There exist indices i,j with det(P(i),P(j))>0 such that this determinant is at least the sum over all indices k other than i and j of x(k) times gcd(|det(P(j),P(k))|, |det(P(k),P(i))|, |det(P(i),P(j))|). The gcd is taken in the natural numbers and cast to the integers.
-/

set_option maxHeartbeats 1800000

set_option maxRecDepth 12000

open Multiset

private theorem sum_fin_remove_two {n : ℕ} (a b : Fin n) (ne : a ≠ b) (g : Fin n → ℤ) :
    (∑ i,g i) = g a+g b+∑ i ∈ (Finset.univ.erase a).erase b,g i := by
  have e := Finset.sum_erase_add Finset.univ g (Finset.mem_univ a)
  have f := Finset.sum_erase_add (Finset.univ.erase a) g (show b ∈ Finset.univ.erase a by simp [ne.symm])
  omega

private theorem five_coarsened_atom_admits_switch_of_anchors
    (P : Fin 5 → ℤ×ℤ) (x u v k : Fin 5 → ℤ) (a b p : Fin 5)
    (ab : a ≠ b) (pa : p ≠ a) (pb : p ≠ b)
    (xp : ∀ i,0 < x i) (pos : ∀ i,0 ≤ u i ∧ 0 ≤ v i ∧ 0 ≤ k i)
    (ca : u a=1 ∧ v a=0 ∧ k a=0) (cb : u b=0 ∧ v b=1 ∧ k b=0) (cp : u p=0 ∧ v p=0 ∧ k p=1)
    (rep : ∀ i,square_swap_rep (P a) (P b) (P p) (P i) (u i) (v i) (k i))
    (cu : ∑ i,x i*u i=davenport_det (P b) (P p)) (cv : ∑ i,x i*v i=davenport_det (P p) (P a))
    (ck : ∑ i,x i*k i=davenport_det (P a) (P b))
    (pr : davenport_triangle_weight (P a) (P b) (P p)=1)
    (d1 : 0 < davenport_det (P a) (P b)) (d2 : 0 < davenport_det (P b) (P p)) (d3 : 0 < davenport_det (P p) (P a))
    (mixed : ∀ i,i ≠ a → i ≠ b → i ≠ p →
      (0 < u i ∧ 0 < v i) ∨ (0 < v i ∧ 0 < k i) ∨ (0 < k i ∧ 0 < u i)) :
    ∃ i j,0 < davenport_det (P i) (P j) ∧
      (∑ z ∈ (Finset.univ.erase i).erase j,x z*(davenport_triangle_weight (P i) (P j) (P z):ℤ)) ≤ davenport_det (P i) (P j) := by
  classical
  let F := ((Finset.univ.erase a).erase b).erase p
  have mF (i) : i∈F ↔ i ≠ a ∧ i ≠ b ∧ i ≠ p := by simp [F,and_comm,and_left_comm,and_assoc]
  have cardF : F.card=2 := by
    dsimp [F];rw [Finset.card_erase_of_mem (by simp [pa,pb]),Finset.card_erase_of_mem (by simp [Ne.symm ab]),Finset.card_erase_of_mem (Finset.mem_univ a)]
    decide
  obtain ⟨r,s,rs,eq⟩ := Finset.card_eq_two.mp cardF
  have rm := (mF r).mp (eq ▸ Finset.mem_insert_self ..)
  have sm := (mF s).mp (eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have couple (f : Fin 5 → ℤ) (rpos : 0 < f r) (spos : 0 < f s) : ∀ i∈F,0 < f i := by
    intro i mem;rw [eq] at mem;simp only [Finset.mem_insert,Finset.mem_singleton] at mem;rcases mem with rfl|rfl <;> assumption
  have overlap : (∀ i∈F,0 < u i) ∨ (∀ i∈F,0 < v i) ∨ (∀ i∈F,0 < k i) := by
    rcases mixed r rm.1 rm.2.1 rm.2.2 with h|h|h <;>
    rcases mixed s sm.1 sm.2.1 sm.2.2 with g|g|g <;>
    first | left;apply couple <;> tauto | right;left;apply couple <;> tauto | right;right;apply couple <;> tauto
  have solve (i j t : Fin 5) (U V K : Fin 5 → ℤ)
      (d : 0 < davenport_det (P i) (P j)) (wt : davenport_triangle_weight (P i) (P j) (P t)=1)
      (all : ∀ z,0 ≤ K z) (goal : ∑ z,x z*K z=davenport_det (P i) (P j))
      (positive : ∀ z,z ≠ i → z ≠ j → 0 < K z)
      (r : ∀ z,square_swap_rep (P i) (P j) (P t) (P z) (U z) (V z) (K z)) :
      (∑ z ∈ (Finset.univ.erase i).erase j,x z*(davenport_triangle_weight (P i) (P j) (P z):ℤ)) ≤ davenport_det (P i) (P j) := by
    apply planar_triangle_coarsening_has_weighted_pair _ (P i) (P j) (P t) P x U V K d (fun z _ => (xp z).le)
      (fun z hz => by simp only [Finset.mem_erase,Finset.mem_univ,and_true] at hz;exact positive z hz.2 hz.1)
      (fun z _ => (r z).1) (fun z _ => (r z).2)
    rw [wt,Int.natCast_one,mul_one,←goal]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ => mul_nonneg (xp z).le (all z))
  have c1 : davenport_triangle_weight (P b) (P p) (P a)=1 := by
    simpa only [davenport_triangle_weight,Nat.gcd_comm,Nat.gcd_assoc,Nat.gcd_left_comm] using pr
  have c2 : davenport_triangle_weight (P p) (P a) (P b)=1 := by
    simpa only [davenport_triangle_weight,Nat.gcd_comm,Nat.gcd_assoc,Nat.gcd_left_comm] using pr
  rcases overlap with uu|vv|kk
  · refine ⟨b,p,d2,solve b p a v k u d2 c1 (fun z => (pos z).1) cu ?_ ?_⟩
    · intro z zb zp;by_cases za : z=a
      · rw [za,ca.1];decide
      · exact uu z ((mF z).mpr ⟨za,zb,zp⟩)
    · intro i;obtain ⟨e,f⟩ := rep i;exact ⟨by linarith only [e],by linarith only [f]⟩
  · refine ⟨p,a,d3,solve p a b k u v d3 c2 (fun z => (pos z).2.1) cv ?_ ?_⟩
    · intro z zp za;by_cases zb : z=b
      · rw [zb,cb.2.1];decide
      · exact vv z ((mF z).mpr ⟨za,zb,zp⟩)
    · intro i;obtain ⟨e,f⟩ := rep i;exact ⟨by linarith only [e],by linarith only [f]⟩
  · refine ⟨a,b,d1,solve a b p u v k d1 pr (fun z => (pos z).2.2) ck ?_ rep⟩
    intro z za zb;by_cases zp : z=p
    · rw [zp,cp.2.2];decide
    · exact kk z ((mF z).mpr ⟨za,zb,zp⟩)

private theorem fin_multiset_count_dot {n : ℕ} (V : Multiset (Fin n)) (f : Fin n → ℤ) :
    (∑ i,(V.count i:ℤ)*f i)=(V.map f).sum := by
  classical
  induction V using Multiset.induction_on with
  | empty => simp
  | cons k V ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons]
    rw [←ih]
    simp only [Multiset.count_cons,Nat.cast_add,add_mul,Finset.sum_add_distrib]
    simp [eq_comm,add_comm]

private theorem fin_multiset_expansion_count {n : ℕ} (s : Finset (Fin n)) (c : Fin n → ℕ) (k : Fin n) :
    (∑ i ∈ s,Multiset.replicate (c i) i).count k = if k ∈ s then c k else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s nv ih =>
    rw [Finset.sum_insert nv,Multiset.count_add,Multiset.count_replicate,ih]
    by_cases e : v=k
    · subst v;simp [nv]
    · simp [e,Ne.symm e]

private theorem five_positive_removable_pair_weighted
    (m : ℕ) (hm : 2 ≤ m) (P : Fin 5 → ℤ×ℤ) (inj : Function.Injective P)
    (box : ∀ i,P i∈int_box_two m) (c : Fin 5 → ℕ) (pos : ∀ i,0 < c i)
    (nz : ∀ i,P i ≠ 0) (zero : (fun i => (c i:ℤ)) ∈ planar_five_integral_kernel P)
    (a b : Fin 5) (ab : a ≠ b) (dp : 0 < davenport_det (P a) (P b)) (L : ℤ)
    (len : ∑ i,(c i:ℤ)=L) (near : 4*(m:ℤ)^2-2*m ≤ L)
    (gap : ∀ y ∈ planar_five_integral_kernel P,(∀ i,i ≠ a → i ≠ b → 0 ≤ y i ∧ y i ≤ c i) →
      (∑ i,y i) ≤ 0 ∨ L ≤ ∑ i,y i) :
    ∃ i j,0 < davenport_det (P i) (P j) ∧
      (∑ z ∈ (Finset.univ.erase i).erase j,(c z:ℤ)*(davenport_triangle_weight (P i) (P j) (P z):ℤ)) ≤ davenport_det (P i) (P j) := by
  classical
  let S := (Finset.univ.erase a).erase b
  let I := ∑ i ∈ S,Multiset.replicate (c i) i
  let O := I.map P
  have memS (i : Fin 5) : i ∈ S ↔ i ≠ a ∧ i ≠ b := by simp [S,and_comm]
  have ci (k : Fin 5) : I.count k=if k∈S then c k else 0 := fin_multiset_expansion_count S c k
  let lift (u v : ℤ) (V : Multiset (Fin 5)) (i : Fin 5) : ℤ :=
    if i=a then u else if i=b then v else V.count i
  have dot (u v : ℤ) (V : Multiset (Fin 5)) (le : V ≤ I) (f : Fin 5 → ℤ) :
      (∑ i,lift u v V i*f i)=u*f a+v*f b+(V.map f).sum := by
    have za : V.count a=0 := Nat.le_zero.mp ((Multiset.count_le_of_le a le).trans (by rw [ci,if_neg (by simp [memS])]))
    have zb : V.count b=0 := Nat.le_zero.mp ((Multiset.count_le_of_le b le).trans (by rw [ci,if_neg (by simp [memS])]))
    rw [←fin_multiset_count_dot, sum_fin_remove_two a b ab (fun i => lift u v V i*f i),
      sum_fin_remove_two a b ab (fun i => (V.count i:ℤ)*f i),za,zb]
    simp only [lift,if_pos rfl,if_neg ab.symm,Nat.cast_zero,zero_mul,add_zero,zero_add]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨ia,ib⟩ := (memS i).mp hi
    simp [lift,ia,ib]
  have forms (u v : ℤ) (V : Multiset (Fin 5)) (le : V ≤ I) :
      (∑ i,lift u v V i*(P i).1)=u*(P a).1+v*(P b).1+(V.map P).sum.1 ∧
      (∑ i,lift u v V i*(P i).2)=u*(P a).2+v*(P b).2+(V.map P).sum.2 ∧
      (∑ i,lift u v V i)=u+v+(V.map P).card := by
    have sx : ((V.map P).map (AddMonoidHom.fst ℤ ℤ)).sum=(V.map P).sum.1 := (map_multiset_sum ..).symm
    have sy : ((V.map P).map (AddMonoidHom.snd ℤ ℤ)).sum=(V.map P).sum.2 := (map_multiset_sum ..).symm
    rw [Multiset.map_map] at sx sy
    refine ⟨(dot u v V le (fun i => (P i).1)).trans (congrArg (_+·) sx),
      (dot u v V le (fun i => (P i).2)).trans (congrArg (_+·) sy),?_⟩
    simpa using dot u v V le (fun _ => (1:ℤ))
  have orig : lift (c a) (c b) I=(fun i => (c i:ℤ)) := by
    funext i
    by_cases ia : i=a
    · subst i;simp [lift]
    by_cases ib : i=b
    · subst i;simp [lift,ia]
    simp [lift,ia,ib,ci,(memS i).mpr ⟨ia,ib⟩]
  obtain ⟨fx,fy,fl⟩ := forms (c a) (c b) I le_rfl
  rw [orig] at fx fy fl
  obtain ⟨zx,zy⟩ := zero
  have memb (i : Fin 5) : i ∈ I ↔ i ∈ S := by
    rw [←Multiset.count_pos,ci];by_cases yes : i ∈ S <;> simp [yes,pos]
  have mp (i : Fin 5) (si : i∈S) : P i ∈ O := mem_map_of_mem _ ((memb i).mpr si)
  have cardS : S.card=3 := by dsimp [S];rw [Finset.card_erase_of_mem (by simp [Ne.symm ab]),Finset.card_erase_of_mem (Finset.mem_univ a)];decide
  have mo (q) (qo : q∈O) : ∃ i∈S,P i=q := by
    obtain ⟨i,hi,e⟩ := mem_map.mp qo;exact ⟨i,(memb i).mp hi,e⟩
  have existsOther (q) (qo : q∈O) : ∃ z∈O,z ≠ q := by
    obtain ⟨i,si,rfl⟩ := mo q qo
    have card := Finset.card_erase_of_mem si
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (S.erase i).card by omega)
    obtain ⟨ji,js⟩ := Finset.mem_erase.mp hj
    exact ⟨P j,mp j js,inj.ne ji⟩
  have ogap : ∀ U ≤ O,∀ u v : ℤ,u*(P a).1+v*(P b).1+U.sum.1=0 →
      u*(P a).2+v*(P b).2+U.sum.2=0 → 0 < u+v+U.card → L ≤ u+v+U.card := by
    intro U hu u v xx yy pp
    obtain ⟨V,le,rfl⟩ := submultiset_lifts_through_map P I U hu
    obtain ⟨dx,dy,dl⟩ := forms u v V le
    have ker : lift u v V ∈ planar_five_integral_kernel P := ⟨dx.trans xx,dy.trans yy⟩
    have sel := gap (lift u v V) ker (by
      intro i ia ib
      have hi := Multiset.count_le_of_le i le
      rw [ci,if_pos ((memS i).mpr ⟨ia,ib⟩)] at hi
      simp [lift,ia,ib,hi])
    rw [dl] at sel
    omega
  obtain ⟨p,po,pr,d2,d3,u,v,k,rep,cu,cv,ck,pc,mixed⟩ :=
    planar_near_signed_gap_implies_retained_triangle_coarsening m hm (P a) (P b) (box a) (box b) O
      (fun q h => by obtain ⟨i,_,rfl⟩ := mo _ h;exact box i)
      (fun q h => by obtain ⟨i,hi,rfl⟩ := mo _ h;obtain ⟨ia,ib⟩ := (memS _).mp hi;exact ⟨inj.ne ia,inj.ne ib,nz i⟩)
      existsOther _ rfl dp (c a) (c b) L (fx.symm.trans zx) (fy.symm.trans zy) (fl.symm.trans len) ogap near
  obtain ⟨i,si,rfl⟩ := mo p po
  obtain ⟨ia,ib⟩ := (memS i).mp si
  let ext (r s : ℤ) (f : ℤ×ℤ→ℕ) (j : Fin 5) : ℤ := if j=a then r else if j=b then s else f (P j)
  have unchanged (r s : ℤ) (f : ℤ×ℤ→ℕ) (j : Fin 5) (a' : j ≠ a) (b' : j ≠ b) :
      ext r s f j=(f (P j):ℤ) := by simp [ext,a',b']
  have mass (r s : ℤ) (f : ℤ×ℤ→ℕ) :
      (∑ j,(c j:ℤ)*ext r s f j)=(c a:ℤ)*r+(c b:ℤ)*s+((O.map f).sum:ℤ) := by
    have val (V : Multiset (Fin 5)) : ((V.map P).map f).sum = (V.map (fun i => f (P i))).sum := by rw [map_map];rfl
    have cast (V : Multiset (Fin 5)) : (((V.map (fun i => f (P i))).sum:ℕ):ℤ)=(V.map (fun i => (f (P i):ℤ))).sum := by
      induction V using Multiset.induction_on with
      | empty => simp
      | cons j V ih => simp [ih]
    have e := fin_multiset_count_dot I (fun j => (f (P j):ℤ))
    change _ = _+_+((((I.map P).map f).sum:ℕ):ℤ)
    rw [val,cast,←e,sum_fin_remove_two a b ab (fun j => (c j:ℤ)*ext r s f j),
      sum_fin_remove_two a b ab (fun j => (I.count j:ℤ)*(f (P j):ℤ))]
    simp only [ext,if_pos rfl,if_neg ab.symm,ci,if_neg (by simp [S] : a∉S),
      if_neg (by simp [S] : b∉S),Nat.cast_zero,zero_mul,zero_add]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj;obtain ⟨ja,jb⟩ := (memS j).mp hj
    simp [ja,jb,show j∈S from hj]
  refine five_coarsened_atom_admits_switch_of_anchors P (fun j => (c j:ℤ)) (ext 1 0 u) (ext 0 1 v) (ext 0 0 k) a b i
    ab ia ib (fun j => by exact_mod_cast pos j) ?_ (by simp [ext]) (by simp [ext,ab.symm]) (by simp [ext,ia,ib,pc.1,pc.2.1,pc.2.2]) ?_
    (by rw [mass];simpa using cu) (by rw [mass];simpa using cv) (by rw [mass];simpa using ck) pr dp d2 d3 ?_
  · intro j;by_cases ja : j=a <;> by_cases jb : j=b <;> simp [ext,ja,jb,Ne.symm ab]
  · intro j;by_cases ja : j=a
    · subst j;simp [square_swap_rep,ext]
    by_cases jb : j=b
    · subst j;simp [square_swap_rep,ext,ab.symm]
    simpa only [ext,if_neg ja,if_neg jb] using rep (P j) (mp j ((memS j).mpr ⟨ja,jb⟩))
  · intro j ja jb ji
    have m := (mixed (P j) (mp j ((memS j).mpr ⟨ja,jb⟩)) (inj.ne ji)).2
    simp only [ext,if_neg ja,if_neg jb,Nat.cast_pos];exact m

theorem planar_five_near_extremal_atom_has_weighted_pair
    (m : ℕ) (hm : 2 ≤ m) (P : Fin 5 → ℤ × ℤ) (x : Fin 5 → ℤ)
    (hp : Function.Injective P) (hx : ∀ i, 0 < x i)
    (hbox : ∀ i, P i ∈ int_box_two m)
    (hrank : ∃ i j, davenport_det (P i) (P j) ≠ 0)
    (h1 : (∑ i, x i*(P i).1)=0) (h2 : (∑ i,x i*(P i).2)=0)
    (hmin : ∀ y : Fin 5 → ℤ, (∀ i,0≤y i) → (∀ i,y i≤x i) →
      (∑ i,y i*(P i).1)=0 → (∑ i,y i*(P i).2)=0 → y=0 ∨ y=x)
    (hlen : 4*(m:ℤ)^2-2*m ≤ ∑ i,x i) :
    ∃ i j, 0 < davenport_det (P i) (P j) ∧
      (∑ k ∈ (Finset.univ.erase i).erase j,
        x k * ((((davenport_det (P j) (P k)).natAbs.gcd (davenport_det (P k) (P i)).natAbs).gcd
        (davenport_det (P i) (P j)).natAbs : ℕ) : ℤ)) ≤ davenport_det (P i) (P j) := by
  classical
  let c (i : Fin 5) := (x i).toNat
  have nat (i) : (c i:ℤ)=x i := Int.toNat_of_nonneg (hx i).le
  have cp (i) : 0 < c i := by have e := nat i;have h := hx i;omega
  have zero : (fun i => (c i:ℤ)) ∈ planar_five_integral_kernel P := by
    constructor <;> simp only [nat] <;> assumption
  have min : ∀ y ∈ planar_five_integral_kernel P,(∀ i,0 ≤ y i ∧ y i ≤ c i) → y=0 ∨ y=(fun i => (c i:ℤ)) := by
    intro y yy le
    simpa only [nat] using hmin y (fun i => (le i).1) (fun i => (nat i) ▸ (le i).2) yy.1 yy.2
  let L : ℤ := ∑ i,x i
  have len : ∑ i,(c i:ℤ)=L := by simp only [nat,L]
  have big : 2*(m:ℤ) < L := by
    change 4*(m:ℤ)^2-2*m ≤ L at hlen
    nlinarith only [hlen,mul_pos (show (0:ℤ) <  m by omega) (show (0:ℤ) <  m-1 by omega)]
  have nz (i) : P i ≠ 0 := by
    intro z
    let y (j : Fin 5) : ℤ := if j=i then 1 else 0
    have bounds (j) : 0 ≤ y j ∧ y j ≤ x j := by have pos := hx j;dsimp [y];split <;> omega
    have cases := hmin y (fun j => (bounds j).1) (fun j => (bounds j).2)
      (by simp [y,ite_mul,z]) (by simp [y,ite_mul,z])
    rcases cases with e|e
    · have h := congrFun e i;simp [y] at h
    · obtain ⟨j,ji⟩ := exists_ne i
      have h := congrFun e j;simp [y,ji] at h;have := hx j;omega
  obtain ⟨r,s,rank⟩ := hrank
  let w : Fin 5 → ℤ := fun _ => 1
  have point (i) : -(m:ℤ) ≤ (P i).1 ∧ (P i).1 ≤ m ∧ -(m:ℤ) ≤ (P i).2 ∧ (P i).2 ≤ m := by
    have h := hbox i
    simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at h
    exact ⟨h.1.1,h.1.2,h.2⟩
  have parallel (a b : Fin 5) (ab : a ≠ b) (z : davenport_det (P a) (P b) = 0) :
      ∃ u v : ℤ,u*(P a).1+v*(P b).1 = 0 ∧ u*(P a).2+v*(P b).2 = 0 ∧ 0  <  u*w a+v*w b ∧ u*w a+v*w b  <  L := by
    have h := big
    have decideSign (u v : ℤ) (xx : u*(P a).1+v*(P b).1 = 0) (yy : u*(P a).2+v*(P b).2 = 0)
        (ne : u+v ≠ 0) (lo : -(2*(m:ℤ)) ≤ u+v) (hi : u+v ≤ 2*(m:ℤ)) :
        ∃ u v : ℤ,u*(P a).1+v*(P b).1 = 0 ∧ u*(P a).2+v*(P b).2 = 0 ∧ 0  <  u*w a+v*w b ∧ u*w a+v*w b  <  L := by
      rcases lt_or_gt_of_ne ne with n|p
      · exact ⟨-u,-v,by linear_combination -xx,by linear_combination -yy,by simp [w];omega,by simp [w];omega⟩
      · exact ⟨u,v,xx,yy,by simpa [w] using p,by simp [w];omega⟩
    obtain ⟨ax,bx,ay,by'⟩ := point a
    obtain ⟨cx,dx,cy,dy⟩ := point b
    dsimp [davenport_det] at z
    by_cases eq : (P a).1 = (P b).1
    · have neq : (P a).2 ≠ (P b).2 := fun he => ab (hp (Prod.ext eq he))
      exact decideSign (P b).2 (-(P a).2) (by linear_combination z) (by ring) (by omega) (by omega) (by omega)
    · exact decideSign (P b).1 (-(P a).1) (by ring) (by linear_combination -z) (by omega) (by omega) (by omega)
  let gap (a b : Fin 5) := ∀ y ∈ planar_five_integral_kernel P,(∀ i,i ≠ a → i ≠ b → 0 ≤ y i ∧ y i ≤ c i) →
      (∑ i,y i) ≤ 0 ∨ L ≤ ∑ i,y i
  obtain ⟨a,b,ab,sel⟩ := five_point_atom_has_two_removable_coordinate_intervals P r s rank (fun i => (c i:ℤ))
    (fun i => by exact_mod_cast cp i) zero min w L (by simp [w,len]) (by omega)
  have rule : gap a b := by intro y yy le;simpa [w] using sel y yy le
  have nonzero : davenport_det (P a) (P b) ≠ 0 := by
    intro zz
    obtain ⟨u,v,xx,yy,pos,lt⟩ := parallel a b ab zz
    let y (i : Fin 5) := (if i=a then u else 0)+(if i=b then v else 0)
    have dot (f : Fin 5 → ℤ) : (∑ i,y i*f i)=u*f a+v*f b := by simp [y,add_mul,Finset.sum_add_distrib,ite_mul]
    have h := rule y ⟨(dot _).trans xx,(dot _).trans yy⟩ (by intro i ia ib;simp [y,ia,ib])
    have value : (∑ i,y i)=u+v := by simpa using dot (fun _ => 1)
    rw [value] at h;dsimp [w] at pos lt;omega
  have run (a b : Fin 5) (diff : a ≠ b) (dp : 0 < davenport_det (P a) (P b)) (g : gap a b) :=
    five_positive_removable_pair_weighted m hm P hp hbox c cp nz zero a b diff dp L len hlen g
  have solution : ∃ i j,0 < davenport_det (P i) (P j) ∧
      (∑ k ∈ (Finset.univ.erase i).erase j,(c k:ℤ)*(davenport_triangle_weight (P i) (P j) (P k):ℤ)) ≤ davenport_det (P i) (P j) := by
    rcases lt_or_gt_of_ne nonzero with neg|pos
    · exact run b a ab.symm (by dsimp [davenport_det] at neg ⊢;linarith)
        (fun y yy le => rule y yy (fun j ja jb => le j jb ja))
    · exact run a b ab pos rule
  simpa only [nat,davenport_triangle_weight] using solution
