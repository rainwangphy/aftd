import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.SubmultisetLiftsThroughMap
import AFTD.Kb.NumberTheory.IntegerAtomSignCountsProductLePositiveSum
import AFTD.Kb.NumberTheory.PlanarAtomSmallSumsOnDisjointBlocks
import AFTD.Kb.NumberTheory.SquareAtomLowMultiplicityTailIsUniformlySmall
import AFTD.Kb.NumberTheory.PlanarFrequentCoreSquareLengthBound
import AFTD.Kb.GameTheoryEconomics.Strict
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.Weight

/-!
# square_atom_unrestricted_asymptotic_upper_bound

Topic: elementary_number_theory   Node: ad67ae874bc0

Provenance: original. Related work: AFTD research on arXiv:2610.16562, Conjecture 1. Theorem 1 gives the sharp three-site value and the asymptotic lower bound for unrestricted support.

For every rational ε greater than zero there exists a natural number M such that, for all natural radii m at least M, every nonempty minimal zero-sum multiset S of integer pairs in the closed square [−m,m]² has cardinality less than (4+ε)m². Multiplicities and the number of distinct sites are unrestricted.
-/

section
open scoped BigOperators
namespace BoxScatter
open Multiset
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

private theorem split {α G : Type*} [AddCommGroup G] (P : α → G) (S : Multiset α)
    (zero : (S.map P).sum=0) :
    ∃ W : Multiset (Multiset α),W.sum=S ∧ ∀ U∈W,multiset_is_minimal_zero_sum (U.map P) := by
  classical
  by_cases h : S=0
  · exact ⟨0,by simp [h],by simp⟩
  let T:=S.powerset.toFinset.filter (fun U=>U≠0 ∧ (U.map P).sum=0)
  have mem (U) : U∈T ↔ U≤S ∧ U≠0 ∧ (U.map P).sum=0:=by simp [T]
  obtain ⟨U,u,best⟩:=T.exists_min_image Multiset.card ⟨S,(mem S).mpr ⟨le_rfl,h,zero⟩⟩
  obtain ⟨us,nn,uz⟩:=(mem U).mp u
  have ua : multiset_is_minimal_zero_sum (U.map P):=by
    refine ⟨by simpa using nn,uz,?_⟩
    intro R rs rn rz
    obtain ⟨V,vu,rfl⟩:=submultiset_lifts_through_map P U R rs
    have vn : V≠0:=by intro e;simp [e] at rn
    have sm:=best V ((mem V).mpr ⟨vu.trans us,vn,rz⟩)
    have : V=U:=eq_of_le_of_card_le vu sm
    rw [this]
  obtain ⟨R,r⟩:=Multiset.le_iff_exists_add.mp us
  have small : R<S:=by rw [r];exact lt_add_of_pos_left _ (lt_of_le_of_ne (zero_le _) nn.symm)
  have rz : (R.map P).sum=0:=by rw [r,map_add,sum_add,uz,zero_add] at zero;exact zero
  obtain ⟨W,e,a⟩:=split P R rz
  exact ⟨U ::ₘ W,by rw [sum_cons,e,r],fun V hv=>by
    rcases mem_cons.mp hv with eq|w
    · exact eq.symm ▸ ua
    · exact a V w⟩
termination_by S.card
decreasing_by exact card_lt_card small

private theorem side {α : Type*} [AddCommMonoid α] (f : α →+ ℤ) (U : Multiset α) :
    (U.map f).sum=f U.sum:=by
  induction U using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih]

private theorem map_atom (S : Multiset (ℤ×ℤ)) (atom : multiset_is_minimal_zero_sum S)
    (W : Multiset (Multiset (ℤ×ℤ))) (total : W.sum=S)
    (f g : (ℤ×ℤ) →+ ℤ) (ker : ∀ p,f p=0 → g p=0 → p=0)
    (blocks : ∀ U∈W,multiset_is_minimal_zero_sum (U.map g)) :
    multiset_is_minimal_zero_sum (W.map (fun V=> f V.sum)):=by
  have whole (A : Multiset (Multiset (ℤ×ℤ))) : (A.map (fun V=> f V.sum)).sum=f A.sum.sum:=by
    induction A using Multiset.induction_on with
    | empty => simp
    | cons U W ih => simp [ih]
  have inj (A : Multiset (Multiset (ℤ×ℤ))) (aw : A≤W) (e : A.sum=0) : A=0:=by
    by_contra bad
    obtain ⟨U,hU⟩:=Multiset.exists_mem_of_ne_zero bad
    obtain ⟨B,rfl⟩:=exists_cons_of_mem hU
    have n : U≠0:=by
      have b:=(blocks U (mem_of_le aw hU)).1
      simpa using b
    rw [sum_cons] at e
    have:=congrArg Multiset.card e
    rw [card_add,card_zero] at this
    exact n (card_eq_zero.mp (by omega))
  have wn : W≠0:=by intro e;exact atom.1 (by rw [←total,e,sum_zero])
  refine ⟨by simpa using wn,by rw [whole,total,atom.2.1,_root_.map_zero],?_⟩
  intro T tw tn tz
  obtain ⟨A,aw,rfl⟩:=submultiset_lifts_through_map _ W T tw
  have z : g A.sum.sum=0:=by
    clear tn tz tw
    induction A using Multiset.induction_on with
    | empty => simp
    | @cons U A ih =>
      have e:=(blocks U (mem_of_le aw (mem_cons_self ..))).2.1
      rw [side] at e
      rw [sum_cons,sum_add,_root_.map_add,e,ih ((le_cons_self ..).trans aw),zero_add]
  rw [whole] at tz
  obtain ⟨B,h⟩:=Multiset.le_iff_exists_add.mp aw
  have s : S=A.sum+B.sum:=by rw [←total,h,sum_add]
  have nz : A.sum≠0:=by intro e;rw [inj A aw e,Multiset.map_zero] at tn;exact tn rfl
  have e:=atom.2.2 _ (show A.sum≤S by rw [s];exact Multiset.le_add_right _ _) nz (ker _ tz z)
  have bn : B.sum=0:=add_left_cancel (by rw [←s,e,add_zero])
  rw [inj B (by rw [h];exact Multiset.le_add_left _ _) bn,add_zero] at h
  rw [←h]

private theorem coord (m : ℕ) (p : ℤ×ℤ) (box : p∈int_box_two m) :
    |p.1|≤ m ∧ |p.2|≤ m:=by simpa only [int_box_two,Finset.mem_product,Finset.mem_Icc,abs_le] using box

private def cross (v : ℤ×ℤ) : (ℤ×ℤ) →+ ℤ where
  toFun := davenport_det v
  map_zero' := by simp [davenport_det]
  map_add' := by intro p q; simp [davenport_det];ring

private theorem dual (v : ℤ×ℤ) (nv : v≠0) :
    ∃ (w : ℤ×ℤ) (f : (ℤ×ℤ) →+ ℤ), f w=1 ∧ 0<f v ∧
      ∀ p,davenport_det v p=0 → cross w p=0:=by
  let k:ℤ:=Int.gcd v.1 v.2
  obtain ⟨x,hx⟩:=Int.gcd_dvd_left v.1 v.2
  obtain ⟨y,hy⟩:=Int.gcd_dvd_right v.1 v.2
  change v.1=k*x at hx
  change v.2=k*y at hy
  have k0 : k≠0:=by intro h;exact nv (Prod.ext (by simpa [h] using hx) (by simpa [h] using hy))
  let r:=Int.gcdA v.1 v.2
  let s:=Int.gcdB v.1 v.2
  let f : (ℤ×ℤ) →+ ℤ:=
    { toFun:=fun p=>p.1*r+p.2*s
      map_zero':=by simp
      map_add':=by intros;simp;ring }
  have e : k=v.1*r+v.2*s:=Int.gcd_eq_gcd_ab _ _
  refine ⟨(x,y),f,?_,?_,?_⟩
  · change x*r+y*s=1
    apply mul_left_cancel₀ k0
    linear_combination -e - r*hx - s*hy
  · change 0<v.1*r+v.2*s
    rw [←e];exact lt_of_le_of_ne (Int.natCast_nonneg _) k0.symm
  · intro p h
    change x*p.2-y*p.1=0
    apply mul_left_cancel₀ k0
    unfold davenport_det at h
    linear_combination h-p.2*hx+p.1*hy

private theorem unit (w p : ℤ×ℤ) (f : (ℤ×ℤ) →+ ℤ)
    (norm : f w=1) (h : cross w p=0) : p=f p • w:=by
  have base : p.1 • w=w.1 • p ∧ p.2 • w=w.2 • p:=by
    change w.1*p.2-w.2*p.1=0 at h
    constructor <;> ext <;> simp [smul_eq_mul] <;> nlinarith
  have one:=congrArg f base.1
  have two:=congrArg f base.2
  simp only [map_zsmul,norm,smul_eq_mul,mul_one] at one two
  ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> nlinarith

end BoxScatter

open scoped BigOperators
namespace BoxScatter
open Multiset
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
private theorem lengths (S : Multiset (ℤ×ℤ)) (m : ℕ) (box : ∀ p∈S,p∈int_box_two m) :
    |S.sum.1|≤(S.card:ℤ)*m ∧ |S.sum.2|≤(S.card:ℤ)*m:=by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons p T ih =>
    have hp:=coord m p (box p (mem_cons_self ..))
    have h:=ih (fun r hr=>box r (mem_cons_of_mem hr))
    simp only [sum_cons,Prod.fst_add,Prod.snd_add,card_cons,Nat.cast_add,Nat.cast_one]
    exact ⟨(abs_add_le ..).trans (by linarith [hp.1,h.1]),(abs_add_le ..).trans (by linarith [hp.2,h.2])⟩

private theorem one (T : Multiset (ℤ×ℤ)) (g : (ℤ×ℤ) →+ ℤ)
    (atom : multiset_is_minimal_zero_sum (T.map g)) (p : ℤ×ℤ) (hp : p∈T) (z : g p=0) : T={p}:=by
  have eq:=atom.2.2 {g p} (singleton_le.mpr (mem_map.mpr ⟨p,hp,rfl⟩)) (by simp) (by simp [z])
  have l:=congrArg card eq
  rw [card_singleton,card_map] at l
  exact (eq_of_le_of_card_le (singleton_le.mpr hp) (by rw [card_singleton,l])).symm

private theorem block (w : ℤ×ℤ) (f : (ℤ×ℤ) →+ ℤ) (norm : f w=1)
    (m : ℕ) (mp : 0< m) (T : Multiset (ℤ×ℤ)) (box : ∀ p∈T,p∈int_box_two m)
    (atom : multiset_is_minimal_zero_sum (T.map (cross w))) : |f T.sum|≤2*(m:ℤ)^2:=by
  let g:=cross w
  have z : g T.sum=0:=by rw [←side];exact atom.2.1
  have id:=unit w T.sum f norm z
  by_cases has : ∃ p∈T,g p=0
  · obtain ⟨p,hp,h⟩:=has
    have b:=coord m p (box p hp)
    have e:=one T g atom p hp h
    rw [e,sum_singleton] at id ⊢
    have ne : w≠0:=by intro t;simp [t] at norm
    have axis : 1≤|w.1| ∨ 1≤|w.2|:=by
      by_contra! no
      exact ne (Prod.ext (abs_eq_zero.mp (le_antisymm (by omega) (abs_nonneg w.1))) (abs_eq_zero.mp (le_antisymm (by omega) (abs_nonneg w.2))))
    have cap : |f p|≤ m:=by
      rcases axis with h|h
      · have x:=congrArg Prod.fst id
        simp only [Prod.smul_fst,smul_eq_mul] at x
        have u:=b.1
        rw [x,abs_mul] at u
        exact (le_mul_of_one_le_right (abs_nonneg _) h).trans u
      · have x:=congrArg Prod.snd id
        simp only [Prod.smul_snd,smul_eq_mul] at x
        have u:=b.2
        rw [x,abs_mul] at u
        exact (le_mul_of_one_le_right (abs_nonneg _) h).trans u
    nlinarith [show (1:ℤ)≤ m by omega]
  push Not at has
  let P:=T.filter (fun p=>0<g p)
  let N:=T.filter (fun p=>g p<0)
  have part : T=P+N:=by
    have e : N=T.filter (fun p=>¬0<g p):=by
      apply filter_congr;intro p hp;have nz:=has p hp;omega
    rw [e];exact (filter_add_not _ T).symm
  have sign:=integer_atom_sign_counts_product_le_positive_sum _ atom
  rw [filter_map,filter_map,card_map,card_map,side] at sign
  change (P.card:ℤ)*N.card≤g P.sum at sign
  have pos : 0<g P.sum:=by
    by_cases pn : P=0
    · have tn : T≠0:=by simpa using atom.1
      obtain ⟨p,hp⟩:=exists_mem_of_ne_zero tn
      have eq : T=N:=by simpa [pn] using part
      have neg (x) (hx : x∈T) : g x≤-1:=by
        have u : g x<0:=(mem_filter.mp (show x∈N by rw [←eq];exact hx)).2
        omega
      have s:=Multiset.sum_le_card_nsmul (T.map g) (-1) (by
        intro a ha;obtain ⟨x,hx,rfl⟩:=mem_map.mp ha;exact neg x hx)
      rw [side,z,card_map,nsmul_eq_mul] at s
      have:=card_pos_iff_exists_mem.mpr ⟨p,hp⟩
      omega
    obtain ⟨p,hp⟩:=exists_mem_of_ne_zero pn
    obtain ⟨U,e⟩:=exists_cons_of_mem hp
    have positive (q) (hq : q∈P) : 0<g q:=(mem_filter.mp hq).2
    have u : 0≤g U.sum:=by
      rw [←side];apply Multiset.sum_nonneg
      intro x hx;obtain ⟨q,hq,rfl⟩:=mem_map.mp hx
      exact (positive q (by rw [e];exact mem_cons_of_mem hq)).le
    rw [e,sum_cons,_root_.map_add]
    exact add_pos_of_pos_of_nonneg (positive p hp) u
  have cr : davenport_det P.sum N.sum= -(f T.sum)*(g P.sum):=by
    have lhs : davenport_det P.sum T.sum=davenport_det P.sum N.sum:=by
      rw [part,sum_add]
      simp [davenport_det];ring
    rw [←lhs]
    conv_lhs => rw [id]
    change davenport_det P.sum _= -(f T.sum)*davenport_det w P.sum
    simp [davenport_det,smul_eq_mul];ring
  have bp:=lengths P m (fun p hp=>box p (mem_filter.mp hp).1)
  have bn:=lengths N m (fun p hp=>box p (mem_filter.mp hp).1)
  have estimate : |davenport_det P.sum N.sum|≤(2*(m:ℤ)^2)*((P.card:ℤ)*N.card):=by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul bp.1 bn.2 (abs_nonneg _) (by positivity),
      mul_le_mul bp.2 bn.1 (abs_nonneg _) (by positivity)]
  rw [cr,abs_mul,abs_neg,abs_of_pos pos] at estimate
  exact le_of_mul_le_mul_right (estimate.trans (mul_le_mul_of_nonneg_left sign (by positivity))) pos

private theorem sign_count (R : Multiset ℤ) (a : multiset_is_minimal_zero_sum R)
    (B : ℤ) (bp : 0≤B) (b : ∀ x∈R,|x|≤B) : ((R.filter (fun x=>0<x)).card:ℤ)≤B:=by
  by_cases z : 0∈R
  · have e:=a.2.2 {0} (singleton_le.mpr z) (by simp) (by simp)
    rw [←e];simpa [Multiset.filter_singleton] using bp
  let P:=R.filter (fun p=>0<p)
  let N:=R.filter (fun p=>p<0)
  have e : R=P+N:=by
    have h : N=R.filter (fun p=>¬0<p):=by
      apply filter_congr;intro p hp;have : p≠0:=fun ep=>z (ep ▸ hp);omega
    rw [h];exact (filter_add_not _ R).symm
  have part:=a.2.1
  rw [e,sum_add] at part
  have lower : ∀ S≤N,-B*(S.card:ℤ)≤S.sum:=by
    intro S u
    induction S using Multiset.induction_on with
    | empty => simp
    | @cons x S ih =>
      have v:=abs_le.mp (b x (mem_filter.mp (mem_of_le u (mem_cons_self ..))).1)
      have q:=ih ((le_cons_self _ _).trans u)
      rw [sum_cons,card_cons,Nat.cast_add,Nat.cast_one];linarith
  have hi:=integer_atom_sign_counts_product_le_positive_sum _ a
  change (P.card:ℤ)*N.card≤P.sum at hi
  by_cases n : N=0
  · have p : (P.card:ℤ)≤P.sum:=by
      suffices ∀ V : Multiset ℤ,(∀ x∈V,1≤x) → (V.card:ℤ)≤V.sum from this P (fun _ hx=>(mem_filter.mp hx).2)
      intro V
      induction V using Multiset.induction_on with
      | empty => simp
      | @cons x T ih =>
        intro h
        have v:=ih (fun q u=>h q (mem_cons_of_mem u))
        have:=h x (mem_cons_self ..)
        rw [card_cons,sum_cons,Nat.cast_add,Nat.cast_one];omega
    rw [n,sum_zero,add_zero] at part
    change (P.card:ℤ)≤B
    omega
  have nz : 0<(N.card:ℤ):=by exact_mod_cast card_pos.mpr n
  exact le_of_mul_le_mul_right (hi.trans (by linarith [lower N le_rfl])) nz

open Multiset

private theorem square_atom_has_at_most_two_radius_squared_occurrences_on_one_ray
    (m : ℕ) (mp : 0< m) (v : ℤ×ℤ) (nv : v≠0) (R O : Multiset (ℤ×ℤ))
    (box : ∀ p∈R+O,p∈int_box_two m) (atom : multiset_is_minimal_zero_sum (R+O))
    (line : ∀ p∈R,davenport_det v p=0)
    (ray : ∀ p∈R,0<v.1*p.1+v.2*p.2) :
    R.card≤2*m^2:=by
  obtain ⟨w,f,norm,positive,ker⟩:=dual v nv
  let g:=cross w
  have inj (p : ℤ×ℤ) (fp : f p=0) (gp : g p=0) : p=0:=by
    simpa [fp] using unit w p f norm gp
  have good (p) (hp : p∈R) : g p=0 ∧ 0<f p:=by
    have gp:=ker p (line p hp)
    have ev:=unit w v f norm (ker v (by dsimp [davenport_det];ring))
    have et:=unit w p f norm gp
    refine ⟨gp,?_⟩
    by_contra! neg
    have h:=ray p hp
    conv at h => rhs;rw [ev,et]
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at h
    have e:=mul_nonpos_of_nonneg_of_nonpos positive.le neg
    nlinarith only [h,mul_nonpos_of_nonpos_of_nonneg e (add_nonneg (sq_nonneg w.1) (sq_nonneg w.2))]
  obtain ⟨W,eq,blocks⟩:=BoxScatter.split g (R+O) (by rw [side,atom.2.1,_root_.map_zero])
  have a:=map_atom (R+O) atom W eq f g inj blocks
  have b (x) (hx : x∈W.map (fun V=>f V.sum)) : |x|≤2*(m:ℤ)^2:=by
    obtain ⟨U,hu,rfl⟩:=mem_map.mp hx
    apply block w f norm m mp U _ (blocks U hu)
    obtain ⟨T,rfl⟩:=exists_cons_of_mem hu
    intro p hp;apply box;rw [←eq,sum_cons]
    exact mem_add.mpr (Or.inl hp)
  let hit:=fun p=>g p=0 ∧ 0<f p
  have comp (T : Multiset (Multiset (ℤ×ℤ))) (tw : T≤W) :
      (T.sum.filter hit).card≤((T.map (fun V=>f V.sum)).filter (fun x=>0<x)).card:=by
    induction T using Multiset.induction_on with
    | empty => simp
    | @cons U T ih =>
      have tail:=ih ((le_cons_self ..).trans tw)
      have unit : (U.filter hit).card≤(({f U.sum} : Multiset ℤ).filter (fun x=>0<x)).card:=by
        by_cases non : U.filter hit=0
        · simp [non]
        obtain ⟨p,hp⟩:=exists_mem_of_ne_zero non
        obtain ⟨u,z,fp⟩:=mem_filter.mp hp
        have e:=one U g (blocks U (mem_of_le tw (mem_cons_self ..))) p u z
        rw [e,sum_singleton]
        exact (card_le_card (filter_le _ _)).trans (by simp [Multiset.filter_singleton,fp])
      rw [sum_cons,filter_add,card_add,←singleton_add,Multiset.map_add,filter_add,card_add,map_singleton]
      exact Nat.add_le_add unit tail
  have sub:=comp W le_rfl
  rw [eq,filter_add,card_add,filter_eq_self.mpr good] at sub
  have cap : ((W.map (fun V=> f V.sum)).filter (fun x=>0<x)).card≤2*m^2:=by
    exact_mod_cast sign_count _ a _ (by positivity) b
  omega

end BoxScatter
end

section
open scoped BigOperators
namespace ScatterRounding
set_option maxHeartbeats 1400000
set_option maxRecDepth 9000
variable {ι : Type*}

private theorem direction (s : Finset ι) (P Q : ι → ℚ) (many : 3< s.card) :
    ∃ f : ι → ℚ, (∑ i ∈ s,f i)=0 ∧ (∑ i ∈ s,P i*f i)=0 ∧ (∑ i ∈ s,Q i*f i)=0 ∧
      ∃ i∈s, f i≠0 := by
  classical
  let A : ι → Fin 3 → ℚ := fun i => ![1,P i,Q i]
  have dep : ¬ LinearIndepOn ℚ A (s : Set ι) := by
    intro ind
    have h : s.card≤Module.finrank ℚ (Fin 3 → ℚ) := by simpa using LinearIndependent.fintype_card_le_finrank ind
    have eq : Module.finrank ℚ (Fin 3 → ℚ)=3:=by simp
    omega
  obtain ⟨f,eq,ne⟩:=not_linearIndepOn_finset_iff.mp dep
  refine ⟨f,?_,?_,?_,ne⟩
  · simpa [Finset.sum_apply,A] using congrFun eq 0
  · simpa [Finset.sum_apply,A,mul_comm] using congrFun eq 1
  · simpa [Finset.sum_apply,A,mul_comm] using congrFun eq 2

private theorem edge (s : Finset ι) (x f : ι → ℚ) (small : ∀ i∈s,0< x i ∧ x i<1)
    (ne : ∃ i∈s,f i≠0) :
    ∃ t : ℚ,(∀ i∈s,0≤ x i+t*f i ∧ x i+t*f i≤1) ∧
       ∃ i∈s,x i+t*f i=0 ∨ x i+t*f i=1:=by
  classical
  let r := fun i => if 0< f i then (1-x i)/f i else x i/(-f i)
  let T:=s.filter (fun i=> f i≠0)
  obtain ⟨k,hk,nk⟩:=ne
  obtain ⟨j,hj,best⟩:=T.exists_min_image r ⟨k,Finset.mem_filter.mpr ⟨hk,nk⟩⟩
  obtain ⟨js,nj⟩:=Finset.mem_filter.mp hj
  obtain ⟨xj,yj⟩:=small j js
  have step : 0< r j ∧ (x j+r j*f j=0 ∨ x j+r j*f j=1):=by
    dsimp [r];split <;> rename_i c
    · rw [div_mul_cancel₀ _ c.ne']
      exact ⟨div_pos (by linarith) c,Or.inr (by ring)⟩
    · have h : 0< -f j:=by rcases nj.lt_or_gt with a|b <;> linarith
      exact ⟨div_pos xj h,Or.inl (by linarith only [div_mul_cancel₀ (x j) h.ne'])⟩
  refine ⟨r j,?_,j,js,step.2⟩
  intro i hi
  obtain ⟨xp,xl⟩:=small i hi
  by_cases z : f i=0
  · simpa [z] using And.intro xp.le xl.le
  have h:=best i (Finset.mem_filter.mpr ⟨hi,z⟩)
  rcases lt_or_gt_of_ne z with neg|pos
  · have n : 0< -f i:=by linarith
    have e : r j≤ x i/(-f i):=by simpa only [show r i=x i/(-f i) by simp [r,not_lt.mpr neg.le]] using h
    constructor <;> linarith [(le_div_iff₀ n).mp e,mul_neg_of_pos_of_neg step.1 neg]
  · have e : r j≤(1-x i)/f i:=by simpa only [show r i=(1-x i)/f i by simp [r,pos]] using h
    constructor <;> linarith [(le_div_iff₀ pos).mp e,mul_pos step.1 pos]

private theorem round (s : Finset ι) (P Q x : ι → ℚ)
    (bound : ∀ i∈s,0≤ x i ∧ x i≤1) :
    ∃ y : ι → ℚ,(∀ i∈s,0≤ y i ∧ y i≤1) ∧
      (∑ i∈s,y i)=∑ i∈s,x i ∧ (∑ i∈s,P i*y i)=∑ i∈s,P i*x i ∧
      (∑ i∈s,Q i*y i)=∑ i∈s,Q i*x i ∧
      (s.filter (fun i=>0< y i ∧ y i<1)).card≤3:=by
  classical
  let F := fun y : ι → ℚ => s.filter (fun i=>0< y i ∧ y i<1)
  let ok := fun y : ι → ℚ => (∀ i∈s,0≤ y i ∧ y i≤1) ∧
      (∑ i∈s,y i)=∑ i∈s,x i ∧ (∑ i∈s,P i*y i)=∑ i∈s,P i*x i ∧
      (∑ i∈s,Q i*y i)=∑ i∈s,Q i*x i
  have ex : ∃ n,∃ y,ok y ∧ (F y).card=n:=⟨_,x,⟨bound,rfl,rfl,rfl⟩,rfl⟩
  obtain ⟨y,⟨b,l,u,v⟩,card⟩:=Nat.find_spec ex
  refine ⟨y,b,l,u,v,?_⟩
  by_contra! many
  let S:=F y
  obtain ⟨f,hf,pf,qf,ne⟩:=direction S P Q many
  obtain ⟨t,valid,j,hj,eq⟩:=edge S y f (fun i hi=>(Finset.mem_filter.mp hi).2) ne
  let z:=fun i => y i+(if i∈S then t*f i else 0)
  have zmem (i) (h : i∈S) : z i=y i+t*f i:=by simp [z,h]
  have zn (i) (h : i∉S) : z i=y i:=by simp [z,h]
  have zero (U : ι → ℚ) (e : (∑ i∈S,U i*f i)=0) :
      (∑ i∈s,U i*z i)=(∑ i∈s,U i*y i):=by
    simp only [z,mul_add,mul_ite,mul_zero,Finset.sum_add_distrib,←Finset.sum_filter]
    have same : s.filter (fun i=> i∈S)=S:=Finset.filter_mem_eq_inter .. |>.trans
      (Finset.inter_eq_right.mpr (Finset.filter_subset ..))
    rw [same]
    simp_rw [mul_left_comm (U _) t]
    rw [←Finset.mul_sum,e,mul_zero,add_zero]
  have oz : ok z:=by
    refine ⟨?_,?_,(zero P pf).trans u,(zero Q qf).trans v⟩
    · intro i hi;by_cases h : i∈S
      · rw [zmem i h];exact valid i h
      · rw [zn i h];exact b i hi
    · apply Eq.trans _ l
      simpa using zero (fun _=>1) (by simpa using hf)
  have ss : F z ⊂ S:=by
    constructor
    · intro i hi
      by_contra hn
      obtain ⟨h,lt⟩:=Finset.mem_filter.mp hi
      rw [zn i hn] at lt
      exact hn (Finset.mem_filter.mpr ⟨h,lt⟩)
    · intro incl
      have h:=(Finset.mem_filter.mp (incl hj)).2
      rw [zmem j hj] at h
      rcases eq with e|e <;> linarith
  have less:=Finset.card_lt_card ss
  exact less.not_ge (card.trans_le (Nat.find_min' ex ⟨z,oz,rfl⟩))
end ScatterRounding

namespace BoxScatter
open Multiset
open scoped BigOperators
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000
private def planar_anchor_lattice (a b : ℤ×ℤ) : Submodule ℤ (Fin 2 → ℤ) :=
  LinearMap.range (Matrix.toLin' (!![a.1,b.1;a.2,b.2] : Matrix (Fin 2) (Fin 2) ℤ))

private theorem planar_anchor_lattice_mem (a b p : ℤ×ℤ) :
    ![p.1,p.2] ∈ planar_anchor_lattice a b ↔
      ∃ u v : ℤ,p.1=u*a.1+v*b.1 ∧ p.2=u*a.2+v*b.2 := by
  change (∃ w : Fin 2 → ℤ,Matrix.toLin' (!![a.1,b.1;a.2,b.2] : Matrix (Fin 2) (Fin 2) ℤ) w=_) ↔ _
  constructor
  · rintro ⟨w,he⟩
    have h0 := congrFun he 0
    have h1 := congrFun he 1
    simp [Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at h0 h1
    exact ⟨w 0,w 1,by linarith only [h0],by linarith only [h1]⟩
  · rintro ⟨u,v,h0,h1⟩
    refine ⟨![u,v],?_⟩
    funext i;fin_cases i <;> simp [Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> linarith only [h0,h1]

private theorem planar_anchor_quotient_card (a b : ℤ×ℤ) (hd : davenport_det a b ≠ 0) :
    Nat.card ((Fin 2 → ℤ) ⧸ planar_anchor_lattice a b)=(davenport_det a b).natAbs := by
  classical
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![a.1,b.1;a.2,b.2]
  let f := Matrix.toLin' A
  have det : A.det=davenport_det a b := by simp [A,Matrix.det_fin_two,davenport_det,mul_comm]
  have inj : Function.Injective f := Matrix.mulVec_injective_of_det_ne_zero (det ▸ hd)
  let e := LinearEquiv.ofInjective f inj
  have H := Submodule.natAbs_det_equiv (LinearMap.range f) e
  change (LinearMap.det f).natAbs=Nat.card ((Fin 2 → ℤ) ⧸ planar_anchor_lattice a b) at H
  rw [LinearMap.det_toLin',det] at H
  exact H.symm


private def proper_multiset_subsums {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (T : Multiset G) : Finset G := T.powerset.toFinset.filter (fun U => U ≠ T) |>.image Multiset.sum

private theorem mem_proper_multiset_subsums {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (T : Multiset G) (v : G) : v ∈ proper_multiset_subsums T ↔ ∃ U < T,U.sum=v := by
  simp only [proper_multiset_subsums,Finset.mem_image,Finset.mem_filter,Multiset.mem_toFinset,
    Multiset.mem_powerset,lt_iff_le_and_ne]

private theorem atom_proper_subsums_card_superadditive {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S T : Multiset G) (hfree : ∀ U < S+T,U.sum=0 → U=0) :
    (proper_multiset_subsums S).card+(proper_multiset_subsums T).card ≤
      (proper_multiset_subsums (S+T)).card := by
  classical
  let A := proper_multiset_subsums S
  let B := (proper_multiset_subsums T).image (fun t => S.sum+t)
  have sub : A ∪ B ⊆ proper_multiset_subsums (S+T) := by
    intro z hz
    rcases Finset.mem_union.mp hz with a|b
    · obtain ⟨U,hU,eU⟩ := (mem_proper_multiset_subsums ..).mp a
      exact (mem_proper_multiset_subsums ..).mpr ⟨U,hU.trans_le (Multiset.le_add_right _ _),eU⟩
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp b
      obtain ⟨V,hV,rfl⟩ := (mem_proper_multiset_subsums ..).mp ht
      exact (mem_proper_multiset_subsums ..).mpr ⟨S+V,add_lt_add_right hV _,Multiset.sum_add ..⟩
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro z hz hb
    obtain ⟨U,hU,eU⟩ := (mem_proper_multiset_subsums ..).mp hz
    obtain ⟨t,ht,et⟩ := Finset.mem_image.mp hb
    obtain ⟨V,hV,ev⟩ := (mem_proper_multiset_subsums ..).mp ht
    let Q := S-U
    have part : Q+U=S := tsub_add_cancel_of_le hU.le
    have qs := congrArg Multiset.sum part
    rw [Multiset.sum_add] at qs
    have qz : (Q+V).sum=0 := by
      rw [Multiset.sum_add]
      apply add_left_cancel (a:=U.sum)
      calc
        _ = S.sum+V.sum := by rw [←qs]; abel
        _ = U.sum := by rw [ev]; exact et.trans eU.symm
        _ = U.sum+0 := (add_zero _).symm
    have qle : Q ≤ S := by rw [←part];exact Multiset.le_add_right _ _
    have qzero := hfree (Q+V) (add_lt_add_of_le_of_lt qle hV) qz
    have q0 : Q=0 := le_antisymm (by simpa only [qzero] using Multiset.le_add_right Q V) (Multiset.zero_le _)
    rw [q0,zero_add] at part
    exact hU.ne part
  have cardB : B.card=(proper_multiset_subsums T).card :=
    Finset.card_image_of_injective _ (fun _ _ e => add_left_cancel e)
  have H := Finset.card_le_card sub
  rwa [Finset.card_union_of_disjoint dis,cardB] at H

private theorem atom_proper_subsums_card_ge_length {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Multiset G) (hfree : ∀ U < S,U.sum=0 → U=0) : S.card ≤ (proper_multiset_subsums S).card := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons a S ih =>
    have eq : a ::ₘ S = S+{a} := by rw [←Multiset.singleton_add,add_comm]
    rw [eq] at hfree ⊢
    have le : S ≤ S+{a} := Multiset.le_add_right _ _
    have old := ih (fun U h => hfree U (h.trans_le le))
    have mem : (0:G) ∈ proper_multiset_subsums {a} := (mem_proper_multiset_subsums ..).mpr
      ⟨0,lt_of_le_of_ne (Multiset.zero_le _) (by simp),by simp⟩
    have card := Finset.card_pos.mpr ⟨_,mem⟩
    have h := atom_proper_subsums_card_superadditive S {a} hfree
    simp only [Multiset.card_add,Multiset.card_singleton];omega



private theorem parts (a b : ℤ×ℤ) (ne : davenport_det a b≠0)
    (O : Multiset (ℤ×ℤ)) (x y : ℕ)
    (zero : (replicate x a+replicate y b+O).sum=0) :
    ∃ (n : ℕ) (U : Fin n → Multiset (ℤ×ℤ)) (r s : Fin n → ℤ), (∑ i,U i)=O ∧
      (∀ i, ((U i).card:ℤ)≤ |davenport_det a b|) ∧
      (∀ i,(U i).sum.1+r i*a.1+s i*b.1=0) ∧ (∀ i,(U i).sum.2+r i*a.2+s i*b.2=0):=by
  classical
  let H := planar_anchor_lattice a b
  let G := (Fin 2 → ℤ) ⧸ H
  have cardG : Nat.card G = (davenport_det a b).natAbs := planar_anchor_quotient_card a b ne
  letI : Finite G := Nat.finite_of_card_ne_zero (by rw [cardG];exact Int.natAbs_ne_zero.mpr ne)
  letI : Fintype G := Fintype.ofFinite G
  letI : DecidableEq G := Classical.decEq _
  have cardEq : Fintype.card G = (davenport_det a b).natAbs := by rwa [← Nat.card_eq_fintype_card]
  let phase (p : ℤ×ℤ) : G := H.mkQ ![p.1,p.2]
  have mapSum (V : Multiset (ℤ×ℤ)) : (V.map phase).sum=phase V.sum := by
    induction V using Multiset.induction_on with
    | empty =>
      change 0 = H.mkQ ![0,0]
      rw [show (![0,0] : Fin 2 → ℤ) = 0 by funext i;fin_cases i <;> rfl,_root_.map_zero]
    | @cons v V ih =>
      rw [map_cons,sum_cons,sum_cons,ih]
      dsimp only [phase]
      rw [← _root_.map_add]
      congr 1;funext i;fin_cases i <;> rfl
  have phaseZero (p : ℤ×ℤ) : phase p=0 ↔ ∃ u v : ℤ,p.1=u*a.1+v*b.1 ∧ p.2=u*a.2+v*b.2 := by
    dsimp only [phase];rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero];exact planar_anchor_lattice_mem ..
  have z : (O.map phase).sum=0:=by
    rw [mapSum,phaseZero]
    simp only [sum_add,sum_replicate] at zero
    have p:=congrArg Prod.fst zero
    have q:=congrArg Prod.snd zero
    simp only [Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero,Prod.smul_fst,Prod.smul_snd] at p q
    simp only [nsmul_eq_mul] at p q
    exact ⟨-x,-y,by linarith,by linarith⟩
  obtain ⟨W,tot,atoms⟩:=BoxScatter.split phase O z
  let n:=W.toList.length
  let U : Fin n → Multiset (ℤ×ℤ):=W.toList.get
  have e : (∑ i,U i)=O:=by
    rw [←Fin.sum_ofFn,show List.ofFn U = W.toList from List.ofFn_get _]
    simpa using tot
  have at' (i) : multiset_is_minimal_zero_sum ((U i).map phase):=by
    apply atoms
    change W.toList.get i ∈ W
    rw [←Multiset.mem_toList];exact List.get_mem W.toList i
  have lift (i) := (phaseZero (U i).sum).mp ((mapSum _).symm.trans (at' i).2.1)
  choose r s h using lift
  refine ⟨n,U,-r,-s,e,?_,fun i=>by simp only [Pi.neg_apply];linarith [(h i).1],
    fun i=>by simp only [Pi.neg_apply];linarith [(h i).2]⟩
  intro i
  have free (V : Multiset G) (le : V< (U i).map phase) (z : V.sum=0) : V=0:=by
    by_contra vn;exact le.ne ((at' i).2.2 _ le.le vn z)
  have len:=(atom_proper_subsums_card_ge_length ((U i).map phase) free).trans (Finset.card_le_univ _)
  rw [card_map,cardEq] at len
  simpa [Int.natCast_natAbs] using (Int.ofNat_le.mpr len)

private theorem half {n : ℕ} (P Q : Fin n → ℤ) (B : ℤ) (bp : 0≤B)
    (p : ∀ i,|P i|≤B) (q : ∀ i,|Q i|≤B) :
    ∃ S : Finset (Fin n), |2*(∑ i∈S,P i)-∑ i,P i|≤6*B ∧ |2*(∑ i∈S,Q i)-∑ i,Q i|≤6*B:=by
  classical
  obtain ⟨y,b,_,eq,eq',size⟩:=ScatterRounding.round Finset.univ (fun i=>(P i:ℚ)) (fun i=>(Q i:ℚ))
    (fun _=>1/2) (by intros;norm_num)
  let F:=Finset.univ.filter (fun i=>0< y i ∧ y i<1)
  let S:=Finset.univ.filter (fun i=>y i=1)
  have cap (R : Fin n → ℤ) (small : ∀ i,|R i|≤B)
      (e : (∑ i,(R i:ℚ)*y i)=∑ i,(R i:ℚ)*(1/2)) : |2*(∑ i∈S,R i)-∑ i,R i|≤6*B:=by
    have err : |∑ i∈F,(R i:ℚ)*y i|≤3*B:=by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      refine (Finset.sum_le_sum (g:=fun _=>(B:ℚ)) ?_).trans ?_
      · intro i hi
        have t:=b i (Finset.mem_univ _)
        rw [abs_mul,abs_of_nonneg t.1]
        exact (mul_le_of_le_one_right (abs_nonneg _) t.2).trans (by exact_mod_cast small i)
      · rw [Finset.sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by exact_mod_cast bp)
        exact_mod_cast (show F.card≤3 from size)
    have ee : (∑ i,(R i:ℚ)*y i)=(∑ i∈S,(R i:ℚ))+(∑ i∈F,(R i:ℚ)*y i):=by
      dsimp only [S,F]
      rw [Finset.sum_filter,Finset.sum_filter,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl;intro i hi
      have t:=b i hi
      by_cases a : y i=0
      · simp [a]
      by_cases z : y i=1
      · simp [z]
      have u : 0<y i ∧ y i<1:=⟨lt_of_le_of_ne t.1 (Ne.symm a),lt_of_le_of_ne t.2 z⟩
      simp [u.1,u.2,z]
    rw [←Finset.sum_mul] at e
    have out : |2*(∑ i∈S,(R i:ℚ))-∑ i,(R i:ℚ)|≤6*B:=by
      rw [abs_le];constructor <;> linarith only [abs_le.mp err,e,ee]
    exact_mod_cast out
  exact ⟨S,cap P p eq,cap Q q eq'⟩

private theorem lift_pair {n : ℕ} (a b : ℤ×ℤ)
    (U : Fin n → Multiset (ℤ×ℤ)) (r s : Fin n → ℤ)
    (u : ∀ i,(U i).sum.1+r i*a.1+s i*b.1=0) (v : ∀ i,(U i).sum.2+r i*a.2+s i*b.2=0)
    (I : Finset (Fin n)) : (∑ i∈I,U i).sum+(∑ i∈I,r i) • a+(∑ i∈I,s i) • b=0:=by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have one : (U i).sum+r i • a+s i • b=0:=by
      ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
        Prod.fst_zero,Prod.snd_zero,u,v]
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi,Multiset.sum_add,add_smul,add_smul]
    apply Eq.trans _ (show (U i).sum+r i • a+s i • b+((∑ x∈I,U x).sum+(∑ x∈I,r x) • a+(∑ x∈I,s x) • b)=0 by rw [one,ih,add_zero]);abel

private theorem cramer (a b u : ℤ×ℤ) (r s : ℤ)
    (h : u.1+r*a.1+s*b.1=0) (k : u.2+r*a.2+s*b.2=0) :
    r*davenport_det a b=davenport_det b u ∧ s*davenport_det a b=davenport_det u a:=by
  unfold davenport_det
  constructor
  · linear_combination b.2*h-b.1*k
  · linear_combination a.1*k-a.2*h

private theorem cramer_bound (u v : ℤ×ℤ) {m k l : ℕ}
    (box : |u.1|≤(l:ℤ)*m ∧ |u.2|≤(l:ℤ)*m)
    (small : |v.1|≤k ∧ |v.2|≤k) :
    |davenport_det u v|≤2*(m:ℤ)*k*l ∧ |davenport_det v u|≤2*(m:ℤ)*k*l:=by
  have h:=mul_le_mul box.1 small.2 (abs_nonneg _) (by positivity)
  have g:=mul_le_mul box.2 small.1 (abs_nonneg _) (by positivity)
  constructor <;> apply (abs_sub _ _).trans <;> rw [abs_mul,abs_mul] <;> linarith

open Multiset
set_option maxHeartbeats 2000000

private theorem square_atom_cannot_have_two_independent_frequent_sites_near_zero
    (m k x y : ℕ) (a b : ℤ×ℤ) (O : Multiset (ℤ×ℤ)) (ne : davenport_det a b≠0)
    (ha : a∈int_box_two k) (hb : b∈int_box_two k)
    (box : ∀ p∈O,p∈int_box_two m)
    (atom : multiset_is_minimal_zero_sum (replicate x a+replicate y b+O)) :
    x≤12*m*k ∨ y≤12*m*k:=by
  classical
  by_contra! big
  obtain ⟨n,U,r,s,e,l,u,v⟩:=parts a b ne O x y atom.2.1
  have D:=abs_pos.mpr ne
  have bound (i : Fin n) : |r i|≤2*(m:ℤ)*k ∧ |s i|≤2*(m:ℤ)*k:=by
    have sub : U i≤O:=by rw [←e];exact Finset.single_le_sum (f:=U) (fun _ _=>zero_le _) (Finset.mem_univ i)
    have bnd:=lengths (U i) m (fun p hp=>box p (mem_of_le sub hp))
    have eq:=cramer a b (U i).sum _ _ (u i) (v i)
    constructor <;> apply le_of_mul_le_mul_right _ D <;> rw [←abs_mul]
    · rw [eq.1];exact (cramer_bound _ _ bnd (coord _ b hb)).2.trans (mul_le_mul_of_nonneg_left (l i) (by positivity))
    · rw [eq.2];exact (cramer_bound _ _ bnd (coord _ a ha)).1.trans (mul_le_mul_of_nonneg_left (l i) (by positivity))
  have total : (∑ i,r i)=(x:ℤ) ∧ (∑ i,s i)=(y:ℤ):=by
    have w:=lift_pair a b U r s u v Finset.univ
    rw [e] at w
    have z:=atom.2.1
    simp only [sum_add,sum_replicate] at z
    have diff (f : ℤ×ℤ → ℤ) (p : f O.sum+(∑ i,r i)*f a+(∑ i,s i)*f b=0)
        (q : (x:ℤ)*f a+(y:ℤ)*f b+f O.sum=0) :
        (0:ℤ)+((∑ i,r i)-x)*f a+((∑ i,s i)-y)*f b=0:=by linear_combination p-q
    have h:=cramer a b 0 ((∑ i,r i)-x) ((∑ i,s i)-y)
      (diff Prod.fst (by simpa only [Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] using congrArg Prod.fst w)
        (by simpa [nsmul_eq_mul,Prod.fst_mul,Prod.snd_mul] using congrArg Prod.fst z))
      (diff Prod.snd (by simpa only [Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] using congrArg Prod.snd w)
        (by simpa [nsmul_eq_mul,Prod.fst_mul,Prod.snd_mul] using congrArg Prod.snd z))
    simp [davenport_det] at ne
    simpa [davenport_det,ne,sub_eq_zero] using h
  obtain ⟨I,rh,sh⟩:=half r s (2*(m:ℤ)*k) (by positivity) (fun i=>(bound i).1) (fun i=>(bound i).2)
  rw [total.1] at rh;rw [total.2] at sh
  have rx : 0<(∑ i∈I,r i) ∧ (∑ i∈I,r i)<(x:ℤ):=by
    have t : 12*(m:ℤ)*k < x:=by exact_mod_cast big.1
    rw [abs_le] at rh;constructor <;> linarith
  have sy : 0<(∑ i∈I,s i) ∧ (∑ i∈I,s i)<(y:ℤ):=by
    have t : 12*(m:ℤ)*k < y:=by exact_mod_cast big.2
    rw [abs_le] at sh;constructor <;> linarith
  let V:=∑ i∈I,U i
  let X:=(∑ i∈I,r i).toNat
  let Y:=(∑ i∈I,s i).toNat
  have vo : V≤O:=by
    rw [←e];exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>zero_le _)
  have xl : X<x:=by dsimp [X];omega
  have yl : Y<y:=by dsimp [Y];omega
  let S:=replicate X a+replicate Y b+V
  have sub : S≤replicate x a+replicate y b+O:=
    add_le_add (add_le_add ((replicate_le_replicate _).mpr xl.le) ((replicate_le_replicate _).mpr yl.le)) vo
  have z : S.sum=0:=by
    have h:=lift_pair a b U r s u v I
    rw [←Int.toNat_of_nonneg rx.1.le,←Int.toNat_of_nonneg sy.1.le] at h
    simpa only [S,V,X,Y,sum_add,sum_replicate,natCast_zsmul,add_assoc,add_comm,add_left_comm] using h
  have nz : S≠0:=by
    have xp : 0<X:=by dsimp [X];omega
    intro g;have sz:=congrArg card g;simp [S] at sz;omega
  have fin:=congrArg card (atom.2.2 _ sub nz z)
  simp only [S,card_add,card_replicate] at fin
  have:=card_le_card vo;omega

end BoxScatter
end

section
open scoped BigOperators
namespace BoxSqueeze
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
variable {n m : ℕ}
private def balance (P : Fin n → ℤ×ℤ) (x : Fin n → ℤ) :=
  (∑ i,(P i).1*x i,∑ i,(P i).2*x i)

private theorem step (P : Fin n → ℤ×ℤ) (x : Fin n → ℤ) (t : ℚ) (C : ℚ)
    (tp : 0 ≤ t) (tl : t≤1) (bound : ∀ i,|(P i).1|≤ m ∧ |(P i).2|≤ m)
    (size : (n:ℚ)≤C/2)
    (bx : |((balance P x).1:ℚ)|≤C/2*m) (by' : |((balance P x).2:ℚ)|≤C/2*m) :
    ∃ y : Fin n → ℤ,(∀ i,|(y i:ℚ)-t*x i|≤1/2) ∧
        |((balance P y).1:ℚ)|≤C*m ∧ |((balance P y).2:ℚ)|≤C*m:=by
  let y:=fun i=>round (t*x i)
  have approx (i) : |(y i:ℚ)-t*x i|≤1/2:=by rw [abs_sub_comm];exact abs_sub_round _
  have bound' (f : Fin n → ℤ) (b : ∀ i,|f i|≤ m)
      (prev : |((∑ i,f i*x i:ℤ):ℚ)|≤C/2*m) : |((∑ i,f i*y i:ℤ):ℚ)|≤C*m:=by
    have er : |∑ i,(f i:ℚ)*((y i:ℚ)-t*x i)|≤C/2*m:=by
      apply (Finset.abs_sum_le_sum_abs ..).trans
      refine (Finset.sum_le_sum (g:=fun _=>(m:ℚ)) ?_).trans ?_
      · intro i _
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) ((approx i).trans (by norm_num))).trans
          (by exact_mod_cast b i)
      · simpa using mul_le_mul_of_nonneg_right size (Nat.cast_nonneg (α:=ℚ) m)
    have e : ((∑ i,f i*y i:ℤ):ℚ)=
        (∑ i,(f i:ℚ)*((y i:ℚ)-t*x i))+t*((∑ i,f i*x i:ℤ):ℚ):=by
      push_cast;rw [Finset.mul_sum,←Finset.sum_add_distrib];exact Finset.sum_congr rfl (by intros;ring)
    rw [e];apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg tp]
    linarith only [er,prev,mul_le_of_le_one_left (abs_nonneg ((∑ i,f i*x i:ℤ):ℚ)) tl]
  exact ⟨y,approx,bound' _ (fun i=>(bound i).1) bx,bound' _ (fun i=>(bound i).2) by'⟩

private theorem estimate (p u : ℤ×ℤ) (C : ℚ)
    (b : |p.1|≤ m ∧ |p.2|≤ m) (h : |(u.1:ℚ)|≤C*m) (k : |(u.2:ℚ)|≤C*m) :
    |(davenport_det u p:ℚ)|≤2*C*(m:ℚ)^2 ∧ |(davenport_det p u:ℚ)|≤2*C*(m:ℚ)^2:=by
  have box : |(p.1:ℚ)|≤ m ∧ |(p.2:ℚ)|≤ m:=by exact_mod_cast b
  have a:=mul_le_mul h box.2 (abs_nonneg _) (le_trans (abs_nonneg _) h)
  have c:=mul_le_mul k box.1 (abs_nonneg _) (le_trans (abs_nonneg _) k)
  dsimp [davenport_det];push_cast
  constructor <;> apply (abs_sub _ _).trans <;> rw [abs_mul,abs_mul] <;> linarith only [a,c]

private theorem trimmed (P : Fin n → ℤ×ℤ) (x : Fin n → ℤ) (a b : Fin n)
    (θ δ : ℚ) (tp : 0<θ) (tl : 8*θ≤1) (dp : 0<δ) (mp : 0< m)
    (box : ∀ i,|(P i).1|≤ m ∧ |(P i).2|≤ m) (size : ∀ i, 2≤ θ*x i)
    (ha : δ*(m:ℚ)^2≤x a) (hb : δ*(m:ℚ)^2≤x b)
    (hd : δ*(m:ℚ)^2≤|(davenport_det (P a) (P b):ℚ)|)
    (C : ℚ) (cap : 2*C≤θ*(δ*(m:ℚ)^2)*δ) (dim : (n:ℚ)≤C/2)
    (bx : |((balance P x).1:ℚ)|≤C/2*m) (by' : |((balance P x).2:ℚ)|≤C/2*m) :
    ∃ z : Fin n → ℤ,(∀ i,(1-4*θ)*x i ≤ (z i:ℚ) ∧ z i≤x i) ∧
      |(balance P z).1|≤ m ∧ |(balance P z).2|≤ m:=by
  classical
  obtain ⟨y,near,ys,yt⟩:=step P x (1-2*θ) C (by linarith) (by linarith) box dim bx by'
  let u:=balance P y
  let D:ℚ:=davenport_det (P a) (P b)
  have d0 : 0< δ*(m:ℚ)^2:=by positivity
  have ne : D≠0:=abs_pos.mp (d0.trans_le hd)
  have ab : a≠b:=by rintro rfl;apply ne;dsimp [D,davenport_det];push_cast;ring
  let r:ℚ:=davenport_det u (P b)/D
  let s:ℚ:=davenport_det (P a) u/D
  have est (i) (hi : δ*(m:ℚ)^2≤ x i) (q : ℚ) (hq : |q|≤2*C*(m:ℚ)^2) :
      |(round (q/D):ℚ)|≤θ*x i+1/2:=by
    have small : |q/D|≤θ*x i:=by
      rw [abs_div];apply (div_le_iff₀ (abs_pos.mpr ne)).mpr
      apply hq.trans
      have h:=mul_le_mul (mul_le_mul_of_nonneg_left hi tp.le) hd d0.le (by linarith [size i])
      linarith only [h,mul_le_mul_of_nonneg_right cap (sq_nonneg (m:ℚ)),show D=(davenport_det (P a) (P b):ℚ) from rfl]
    rw [show (round (q/D):ℚ)=q/D-(q/D-round (q/D)) by ring]
    exact (abs_sub _ _).trans (add_le_add small (abs_sub_round _))
  have er : |(round r:ℚ)|≤θ*x a+1/2:=est a ha _ (estimate _ u C (box b) ys yt).1
  have es : |(round s:ℚ)|≤θ*x b+1/2:=est b hb _ (estimate _ u C (box a) ys yt).2
  let z:=fun i=>y i-(if i=a then round r else 0)-(if i=b then round s else 0)
  have small (f : Fin n → ℤ) (hf : ∀ i,|f i|≤ m)
      (id : ((∑ i,f i*y i:ℤ):ℚ)*D=(f a:ℚ)*davenport_det u (P b)+(f b:ℚ)*davenport_det (P a) u) :
      |∑ i,f i*z i|≤ m:=by
    have eq : ((∑ i,f i*y i:ℤ):ℚ)=f a*r+f b*s:=by
      dsimp [r,s];rw [←mul_div_assoc,←mul_div_assoc,←add_div,←id,mul_div_cancel_right₀ _ ne]
    have pe : ((∑ i,f i*z i:ℤ):ℚ)=(f a:ℚ)*(r-round r)+(f b:ℚ)*(s-round s):=by
      simp only [z,mul_sub,mul_ite,mul_zero,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      rw [Int.cast_sub,Int.cast_sub,eq,Int.cast_mul,Int.cast_mul]
      ring
    have e : |((∑ i,f i*z i:ℤ):ℚ)|≤ m:=by
      rw [pe];apply (abs_add_le _ _).trans;rw [abs_mul,abs_mul]
      have h (i) (q : ℚ) : |(f i:ℚ)| *|q-round q|≤ m*(1/2:ℚ):=
        mul_le_mul (by exact_mod_cast hf i) (abs_sub_round _) (abs_nonneg _) (by positivity)
      linarith only [h a r,h b s]
    exact_mod_cast e
  refine ⟨z,?_,small (fun i=>(P i).1) (fun i=>(box i).1) ?_,
    small (fun i=>(P i).2) (fun i=>(box i).2) ?_⟩
  · intro i
    have h : |(z i:ℚ)-y i|≤θ*x i+1/2:=by
      by_cases ia : i=a
      · subst i;simpa [z,ab] using er
      by_cases ib : i=b
      · subst i;simpa [z,ab.symm] using es
      simp only [z,if_neg ia,if_neg ib,sub_zero,sub_self,abs_zero]
      linarith [size i]
    have le : (z i:ℚ)≤x i:=by linarith only [size i,abs_le.mp h,abs_le.mp (near i)]
    exact ⟨by linarith only [size i,abs_le.mp h,abs_le.mp (near i)],by exact_mod_cast le⟩
  · dsimp [D,u,balance,davenport_det];push_cast;ring
  · dsimp [D,u,balance,davenport_det];push_cast;ring

end BoxSqueeze

open scoped BigOperators
namespace BoxSqueeze
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

private theorem separated (n : ℕ) (θ δ : ℚ) (tp : 0<θ) (tl : 8*θ≤1) (dp : 0<δ) :
    ∃ N : ℕ,∀ (m : ℕ) (P : Fin n → ℤ×ℤ) (x : Fin n → ℤ) (a b : Fin n), 0< m →
      (∀ i,|(P i).1|≤ m ∧ |(P i).2|≤ m) → (∀ i, (N:ℤ)<x i) →
      δ*(m:ℚ)^2≤x a → δ*(m:ℚ)^2≤x b →
      δ*(m:ℚ)^2≤|(davenport_det (P a) (P b):ℚ)| →
      2*(m:ℤ)^2≤ (∑ i,x i) →
      (n:ℚ)≤θ*δ^2/4*(m:ℚ)^2 →
      |((balance P x).1:ℚ)|≤θ*δ^2/4*(m:ℚ)^2*m →
      |((balance P x).2:ℚ)|≤θ*δ^2/4*(m:ℚ)^2*m →
      (∀ y : Fin n → ℤ,(∀ i,0≤y i ∧ y i<x i) → balance P y=0 → y=0) →
      (1-5*θ)*(∑ i,(x i:ℚ))<4*(m:ℚ)^2:=by
  obtain ⟨N,h⟩:=planar_frequent_core_square_length_bound (ι:=Fin n) 1 θ tp (by linarith)
  obtain ⟨L,big⟩:=exists_nat_gt (2/θ)
  refine ⟨L+2*N,?_⟩
  intro m P x a b mp box size ha hb hd many dim bx by' avoid
  have p (i) : 2≤θ*x i:=by
    rw [mul_comm];apply (div_le_iff₀ tp).mp
    exact big.le.trans (by exact_mod_cast (by have:=size i;omega : (L:ℤ)≤x i))
  let C:=θ*δ^2/4*(m:ℚ)^2
  obtain ⟨z,est,z1,z2⟩:=trimmed P x a b θ δ tp tl dp mp box p ha hb hd (2*C) (by dsimp [C];exact le_of_eq (by ring))
    (by rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℚ)≠0)];exact dim)
    (by rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℚ)≠0)];exact bx)
    (by rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℚ)≠0)];exact by')
  have xl (i) : (0:ℚ)≤x i:=by exact_mod_cast (by have:=size i;omega : 0≤x i)
  have zbig (i) : x i≤2*z i:=by
    have zq : (x i:ℚ)≤2*z i:=by linarith only [(est i).1,mul_le_mul_of_nonneg_right tl (xl i)]
    exact_mod_cast zq
  have sz (i) : (N:ℤ)<z i:=by have:=zbig i;have:=size i;omega
  have long : (m:ℤ)^2≤∑ i,z i:=by
    have v:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>zbig i)
    rw [←Finset.mul_sum] at v;omega
  have span : davenport_det (P a) (P b)≠0:=by
    exact_mod_cast abs_pos.mp (lt_of_lt_of_le (by positivity) hd)
  let T : Multiset (ℤ×ℤ):={balance P z}
  have hz : (1-θ)*(∑ i,(z i:ℚ))<4*(m:ℚ)^2:=by
    refine h m P z T mp box sz ⟨a,b,span⟩ long (by simp [T]) ?_ (by simp [T,balance]) (by simp [T,balance]) ?_ ?_
    · intro u hu;rw [show u=balance P z by simpa [T] using hu];exact ⟨z1,z2⟩
    · intro y hy e g
      exact avoid y (fun i=>⟨(hy i).1,(hy i).2.trans_le (est i).2⟩) (Prod.ext e g)
    · intro U ut y hy e g
      rcases Multiset.le_singleton.mp ut with rfl|rfl
      · have w:=avoid y (fun i=>⟨(hy i).1.le,(hy i).2.trans_le (est i).2⟩)
          (Prod.ext (by simpa [balance] using e) (by simpa [balance] using g))
        have:=(hy a).1;simp [w] at this
      · simp only [Multiset.sum_singleton,balance] at e g
        have w:=avoid (z-y) (fun i=> by
          simp only [Pi.sub_apply];have:=hy i;have:=(est i).2;omega) (by
            ext <;> simp [balance,mul_sub,Finset.sum_sub_distrib,e,g])
        have q:=congrFun w a
        simp at q;linarith [(hy a).2]
  apply lt_of_le_of_lt _ hz
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have step:=mul_le_mul_of_nonneg_left (est i).1 (by linarith : 0≤1-θ)
  linarith only [step,mul_nonneg (sq_nonneg θ) (xl i)]

end BoxSqueeze

end

section
open scoped BigOperators
namespace AsymptoticTip
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

private def nearPivotPrice (x y : ℚ) (p : ℤ × ℤ) : ℚ := x*p.1 + y*p.2

private theorem ht_pivot {ι : Type*} [Fintype ι] (h v : ι → ℚ) (a : ι)
    (least : ∀ i, h a ≤ h i) (dir : 0 ≤ v a) (drop : ∃ j, v j < v a) :
    ∃ t : ℚ, ∃ b : ι, 0 ≤ t ∧ v b < v a ∧
      h b+t*v b = h a+t*v a ∧ h a ≤ h a+t*v a ∧
      ∀ i, h a+t*v a ≤ h i+t*v i := by
  classical
  let D := Finset.univ.filter (fun i => v i < v a)
  have dn : D.Nonempty := by
    obtain ⟨i,hi⟩ := drop
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let ratio := fun i => (h i-h a)/(v a-v i)
  obtain ⟨b,hb,order⟩ := Finset.exists_min_image D ratio dn
  have bd := (Finset.mem_filter.mp hb).2
  have denom : 0 < v a-v b := by linarith
  have nonneg : 0 ≤ ratio b := div_nonneg (sub_nonneg.mpr (least b)) denom.le
  have eq : ratio b*(v a-v b)=h b-h a := div_mul_cancel₀ _ denom.ne'
  refine ⟨ratio b,b,nonneg,bd,by linarith only [eq],by nlinarith only [mul_nonneg nonneg dir],?_⟩
  intro i
  by_cases vi : v i < v a
  · have cmp := order i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,vi⟩)
    have m := (le_div_iff₀ (show 0 < v a-v i by linarith)).mp (show ratio b ≤ (h i-h a)/(v a-v i) from cmp)
    linarith only [m]
  · have v0 : 0 ≤ v i-v a := by linarith
    nlinarith only [mul_nonneg nonneg v0,least i]


end AsymptoticTip
open scoped BigOperators
namespace AsymptoticTip
variable {ι : Type*} [Fintype ι]
set_option maxHeartbeats 1000000

private theorem pair (P : ι → ℤ × ℤ) (span : ∃ i j, davenport_det (P i) (P j) ≠ 0)
    (p q : ℚ) (pos : ∀ i, 0 < nearPivotPrice p q (P i)) :
    ∃ (a b : ι) (u v : ℚ), davenport_det (P a) (P b) ≠ 0 ∧
       nearPivotPrice u v (P a)=1 ∧ nearPivotPrice u v (P b)=1 ∧ (∀ i,1 ≤ nearPivotPrice u v (P i)) := by
  classical
  obtain ⟨i,j,ij⟩:=span
  let h := fun k => nearPivotPrice p q (P k)
  obtain ⟨a,_,least⟩ := Finset.exists_min_image Finset.univ h ⟨i,Finset.mem_univ _⟩
  have n : ∃ k,davenport_det (P a) (P k) ≠ 0:=by
    by_contra! no
    have A:=no i;have B:=no j
    have pa:=pos a
    have x : (P a).1=0:=by
      apply (mul_eq_zero.mp (show (P a).1*davenport_det (P i) (P j)=0 by
        unfold davenport_det at *;linear_combination (P i).1*B-(P j).1*A)).resolve_right ij
    have y : (P a).2=0:=by
      apply (mul_eq_zero.mp (show (P a).2*davenport_det (P i) (P j)=0 by
        unfold davenport_det at *;linear_combination (P i).2*B-(P j).2*A)).resolve_right ij
    simp [nearPivotPrice,x,y] at pa
  obtain ⟨k,hk⟩:=n
  let S : ℚ:=if davenport_det (P a) (P k)<0 then 1 else -1
  let X : ℚ:=-S*(P a).2
  let Y : ℚ:=S*(P a).1
  let V := fun l => nearPivotPrice X Y (P l)
  have ev (l) : V l=S*davenport_det (P a) (P l):=by
    dsimp [V,nearPivotPrice,X,Y,davenport_det];push_cast;ring
  have va : V a=0:=by rw [ev];dsimp [davenport_det];ring_nf;simp
  have vk : V k < V a:=by
    rw [va,ev];dsimp [S];split <;> rename_i h'
    · rw [one_mul];exact_mod_cast h'
    · rw [neg_mul,one_mul,neg_lt_zero];exact_mod_cast (show 0 < davenport_det (P a) (P k) by omega)
  obtain ⟨t,b,_,vb,bt,_,lower⟩:=ht_pivot h V a (fun l=> least l (Finset.mem_univ _)) va.ge ⟨k,vk⟩
  have ind : davenport_det (P a) (P b)≠0:=by intro z;rw [va,ev,z] at vb;simp at vb
  let u := (p+t*X)/h a
  let v := (q+t*Y)/h a
  have id (l) : nearPivotPrice u v (P l)=(h l+t*V l)/h a:=by dsimp [u,v,h,V,nearPivotPrice];ring
  rw [va,mul_zero,add_zero] at bt lower
  have hp : 0< h a:=pos a
  refine ⟨a,b,u,v,ind,?_,?_,?_⟩
  · rw [id,va,mul_zero,add_zero,div_self hp.ne']
  · rw [id,bt,div_self hp.ne']
  · intro l;rw [id,le_div_iff₀ hp,one_mul];exact lower l

private theorem linear_bound {m : ℕ} (a b p : ℤ×ℤ) (u v : ℚ)
    (eq : nearPivotPrice u v a=1) (eq' : nearPivotPrice u v b=1)
    (boxa : |a.1|≤ m ∧ |a.2|≤ m) (boxb : |b.1|≤ m ∧ |b.2|≤ m) (boxp : |p.1|≤ m ∧ |p.2|≤ m) :
    nearPivotPrice u v p*|(davenport_det a b : ℚ)| ≤ 4*(m:ℚ)^2 := by
  have id : nearPivotPrice u v p*(davenport_det a b : ℚ) = (davenport_det p b:ℚ)+(davenport_det a p:ℚ):=by
    dsimp [nearPivotPrice,davenport_det] at *;push_cast
    linear_combination ((p.1:ℚ)*b.2-(p.2:ℚ)*b.1)*eq+((a.1:ℚ)*p.2-(a.2:ℚ)*p.1)*eq'
  have bound (x y : ℤ×ℤ) (bx : |x.1|≤ m ∧ |x.2|≤ m) (by' : |y.1|≤ m ∧ |y.2|≤ m) :
      |(davenport_det x y:ℚ)| ≤ 2*(m:ℚ)^2:=by
    suffices |davenport_det x y| ≤ 2*(m:ℤ)^2 by exact_mod_cast this
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    have n:=Int.natCast_nonneg m
    linarith only [mul_le_mul bx.1 by'.2 (abs_nonneg _) n,mul_le_mul bx.2 by'.1 (abs_nonneg _) n]
  have big:=abs_add_le (davenport_det p b:ℚ) (davenport_det a p:ℚ)
  rw [← id,abs_mul] at big
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)).trans
    (big.trans (by linarith only [bound p b boxp boxb,bound a p boxa boxp]))

private theorem ht_sum (P : ι → ℤ×ℤ) (u v : ℚ) (z : ι → ℤ) (p : ℤ×ℤ)
    (hx : ∑ i,(P i).1*z i=p.1) (hy : ∑ i,(P i).2*z i=p.2) :
    (∑ i,nearPivotPrice u v (P i)*z i)=nearPivotPrice u v p := by
  simp only [nearPivotPrice,←hx,←hy,Int.cast_sum,Int.cast_mul,Finset.mul_sum,add_mul,Finset.sum_add_distrib,mul_assoc]

private theorem ht_add (u v : ℚ) (p q : ℤ×ℤ) :
    nearPivotPrice u v (p+q)=nearPivotPrice u v p+nearPivotPrice u v q:=by dsimp [nearPivotPrice];push_cast;ring

end AsymptoticTip
namespace AsymptoticTip
open Multiset
open scoped BigOperators
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000
private def planar_anchor_lattice (a b : ℤ×ℤ) : Submodule ℤ (Fin 2 → ℤ) :=
  LinearMap.range (Matrix.toLin' (!![a.1,b.1;a.2,b.2] : Matrix (Fin 2) (Fin 2) ℤ))

private theorem planar_anchor_lattice_mem (a b p : ℤ×ℤ) :
    ![p.1,p.2] ∈ planar_anchor_lattice a b ↔
      ∃ u v : ℤ,p.1=u*a.1+v*b.1 ∧ p.2=u*a.2+v*b.2 := by
  change (∃ w : Fin 2 → ℤ,Matrix.toLin' (!![a.1,b.1;a.2,b.2] : Matrix (Fin 2) (Fin 2) ℤ) w=_) ↔ _
  constructor
  · rintro ⟨w,he⟩
    have h0 := congrFun he 0
    have h1 := congrFun he 1
    simp [Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at h0 h1
    exact ⟨w 0,w 1,by linarith only [h0],by linarith only [h1]⟩
  · rintro ⟨u,v,h0,h1⟩
    refine ⟨![u,v],?_⟩
    funext i;fin_cases i <;> simp [Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> linarith only [h0,h1]

private theorem planar_anchor_quotient_card (a b : ℤ×ℤ) (hd : davenport_det a b ≠ 0) :
    Nat.card ((Fin 2 → ℤ) ⧸ planar_anchor_lattice a b)=(davenport_det a b).natAbs := by
  classical
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![a.1,b.1;a.2,b.2]
  let f := Matrix.toLin' A
  have det : A.det=davenport_det a b := by simp [A,Matrix.det_fin_two,davenport_det,mul_comm]
  have inj : Function.Injective f := Matrix.mulVec_injective_of_det_ne_zero (det ▸ hd)
  let e := LinearEquiv.ofInjective f inj
  have H := Submodule.natAbs_det_equiv (LinearMap.range f) e
  change (LinearMap.det f).natAbs=Nat.card ((Fin 2 → ℤ) ⧸ planar_anchor_lattice a b) at H
  rw [LinearMap.det_toLin',det] at H
  exact H.symm


private def proper_multiset_subsums {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (T : Multiset G) : Finset G := T.powerset.toFinset.filter (fun U => U ≠ T) |>.image Multiset.sum

private theorem mem_proper_multiset_subsums {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (T : Multiset G) (v : G) : v ∈ proper_multiset_subsums T ↔ ∃ U < T,U.sum=v := by
  simp only [proper_multiset_subsums,Finset.mem_image,Finset.mem_filter,Multiset.mem_toFinset,
    Multiset.mem_powerset,lt_iff_le_and_ne]

private theorem atom_proper_subsums_card_superadditive {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S T : Multiset G) (hfree : ∀ U < S+T,U.sum=0 → U=0) :
    (proper_multiset_subsums S).card+(proper_multiset_subsums T).card ≤
      (proper_multiset_subsums (S+T)).card := by
  classical
  let A := proper_multiset_subsums S
  let B := (proper_multiset_subsums T).image (fun t => S.sum+t)
  have sub : A ∪ B ⊆ proper_multiset_subsums (S+T) := by
    intro z hz
    rcases Finset.mem_union.mp hz with a|b
    · obtain ⟨U,hU,eU⟩ := (mem_proper_multiset_subsums ..).mp a
      exact (mem_proper_multiset_subsums ..).mpr ⟨U,hU.trans_le (Multiset.le_add_right _ _),eU⟩
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp b
      obtain ⟨V,hV,rfl⟩ := (mem_proper_multiset_subsums ..).mp ht
      exact (mem_proper_multiset_subsums ..).mpr ⟨S+V,add_lt_add_right hV _,Multiset.sum_add ..⟩
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro z hz hb
    obtain ⟨U,hU,eU⟩ := (mem_proper_multiset_subsums ..).mp hz
    obtain ⟨t,ht,et⟩ := Finset.mem_image.mp hb
    obtain ⟨V,hV,ev⟩ := (mem_proper_multiset_subsums ..).mp ht
    let Q := S-U
    have part : Q+U=S := tsub_add_cancel_of_le hU.le
    have qs := congrArg Multiset.sum part
    rw [Multiset.sum_add] at qs
    have qz : (Q+V).sum=0 := by
      rw [Multiset.sum_add]
      apply add_left_cancel (a:=U.sum)
      calc
        _ = S.sum+V.sum := by rw [←qs]; abel
        _ = U.sum := by rw [ev]; exact et.trans eU.symm
        _ = U.sum+0 := (add_zero _).symm
    have qle : Q ≤ S := by rw [←part];exact Multiset.le_add_right _ _
    have qzero := hfree (Q+V) (add_lt_add_of_le_of_lt qle hV) qz
    have q0 : Q=0 := le_antisymm (by simpa only [qzero] using Multiset.le_add_right Q V) (Multiset.zero_le _)
    rw [q0,zero_add] at part
    exact hU.ne part
  have cardB : B.card=(proper_multiset_subsums T).card :=
    Finset.card_image_of_injective _ (fun _ _ e => add_left_cancel e)
  have H := Finset.card_le_card sub
  rwa [Finset.card_union_of_disjoint dis,cardB] at H

private theorem atom_proper_subsums_card_ge_length {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Multiset G) (hfree : ∀ U < S,U.sum=0 → U=0) : S.card ≤ (proper_multiset_subsums S).card := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons a S ih =>
    have eq : a ::ₘ S = S+{a} := by rw [←Multiset.singleton_add,add_comm]
    rw [eq] at hfree ⊢
    have le : S ≤ S+{a} := Multiset.le_add_right _ _
    have old := ih (fun U h => hfree U (h.trans_le le))
    have mem : (0:G) ∈ proper_multiset_subsums {a} := (mem_proper_multiset_subsums ..).mpr
      ⟨0,lt_of_le_of_ne (Multiset.zero_le _) (by simp),by simp⟩
    have card := Finset.card_pos.mpr ⟨_,mem⟩
    have h := atom_proper_subsums_card_superadditive S {a} hfree
    simp only [Multiset.card_add,Multiset.card_singleton];omega


private theorem size_by_det (a b : ℤ×ℤ) (ne : davenport_det a b≠0)
    (T : Multiset (ℤ×ℤ))
    (minimal : ∀ U< T, ∀ r s : ℤ, U.sum.1=r*a.1+s*b.1 → U.sum.2=r*a.2+s*b.2 → U=0) :
    (T.card:ℚ) ≤ |(davenport_det a b:ℚ)| := by
  classical
  let H := planar_anchor_lattice a b
  let G := (Fin 2 → ℤ) ⧸ H
  have cardG : Nat.card G = (davenport_det a b).natAbs := planar_anchor_quotient_card a b ne
  letI : Finite G := Nat.finite_of_card_ne_zero (by rw [cardG];exact Int.natAbs_ne_zero.mpr ne)
  letI : Fintype G := Fintype.ofFinite G
  letI : DecidableEq G := Classical.decEq _
  have cardEq : Fintype.card G = (davenport_det a b).natAbs := by rwa [← Nat.card_eq_fintype_card]
  let phase (p : ℤ×ℤ) : G := H.mkQ ![p.1,p.2]
  have mapSum (V : Multiset (ℤ×ℤ)) : (V.map phase).sum=phase V.sum := by
    induction V using Multiset.induction_on with
    | empty =>
      change 0 = H.mkQ ![0,0]
      rw [show (![0,0] : Fin 2 → ℤ) = 0 by funext i;fin_cases i <;> rfl,_root_.map_zero]
    | @cons v V ih =>
      rw [map_cons,sum_cons,sum_cons,ih]
      dsimp only [phase]
      rw [← _root_.map_add]
      congr 1;funext i;fin_cases i <;> rfl
  have phaseZero (p : ℤ×ℤ) : phase p=0 ↔ ∃ u v : ℤ,p.1=u*a.1+v*b.1 ∧ p.2=u*a.2+v*b.2 := by
    dsimp only [phase];rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero];exact planar_anchor_lattice_mem ..
  have free (V : Multiset G) (le : V< T.map phase) (z : V.sum=0) : V=0:=by
    obtain ⟨U,ut,rfl⟩:=submultiset_lifts_through_map phase T V le.le
    rw [mapSum,phaseZero] at z
    obtain ⟨r,s,eq,eq'⟩:=z
    have strict : U< T:=lt_of_le_of_ne ut (fun e=> le.ne (by rw [e]))
    rw [minimal U strict r s eq eq',map_zero]
  have len:=(atom_proper_subsums_card_ge_length (T.map phase) free).trans (Finset.card_le_univ _)
  rw [card_map,cardEq] at len
  have h : (T.card:ℤ)≤ |davenport_det a b| := by
    simpa [Int.natCast_natAbs] using (Int.ofNat_le.mpr len)
  exact_mod_cast h

variable {ι : Type*} [Fintype ι]

private def lifted (P : ι → ℤ×ℤ) (T : Multiset (ℤ×ℤ)) : Prop :=
  ∃ y : ι → ℤ,(∑ i,(P i).1*y i)=T.sum.1 ∧ (∑ i,(P i).2*y i)=T.sum.2

private theorem packet (P : ι → ℤ×ℤ) (T : Multiset (ℤ×ℤ)) (a b : ι)
    (u v ε : ℚ) (ep : 0<ε) (el : 3*ε≤1)
    (total : lifted P T) (pos : 0< nearPivotPrice u v T.sum)
    (gap : ∀ U ≤ T, lifted P U →
       nearPivotPrice u v U.sum < ε*nearPivotPrice u v T.sum ∨ (1-ε)*nearPivotPrice u v T.sum < nearPivotPrice u v U.sum) :
    ∃ U≤ T, lifted P U ∧ (1-ε)*nearPivotPrice u v T.sum < nearPivotPrice u v U.sum ∧
      ∀ V< U, ∀ r s : ℤ, V.sum.1=r*(P a).1+s*(P b).1 → V.sum.2=r*(P a).2+s*(P b).2 → V=0 := by
  classical
  let X := nearPivotPrice u v T.sum
  let F := T.powerset.toFinset.filter (fun U=> lifted P U ∧ (1-ε)*X < nearPivotPrice u v U.sum)
  have mem (U) : U∈F ↔ U≤ T ∧ lifted P U ∧ (1-ε)*X < nearPivotPrice u v U.sum := by
    simp only [F,Finset.mem_filter,mem_toFinset,mem_powerset]
  have xp : 0< X:=pos
  obtain ⟨U,um,best⟩:= F.exists_min_image Multiset.card ⟨T,(mem T).mpr
    ⟨le_rfl,total,show (1-ε)*X < X by linarith [mul_pos ep xp]⟩⟩
  obtain ⟨ut,lift,big⟩:=(mem U).mp um
  refine ⟨U,ut,lift,big,?_⟩
  have small (R : Multiset (ℤ×ℤ)) (ru : R< U) (l : lifted P R) : nearPivotPrice u v R.sum<ε*X :=
    (gap R (ru.le.trans ut) l).resolve_right
      (fun c=> (card_lt_card ru).not_ge (best R ((mem R).mpr ⟨ru.le.trans ut,l,c⟩)))
  intro V vu r s p q
  by_contra ne
  obtain ⟨R,eq⟩:=Multiset.le_iff_exists_add.mp vu.le
  have ru : R< U:=eq ▸ lt_add_of_pos_left _ (lt_of_le_of_ne (zero_le _) (Ne.symm ne))
  have liftV : lifted P V:=by
    refine ⟨fun i=> (if i=a then r else 0)+(if i=b then s else 0),?_,?_⟩
    · simp [p,mul_add,mul_ite,Finset.sum_add_distrib,mul_comm]
    · simp [q,mul_add,mul_ite,Finset.sum_add_distrib,mul_comm]
  have liftR : lifted P R:=by
    obtain ⟨y,h,k⟩:=lift
    obtain ⟨z,h',k'⟩:=liftV
    rw [eq,sum_add,Prod.fst_add] at h
    rw [eq,sum_add,Prod.snd_add] at k
    refine ⟨y-z,?_,?_⟩
    · simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,h,h'];ring
    · simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,k,k'];ring
  rw [eq,sum_add,ht_add] at big
  linarith only [big,small R ru liftR,small V vu liftV,mul_le_mul_of_nonneg_right el xp.le]

private theorem big_linear {m : ℕ} (P : ι → ℤ×ℤ) (T : Multiset (ℤ×ℤ)) (a b : ι)
    (u v ε : ℚ) (ep : 0<ε) (el : 3*ε≤1)
    (total : lifted P T) (pos : 0< nearPivotPrice u v T.sum)
    (gap : ∀ U ≤ T, lifted P U →
       nearPivotPrice u v U.sum < ε*nearPivotPrice u v T.sum ∨ (1-ε)*nearPivotPrice u v T.sum < nearPivotPrice u v U.sum)
    (ind : davenport_det (P a) (P b)≠0) (ea : nearPivotPrice u v (P a)=1) (eb : nearPivotPrice u v (P b)=1)
    (box : ∀ i, |(P i).1|≤ m ∧ |(P i).2|≤ m) (rest : ∀ p ∈ T, |p.1|≤ m ∧ |p.2|≤ m) :
    (1-ε)*nearPivotPrice u v T.sum < 4*(m:ℚ)^2 := by
  obtain ⟨U,ut,_,large,free⟩:=packet P T a b u v ε ep el total pos gap
  let D := |(davenport_det (P a) (P b):ℚ)|
  have dp : 0< D:=abs_pos.mpr (by exact_mod_cast ind)
  have le : (U.card:ℚ) ≤ D := size_by_det _ _ ind U free
  have bound (R : Multiset (ℤ×ℤ)) (rt : R≤ T) :
      nearPivotPrice u v R.sum*D ≤ (R.card:ℚ)*(4*(m:ℚ)^2):=by
    induction R using Multiset.induction_on with
    | empty => simp [nearPivotPrice]
    | @cons p R ih =>
      rw [sum_cons,ht_add,add_mul,card_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm (_*_)]
      have sub:=le_trans (le_cons_self _ _) rt
      have hp:=rest p (mem_of_le rt (mem_cons_self ..))
      exact add_le_add (ih sub) (linear_bound _ _ _ _ _ ea eb (box a) (box b) hp)
  apply lt_of_mul_lt_mul_right _ dp.le
  exact (mul_lt_mul_of_pos_right large dp).trans_le ((bound U ut).trans
    (by rw [mul_comm (4*_ )];exact mul_le_mul_of_nonneg_right le (by positivity)))
end AsymptoticTip

open scoped BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000

namespace BoxRound
variable {ι : Type*} [Fintype ι]
private def vec (P : ι → ℤ × ℤ) (v : ι → ℤ) : ℤ × ℤ :=
  (∑ i,v i*(P i).1,∑ i,v i*(P i).2)

private theorem det_right (P : ι → ℤ × ℤ) (v : ι → ℤ) (B : ℤ × ℤ) :
    (davenport_det (vec P v) B:ℚ) = ∑ i,(v i:ℚ)*davenport_det (P i) B := by
  dsimp [davenport_det,vec];push_cast
  rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (by intros;ring)
private theorem det_left (P : ι → ℤ × ℤ) (v : ι → ℤ) (A : ℤ × ℤ) :
    (davenport_det A (vec P v):ℚ) = ∑ i,(v i:ℚ)*davenport_det A (P i) := by
  dsimp [davenport_det,vec];push_cast
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (by intros;ring)

private theorem round_one (x v d : ℤ) (t : ℚ) (dp : 0< d) :
    ∃ k : ℤ, |((v-d*k:ℤ):ℚ)-t*x|≤ d := by
  have p : (0:ℚ)< d:=by exact_mod_cast dp
  let z:=((v:ℚ)-t*x)/d
  have eq : z*(d:ℚ)=v-t*x:=div_mul_cancel₀ _ p.ne'
  refine ⟨⌊z⌋,?_⟩
  push_cast
  rw [abs_le]
  constructor <;> linarith only [p,eq,mul_le_mul_of_nonneg_right (Int.floor_le z) p.le,
    mul_lt_mul_of_pos_right (Int.lt_floor_add_one z) p]

private theorem round_side (x v k D : ι → ℤ) (d X : ℤ) (t ε : ℚ) (dp : 0< d)
    (rnd : ∀ i,|((v i-d*k i:ℤ):ℚ)-t*x i|≤ d)
    (leak : ∑ i,|(D i:ℚ)| ≤ ε*X)
    (error : |(∑ i,(v i:ℚ)*D i)-t*(∑ i,(x i:ℚ)*D i)|≤ ε*X*d) :
    |((∑ i,k i*D i:ℤ):ℚ)|≤2*ε*X := by
  have p : (0:ℚ)< d:=by exact_mod_cast dp
  let E:=fun i=>((v i-d*k i:ℤ):ℚ)-t*x i
  have idi : (d:ℚ)*(∑ i,k i*D i:ℤ)=
      ((∑ i,(v i:ℚ)*D i)-t*(∑ i,(x i:ℚ)*D i)) - ∑ i,E i*D i:=by
    push_cast
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [E];push_cast;ring
  have er : |∑ i,E i*D i|≤ d*(ε*X):=by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left leak p.le)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum;intro i _
    rw [abs_mul];exact mul_le_mul_of_nonneg_right (rnd i) (abs_nonneg _)
  apply le_of_mul_le_mul_left _ p
  rw [←abs_of_pos p,←abs_mul,idi,abs_of_pos p]
  apply (abs_sub _ _).trans
  linarith only [error,er]

private theorem round_add (P : ι → ℤ × ℤ) (a b : ι) (d : ℤ)
    (det : d=davenport_det (P a) (P b)) (k v : ι → ℤ) (R S : ℤ)
    (r : R=∑ i,k i*davenport_det (P i) (P b))
    (s : S=∑ i,k i*davenport_det (P a) (P i))
    (y : ι → ℤ) [DecidableEq ι]
    (form : ∀ i,y i=v i-d*k i+(if i=a then R else 0)+(if i=b then S else 0)) :
    vec P y=vec P v := by
  have coord (f : ℤ × ℤ → ℤ)
      (basis : ∀ i, d*f (P i)=davenport_det (P i) (P b)*f (P a)+davenport_det (P a) (P i)*f (P b)) :
      ∑ i,y i*f (P i)=∑ i,v i*f (P i) := by
    simp only [form,add_mul,sub_mul,ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_ite_eq',Finset.mem_univ,if_true,r,s,Finset.sum_mul]
    have eq : (∑ i,d*k i*f (P i))=(∑ i,k i*davenport_det (P i) (P b)*f (P a))+
        ∑ i,k i*davenport_det (P a) (P i)*f (P b):=by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (by intro i _;linear_combination k i*basis i)
    omega
  exact Prod.ext (coord Prod.fst (by intro i;rw [det];dsimp [davenport_det];ring))
    (coord Prod.snd (by intro i;rw [det];dsimp [davenport_det];ring))

private theorem rounded (P : ι → ℤ × ℤ) (a b : ι) (x v : ι → ℤ) (ε t : ℚ) (ep : 0<ε)
    (lo : 4*ε≤ t) (hi : t≤1-4*ε)
    (dp : 0< davenport_det (P a) (P b))
    (size : ∀ i,(davenport_det (P a) (P b):ℚ)<ε*x i)
    (A : ∑ i,|(davenport_det (P i) (P b):ℚ)|≤ ε*x a)
    (B : ∑ i,|(davenport_det (P a) (P i):ℚ)|≤ ε*x b)
    (u : ℤ × ℤ) (ex : vec P x=u) (w : ℤ × ℤ) (ev : vec P v=w)
    (ea : |(davenport_det w (P b):ℚ)-t*davenport_det u (P b)| ≤ ε*x a*davenport_det (P a) (P b))
    (eb : |(davenport_det (P a) w:ℚ)-t*davenport_det (P a) u| ≤ ε*x b*davenport_det (P a) (P b)) :
    ∃ y : ι → ℤ, (∀ i,0< y i ∧ y i< x i) ∧ vec P y=w := by
  classical
  let d:=davenport_det (P a) (P b)
  let F:=fun i=> davenport_det (P i) (P b)
  let G:=fun i=> davenport_det (P a) (P i)
  choose k hk using (fun i=> round_one (x i) (v i) d t dp)
  let R:=∑ i,k i*F i
  let S:=∑ i,k i*G i
  have r : |(R:ℚ)|≤2*ε*x a:=round_side x v k F d (x a) t ε dp hk A
    (by dsimp [F];rw [←det_right,←det_right,ex,ev];exact ea)
  have s : |(S:ℚ)|≤2*ε*x b:=round_side x v k G d (x b) t ε dp hk B
    (by dsimp [G];rw [←det_left,←det_left,ex,ev];exact eb)
  let y:=fun i=> v i-d*k i+(if i=a then R else 0)+(if i=b then S else 0)
  have ne : a≠b:=by rintro rfl;dsimp [davenport_det] at dp;nlinarith
  refine ⟨y,?_,(round_add P a b d rfl k v R S rfl rfl y (fun _=> rfl)).trans ev⟩
  intro i
  have pos : (0:ℚ)< x i:=pos_of_mul_pos_right
    ((show (0:ℚ)< d by exact_mod_cast dp).trans (size i)) ep.le
  have corr : |(y i:ℚ)-((v i-d*k i:ℤ):ℚ)|≤2*ε*x i := by
    by_cases h : i=a
    · subst i;simpa [y,ne] using r
    by_cases g : i=b
    · subst i;simpa [y,ne.symm] using s
    simp only [y,if_neg g,if_neg h,add_zero,sub_self,abs_zero]
    positivity
  have good : 0<(y i:ℚ) ∧ (y i:ℚ)< x i:=by
    have z : (d:ℚ)<ε*x i:=size i
    constructor <;> linarith only [z,abs_le.mp corr,abs_le.mp (hk i),
      mul_le_mul_of_nonneg_right lo pos.le,mul_le_mul_of_nonneg_right hi pos.le,mul_pos ep pos]
  exact_mod_cast good
end BoxRound

open scoped BigOperators
namespace AsymptoticTip
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
variable {n : ℕ}

private theorem forbid (P : Fin n → ℤ×ℤ) (x : Fin n → ℤ)
    (tiny : ∀ i j k, 3*|davenport_det (P i) (P j)|<x k)
    (minimal : ∀ y : Fin n → ℤ,(∀ i,0≤y i ∧ y i<x i) →
      (∑ i,(P i).1*y i)=0 → (∑ i,(P i).2*y i)=0 → y=0)
    (a b c : Fin n) (p : 0<davenport_det (P a) (P b))
    (q : 0≤davenport_det (P c) (P a)) : davenport_det (P b) (P c)<0:=by
  by_contra! r
  let A:=davenport_det (P b) (P c)
  let B:=davenport_det (P c) (P a)
  let C:=davenport_det (P a) (P b)
  let y:=fun i => (if i=a then A else 0)+(if i=b then B else 0)+(if i=c then C else 0)
  have eq (U : Fin n → ℤ) : (∑ i,U i*y i)=U a*A+U b*B+U c*C :=by
    simp [y,mul_add,mul_ite,Finset.sum_add_distrib]
  have e:=minimal y (by
    intro i
    have h:=tiny b c i;have g:=tiny c a i;have f:=tiny a b i
    rw [abs_of_nonneg r] at h;rw [abs_of_nonneg q] at g;rw [abs_of_pos p] at f
    dsimp [y,A,B,C];split_ifs <;> constructor <;> omega)
    (by rw [eq];dsimp [A,B,C,davenport_det];ring)
    (by rw [eq];dsimp [A,B,C,davenport_det];ring)
  have z:=congrFun e c;simp only [y,if_pos rfl,Pi.zero_apply,A,B,C] at z
  split_ifs at z <;> omega

private theorem raise (F G : Fin n → ℚ) (a : Fin n) (pos : 0<G a)
    (zero : ∀ i,G i=0 → 0<F i)
    (ord : ∀ i j,0<G i → G j<0 → G i*F j - G j*F i>0) :
    ∃ t : ℚ, ∀ i,0<F i+t*G i:=by
  let U:=Finset.univ.filter (fun i=>0<G i)
  let V:=Finset.univ.filter (fun i=>G i<0)
  let s:=fun i=> -F i/G i
  obtain ⟨p,hp,largest⟩:=U.exists_max_image s ⟨a,by simp [U,pos]⟩
  have pp : 0<G p:=(Finset.mem_filter.mp hp).2
  obtain ⟨t,low,high⟩ : ∃ t : ℚ,s p<t ∧ ∀ i∈V,t<s i:=by
    by_cases nz : V.Nonempty
    · obtain ⟨q,hq,h⟩:=V.exists_min_image s nz
      have qn : G q<0:=(Finset.mem_filter.mp hq).2
      have pq : s p<s q:=by
        rw [show s p= -F p/G p from rfl,show s q= -F q/G q from rfl,div_lt_iff₀ pp,div_mul_eq_mul_div,
          lt_div_iff_of_neg qn]
        linarith only [ord p q pp qn]
      obtain ⟨t,l,u⟩:=exists_between pq
      exact ⟨t,l,fun i hi=>u.trans_le (h i hi)⟩
    exact ⟨s p+1,by linarith,fun i hi=>False.elim (nz ⟨i,hi⟩)⟩
  refine ⟨t,?_⟩
  intro i
  rcases lt_trichotomy (G i) 0 with neg|z|p
  · have w:=(lt_div_iff_of_neg neg).mp (high i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,neg⟩))
    linarith
  · simpa [z] using zero i z
  · have w:=(div_lt_iff₀ p).mp ((largest i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩)).trans_lt low)
    linarith

private theorem positive (P : Fin n → ℤ×ℤ) (x : Fin n → ℤ)
    (tiny : ∀ i j k, 3*|davenport_det (P i) (P j)|<x k)
    (minimal : ∀ y : Fin n → ℤ,(∀ i,0≤y i ∧ y i<x i) →
      (∑ i,(P i).1*y i)=0 → (∑ i,(P i).2*y i)=0 → y=0)
    (a b : Fin n) (d : 0<davenport_det (P a) (P b)) : ∃ u v : ℚ,∀ i,0< nearPivotPrice u v (P i):=by
  let F:=fun i=>(davenport_det (P i) (P b):ℚ)
  let G:=fun i=>(davenport_det (P a) (P i):ℚ)
  have rev (i j) : davenport_det (P i) (P j)= -davenport_det (P j) (P i):=by
    dsimp [davenport_det];ring
  have zero (i) (h : G i=0) : 0<F i:=by
    have e : davenport_det (P a) (P i)=0:=by dsimp [G] at h;exact_mod_cast h
    have q:=forbid P x tiny minimal a b i d (by rw [rev i,e,neg_zero])
    dsimp only [F];exact_mod_cast (show 0< davenport_det (P i) (P b) by rw [rev i];omega)
  have ord (i j) (ip : 0<G i) (jn : G j<0) : G i*F j-G j*F i>0:=by
    have p : 0<davenport_det (P a) (P i):=by dsimp [G] at ip;exact_mod_cast ip
    have q : davenport_det (P a) (P j)<0:=by dsimp [G] at jn;exact_mod_cast jn
    have e:=forbid P x tiny minimal a i j p (by rw [rev j];omega)
    have h : G i*F j-G j*F i= -(davenport_det (P i) (P j):ℚ)*davenport_det (P a) (P b):=by
      dsimp [G,F,davenport_det];push_cast;ring
    rw [h];exact mul_pos (neg_pos.mpr (by exact_mod_cast e)) (by exact_mod_cast d)
  obtain ⟨t,h⟩:=raise F G b (by dsimp [G];exact_mod_cast d) zero ord
  refine ⟨(P b).2-t*(P a).2,-(P b).1+t*(P a).1,?_⟩
  intro i
  have s:=h i
  dsimp [nearPivotPrice,F,G,davenport_det] at s ⊢;push_cast at s
  linarith only [s]

end AsymptoticTip

open scoped BigOperators
namespace AsymptoticTip
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

private theorem displacement (R S A B u v : ℚ)
    (pa : 0<A) (pb : B<0) (pu : 0<u) (pv : 0<v) (e : R*u+S*v=0) :
    |R| *|A|≤|R*A+S*B| ∧ |S| *|B|≤|R*A+S*B|:=by
  rw [←abs_mul,←abs_mul]
  rcases le_or_gt R 0 with r|r
  · have s : 0≤S:=nonneg_of_mul_nonneg_left
      (by linarith only [e,mul_nonpos_of_nonpos_of_nonneg r pu.le] : 0≤S*v) pv
    have x:=mul_nonpos_of_nonpos_of_nonneg r pa.le
    have y:=mul_nonpos_of_nonneg_of_nonpos s pb.le
    rw [abs_of_nonpos x,abs_of_nonpos y,abs_of_nonpos (add_nonpos x y)]
    constructor <;> linarith
  have s : S≤0:=by
    by_contra! bad;exact (add_pos (mul_pos r pu) (mul_pos bad pv)).ne' e
  have x:=(mul_pos r pa).le
  have y:=mul_nonneg_of_nonpos_of_nonpos s pb.le
  rw [abs_of_nonneg x,abs_of_nonneg y,abs_of_nonneg (add_nonneg x y)]
  constructor <;> linarith

private theorem err (a b w q : ℤ×ℤ) (x y : ℤ) (u v t ε H : ℚ) (g : (ℤ×ℤ) →+ ℤ)
    (d : 0<davenport_det a b) (ua : 0< nearPivotPrice u v a) (ub : 0< nearPivotPrice u v b)
    (ga : 0<g a) (gb : g b<0)
    (lo : 0≤t) (hi : t≤1) (cost : nearPivotPrice u v w=t*nearPivotPrice u v q)
    (small : |(g w:ℚ)|≤H) (full : |(g q:ℚ)|≤H)
    (ra : 2*H≤ε*x*|(g a:ℚ)|) (rb : 2*H≤ε*y*|(g b:ℚ)|) :
    |(davenport_det w b:ℚ)-t*davenport_det q b|≤ ε*x*davenport_det a b ∧
    |(davenport_det a w:ℚ)-t*davenport_det a q|≤ ε*y*davenport_det a b:=by
  let R:ℚ:=(davenport_det w b:ℚ)-t*davenport_det q b
  let S:ℚ:=(davenport_det a w:ℚ)-t*davenport_det a q
  let D:ℚ:=davenport_det a b
  have dp : 0<D:=by dsimp [D];exact_mod_cast d
  have id (p : ℤ×ℤ) :
      (davenport_det p b:ℚ)*g a+(davenport_det a p:ℚ)*g b=D*g p:=by
    have eq : davenport_det p b • a+davenport_det a p • b=davenport_det a b • p:=by
      ext <;> simp [smul_eq_mul,davenport_det] <;> ring
    have e:=congrArg g eq
    simp only [_root_.map_add,map_zsmul,smul_eq_mul] at e
    dsimp [D];exact_mod_cast e
  have z : R*nearPivotPrice u v a+S*nearPivotPrice u v b=0:=by
    dsimp [R,S,davenport_det,nearPivotPrice] at cost ⊢;push_cast
    linear_combination ((a.1:ℚ)*b.2-(a.2:ℚ)*b.1)*cost
  have h:=displacement R S (g a) (g b) _ _ (by exact_mod_cast ga) (by exact_mod_cast gb) ua ub z
  have e : R*g a+S*g b=D*((g w:ℚ)-t*g q):=by
    dsimp only [R,S];linear_combination id w - t*id q
  have bound : |R*g a+S*g b|≤D*(2*H):=by
    rw [e,abs_mul,abs_of_pos dp]
    apply mul_le_mul_of_nonneg_left _ dp.le
    apply (abs_sub _ _).trans;rw [abs_mul,abs_of_nonneg lo]
    linarith only [small,full,mul_le_of_le_one_left (abs_nonneg (g q:ℚ)) hi]
  constructor
  · apply le_of_mul_le_mul_right _ (abs_pos.mpr (by exact_mod_cast ga.ne' : (g a:ℚ)≠0))
    exact h.1.trans (bound.trans (by linarith only [mul_le_mul_of_nonneg_left ra dp.le,
      show (davenport_det a b:ℚ)=D from rfl]))
  · apply le_of_mul_le_mul_right _ (abs_pos.mpr (by exact_mod_cast gb.ne : (g b:ℚ)≠0))
    exact h.2.trans (bound.trans (by linarith only [mul_le_mul_of_nonneg_left rb dp.le,
      show (davenport_det a b:ℚ)=D from rfl]))

end AsymptoticTip

open scoped BigOperators
namespace AsymptoticTip
open BoxRound
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {n m : ℕ}

private theorem thin (P : Fin n → ℤ×ℤ) (x : Fin n → ℤ)
    (T : Multiset (ℤ×ℤ)) (θ : ℚ) (tp : 0<θ) (tl : 12*θ≤1)
    (box : ∀ i, |(P i).1|≤ m ∧ |(P i).2|≤ m)
    (rest : ∀ p ∈ T, |p.1|≤ m ∧ |p.2|≤ m)
    (total : (∑ i,(P i).1*x i)=T.sum.1 ∧ (∑ i,(P i).2*x i)=T.sum.2)
    (minimal : ∀ y : Fin n → ℤ,(∀ i,0≤y i ∧ y i<x i) →
      (∑ i,(P i).1*y i)=0 → (∑ i,(P i).2*y i)=0 → y=0)
    (avoids : ∀ U ≤ T,∀ y : Fin n → ℤ,(∀ i,0< y i ∧ y i< x i) →
        (∑ i,(P i).1*y i)=U.sum.1 → (∑ i,(P i).2*y i)=U.sum.2 → False)
    (a b : Fin n) (d : 0<davenport_det (P a) (P b))
    (tiny : ∀ i j k,((n:ℚ)+3)*|(davenport_det (P i) (P j):ℚ)|<θ*x k)
    (g : (ℤ×ℤ) →+ ℤ) (ga : 0<g (P a)) (gb : g (P b)<0)
    (H : ℚ) (small : ∀ W≤T,|(g W.sum:ℚ)|≤H)
    (A : 2*H≤θ*x a*|(g (P a):ℚ)|) (B : 2*H≤θ*x b*|(g (P b):ℚ)|) :
    (1-4*θ)*(∑ i,(x i:ℚ))<4*(m:ℚ)^2:=by
  have xp (i) : 0<(x i:ℚ):=pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) (tiny a b i)) tp.le
  have weak (i j k) : 3*|davenport_det (P i) (P j)|<x k:=by
    have h:=tiny i j k
    have l:=mul_le_of_le_one_left (xp k).le (by linarith : θ≤1)
    have b : 3*|(davenport_det (P i) (P j):ℚ)|<(x k:ℚ):=by
      linarith only [h,l,mul_nonneg (Nat.cast_nonneg (α:=ℚ) n) (abs_nonneg (davenport_det (P i) (P j):ℚ))]
    exact_mod_cast b
  have z (i) : (davenport_det (P a) (P b):ℚ)<θ*x i:=by
    have e : 0<(davenport_det (P a) (P b):ℚ):=by exact_mod_cast d
    have w:=tiny a b i
    rw [abs_of_pos e] at w
    linarith only [e,w,mul_nonneg (Nat.cast_nonneg (α:=ℚ) n) e.le]
  have leak (f h : Fin n → Fin n) (k : Fin n) :
      (∑ i,|(davenport_det (P (f i)) (P (h i)):ℚ)|)≤θ*x k:=by
    apply le_of_mul_le_mul_left _ (by positivity : 0<(n:ℚ)+3)
    rw [Finset.mul_sum]
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(tiny (f i) (h i) k).le)).trans
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith only [mul_pos tp (xp k)]
  obtain ⟨r,s,ok⟩:=positive P x weak minimal a b d
  obtain ⟨c,e,u,v,ne,ec,ee,low⟩:=pair P ⟨a,b,d.ne'⟩ r s ok
  have pos (i) : 0< nearPivotPrice u v (P i):=lt_of_lt_of_le zero_lt_one (low i)
  have cost:=ht_sum P u v x T.sum total.1 total.2
  have gt : 0< nearPivotPrice u v T.sum:=by
    rw [←cost]
    exact Finset.sum_pos (fun i _=>mul_pos (pos i) (xp i)) ⟨a,Finset.mem_univ _⟩
  have le : (∑ i,(x i:ℚ))≤nearPivotPrice u v T.sum:=by
    rw [←cost];exact Finset.sum_le_sum (fun i _=>le_mul_of_one_le_left (xp i).le (low i))
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left le (by linarith : 0≤1-4*θ))
  apply big_linear P T c e u v (4*θ) (by positivity) (by linarith)
    ⟨x,total⟩ gt _ ne ec ee box rest
  rintro U ut ⟨y,py,qy⟩
  by_contra! middle
  let t:=nearPivotPrice u v U.sum/nearPivotPrice u v T.sum
  have lo : 4*θ≤t:=(le_div_iff₀ gt).mpr middle.1
  have hi : t≤1-4*θ:=(div_le_iff₀ gt).mpr middle.2
  obtain ⟨ea,eb⟩:=err (P a) (P b) U.sum T.sum (x a) (x b) u v t θ H g d
    (pos a) (pos b) ga gb (by linarith) (by linarith) (div_mul_cancel₀ _ gt.ne').symm
    (small U ut) (small T le_rfl) A B
  have equiv (w : Fin n → ℤ) (R : Multiset (ℤ×ℤ))
      (p : (∑ i,(P i).1*w i)=R.sum.1) (q : (∑ i,(P i).2*w i)=R.sum.2) :
      vec P w=R.sum:=Prod.ext (by simpa [vec,mul_comm] using p) (by simpa [vec,mul_comm] using q)
  obtain ⟨w,pw,eq⟩:=rounded P a b x y θ t tp lo hi d z
    (leak id (fun _=>b) a) (leak (fun _=>a) id b) T.sum (equiv x T total.1 total.2) U.sum (equiv y U py qy) ea eb
  exact avoids U ut w pw (by simpa [vec,mul_comm] using congrArg Prod.fst eq)
    (by simpa [vec,mul_comm] using congrArg Prod.snd eq)
end AsymptoticTip

end
open scoped BigOperators
namespace BoxGrowth
open Multiset
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
private theorem enumeration {α : Type*} (S : Multiset α) :
    ∃ n : ℕ, ∃ f : Fin n → α, Finset.univ.val.map f = S := by
  classical
  have bind {n : ℕ} (f : Fin n → α) (u : Finset (Fin n)) :
      u.val.map f=∑ i∈u,({f i} : Multiset α):=by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert i u ni ih =>
      rw [Finset.sum_insert ni,←ih,Finset.insert_val_of_notMem ni,Multiset.map_cons,Multiset.singleton_add]
  induction S using Multiset.induction_on with
  | empty => exact ⟨0,Fin.elim0,by simp⟩
  | @cons a S ih =>
    obtain ⟨n,f,e⟩:=ih
    refine ⟨n+1,Fin.cons a f,?_⟩
    rw [bind,Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,←bind,e,Multiset.singleton_add]
private theorem singles {α : Type*} {n : ℕ} (f : Fin n → α) (s : Finset (Fin n)) :
    (∑ i∈s,({f i} : Multiset α))=s.val.map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s ni ih =>
    rw [Finset.sum_insert ni,ih,Finset.insert_val_of_notMem ni,Multiset.map_cons,Multiset.singleton_add]

private theorem atoms_bound (m : ℕ) (mp : 0< m) (S : Multiset (ℤ×ℤ))
    (atom : multiset_is_minimal_zero_sum S) (box : ∀ p∈S,|p.1|≤ m ∧ |p.2|≤ m) :
    S.card ≤ 289*m^2:=by
  obtain ⟨n,f,eq⟩:=enumeration S
  have mem (i) : f i∈S:=by rw [←eq];exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩
  have sum : (∑ i,({f i} : Multiset (ℤ×ℤ)))=S:=by
    rw [singles,eq]
  have h:=planar_atom_small_sums_on_disjoint_blocks m m (fun i=>{f i}) (sum.symm ▸ atom)
    (fun i=> by simpa using box _ (mem i)) (fun i=>{f i}) (by
      intro i p hp
      obtain rfl:=Finset.mem_singleton.mp hp
      exact ⟨(box _ (mem i)).1,(box _ (mem i)).2,_,le_rfl,by simp,Multiset.sum_singleton _⟩)
  have e : S.card=n:=by rw [←eq,Multiset.card_map];simp
  simp only [Finset.card_singleton,Finset.sum_const,smul_eq_mul,Finset.card_univ,Fintype.card_fin,mul_one] at h
  rw [e]
  exact h.trans (by nlinarith)

private theorem neg_sum (O : Multiset (ℤ×ℤ)) :
    (O.map Neg.neg).sum= -O.sum := by
  induction O using Multiset.induction_on with
  | empty => simp
  | cons a T ih => simp only [Multiset.map_cons,Multiset.sum_cons,ih,neg_add]

private theorem abs_box {m : ℕ} (p : ℤ×ℤ) (hp : p∈int_box_two m) :
    |p.1|≤ m ∧ |p.2|≤ m := by
  simpa only [int_box_two,Finset.mem_product,Finset.mem_Icc,abs_le] using hp

private def long (m : ℕ) (S : Multiset (ℤ×ℤ)) :=
  0< m ∧ multiset_is_minimal_zero_sum S ∧ (∀ p∈S,p∈int_box_two m) ∧ 4*m^2≤S.card

private def cut (m : ℕ) (S : Multiset (ℤ×ℤ)) (ρ ε : ℚ)
    (R O : Multiset (ℤ×ℤ)) :=
  S=R+O ∧ (O.card:ℚ)≤ε*(m:ℚ)^2 ∧ 3*m^2≤R.card ∧
  (∀ p∈R,ρ*(m:ℚ)^2≤S.count p ∧ R.count p=S.count p) ∧
  (∀ p∈S,ρ*(m:ℚ)^2≤S.count p → p∈R)

private theorem take_cut (ε δ : ℚ) (ep : 0<ε) (el : ε≤1) (dp : 0<δ) :
    ∃ (ρ : ℚ) (M : ℕ),0<ρ ∧ ρ≤δ ∧ ∀ m≥M,∀ S,long m S → ∃ R O,cut m S ρ ε R O:=by
  obtain ⟨q,M,p,work⟩:=square_atom_low_multiplicity_tail_is_uniformly_small ε ep
  let ρ:=min q δ
  refine ⟨ρ,M,lt_min p dp,min_le_right ..,?_⟩
  rintro m hm S ⟨mp,atom,box,len⟩
  let f:=fun p=>(S.count p:ℚ)<ρ*(m:ℚ)^2
  let R:=S.filter (fun p=>¬f p)
  let O:=S.filter f
  have eq : S=R+O:=by rw [add_comm];exact (filter_add_not f S).symm
  have l : (O.card:ℚ)≤ε*(m:ℚ)^2:=by
    apply le_trans _ (work m hm S atom box)
    exact_mod_cast card_le_card (monotone_filter_right S (p:=f) (q:=fun p=>(S.count p:ℚ)<q*(m:ℚ)^2)
      (fun _ h=>lt_of_lt_of_le h (mul_le_mul_of_nonneg_right (min_le_left q δ) (sq_nonneg (m:ℚ)))))
  have le : O.card≤ m^2:=by exact_mod_cast l.trans (mul_le_of_le_one_left (sq_nonneg (m:ℚ)) el)
  have card : S.card=R.card+O.card:=by rw [eq,card_add]
  refine ⟨R,O,eq,l,by omega,?_,?_⟩
  · intro p hp
    have h : ¬f p:=(mem_filter.mp hp).2
    exact ⟨le_of_not_gt h,count_filter_of_pos h⟩
  · intro p hp h
    exact mem_filter.mpr ⟨hp,h.not_gt⟩

private theorem large_for (c : ℚ) (cp : 0< c) (a : ℕ) :
    ∃ M : ℕ,∀ m≥M,(a:ℚ)+m< c*(m:ℚ)^2:=by
  obtain ⟨M,hM⟩:=exists_nat_gt (((a:ℚ)+1)/c)
  refine ⟨M+1,?_⟩
  intro m hm
  have v : (1:ℚ)≤ m:=by exact_mod_cast (by omega : 1≤ m)
  have h : (a:ℚ)+1< m*c:=(div_lt_iff₀ cp).mp (hM.trans_le (by exact_mod_cast (by omega : M≤ m)))
  linarith only [mul_lt_mul_of_pos_right h (show (0:ℚ)< m by linarith),
    le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℚ) a) v]

private theorem pack {m : ℕ} {S R O : Multiset (ℤ×ℤ)} {ρ ε : ℚ} (a : long m S)
    (q : cut m S ρ ε R O) (rp : 0<ρ) {K : ℕ} (hk : 289/ρ≤(K:ℚ)) :
    ∃ n≤K, ∃ (v : Fin n → ℤ×ℤ) (x : Fin n → ℤ) (T : Multiset (ℤ×ℤ)),
      (∀ i,v i∈S) ∧ (∀ i,x i=(S.count (v i):ℤ)) ∧ (∀ i,ρ*(m:ℚ)^2≤x i) ∧
      (∀ p∈S,ρ*(m:ℚ)^2≤S.count p → ∃ i,v i=p) ∧
      (R.card:ℤ)=(∑ i,x i) ∧
      T.card=O.card ∧ (∀ p∈T,p∈int_box_two m) ∧
      ((∑ i,(v i).1*x i)=T.sum.1 ∧ (∑ i,(v i).2*x i)=T.sum.2) ∧
      (∀ U≤T,∀ y : Fin n → ℤ,(∀ i,0≤y i ∧ y i<x i) →
        (∑ i,(v i).1*y i)=U.sum.1 → (∑ i,(v i).2*y i)=U.sum.2 → y=0):=by
  classical
  obtain ⟨e,small,len,hd,back⟩:=q
  obtain ⟨mp,atom,box,_⟩:=a
  have cap:=atoms_bound m mp S atom (fun p hp=>abs_box p (box p hp))
  let n:=R.toFinset.card
  let E : Fin n ≃ R.toFinset := (Finset.equivFinOfCardEq (show R.toFinset.card=n from rfl)).symm
  let v : Fin n → ℤ×ℤ := fun i=>(E i).val
  let x : Fin n → ℕ := fun i=>R.count (v i)
  have mem (i) : v i∈R:=mem_toFinset.mp (E i).property
  have ex (p) (hp : p∈S) (hc : ρ*(m:ℚ)^2≤S.count p) : ∃ i,v i=p:=by
    exact ⟨E.symm ⟨p,mem_toFinset.mpr (back p hp hc)⟩,by simp [v]⟩
  have orig : R=∑ i,Multiset.replicate (x i) (v i):=by
    conv_lhs => rw [← Multiset.toFinset_sum_count_nsmul_eq R]
    rw [← Finset.sum_coe_sort]
    simpa only [Multiset.nsmul_singleton,x,v] using
      (E.sum_comp (fun p : R.toFinset => R.count p.val • ({p.val} : Multiset (ℤ×ℤ)))).symm
  have big (i) : ρ*(m:ℚ)^2≤x i:=by
    have h:=hd _ (mem i)
    dsimp [x];rw [h.2];exact h.1
  have card : R.card=∑ i,x i:=by rw [orig];simp [Multiset.card_sum]
  have bound : n≤K:=by
    have up : (R.card:ℚ)≤289*(m:ℚ)^2:=by
      exact_mod_cast (show R.card≤289*m^2 by rw [e,card_add] at cap;omega)
    have low : (n:ℚ)*(ρ*(m:ℚ)^2)≤R.card:=by
      rw [card,Nat.cast_sum]
      simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>big i)
    have nc : (n:ℚ)≤289/ρ:=by
      apply (le_div_iff₀ rp).mpr
      apply le_of_mul_le_mul_right _ (show 0<(m:ℚ)^2 by positivity)
      rw [mul_assoc];exact low.trans up
    exact_mod_cast nc.trans hk
  refine ⟨n,bound,v,(fun i=>x i),O.map Neg.neg,fun i=>by rw [e];exact mem_add.mpr (Or.inl (mem i)),
    (fun i=>by simp [x,(hd _ (mem i)).2]),(fun i=>by exact_mod_cast big i),ex,by rw [card,Nat.cast_sum],card_map _ _,?_,?_⟩
  · intro p hp
    obtain ⟨r,hr,rfl⟩:=mem_map.mp hp
    have h:=box r (by rw [e];exact mem_add.mpr (Or.inr hr))
    simpa only [int_box_two,Finset.mem_product,Finset.mem_Icc,←abs_le,Prod.fst_neg,Prod.snd_neg,abs_neg] using h
  have np : 0<n:=by
    by_contra! no
    have u : n=0:=by omega
    have hh : R=0:=by simpa [n] using u
    rw [hh,card_zero] at len;nlinarith
  let a : Fin n:=⟨0,np⟩
  rw [e] at atom
  let M (z : Fin n → ℕ) := ∑ i, Multiset.replicate (z i) (v i)
  have sumM (z : Fin n → ℕ) : (M z).sum = ∑ i, (z i) • v i := by
    change Multiset.sumAddMonoidHom _ = _
    rw [map_sum]
    simp [Multiset.coe_sumAddMonoidHom]
  have components (z : Fin n → ℕ) :
      (M z).sum = (∑ i,(v i).1*(z i:ℤ), ∑ i,(v i).2*(z i:ℤ)) := by
    rw [sumM]
    ext <;> simp [Prod.fst_sum,Prod.snd_sum,nsmul_eq_mul,mul_comm]
  have cards (t : Fin n → ℕ) : (M t).card = ∑ i,t i:=by simp [M,Multiset.card_sum]
  have hM : R=M x:=orig
  have length : R.card=∑ i,x i:=by rw [hM,cards]
  have eq : R.sum=(O.map Neg.neg).sum:=by
    have total:=atom.2.1
    rw [Multiset.sum_add] at total
    rw [neg_sum];exact eq_neg_of_add_eq_zero_left total
  rw [hM,components] at eq
  have avoid (U : Multiset (ℤ×ℤ)) (ut : U≤ O.map Neg.neg) (y : Fin n → ℤ)
      (hy : ∀ i,0≤ y i ∧ y i< x i)
      (p : (∑ i,(v i).1*y i)=U.sum.1) (q : (∑ i,(v i).2*y i)=U.sum.2) : y=0:=by
    obtain ⟨part,ro,rfl⟩:=submultiset_lifts_through_map Neg.neg O U ut
    let z := fun i => (y i).toNat
    have zcast (i) : (z i:ℤ)=y i := Int.toNat_of_nonneg (hy i).1
    have lt (i) : z i< x i:=by have:=hy i;dsimp [z];omega
    have sub : M z ≤ R:=by
      rw [hM]
      exact Finset.sum_le_sum (fun i _=>(Multiset.replicate_le_replicate _).mpr (lt i).le)
    have free : (M z+part).sum=0:=by
      rw [Multiset.sum_add,components]
      simp only [zcast,p,q,neg_sum,Prod.mk.eta,neg_add_cancel]
    by_cases zero : M z+part=0
    · have sz:=congrArg Multiset.card zero
      rw [Multiset.card_add,cards,Multiset.card_zero] at sz
      funext i
      have hi : z i=0:=Finset.sum_eq_zero_iff.mp (by omega : (∑ i,z i)=0) i (Finset.mem_univ i)
      have:=zcast i
      change y i=(0:ℤ)
      omega
    · have full:=atom.2.2 _ (add_le_add sub ro) zero free
      have sizes:=congrArg Multiset.card full
      rw [Multiset.card_add,Multiset.card_add,cards,length] at sizes
      have smaller : (∑ i,z i)<∑ i,x i:=Finset.sum_lt_sum
        (fun i _=>(lt i).le) ⟨a,Finset.mem_univ _,lt a⟩
      have:=Multiset.card_le_card ro
      omega
  exact ⟨⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩,avoid⟩
end BoxGrowth

open scoped BigOperators
namespace BoxGrowth
open BoxSqueeze
set_option maxHeartbeats 2000000
set_option maxRecDepth 11000

private def excessive (m : ℕ) (S : Multiset (ℤ×ℤ)) (θ : ℚ) :=
  long m S ∧ 4*(m:ℚ)^2≤ (1-6*θ)*S.card

private theorem contradiction {θ η : ℚ} {m : ℕ} {S R O : Multiset (ℤ×ℤ)}
    (h : excessive m S θ) (tp : 0<θ) (tl : 12*θ≤1) (l : η≤θ)
    (eq : S=R+O) (small : (O.card:ℚ)≤η*(m:ℚ)^2)
    (cap : (1-5*θ)*(R.card:ℚ)<4*(m:ℚ)^2) : False:=by
  have bound : 4*(m:ℚ)^2≤S.card:=by exact_mod_cast h.1.2.2.2
  have le : (O.card:ℚ)≤θ*(m:ℚ)^2:=small.trans (mul_le_mul_of_nonneg_right l (sq_nonneg _))
  have count : (S.card:ℚ)=R.card+O.card:=by rw [eq,Multiset.card_add,Nat.cast_add]
  have e : θ*(m:ℚ)^2≤θ*S.card:=mul_le_mul_of_nonneg_left (by linarith only [bound,sq_nonneg (m:ℚ)]) tp.le
  linarith only [h.2,cap,le,e,count,congrArg (fun x=>θ*x) count,mul_nonneg tp.le (Nat.cast_nonneg (α:=ℚ) O.card)]

private theorem no_area (θ δ : ℚ) (tp : 0<θ) (tl : 12*θ≤1) (dp : 0<δ) :
    ∃ M : ℕ,∀ m≥M,∀ S,excessive m S θ → ∀ a∈S,∀ b∈S,
      δ*(m:ℚ)^2≤S.count a → δ*(m:ℚ)^2≤S.count b →
      |(davenport_det a b:ℚ)|<δ*(m:ℚ)^2:=by
  classical
  let η:=min θ (θ*δ^2/4)
  have ep : 0<η:=by dsimp [η];positivity
  have el : η≤θ:=min_le_left ..
  obtain ⟨ρ,M,rp,rd,give⟩:=take_cut η δ ep (by linarith) dp
  obtain ⟨K,hK⟩:=exists_nat_gt (289/ρ)
  choose N work using (fun n=>separated n θ δ tp (by linarith) dp)
  let B:=(Finset.range (K+1)).sup N
  obtain ⟨L,hL⟩:=large_for ρ rp B
  obtain ⟨J,hJ⟩:=large_for (θ*δ^2/4) (by positivity) K
  refine ⟨M+L+J,?_⟩
  intro m hm S h a ha b hb av bv
  by_contra! hd
  obtain ⟨R,O,cut'⟩:=give m (by omega) S h.1
  obtain ⟨n,nk,P,x,T,mem,ct,lb,cover,len,tc,rest,moment,avoid⟩:=pack h.1 cut' rp hK.le
  have le:=mul_le_mul_of_nonneg_right rd (sq_nonneg (m:ℚ))
  obtain ⟨i,rfl⟩:=cover a ha (le.trans av)
  obtain ⟨j,rfl⟩:=cover b hb (le.trans bv)
  have mp:=h.1.1
  have dim : (n:ℚ)≤θ*δ^2/4*(m:ℚ)^2:=by
    have nn : (n:ℚ)≤K:=by exact_mod_cast nk
    linarith only [nn,hJ m (by omega),Nat.cast_nonneg (α:=ℚ) m]
  have big (i) : (N n:ℤ)<x i:=by
    have bound : N n≤B:=Finset.le_sup (f:=N) (Finset.mem_range.mpr (by omega : n<K+1))
    have q : (N n:ℚ)≤B:=by exact_mod_cast bound
    have e : (N n:ℚ)<x i:=by linarith only [q,hL m (by omega),lb i,Nat.cast_nonneg (α:=ℚ) m]
    exact_mod_cast e
  have many : 2*(m:ℤ)^2≤∑ i,x i:=by
    rw [←len];exact_mod_cast (by have:=cut'.2.2.1;omega : 2*m^2≤R.card)
  have up : (T.card:ℚ)≤θ*δ^2/4*(m:ℚ)^2:=by
    rw [tc];exact cut'.2.1.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _))
  have abs : |(T.sum.1:ℚ)|≤(T.card:ℚ)*m ∧ |(T.sum.2:ℚ)|≤(T.card:ℚ)*m:=by
    exact_mod_cast BoxScatter.lengths T m rest
  have bd:=mul_le_mul_of_nonneg_right up (Nat.cast_nonneg (α:=ℚ) m)
  have eq : balance P x=T.sum:=Prod.ext moment.1 moment.2
  have cap:=work n m P x i j mp (fun i=>abs_box _ (h.1.2.2.1 _ (mem i))) big
    (by rw [ct];exact_mod_cast av) (by rw [ct];exact_mod_cast bv) hd many dim
    (by rw [eq];exact abs.1.trans bd) (by rw [eq];exact abs.2.trans bd)
    (fun y hy z=>avoid 0 (Multiset.zero_le _) y hy
      (by simpa [balance] using congrArg Prod.fst z) (by simpa [balance] using congrArg Prod.snd z))
  apply contradiction h tp tl el cut'.1 cut'.2.1
  have count : (R.card:ℚ)=(∑ i,(x i:ℚ)):=by exact_mod_cast len
  rwa [count]

end BoxGrowth

open scoped BigOperators
namespace BoxGrowth
open Multiset
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

private theorem two {S : Multiset (ℤ×ℤ)} {p q : ℤ×ℤ} (ne : p≠q) {x y : ℕ}
    (a : x≤S.count p) (b : y≤S.count q) :
    replicate x p+replicate y q≤S:=by
  rw [Multiset.le_iff_count]
  intro r;rw [count_add,count_replicate,count_replicate]
  by_cases e : p=r
  · subst r;simpa [ne.symm] using a
  by_cases h : q=r
  · subst r;simpa [ne] using b
  simp [e,h]

private theorem parallel (p q : ℤ×ℤ) (g : (ℤ×ℤ) →+ ℤ) (line : davenport_det p q=0) :
    g p • q=g q • p:=by
  have eq : p.1 • q=q.1 • p ∧ p.2 • q=q.2 • p:=by
    dsimp [davenport_det] at line
    constructor <;> ext <;> simp [smul_eq_mul] <;> nlinarith
  have a:=congrArg g eq.1
  have b:=congrArg g eq.2
  simp only [map_zsmul,smul_eq_mul] at a b
  ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> linarith

private theorem direction {m : ℕ} {S : Multiset (ℤ×ℤ)} (h : long m S)
    (g : (ℤ×ℤ) →+ ℤ) (bd : ∀ p∈int_box_two m,|g p|≤ m)
    (p q : ℤ×ℤ) (a : p∈S) (b : q∈S) (x : m<S.count p) (y : m<S.count q)
    (pa : 0<g p) (line : davenport_det p q=0) : 0<g q:=by
  by_contra! neg
  have ne : p≠q:=by intro e;rw [e] at pa;omega
  have hp:=abs_le.mp (bd p (h.2.2.1 p a))
  have hq:=abs_le.mp (bd q (h.2.2.1 q b))
  let X:=(-g q).toNat
  let Y:=(g p).toNat
  have l : X<S.count p:=by dsimp [X];omega
  have r : Y<S.count q:=by dsimp [Y];omega
  let T:=replicate X p+replicate Y q
  have sub : T≤S:=two ne l.le r.le
  have tn : T≠0:=by
    have y0 : 0<Y:=by dsimp [Y];omega
    intro e;have:=congrArg card e;simp [T] at this;omega
  have zero : T.sum=0:=by
    dsimp only [T]
    rw [sum_add,sum_replicate,sum_replicate,←natCast_zsmul,←natCast_zsmul]
    dsimp only [X,Y]
    rw [Int.toNat_of_nonneg (neg_nonneg.mpr neg),Int.toNat_of_nonneg pa.le,parallel p q g line,neg_smul,neg_add_cancel]
  have full:=congrArg (Multiset.count p) (h.2.1.2.2 _ sub tn zero)
  simp [T,count_replicate,ne.symm] at full;omega

private def radius (p : ℤ×ℤ) := max p.1.natAbs p.2.natAbs

private theorem axis (p : ℤ×ℤ) (m : ℕ) :
    ∃ g : (ℤ×ℤ) →+ ℤ,(∀ v∈int_box_two m,|g v|≤ m) ∧ g p=radius p:=by
  suffices ∃ f : (ℤ×ℤ) →+ ℤ,(∀ v∈int_box_two m,|f v|≤ m) ∧ |f p|=radius p by
    obtain ⟨f,b,e⟩:=this
    rcases le_or_gt 0 (f p) with ge|lt
    · exact ⟨f,b,by rwa [abs_of_nonneg ge] at e⟩
    exact ⟨-f,fun v hv=>by simpa using b v hv,by rw [abs_of_neg lt] at e;exact e⟩
  dsimp only [radius]
  rcases le_total p.1.natAbs p.2.natAbs with l|l
  · rw [max_eq_right l]
    exact ⟨AddMonoidHom.snd ℤ ℤ,fun v hv=>(abs_box v hv).2,by simp⟩
  · rw [max_eq_left l]
    exact ⟨AddMonoidHom.fst ℤ ℤ,fun v hv=>(abs_box v hv).1,by simp⟩

private theorem escape {m : ℕ} {S R O : Multiset (ℤ×ℤ)}
    (h : long m S) {ρ ε : ℚ} (q : cut m S ρ ε R O)
    (many : (m:ℚ)<ρ*(m:ℚ)^2) :
    ∃ p∈R,ρ*(m:ℚ)^2≤12*(m:ℚ)*radius p:=by
  have mem (p) (hp : p∈R) : p∈S:=by rw [q.1];exact mem_add.mpr (Or.inl hp)
  have big (p) (hp : p∈R) : m<S.count p:=by exact_mod_cast many.trans_le (q.2.2.2.1 p hp).1
  have mp:=h.1
  have len:=q.2.2.1
  have p0 : 0<R.card:=by nlinarith
  obtain ⟨a,ha⟩:=card_pos_iff_exists_mem.mp p0
  have an : a≠0:=by
    rintro rfl
    have e:=h.2.1.2.2 {0} (singleton_le.mpr (mem 0 ha)) (by simp) (by simp)
    have c:=congrArg card e;rw [card_singleton] at c
    have:=h.2.2.2;nlinarith
  obtain ⟨b,hb,d⟩ : ∃ b∈R,davenport_det a b≠0:=by
    by_contra! line
    obtain ⟨g,bd,n⟩:=axis a m
    have ga : 0<g a:=by
      rw [n];dsimp [radius];by_contra! bad
      exact an (Prod.ext (by change a.1=0;omega) (by change a.2=0;omega))
    have pos (p) (hp : p∈R) : 0<a.1*p.1+a.2*p.2:=by
      have gp:=direction h g bd a p (mem a ha) (mem p hp) (big a ha) (big p hp) ga (line p hp)
      have eq:=parallel a p g (line p hp)
      have v:=congrArg Prod.fst eq
      have w:=congrArg Prod.snd eq
      simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at v w
      have sq : 0<a.1^2+a.2^2:=by
        by_contra! bad;exact an (Prod.ext (by change a.1=0;nlinarith [sq_nonneg a.2]) (by change a.2=0;nlinarith [sq_nonneg a.1]))
      apply pos_of_mul_pos_right _ ga.le
      have e : g a*(a.1*p.1+a.2*p.2)=g p*(a.1^2+a.2^2):=by linear_combination a.1*v+a.2*w
      rw [e];exact mul_pos gp sq
    have atom:=h.2.1
    have box:=h.2.2.1
    rw [q.1] at atom box
    have bd':=BoxScatter.square_atom_has_at_most_two_radius_squared_occurrences_on_one_ray m mp a an R O box atom line pos
    nlinarith
  have ab : a≠b:=by rintro rfl;apply d;unfold davenport_det;ring
  let k:=max (radius a) (radius b)
  have inside (p) (small : radius p≤k) : p∈int_box_two k:=by
    dsimp only [radius] at small
    simp only [int_box_two,Finset.mem_product,Finset.mem_Icc];omega
  obtain ⟨T,e⟩:=Multiset.le_iff_exists_add.mp (two ab (le_refl (S.count a)) (le_refl (S.count b)))
  have atom:=h.2.1
  conv at atom => arg 1;rw [e]
  have ub (p) (hp : p∈T) : p∈int_box_two m:=h.2.2.1 p (by rw [e];exact mem_add.mpr (Or.inr hp))
  have cap:=BoxScatter.square_atom_cannot_have_two_independent_frequent_sites_near_zero m k _ _ a b T d
    (inside a (le_max_left ..)) (inside b (le_max_right ..)) ub atom
  have bound : ρ*(m:ℚ)^2≤12*(m:ℚ)*k:=by
    rcases cap with u|v
    · exact (q.2.2.2.1 a ha).1.trans (by exact_mod_cast u)
    · exact (q.2.2.2.1 b hb).1.trans (by exact_mod_cast v)
  rcases max_choice (radius a) (radius b) with u|v
  · exact ⟨a,ha,by rwa [show k=radius a from u] at bound⟩
  · exact ⟨b,hb,by rwa [show k=radius b from v] at bound⟩

end BoxGrowth

open scoped BigOperators
namespace BoxGrowth
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

private theorem test {m : ℕ} {ε : ℚ} (T : Multiset (ℤ×ℤ))
    (size : (T.card:ℚ)≤ε*(m:ℚ)^2) (box : ∀ p∈T,p∈int_box_two m)
    (g : (ℤ×ℤ) →+ ℤ) (bd : ∀ p∈int_box_two m,|g p|≤ m) (U : Multiset (ℤ×ℤ)) (ut : U≤T) :
    |(g U.sum:ℚ)|≤ε*(m:ℚ)^2*m:=by
  have t : |g U.sum|≤(U.card:ℤ)*m:=by
    induction U using Multiset.induction_on with
    | empty => simp
    | @cons a U ih =>
      have h:=ih (le_trans (Multiset.le_cons_self _ _) ut)
      have p:=bd a (box a (Multiset.mem_of_le ut (Multiset.mem_cons_self ..)))
      rw [Multiset.sum_cons,Multiset.card_cons,map_add,Nat.cast_add,Nat.cast_one]
      exact (abs_add_le _ _).trans (by linarith)
  have l : (U.card:ℚ)≤ε*(m:ℚ)^2:=(show (U.card:ℚ)≤T.card by exact_mod_cast Multiset.card_le_card ut).trans size
  exact le_trans (by exact_mod_cast t) (mul_le_mul_of_nonneg_right l (Nat.cast_nonneg _))

private theorem test_total {n : ℕ} (P : Fin n → ℤ×ℤ) (x : Fin n → ℤ) (w : ℤ×ℤ)
    (p : (∑ i,(P i).1*x i)=w.1) (q : (∑ i,(P i).2*x i)=w.2)
    (g : (ℤ×ℤ) →+ ℤ) : (∑ i,(x i:ℚ)*g (P i))=g w:=by
  have sum : ∑ i,x i • P i=w:=by
    ext <;> simp [Prod.fst_sum,Prod.snd_sum,smul_eq_mul,mul_comm,p,q]
  have e:=congrArg g sum
  simp only [map_sum,map_zsmul,smul_eq_mul] at e
  exact_mod_cast e

private theorem both {n K m : ℕ} (nk : n≤K) (mp : 0< m) (f : Fin n → ℚ)
    {α ε : ℚ} (ap : 0<α) (small : ε≤α/2) (a : Fin n)
    (large : α*(m:ℚ)^2*m≤f a) (bound : (∑ i,f i)≤ε*(m:ℚ)^2*m) :
    ∃ b,α/(2*((K:ℚ)+1))*(m:ℚ)^2*m≤ -f b:=by
  let τ:=α/(2*((K:ℚ)+1))
  let L:=τ*(m:ℚ)^2*m
  have lp : 0<L:=by dsimp [L,τ];positivity
  have rel : 2*((K:ℚ)+1)*L=α*(m:ℚ)^2*m:=by
    dsimp [L,τ];field_simp
  by_contra! fail
  have pos (i) : 0≤f i+L:=by
    have h : -f i<L:=fail i
    linarith
  have big:=Finset.single_le_sum (f:=fun i=>f i+L) (fun i _=>pos i) (Finset.mem_univ a)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at big
  have k:=mul_le_mul_of_nonneg_right (show (n:ℚ)≤K by exact_mod_cast nk) lp.le
  have e:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right small (sq_nonneg (m:ℚ)))
    (Nat.cast_nonneg (α:=ℚ) m)
  linarith only [rel,big,k,e,lp,large,bound]

private theorem opposite :
    ∃ (τ : ℚ) (M : ℕ),0<τ ∧ ∀ m≥M,∀ S,long m S →
      ∃ (g : (ℤ×ℤ) →+ ℤ), (∀ p∈int_box_two m,|g p|≤ m) ∧
      ∃ a∈S,∃ b∈S,τ*(m:ℚ)^2*m≤S.count a*(g a:ℚ) ∧ τ*(m:ℚ)^2*m≤ -(S.count b*(g b:ℚ)):=by
  obtain ⟨r,M,rp,_,start⟩:=take_cut 1 1 (by norm_num) le_rfl (by norm_num)
  obtain ⟨J,above⟩:=large_for r rp 0
  let α:=r^2/12
  have ap : 0<α:=by dsimp [α];positivity
  let η:=min 1 (α/2)
  obtain ⟨ρ,L,p,lr,fine⟩:=take_cut η r (by dsimp [η];positivity) (min_le_left ..) rp
  obtain ⟨K,hK⟩:=exists_nat_gt (289/ρ)
  let τ:=α/(2*((K:ℚ)+1))
  refine ⟨τ,M+L+J,by dsimp [τ];positivity,?_⟩
  intro m hm S h
  obtain ⟨R,O,c⟩:=start m (by omega) S h
  obtain ⟨a,ha,ang⟩:=escape h c (by simpa using above m (by omega))
  have mem : a∈S:=by rw [c.1];exact Multiset.mem_add.mpr (Or.inl ha)
  obtain ⟨g,bd,n⟩:=axis a m
  have mp:=h.1
  have av:=(c.2.2.2.1 a ha).1
  have large : α*(m:ℚ)^2*m≤S.count a*(g a:ℚ):=by
    have u:=mul_le_mul av ang (by positivity) (by positivity)
    rw [n,Int.cast_natCast]
    apply le_of_mul_le_mul_left _ (by positivity : 0<12*(m:ℚ))
    dsimp [α];linarith only [u]
  have low : τ≤α:=by
    dsimp [τ];rw [div_le_iff₀ (by positivity : 0<2*((K:ℚ)+1))]
    linarith [mul_nonneg ap.le (Nat.cast_nonneg (α:=ℚ) K)]
  obtain ⟨H,V,cut'⟩:=fine m (by omega) S h
  obtain ⟨n,nk,P,x,T,inside,ct,lb,cover,len,tc,rest,moment,_⟩:=pack h cut' p hK.le
  obtain ⟨i,rfl⟩:=cover _ mem ((mul_le_mul_of_nonneg_right lr (sq_nonneg _)).trans av)
  have size : (T.card:ℚ)≤η*(m:ℚ)^2:=by rw [tc];exact cut'.2.1
  have cap:=test T size rest g bd T le_rfl
  have total:=test_total P x T.sum moment.1 moment.2 g
  obtain ⟨j,hj⟩:=both nk mp (fun j=>(x j:ℚ)*g (P j)) ap (show η≤α/2 from min_le_right ..) i
    (by rw [ct,Int.cast_natCast];exact large) (by rw [total];exact (le_abs_self _).trans cap)
  rw [ct,Int.cast_natCast] at hj
  exact ⟨g,bd,P i,mem,P j,inside j,(mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right low (sq_nonneg _)) (Nat.cast_nonneg _)).trans large,hj⟩
end BoxGrowth

open scoped BigOperators
namespace BoxGrowth
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

private theorem thin_bound {n m : ℕ} (P : Fin n → ℤ×ℤ) (x : Fin n → ℤ)
    (T : Multiset (ℤ×ℤ)) (θ : ℚ) (tp : 0<θ) (tl : 12*θ≤1)
    (box : ∀ i, |(P i).1|≤ m ∧ |(P i).2|≤ m)
    (rest : ∀ p∈T,p∈int_box_two m)
    (total : (∑ i,(P i).1*x i)=T.sum.1 ∧ (∑ i,(P i).2*x i)=T.sum.2)
    (avoid : ∀ U ≤ T,∀ y : Fin n → ℤ,(∀ i,0≤ y i ∧ y i< x i) →
      (∑ i,(P i).1*y i)=U.sum.1 → (∑ i,(P i).2*y i)=U.sum.2 → y=0)
    (a b : Fin n) (d : davenport_det (P a) (P b)≠0)
    (tiny : ∀ i j k,((n:ℚ)+3)*|(davenport_det (P i) (P j):ℚ)|<θ*x k)
    (g : (ℤ×ℤ) →+ ℤ) (ga : 0<g (P a)) (gb : g (P b)<0)
    (H : ℚ) (small : ∀ W≤T,|(g W.sum:ℚ)|≤H)
    (A : 2*H≤θ*x a*|(g (P a):ℚ)|) (B : 2*H≤θ*x b*|(g (P b):ℚ)|) :
    (1-4*θ)*(∑ i,(x i:ℚ))<4*(m:ℚ)^2:=by
  have h:=AsymptoticTip.thin P x T θ tp tl box (fun p hp=>abs_box p (rest p hp)) total
    (fun y hy u v=>avoid 0 (Multiset.zero_le _) y hy (by simpa using u) (by simpa using v))
    (fun U ut y hy u v=>by
      have e:=avoid U ut y (fun i=>⟨(hy i).1.le,(hy i).2⟩) u v
      have:= (hy a).1;simp [e] at this)
  rcases d.lt_or_gt with lt|gt
  · have rev : 0<davenport_det (P b) (P a):=by unfold davenport_det at *;linarith only [lt]
    exact h b a rev tiny (-g) (by simpa using gb) (by simpa using ga) H
      (fun W wt=>by simpa using small W wt) (by simpa using B) (by simpa using A)
  exact h a b gt tiny g ga gb H small A B

private theorem weight {m k : ℕ} {τ : ℚ} {z : ℤ}
    (mp : 0< m) (p : 0<τ) (b : |z|≤ m) (big : τ*(m:ℚ)^2*m≤k*(z:ℚ)) :
    τ*(m:ℚ)^2≤k ∧ 0<z:=by
  have h : (0:ℚ)< m:=by exact_mod_cast mp
  have l : (z:ℚ)≤ m:=by exact_mod_cast (abs_le.mp b).2
  exact ⟨le_of_mul_le_mul_right (big.trans (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg _))) h,
    by exact_mod_cast pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) big) (Nat.cast_nonneg _)⟩

private theorem impossible (θ : ℚ) (tp : 0<θ) (tl : 12*θ≤1) :
    ∃ M : ℕ,∀ m≥M,∀ S,¬excessive m S θ:=by
  obtain ⟨τ,M,p,opp⟩:=opposite
  let η:=min θ (θ*τ/2)
  have ep : 0<η:=by dsimp [η];positivity
  have el : η≤θ:=min_le_left ..
  obtain ⟨ρ,L,rp,le,fine⟩:=take_cut η τ ep (by linarith) p
  obtain ⟨K,hK⟩:=exists_nat_gt (289/ρ)
  let δ:=θ*ρ/((K:ℚ)+3)
  have dp : 0<δ:=by dsimp [δ];positivity
  have dr : δ≤ρ:=by
    dsimp only [δ]
    apply (div_le_iff₀ (by positivity : 0<(K:ℚ)+3)).mpr
    linarith only [mul_le_mul_of_nonneg_right tl rp.le,rp,mul_nonneg rp.le (Nat.cast_nonneg (α:=ℚ) K)]
  obtain ⟨J,area⟩:=no_area θ δ tp tl dp
  obtain ⟨I,above⟩:=large_for τ p 0
  refine ⟨M+L+J+I,?_⟩
  intro m hm S h
  have mp:=h.1.1
  obtain ⟨g,bd,a,ha,b,hb,pa,pb⟩:=opp m (by omega) S h.1
  obtain ⟨xa,ga⟩:=weight mp p (bd a (h.1.2.2.1 a ha)) pa
  have pb' : τ*(m:ℚ)^2*m≤S.count b*((-g b:ℤ):ℚ):=by simpa using pb
  obtain ⟨xb,gb⟩:=weight mp p (by simpa using bd b (h.1.2.2.1 b hb)) pb'
  have neg : g b<0:=by omega
  have large : (m:ℚ)<τ*(m:ℚ)^2:=by simpa using above m (by omega)
  have d : davenport_det a b≠0:=by
    intro z
    have good:=direction h.1 g bd a b ha hb (by exact_mod_cast large.trans_le xa)
      (by exact_mod_cast large.trans_le xb) ga z
    omega
  obtain ⟨R,O,c⟩:=fine m (by omega) S h.1
  obtain ⟨n,nk,P,x,T,mem,ct,lb,cover,len,tc,rest,moment,avoid⟩:=pack h.1 c rp hK.le
  have below:=mul_le_mul_of_nonneg_right le (sq_nonneg (m:ℚ))
  obtain ⟨i,rfl⟩:=cover _ ha (below.trans xa)
  obtain ⟨j,rfl⟩:=cover _ hb (below.trans xb)
  have top (u) : δ*(m:ℚ)^2≤S.count (P u):=by
    have r:=lb u;rw [ct,Int.cast_natCast] at r
    exact (mul_le_mul_of_nonneg_right dr (sq_nonneg _)).trans r
  have tiny (u v w) : ((n:ℚ)+3)*|(davenport_det (P u) (P v):ℚ)|<θ*x w:=by
    have est:=area m (by omega) S h (P u) (mem u) (P v) (mem v) (top u) (top v)
    have k : (n:ℚ)+3≤K+3:=by exact_mod_cast (by omega : n+3≤K+3)
    have e : ((K:ℚ)+3)*(δ*(m:ℚ)^2)=θ*(ρ*(m:ℚ)^2):=by
      dsimp [δ];field_simp
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right k (abs_nonneg _))
      ((mul_lt_mul_of_pos_left est (by positivity : 0<(K:ℚ)+3)).trans_le
        (e.trans_le (mul_le_mul_of_nonneg_left (lb w) tp.le)))
  let H:=η*(m:ℚ)^2*m
  have cost : 2*H≤θ*(τ*(m:ℚ)^2*m):=by
    have hη : η≤θ*τ/2:=min_le_right ..
    dsimp [H]
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη (sq_nonneg (m:ℚ)))
      (Nat.cast_nonneg (α:=ℚ) m)]
  have v:=thin_bound P x T θ tp tl (fun i=>abs_box _ (h.1.2.2.1 _ (mem i))) rest moment avoid i j d tiny g ga neg H
    (test T (by rw [tc];exact c.2.1) rest g bd)
    (by rw [ct,Int.cast_natCast,abs_of_pos (show (0:ℚ)<g (P i) by exact_mod_cast ga),mul_assoc]
        exact cost.trans (mul_le_mul_of_nonneg_left pa tp.le))
    (by rw [ct,Int.cast_natCast,abs_of_neg (show (g (P j):ℚ)<0 by exact_mod_cast neg),mul_assoc,mul_neg]
        exact cost.trans (mul_le_mul_of_nonneg_left pb tp.le))
  have count : (R.card:ℚ)=∑ i,(x i:ℚ):=by exact_mod_cast len
  rw [←count] at v
  apply BoxGrowth.contradiction h tp tl el c.1 c.2.1
  linarith only [v,mul_nonneg tp.le (Nat.cast_nonneg (α:=ℚ) R.card)]

end BoxGrowth
open BoxGrowth

theorem square_atom_unrestricted_asymptotic_upper_bound
    (ε : ℚ) (ep : 0<ε) :
    ∃ M : ℕ,∀ m≥M,∀ S : Multiset (ℤ×ℤ),
      multiset_is_minimal_zero_sum S → (∀ p∈S,p∈int_box_two m) →
      (S.card:ℚ)<(4+ε)*(m:ℚ)^2 := by
  let θ:=ε/(12*(4+ε))
  have tp : 0<θ:=by dsimp [θ];positivity
  have tl : 12*θ≤1:=by
    dsimp [θ];field_simp;linarith
  obtain ⟨M,done⟩:=BoxGrowth.impossible θ tp tl
  refine ⟨M+1,?_⟩
  intro m hm S atom box
  by_contra! big
  have l : 4*(m:ℚ)^2≤S.card:=by linarith only [big,mul_nonneg ep.le (sq_nonneg (m:ℚ))]
  apply done m (by omega) S
  refine ⟨⟨by omega,atom,box,by exact_mod_cast l⟩,?_⟩
  have eq : (1-6*θ)*(4+ε)=4+ε/2:=by dsimp [θ];field_simp;ring
  have z:=mul_le_mul_of_nonneg_left big (by linarith : 0≤1-6*θ)
  rw [←mul_assoc,eq] at z
  linarith only [z,mul_nonneg ep.le (sq_nonneg (m:ℚ))]
