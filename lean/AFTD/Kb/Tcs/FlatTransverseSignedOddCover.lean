import AFTD.Prelude
import AFTD.Kb.Tcs.FlatBinaryResidueClose
import AFTD.Kb.Tcs.FlatBinarySixClique
import AFTD.Kb.Tcs.FlatTransverseSixOfNoStar
import AFTD.Kb.Tcs.FlatTransverseGroupPositive
import AFTD.Kb.Tcs.FlatTransverseResponseOfCompression
import AFTD.Kb.Tcs.FlatTransverseSignedShareCongruence
import AFTD.Kb.Tcs.FlatTransversePair
import AFTD.Kb.Tcs.FlatTransverseEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.FlatSignedBinaryNegativeNorm
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.FlatTransverseSignedTriangle
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.G

/-!
# flat_transverse_signed_odd_cover

Topic: quantum   Node: c8abb50bbaa2

Provenance: original. Related work: OP-4076. The criterion in arXiv:2610.36076, Theorem 2, characterizes flatness of fixed Pauli selections. Compare the constructions of symplectic ovoids in arXiv:1909.07954. The present question concerns arbitrary transverse Hermitian perturbations.

For natural r,m, families A,B : QUniform.Fam r m and real c, let k be any odd natural number with 3 ≤ k. Assume ProbeSpace.Covered A k, meaning every probe belongs to a set of 2^k−1 probes whose commutation sign rows together with the all-positive row are closed under entrywise multiplication. Suppose r=4^k, c*r=2^k−1, flat_transverse_pair A B c holds and for all i,j either A i * A j = A j * A i or A i * A j = -(A j * A i). Then 2*c*(∑ i, (B i * B i).trace.re) ≤ 4*flat_transverse_energy A B. Moreover, 4*flat_transverse_energy A B = 2*c*(∑ i, (B i * B i).trace.re) if and only if there exists X : QUniform.Mat r, Hermitian and traceless, with (A i * X).trace = 0 for every i and ((A i * A j + A j * A i) * X).trace = 0 for every i,j and B i = A i * X + X * A i for every i.
-/

open Finset
namespace ProbeSpace
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [AddCommGroup G] [Polar G] [Fintype G] {f : G → ℤ}
variable {q : ℤ} {S : AddSubgroup G}

def perp (S : AddSubgroup G) (x : G) := ∀ a : S, χ x (a:G)=1

lemma sub_sum (size : (Fintype.card S:ℤ)=q) (y : G) :
    (∑ x : S, χ y (x:G)) = if perp S y then q else 0 := by
  by_cases e : perp S y
  · rw [if_pos e]
    simp [show ∀ a : S, χ y (a:G)=1 from e,size]
  rw [if_neg e]
  unfold perp at e
  push Not at e
  obtain ⟨x,hx⟩ := e
  have j := Equiv.sum_comp (Equiv.addRight x) (fun z : S => χ y (z:G))
  change (∑ z : S, χ y ((z+x : S):G)) = _ at j
  simp only [AddSubgroup.coe_add,cr,(signs _ _).resolve_left hx,mul_neg,mul_one,
    sum_neg_distrib] at j
  omega

lemma pair_support (h : Net (q^2) (q-1) f) (qp : 1<q)
    (size : (Fintype.card S:ℤ)=q) (full : ∀ x : S, x≠0 → f (x:G)=1) :
    ∃ D : AddSubgroup G, (Fintype.card D:ℤ)=q ∧
      ∀ x, x ∈ D ↔ x=0 ∨ f x=1 ∧ perp S x := by
  let v := fun x => if perp S x then f x else 0
  have ftv (y : G) : ft v y= -q * ∑ x : S, f (y+(x:G)) := by
    have e : ∑ x : S, ft f (y+(x:G)) = q * ft v y := by
      simp only [ft,v,cl]
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp_rw [cs (_:G) i,← sum_mul,← mul_sum,sub_sum size]
      split_ifs <;> ring
    simp_rw [h.1 _,← mul_sum] at e
    apply mul_left_cancel₀ (show q≠0 by omega)
    rw [← e]
    ring
  have base : ∑ x : S, f (x:G) = 0 := by
    have e (x : S) : f (x:G)=1 - if x=0 then q else 0 := by
      by_cases t : x=0
      · simp [t,h.2.1]
      rw [full x t,if_neg t,sub_zero]
    simp [e,sum_sub_distrib,size]
  have inS {y} (e : y∈S) : ft v y=0 := by
    have w := Equiv.sum_comp (Equiv.addLeft (⟨y,e⟩:S)) (fun x : S => f (x:G))
    change (∑ x : S, f (y+(x:G))) = _ at w
    rw [ftv,w,base,mul_zero]
  have ph : perp S 0 := fun _ => zc _
  have sm : (∑ i, v i)=0 := by simpa [ft] using inS S.zero_mem
  let u := fun i => v i + if i=0 then q else 0
  have z : u 0=1 := by simp [u,v,ph,h.2.1]
  have nn i : 0 ≤ u i := by
    by_cases a : i=0
    · rw [a,z];decide
    simp only [u,v,if_neg a,add_zero]
    split_ifs
    · exact h.2.2 i a
    · exact le_rfl
  have tot : ∑ i, u i=q := by simp [u,sum_add_distrib,sm]
  have spectrum (y) : ft u y=0 ∨ ft u y=q := by
    have k : ft u y=ft v y+q := by simp [ft,u,mul_add,sum_add_distrib]
    by_cases t : y∈S
    · right;rw [k,inS t,zero_add]
    let b := ∑ i : S, f (y+(i:G))
    have p : 0≤b := by
      refine sum_nonneg fun i _ => h.2.2 _ ?_
      intro l
      exact t ((addz.mp l).symm ▸ i.property)
    have m : ft u y= -q*b+q := by rw [k,ftv]
    have bh : b<2 := by
      by_contra! g
      have hlt : -q < ft u y := by
        have r : ∑ i, (1+χ y i)*u i= q+ft u y := by simp [add_mul,sum_add_distrib,tot,ft]
        have j := single_le_sum (s:=univ) (f:=fun i => (1+χ y i)*u i)
          (fun i _ => mul_nonneg (by rcases signs y i with e|e <;> omega) (nn i)) (mem_univ 0)
        rw [r,z,cz] at j
        omega
      nlinarith
    rcases show b=0 ∨ b=1 by omega with i|i <;> rw [m,i] <;> simp
  have eq (x : G) (e : u x≠0) (y : G) : χ x y * ft u y = ft u y := by
    rcases spectrum y with t|t
    · rw [t,mul_zero]
    have r : ∑ i,(1-χ y i)*u i=0 := by
      rw [ft] at t
      simp [sub_mul,sum_sub_distrib,tot,t]
    have j := single_le_sum (s:=univ) (f:=fun i => (1-χ y i)*u i)
      (fun i _ => mul_nonneg (by rcases signs y i with p|p <;> omega) (nn i)) (mem_univ x)
    rw [r] at j
    rw [cs]
    rcases signs y x with a|a
    · rw [a,one_mul]
    · have := nn x
      rw [a] at j
      exfalso
      omega
  have stable (x) (hx : u x≠0) (y) : u (y+x)=u y := by
    have p : (0:ℤ)<Fintype.card G := by exact_mod_cast Fintype.card_pos
    apply mul_left_cancel₀ p.ne'
    rw [← ft_twice,← ft_twice]
    exact sum_congr rfl fun i _ => by rw [cl,mul_assoc,eq x hx]
  let D : AddSubgroup G := {
    carrier := {x | u x≠0}
    zero_mem' := by simp [z]
    neg_mem' := by intro x hx;rwa [ProbeSpace.neg]
    add_mem' := by
      intro x y hx hy
      change u (x+y)≠0
      rw [stable y hy]
      exact hx }
  have mem (x : G) : x ∈ D ↔ u x=1 := by
    change u x≠0 ↔ u x=1
    exact ⟨fun p => by simpa [z] using stable x p 0,fun e => by omega⟩
  refine ⟨D,?_,fun x => ?_⟩
  · have e (x) : u x=if x∈D then 1 else 0 := by
      split_ifs with y
      · exact (mem x).mp y
      · exact not_not.mp y
    have c : Fintype.card D = (univ.filter (fun x => x∈D)).card := Fintype.card_subtype _
    rw [c]
    simpa only [e,← sum_filter,sum_const,nsmul_eq_mul,mul_one] using tot
  · rw [mem]
    by_cases g : x=0
    · simp [g,z]
    by_cases p : perp S x <;> simp [u,v,g,p]

end
end ProbeSpace

open Finset
namespace ProbeSpace
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [AddCommGroup G] [Polar G] [Fintype G] {n t : ℤ} {f : G → ℤ}

variable {q : ℤ} {S : AddSubgroup G}
lemma degree (qp : 1<q) (h : Net (q^2) (q-1) f) (lt : Thin f) {a : G} (ha : f a=1) :
    ((hood f a).card:ℤ)=q-1 := by
  have an : a≠0 := by intro e; rw [e,h.2.1] at ha;omega
  have p (x : G) : pile f (q-1) x=if f x=1 then 1 else 0 := by
    by_cases z : x=0
    · simp [z,pile_zero h,h.2.1];omega
    rw [pile_off z]
    have a := lt _ z
    have b := h.2.2 _ z
    split_ifs <;> omega
  have t (x : G) : (if x∈hood f a then (1:ℤ) else 0) =
      pile f (q-1) x * pile f (q-1) (a+x) + if x=a then 1 else 0 := by
    by_cases z : x=a
    · simp [z,hood,ha,pile_zero h]
    simp [hood,p,z,Ne.symm z,add_comm a x]
    <;> split_ifs <;> first | rfl | omega | simp_all
  have s := sum_congr (s₁:=univ) rfl (fun i _ => t i)
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_add_distrib,hits h lt a an,ha,
    sum_ite_eq',if_pos (mem_univ _)] at s
  simp only [nsmul_eq_mul,mul_one] at s
  nlinarith

lemma hits_space (qp : 1<q) (h : Net (q^2) (q-1) f) (lt : Thin f)
    (size : (Fintype.card S:ℤ)=q) (full : ∀ x : S, x≠0 → f (x:G)=1)
    {a : G} (ha : a∈S) (an : a≠0) (x : G) :
    x∈S ↔ x=0 ∨ x∈hood f a := by
  have g {y : G} (m : y∈S) (v : y≠0) : f y=1 :=
    full ⟨y,m⟩ (fun e => v (congrArg Subtype.val e))
  let U := univ.filter (fun y => y∈S)
  have sub : U ⊆ insert 0 (hood f a) := by
    intro y hy
    have w := (mem_filter.mp hy).2
    by_cases v : y=0
    · simp [v]
    apply mem_insert_of_mem
    refine mem_filter.mpr ⟨mem_univ _,g w v,?_⟩
    by_cases e : a=y
    · exact Or.inl e
    exact Or.inr (g (S.add_mem w ha) (fun z => e (addz.mp z).symm))
  have z : (0:G)∉hood f a := by
    intro e
    have b := (mem_filter.mp e).2.1
    rw [h.2.1] at b
    omega
  have eq : U=insert 0 (hood f a) := by
    refine eq_of_subset_of_card_le sub ?_
    rw [card_insert_of_notMem z]
    have c : Fintype.card S=U.card := Fintype.card_subtype _
    have d := degree qp h lt (g ha an)
    omega
  have := show x∈U ↔ x∈insert 0 (hood f a) by rw [eq]
  simpa [U] using this

lemma odd_radical {k : ℕ} (odd : Odd k) (size : Fintype.card S=2^k) :
    ∃ x : S, x≠0 ∧ perp S x := by
  by_contra! e
  letI sp : Polar S := {
    χ := fun x y => χ (x:G) (y:G)
    symm := fun x y => cs _ _
    alternate := fun x => diag _
    dist := fun x y z => cr _ _ _
    inj := fun x h => by by_contra n; exact e x n h }
  obtain ⟨d,j,_⟩ := charts S
  have c := Fintype.card_congr j
  rw [size] at c
  simp only [SignedChart.Label,SignedChart.Idx,Fintype.card_finset,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin] at c
  have u := (pow_right_strictMono₀ (show (1:ℕ)<2 by decide)).injective c
  obtain ⟨l,b⟩ := odd
  omega

lemma odd_space {k : ℕ} (odd : Odd k) (qp : 1<q) (qk : q=(2:ℤ)^k)
    (h : Net (q^2) (q-1) f) (lt : Thin f) (size : (Fintype.card S:ℤ)=q)
    (full : ∀ x : S, x≠0 → f (x:G)=1) (x y : S) : χ (x:G) (y:G)=1 := by
  obtain ⟨D,ds,hd⟩ := pair_support h qp size full
  have u : Fintype.card S=2^k := by exact_mod_cast (size.trans qk)
  obtain ⟨a,an,ap⟩ := odd_radical odd u
  have w : (a:G)≠0 := fun e => an (Subtype.ext e)
  have ha : (a:G)∈D := (hd _).mpr (Or.inr ⟨full a an,ap⟩)
  have d (z : D) (zn : z≠0) : f (z:G)=1 :=
    ((hd _).mp z.property |>.resolve_left (fun e => zn (Subtype.ext e))).1
  by_cases m : (x:G)=0
  · rw [m,zc]
  have i : (x:G)∈D := (hits_space qp h lt ds d ha w _).mpr
    ((hits_space qp h lt size full a.property w _).mp x.property)
  exact (((hd _).mp i).resolve_left m).2 y
end
end ProbeSpace

open scoped Matrix
open Finset Matrix QUniform
namespace ProbeSpace
noncomputable section
open scoped Classical
open SignedWalsh SignedChart SignedWord
set_option maxHeartbeats 1800000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false

attribute [local instance] cubeGroup cubePolar
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

/-- Every probe belongs to a family whose sign rows, with the all-positive row,
form a multiplicative group of order 2^k. -/
def Covered (A : Fam r m) (k : ℕ) : Prop :=
  ∀ i, ∃ s : Finset (Fin m), i∈s ∧ s.card+1=2^k ∧
    ∀ a∈s, ∀ b∈s, a≠b → ∃ j∈s, β A j=β A a * β A b

lemma classify_odd {q : ℤ} {k : ℕ} (odd : Odd k) (qp : 1<q) (qk : q=(2:ℤ)^k)
    (cover : Covered A k) (hr : (r:ℤ)=q^2) (H : Data A c (q-1)) :
    ∃ R : Fin m → Finset (Fin m),
    ∀ i j, part A (A i * A j) = part A (A j * A i) ∧
    part A (A i * A j) + (if i=j then (((1/(r:ℝ)):ℝ):ℂ) • (1:Mat r) else 0) =
      if R i = R j then A i * A j else 0 := by
  obtain ⟨d,L,hi,hl,hw⟩ := coordinates (words_closed A) (β A) (form_β A) (members H)
  let f : Label d → ℤ := fun x => digit (β A) (chart L x) - if x=∅ then q-1 else 0
  have z (x : Label d) : chart L x=1 ↔ x=∅ := by rw [← SignedFold.empty L,hi.eq_iff]
  have t (x : Label d) : digit (β A) (chart L x) = 0 ∨ digit (β A) (chart L x) = 1 := by
    by_cases e : ∃ i, chart L x=β A i
    · obtain ⟨i,w⟩ := e
      exact Or.inr (by rw [w,digit_self H])
    · push Not at e
      exact Or.inl (by simp [digit,e])
  have h : Net (q^2) (q-1) f := by
    refine ⟨fun x => ?_,?_,?_⟩
    · have e := totals H (hw x)
      rw [hr,if_congr (z x) rfl rfl] at e
      change ∑ y : Label d, phase (rev d) x y * f y = _
      have j (y : Label d) (i : Fin m) : chart L y=β A i ↔ y=L i := by
        rw [← hl,hi.eq_iff]
      conv_lhs =>
        simp only [f,digit,j,mul_sub,mul_sum,mul_ite,mul_zero,mul_one,sum_sub_distrib]
        rw [sum_comm]
        simp only [sum_ite_eq',mem_univ,if_true,show phase (rev d) x ∅=1 by simp [phase],
          one_mul]
      change (∑ i, chart L x i) - (q-1) = -(q^2)*f x
      unfold f
      rw [e]
      ring
    · change f ∅= -(q-1)
      simp [f,SignedFold.empty,digit_one H]
    · intro x hx
      rcases t x with k|k <;> simp [f,show x≠∅ from hx,k]
  have lt : Thin f := by
    intro x hx
    rcases t x with k|k <;> simp [f,show x≠∅ from hx,k]
  have li : Function.Injective L := fun i j e => distinct H (by rw [← hl,← hl,e])
  have le (i : Fin m) : L i≠∅ := fun e => row_ne H i (by rw [← hl,e,SignedFold.empty])
  have mem (i : Fin m) : f (L i)=1 := by simp [f,hl,digit_self H,le]
  have groups (i : Fin m) : ∃ E : AddSubgroup (Label d), L i ∈ E ∧
      (Fintype.card E:ℤ)=q ∧ ∀ x : E, x≠0 → f (x:Label d)=1 := by
    obtain ⟨s,si,sc,ss⟩ := cover i
    let U := insert (0:Label d) (s.image L)
    have nz (j) : L j≠0 := le j
    have u (x : Label d) : x ∈ U ↔ x=0 ∨ ∃ j∈s, L j=x := by simp [U]
    let E : AddSubgroup (Label d) := {
      carrier := {x | x∈U}
      zero_mem' := (u _).mpr (Or.inl rfl)
      neg_mem' := by intro x hx;rwa [ProbeSpace.neg]
      add_mem' := by
        intro x y hx hy
        change x+y∈U
        rcases (u _).mp hx with rfl|⟨a,sa,rfl⟩
        · rwa [zero_add]
        rcases (u _).mp hy with rfl|⟨b,sb,rfl⟩
        · rwa [add_zero]
        apply (u _).mpr
        by_cases ne : a=b
        · exact Or.inl (addz.mpr (congrArg L ne))
        obtain ⟨j,sj,ej⟩ := ss a sa b sb ne
        refine Or.inr ⟨j,sj,hi ?_⟩
        rw [hl,ej,← hl,← hl]
        ext z
        exact (cl (L a) (L b) (L z)).symm }
    refine ⟨E,(u _).mpr (Or.inr ⟨i,si,rfl⟩),?_,?_⟩
    · have e : Fintype.card E=U.card := by
        have c : Fintype.card E=(univ.filter (fun x => x∈E)).card := Fintype.card_subtype _
        rw [c]
        congr 1
        ext x
        simp [E]
      have n : (0:Label d) ∉ s.image L := by simp [nz]
      rw [e,show U=insert (0:Label d) (s.image L) from rfl,card_insert_of_notMem n,
        card_image_of_injective _ li,sc,qk]
      norm_cast
    · rintro ⟨x,hx⟩ xn
      have ne : x≠0 := fun e => xn (Subtype.ext e)
      obtain ⟨j,_,rfl⟩ := ((u x).mp hx).resolve_left ne
      exact mem j
  have pair (i j) (p : L i=L j ∨ f (L j+L i)=1) :
      χ (L i) (L j)=1 ∧ hood f (L i)=hood f (L j) := by
    obtain ⟨E,v,sz,fu⟩ := groups i
    have vi := hits_space qp h lt sz fu v (show L i≠0 from le _)
    have w : L j∈E := (vi _).mpr (Or.inr (by simpa [hood,mem] using p))
    have vj := hits_space qp h lt sz fu w (show L j≠0 from le _)
    refine ⟨odd_space odd qp qk h lt sz fu ⟨_,v⟩ ⟨_,w⟩,?_⟩
    ext x
    by_cases e : x=0
    · simp [e,hood,h.2.1];omega
    have t := (vi x).symm.trans (vj x)
    simpa [e] using t

  let R := fun i => univ.filter fun j => L j ∈ hood f (L i)
  have re (i j : Fin m) : R i=R j ↔ L i=L j ∨ f (L j+L i)=1 := by
    constructor
    · intro e
      have p : j∈R j := by simp [R,hood,mem]
      rw [← e] at p
      have y := (mem_filter.mp p).2
      simpa [hood,mem] using y
    · intro g
      have q := (pair i j g).2
      simp [R,q]
  refine ⟨R,fun i j => ?_⟩
  by_cases ne : i=j
  · subst j
    simp [sqr H i,part,H.ht]
  have ln : L j+L i≠0 := by simp [li.eq_iff,Ne.symm ne]
  have v : chart L (L j+L i)=β A i * β A j := by
    rw [← hl,← hl]
    ext k
    change χ (L j+L i) (L k) = χ (L i) (L k) * χ (L j) (L k)
    rw [cl,mul_comm]
  have u : digit (β A) (β A i * β A j) = f (L j+L i) := by
    simp [f,v,show L j+L i ≠∅ from ln]
  have p (a b : Fin m) : part A (A a * A b) =
      ((digit (β A) (β A a * β A b):ℤ):ℂ) • (A a * A b) := by
    rw [TransSigned.rel H.hr H.hp H.h H.ha H.ht H.hg H.hs,pair_digit H]
    simp
  rw [p,p,mul_comm (β A j),u,if_neg ne,add_zero,if_congr (re i j) rfl rfl]
  simp only [li.eq_iff,or_iff_right ne]
  have o := t (L j+L i)
  rw [v,u] at o
  rcases o with q|q
  · simp [q]
  · have eq : χ (L i) (L j)=1 := (pair i j (Or.inr q)).1
    change chart L (L i) j=1 at eq
    rw [hl,β] at eq
    have a : A i*A j=A j*A i := by split_ifs at eq <;> first | assumption | contradiction
    simp [q,a]

end
end ProbeSpace

open Matrix QUniform in
open scoped Matrix in
theorem flat_transverse_signed_odd_cover {r m k : ℕ} {A B : Fam r m} {c : ℝ}
    (large : 3≤k) (odd : Odd k) (cover : ProbeSpace.Covered A k)
    (hr : r=4^k) (hc : c*r=2^k-1) (hab : flat_transverse_pair A B c)
    (hs : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i)) :
    2*c*(∑ i, (B i * B i).trace.re) ≤ 4 * flat_transverse_energy A B ∧
    (4 * flat_transverse_energy A B = 2*c*(∑ i, (B i * B i).trace.re) ↔
      ∃ X : Mat r, X.IsHermitian ∧ X.trace = 0 ∧ (∀ i, (A i * X).trace = 0) ∧
        (∀ i j, ((A i * A j + A j * A i) * X).trace = 0) ∧
        ∀ i, B i = A i * X + X * A i) := by

  have e : (r:ℝ)=((2:ℝ)^k)^2 := by
    rw [← pow_mul,mul_comm k, pow_mul,hr]
    norm_num
  have a : 8≤(2:ℝ)^k := by
    exact le_trans (by norm_num : (8:ℝ)≤2^3) (pow_le_pow_right₀ (by norm_num) large)
  have b : (8:ℤ)≤2^k := by exact_mod_cast a
  have v : 2≤r := by
    have u : (2:ℝ)≤r := by rw [e];nlinarith
    exact_mod_cast u
  have p : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have ce : 0<c := pos_of_mul_pos_left (by rw [hc];linarith : 0<c*r) p.le
  have H : SignedWord.Data A c ((2:ℤ)^k-1) := by
    obtain ⟨ha,ht,hg,hf,_⟩ := hab
    refine ⟨v,ce,?_,ha,ht,hg,hs,by push_cast;exact hc⟩
    intro x
    simpa only [QUniform.f,Matrix.mul_one] using hf x
  obtain ⟨R,h⟩ := ProbeSpace.classify_odd odd (by omega) rfl cover (by exact_mod_cast e) H
  have num : c+1/(r:ℝ)≤1/8 := by
    apply (mul_le_mul_iff_left₀ p).mp
    rw [add_mul,hc,div_mul_cancel₀ _ p.ne',e]
    nlinarith
  exact flat_transverse_response_of_compression (by omega) (by linarith)
    (by rw [hc,sub_add_cancel,e]) num hab (fun i j => (h i j).1)
    (flat_transverse_group_positive R H.ha (fun j i => (h j i).2))
