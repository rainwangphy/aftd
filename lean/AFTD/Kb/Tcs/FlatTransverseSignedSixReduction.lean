import AFTD.Prelude
import AFTD.Kb.Tcs.FlatTransverseSignedSixOfLineMultiplicity
import AFTD.Kb.Tcs.FlatTransverseSixOfNoStar
import AFTD.Kb.Tcs.FlatBinarySixClique
import AFTD.Kb.Tcs.FlatBinaryResidueClose
import AFTD.Kb.Tcs.FlatTransverseGroupPositive
import AFTD.Kb.Tcs.FlatTransverseResponseOfCompression
import AFTD.Kb.Tcs.FlatTransverseSignedShareCongruence
import AFTD.Kb.Tcs.FlatTransversePair
import AFTD.Kb.Tcs.FlatTransverseEnergy
import AFTD.Kb.Tcs.FlatBinaryFourMeeting
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.FlatSignedBinaryNegativeNorm
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# flat_transverse_signed_six_reduction

Topic: quantum   Node: a0d10478f1a1

Provenance: original. Related work: OP-4076. The criterion in arXiv:2610.36076, Theorem 2, characterizes flatness of fixed Pauli selections. Compare the constructions of symplectic ovoids in arXiv:1909.07954. The present question concerns arbitrary transverse Hermitian perturbations.

For natural r,m, families A,B : QUniform.Fam r m and real c, assume ProbeSpace.Exclude68. This predicate excludes ternary arrays g on the eight-bit symplectic space with g(0)=0, sum 24, Walsh transform in {8,−8,24} and squared function with Walsh transform 4−16g²+64δ₀. Suppose r=64, c*r=7, flat_transverse_pair A B c holds and for all i,j either A i * A j = A j * A i or A i * A j = -(A j * A i). Then 2*c*(∑ i, (B i * B i).trace.re) ≤ 4*flat_transverse_energy A B. Moreover, 4*flat_transverse_energy A B = 2*c*(∑ i, (B i * B i).trace.re) if and only if there exists X : QUniform.Mat r, Hermitian and traceless, with (A i * X).trace = 0 for every i and ((A i * A j + A j * A i) * X).trace = 0 for every i,j and B i = A i * X + X * A i for every i.
-/

open Finset
namespace ProbeSpace
noncomputable section
open scoped Classical
open SignedChart SignedWalsh
set_option maxHeartbeats 1600000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [AddCommGroup G] [Polar G] [Fintype G] {f : G → ℤ}

/-- A finite test on ternary arrays indexed by eight bits. -/
def Exclude68 : Prop :=
  ∀ g : Label 4 → ℤ, g ∅ = 0 → (∀ x, g x = 0 ∨ g x = 1 ∨ g x = -1) →
    (∑ x, g x) = 24 →
    (∀ x, (∑ y, phase (rev 4) x y * (g y)^2) = 4 - 16*(g x)^2 + if x=∅ then 64 else 0) →
    (∀ x, (∑ y, phase (rev 4) x y * g y) = 8 ∨
      (∑ y, phase (rev 4) x y * g y) = -8 ∨ (∑ y, phase (rev 4) x y * g y) = 24) → False

lemma rank4_frame (h : Net 16 4 f) :
    ∃ e : G ≃ Label 4, e 0=∅ ∧ ∀ x y, phase (rev 4) (e x) (e y)=χ x y := by
  obtain ⟨d,e,he⟩ := charts G
  have hz : e 0=∅ := by
    by_contra hne
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hne
    have eq := he 0 (e.symm {rev d i})
    rw [Equiv.apply_symm_apply,zc] at eq
    have ee (j : Idx d) : (rev d j ∈ ({rev d i} : Label d)) ↔ j=i := by simp
    simp [phase,ee,hi] at eq
  let g := fun x => f (e.symm x)
  have ge (x : Label d) : ∑ y, phase (rev d) x y * g y = -((2:ℤ)^4)*g x := by
    obtain ⟨z,rfl⟩ := e.surjective x
    rw [← Equiv.sum_comp e]
    simp only [he,g,Equiv.symm_apply_apply]
    exact h.1 z
  have v : d=4 := SignedFold.dimension g (by simp [g,← hz,h.2.1]) ge
  subst d
  exact ⟨e,hz,he⟩

lemma transport68 (test : Exclude68) (h : Net 16 4 f) (lt : Thin f) (g : G → ℤ)
    (hs : ∀ x, (g x)^2 = pile f 4 x)
    (mass : ∑ x, g x=24)
    (spec : ∀ x, ft g x=8 ∨ ft g x= -8 ∨ ft g x=24) : False := by
  obtain ⟨e,hz,he⟩ := rank4_frame h
  have gz : g 0=0 := by
    have := hs 0
    rw [pile_zero h] at this
    exact sq_eq_zero_iff.mp this
  have inter (w : G → ℤ) (z : G) :
      ∑ y, phase (rev 4) (e z) y * w (e.symm y) = ft w z := by
    rw [← Equiv.sum_comp e]
    simp only [he,Equiv.symm_apply_apply,ft]
  apply test (fun y => g (e.symm y)) (by simp [← hz,gz])
  · intro x
    have t := hs (e.symm x)
    by_cases n : e.symm x=0
    · simp [n,gz]
    rw [pile_off n] at t
    have m := bound h (by decide) n
    have u : g (e.symm x) ^2 ≤ 1 := by
      rw [t]
      exact lt _ n
    have k := sq_nonneg (g (e.symm x))
    rcases le_or_gt (g (e.symm x)) 0 with v|v
    · have r : -1 ≤ g (e.symm x) := by nlinarith
      omega
    have r : g (e.symm x) ≤ 1 := by nlinarith
    omega
  · exact (Equiv.sum_comp e.symm g).trans mass
  · intro x
    obtain ⟨z,rfl⟩ := e.surjective x
    simp only [Equiv.symm_apply_apply,hs,inter]
    have a : ft (pile f 4) z = ft f z + 4 := by
      simp [ft,pile,mul_add,sum_add_distrib]
    rw [a,h.1,← hz]
    by_cases v : z=0 <;> simp [pile,v] <;> ring
  · intro x
    obtain ⟨z,rfl⟩ := e.surjective x
    simp only [inter]
    exact spec z

lemma normalize68 (test : Exclude68) (h : Net 16 4 f) (lt : Thin f) (w : G → ℤ)
    (hs : ∀ x, (w x)^2 = pile f 4 x)
    (spec : ∀ x, ∃ j : ℤ, 0 ≤ j ∧ ft w x = 8 - 16*j) : False := by
  have num : Fintype.card G=256 := by
    have e := ft_twice f 0
    have r : ft (ft f) 0= -16 * ft f 0 := by
      rw [ft,ft]
      simp only [h.1 _,zc,one_mul,mul_sum]
    rw [r,h.1,h.2.1] at e
    omega
  let u := fun i => ft w i ^ 2 - 64
  have sum : ∑ i, u i = 1024 := by
    have a := pars w
    simp only [hs,pile_sum h,num] at a
    simp only [u,sum_sub_distrib,sum_const,card_univ,num]
    norm_num at a ⊢
    omega
  have nn (i : G) : 0 ≤ u i := by
    obtain ⟨j,p,r⟩ := spec i
    unfold u
    by_cases e : j=0
    · rw [r,e];norm_num
    have b : ft w i ≤ -8 := by omega
    nlinarith
  have tr (i : G) : ft w i=8 ∨ ft w i= -8 ∨ ft w i= -24 := by
    have p := single_le_sum (s:=univ) (f:=u) (fun j _ => nn j) (mem_univ i)
    rw [sum] at p
    unfold u at p
    have z : -40 < ft w i := by nlinarith
    obtain ⟨j,b,g⟩ := spec i
    omega
  obtain ⟨z,hz⟩ : ∃ x, ft w x= -24 := by
    by_contra! c
    have zero (i : G) : u i=0 := by
      rcases tr i with a|a|a
      · norm_num [u,a]
      · norm_num [u,a]
      · exact False.elim (c i a)
    simp [zero] at sum
  let g := fun y => -(χ z y * w y)
  apply transport68 test h lt g
  · intro x
    simp only [g,neg_sq,mul_pow,show χ z x ^ 2=1 by rw [sq,c2],one_mul,hs]
  · rw [ft] at hz
    simp only [g,sum_neg_distrib,hz,neg_neg]
  · intro x
    have e : ft g x= -ft w (x+z) := by
      simp only [g,ft,cl,mul_neg,← mul_assoc,sum_neg_distrib]
    rw [e]
    have := tr (x+z)
    omega

end
end ProbeSpace

open Finset
namespace ProbeSpace
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [AddCommGroup G] [Polar G] [Fintype G] {f : G → ℤ}

lemma multiple (test : Exclude68) (h : Net 32 6 f) {a b : G} (ha : f a=2)
    (t : χ a b= -1) : ∃ x : Face a b, x≠0 ∧ 2≤down a b f x := by
  by_contra! small
  letI := inside t
  have r : Net 16 (6-f a) (down a b f) := fold h t
  rw [ha,show (6:ℤ)-2=4 by decide] at r
  have lt : Thin (down a b f) := fun x k => by have := small x k;omega
  let w := fun x => wave a b f false true x + if x=0 then 8 else 0
  apply normalize68 test r lt w
  · intro x
    by_cases z : x=0
    · simp [z,w,pile_zero r,wave,tag,SignedChart.val,h.2.1,ha]
    obtain ⟨p,q⟩ := pair_pos t z
    have y := h.2.2 _ p
    have u := h.2.2 _ q
    have v := lt x z
    rw [down] at v
    simp only [w,if_neg z,pile_off z,down,wave,tag,SignedChart.val,
      Bool.false_eq_true,if_false,add_zero,if_true]
    rcases show (f (x:G)=0 ∧ f ((x:G)+a)=0) ∨ (f (x:G)=1 ∧ f ((x:G)+a)=0) ∨
        (f (x:G)=0 ∧ f ((x:G)+a)=1) by omega with ⟨j,k⟩|⟨j,k⟩|⟨j,k⟩ <;> norm_num [j,k]
  · intro x
    refine ⟨wave a b f true false x,?_,?_⟩
    · have p : (x:G)+b≠0 := by
        intro e
        have v := (near x).1
        rw [addz.mp e,t] at v
        contradiction
      have q : (x:G)+b+a≠0 := by
        intro e
        have v := congrArg (χ a) (addz.mp e)
        rw [cr,(near x).1,t,diag] at v
        contradiction
      simpa [wave,tag,SignedChart.val] using add_nonneg (h.2.2 _ p) (h.2.2 _ q)
    · have e := interchange (n:=16) h.1 t false true x
      have c : ft w x = ft (wave a b f false true) x + 8 := by
        simp [w,ft,mul_add,sum_add_distrib]
      rw [c,e]
      ring

lemma all_rich (test : Exclude68) (h : Net 64 7 f) : GoodLines f := by
  intro a b ha hb hba ab
  obtain ⟨an,ba⟩ := diffs h ha hba
  obtain ⟨q,aq,bq⟩ := separating an ba.symm
  letI := inside aq
  let u : Face a q := ⟨b,ab,(cs _ _).trans bq⟩
  have bn : b≠0 := by intro e; simp [e,h.2.1] at hb
  have un : u≠0 := fun e => bn (congrArg Subtype.val e)
  have m : Net 32 (7-f a) (down a q f) := fold h aq
  rw [ha] at m
  have k : down a q f u=2 := by change f b+f (b+a)=2;rw [hb,hba];decide
  obtain ⟨v,uv⟩ := away un
  letI := inside uv
  obtain ⟨z,zn,mass⟩ := multiple test m k uv
  obtain ⟨p,r⟩ := pair_pos uv zn
  obtain ⟨h0,h1⟩ := pair_pos aq p
  obtain ⟨h2,h3⟩ := pair_pos aq r
  let c : G := ((z:Face a q):G)
  have ac : χ a c=1 := (near (z:Face a q)).1
  have bc : χ b c=1 := (near z).1
  have ca : c≠a := fun e => h1 (addz.mpr e)
  have cb : c≠b := fun e => h2 (addz.mpr e)
  have d : c≠b+a := by
    intro e
    apply h3
    change c+b+a=0
    rw [e,add_right_comm b,two,zero_add,two]
  exact ⟨c,ac,bc,h0,ca,cb,d,mass⟩
end
end ProbeSpace

open Finset
namespace ProbeSpace
noncomputable section
open scoped Classical Matrix
open QUniform SignedWalsh SignedChart SignedWord
set_option maxHeartbeats 1600000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
attribute [local instance] cubeGroup cubePolar
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

lemma full_words (H : Data A c 7) {d : ℕ} (L : Fin m → Label d)
    (hi : Function.Injective (chart L)) (hl : ∀ i, chart L (L i)=β A i) :
    ∀ x, words A (chart L x) := by
  let w : Label d → ℤ := fun x => if words A (chart L x) then 1 else 0
  have cw := words_closed A
  have init : chart L 0=1 := SignedFold.empty L
  have w0 : w 0=1 := by simp [w,init,cw.1]
  have step (z) (i : Fin m) (k : words A (chart L z)) : words A (chart L (z+L i)) := by
    have e : chart L (z+L i)=chart L z * chart L (L i) := by
      ext j
      exact cl z (L i) (L j)
    rw [e,hl]
    exact cw.2 _ _ k (members H _)
  have stable (z) (i : Fin m) : w (z+L i)=w z := by
    have j : words A (chart L (z+L i)) ↔ words A (chart L z) :=
      ⟨fun k => by simpa only [dup'] using step (z+L i) i k,step z i⟩
    simp [w,j]
  have hz (x : Label d) (hx : x≠0) : ft w x=0 := by
    have n : ∃ i, χ x (L i) ≠ 1 := by
      by_contra! k
      apply hx
      apply hi
      rw [init]
      exact funext k
    obtain ⟨i,u⟩ := n
    have e := ft_shift w (L i) x
    have j : (fun z => w (z+L i))=w := funext (fun z => stable z i)
    rw [j,(signs _ _).resolve_left u] at e
    omega
  have avg x : (Fintype.card (Label d):ℤ)*w x=ft w 0 := by
    rw [← ft_twice,ft,sum_eq_single 0,cz,one_mul]
    · intro i _ p
      rw [hz i p,mul_zero]
    · simp
  intro x
  by_contra ne
  have k := (avg x).trans (avg 0).symm
  rw [w0,show w x=0 by simp [w,ne]] at k
  have v : 0<Fintype.card (Label d) := Fintype.card_pos
  omega

lemma rich_of_test (test : Exclude68) (hr : r=64) (H : Data A c 7) : Rich A := by
  intro d L hi hl
  have hw := full_words H L hi hl
  let f : Label d → ℤ := fun x => digit (β A) (chart L x) - if x=∅ then 7 else 0
  apply all_rich test (f:=f)

  have z (x : Label d) : chart L x=1 ↔ x=∅ := by rw [← SignedFold.empty L,hi.eq_iff]
  have t (x : Label d) : digit (β A) (chart L x) = 0 ∨ digit (β A) (chart L x) = 1 := by
    by_cases e : ∃ i, chart L x=β A i
    · obtain ⟨i,w⟩ := e
      exact Or.inr (by rw [w,digit_self H])
    · push Not at e
      exact Or.inl (by simp [digit,e])
  refine ⟨fun x => ?_,?_,?_⟩
  · have e := totals H (hw x)
    rw [show (r:ℤ)=64 by exact_mod_cast hr,if_congr (z x) rfl rfl] at e
    change ∑ y : Label d, phase (rev d) x y * f y = _
    have j (y : Label d) (i : Fin m) : chart L y=β A i ↔ y=L i := by
      rw [← hl,hi.eq_iff]
    conv_lhs =>
      simp only [f,digit,j,mul_sub,mul_sum,mul_ite,mul_zero,mul_one,sum_sub_distrib]
      rw [sum_comm]
      simp only [sum_ite_eq',mem_univ,if_true,show phase (rev d) x ∅=1 by simp [phase],
        one_mul]
    change (∑ i, chart L x i) - 7 = -64*f x
    unfold f
    rw [e]
    norm_num
  · change f ∅= -7
    simp [f,SignedFold.empty,digit_one H]
  · intro x hx
    rcases t x with k|k <;> simp [f,show x≠∅ from hx,k]
end
end ProbeSpace

open Matrix QUniform in
open scoped Matrix in
theorem flat_transverse_signed_six_reduction {r m : ℕ} {A B : Fam r m} {c : ℝ}
    (test : ProbeSpace.Exclude68) (hr : r=64) (hc : c*r=7) (hab : flat_transverse_pair A B c)
    (hs : ∀ i j, A i * A j = A j * A i ∨ A i * A j = -(A j * A i)) :
    2*c*(∑ i, (B i * B i).trace.re) ≤ 4 * flat_transverse_energy A B ∧
    (4 * flat_transverse_energy A B = 2*c*(∑ i, (B i * B i).trace.re) ↔
      ∃ X : Mat r, X.IsHermitian ∧ X.trace = 0 ∧ (∀ i, (A i * X).trace = 0) ∧
        (∀ i j, ((A i * A j + A j * A i) * X).trace = 0) ∧
        ∀ i, B i = A i * X + X * A i) := by
  have p : (r:ℝ)=64 := by exact_mod_cast hr
  have q : c=7/64 := by rw [p] at hc; linarith
  have H : SignedWord.Data A c 7 := by
    obtain ⟨ha,ht,hg,hf,_⟩ := hab
    refine ⟨by omega,by rw [q];norm_num,?_,ha,ht,hg,hs,by simpa using hc⟩
    intro x
    simpa only [QUniform.f,Matrix.mul_one] using hf x
  exact flat_transverse_signed_six_of_line_multiplicity (ProbeSpace.rich_of_test test hr H) hr hc hab hs
