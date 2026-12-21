import AFTD.Prelude
import AFTD.Kb.Tcs.FlatBinaryResidueClose
import AFTD.Kb.Tcs.FlatBinarySixClique
import AFTD.Kb.Tcs.FlatTransversePair
import AFTD.Kb.Tcs.FlatTransverseEnergy
import AFTD.Kb.Tcs.FlatTransverseSignedTriangle
import AFTD.Kb.Tcs.FlatTransverseResponseOfCompression
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.FlatTransverseSignedShareCongruence
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.FlatSignedBinaryNegativeNorm
import AFTD.Kb.Tcs.FlatTransverseGroupPositive
import AFTD.Kb.Tcs.G

/-!
# flat_transverse_six_of_no_star

Topic: quantum   Node: 6e6d6f264763

Provenance: helper lemma. OP-4076. Structural step in the six-qubit case for signed flat probes. Uses the binary negative-norm congruence and the previously established compression criterion for the energy gap.

Assume ProbeSpace.NoStars, the exclusion of a specified configuration of three independent doubles in an integer rank-five residue. Let A,B be a transverse pair in dimension r=64 with cr=7, each pair of A matrices commuting or anticommuting and satisfying ProbeSpace.Rich A. This requires two selected points in a common nonzero orthogonal coset of each selected commuting line in every binary signature chart. Then 4E≥2cN, with equality exactly for the traceless Hermitian Jordan generators satisfying all probe and anticommutator tests.
-/

open scoped Matrix
open Finset Matrix QUniform
namespace ProbeSpace
noncomputable section
open scoped Classical
open SignedWalsh SignedChart SignedWord
set_option maxHeartbeats 1800000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false

def AtMostThree {G : Type} (w : G → ℤ) : Prop :=
  ∀ a b c d, a≠b → a≠c → a≠d → b≠c → b≠d → c≠d →
    w a=2 → w b=2 → w c=2 → w d≠2

lemma three {G : Type} [AddCommGroup G] [Polar G] [Fintype G] {f : G → ℤ}
    (h : Net 64 7 f) (lt : Thin f) {a b : G} (ha : f a=1) (ab : χ a b= -1) :
    AtMostThree (down a b f) := by
  let g := fun y => pile f 7 y * pile f 7 (a+y)
  have nn (u : G) : 0 ≤ g u := mul_nonneg (pile_nonneg h _) (pile_nonneg h _)
  let l := fun y : Face a b => g y + g (y+a) + g (y+b) + g (y+a+b)
  have an : a≠0 := (apart ab).1
  have tot : ∑ y, l y = 6 := by
    rw [show (∑ y, l y) = ∑ x,g x from (quad_sum ab g).symm]
    rw [show ∑ x, g x = _ from hits h lt a an,ha]
    decide
  have ge (x : Face a b) (p : down a b f x=2) : 2 ≤ l x := by
    obtain ⟨e,k⟩ := down_eq h lt ha ab p
    have z : f 0= -7 := h.2.1
    have ne (y : G) (u : f y=1) : y≠0 := by rintro rfl;omega
    have p1 : g x=1 := by
      unfold g
      rw [add_comm a,pile_off (ne _ e),pile_off (ne _ k),e,k,one_mul]
    have p2 : g (x+a)=1 := by
      unfold g
      rw [add_comm a,dup',pile_off (ne _ k),pile_off (ne _ e),e,k,one_mul]
    unfold l
    linarith only [p1,p2,nn (x+b),nn (x+a+b)]
  intro x y z w e1 e2 e3 e4 e5 e6 h1 h2 h3 h4
  have t : ∑ i ∈ ({x,y,z,w}:Finset (Face a b)), l i ≤ ∑ i,l i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      add_nonneg (add_nonneg (add_nonneg (nn _) (nn _)) (nn _)) (nn _)
  simp [tot,e1,e2,e3,e4,e5,e6] at t
  linarith only [t,ge x h1,ge y h2,ge z h3,ge w h4]

def NoStars : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Polar G] [Fintype G] (f : G → ℤ),
    Net 32 6 f → (∀ x, x≠0 → f x ≤ 2) → AtMostThree f → ¬Star f

lemma cube_symm {d : ℕ} (x y : Label d) :
    phase (rev d) x y = phase (rev d) y x := by
  induction d with
  | zero =>
    have t (z : Label 0) : z=∅ := by ext i; exact Fin.elim0 i.1
    rw [t x,t y]
  | succ d ih =>
    obtain ⟨a,b,u,rfl⟩ := decompose x
    obtain ⟨c,e,v,rfl⟩ := decompose y
    rw [phase_extend,phase_extend,cross_sym,ih]

lemma cube_diag {d : ℕ} (x : Label d) : phase (rev d) x x=1 := by
  induction d with
  | zero =>
    have z : x=∅ := by ext i; exact Fin.elim0 i.1
    simp [z,phase]
  | succ d ih =>
    obtain ⟨a,b,u,rfl⟩ := decompose x
    rw [phase_extend,cross_same,ih,one_mul]

local instance cubeGroup (d : ℕ) : AddCommGroup (Label d) :=
  inferInstanceAs (AddCommGroup (AsBoolRing (Label d)))

local instance cubePolar (d : ℕ) : Polar (Label d) where
  χ := phase (rev d)
  symm := cube_symm
  alternate := cube_diag
  dist x y z := by
    change phase (rev d) x (ofBoolRing (toBoolRing y + toBoolRing z)) = _
    rw [phase,phase,phase,← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases h : rev d i∈y <;> by_cases k : rev d i∈z <;>
      simp [ofBoolRing_add,Finset.mem_symmDiff,h,k]
  inj x h := by
    change x=∅
    by_contra hn
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hn
    have v := h {rev d i}
    rw [cube_symm] at v
    simp [phase,rtwice d i,hi] at v

variable {r m : ℕ} {A : Fam r m} {c : ℝ}

def Rich (A : Fam r m) : Prop :=
  ∀ (d : ℕ) (L : Fin m → Label d), Function.Injective (chart L) →
    (∀ i, chart L (L i) = β A i) →
    GoodLines (fun x : Label d => digit (β A) (chart L x) - if x=∅ then 7 else 0)

lemma classify (ns : NoStars) (rich : Rich A) (hr : r=64) (H : Data A c 7) :
    ∃ R : Fin m → Finset (Fin m),
    ∀ i j, part A (A i * A j) = part A (A j * A i) ∧
    part A (A i * A j) + (if i=j then (((1/(r:ℝ)):ℝ):ℂ) • (1:Mat r) else 0) =
      if R i = R j then A i * A j else 0 := by
  obtain ⟨d,L,hi,hl,hw⟩ := coordinates (words_closed A) (β A) (form_β A) (members H)
  let f : Label d → ℤ := fun x => digit (β A) (chart L x) - if x=∅ then 7 else 0
  have z (x : Label d) : chart L x=1 ↔ x=∅ := by rw [← SignedFold.empty L,hi.eq_iff]
  have t (x : Label d) : digit (β A) (chart L x) = 0 ∨ digit (β A) (chart L x) = 1 := by
    by_cases e : ∃ i, chart L x=β A i
    · obtain ⟨i,w⟩ := e
      exact Or.inr (by rw [w,digit_self H])
    · push Not at e
      exact Or.inl (by simp [digit,e])
  have h : Net 64 7 f := by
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
  have lt : Thin f := by
    intro x hx
    rcases t x with k|k <;> simp [f,show x≠∅ from hx,k]
  have no : ¬HasStar f := by
    rintro ⟨a,b,e,ab,o⟩
    letI := inside ab
    have m : Net 32 (7-f a) (down a b f) := fold h ab
    rw [e] at m
    exact ns _ _ m (down_thin h lt ab) (three h lt e ab) o
  have li : Function.Injective L := fun i j e => distinct H (by rw [← hl,← hl,e])
  have le (i : Fin m) : L i≠∅ := fun e => row_ne H i (by rw [← hl,e,SignedFold.empty])
  have mem (i : Fin m) : f (L i)=1 := by simp [f,hl,digit_self H,le]
  let R := fun i => univ.filter fun j => L j ∈ hood f (L i)
  have re (i j : Fin m) : R i=R j ↔ L i=L j ∨ f (L j+L i)=1 := by
    constructor
    · intro e
      have p : j∈R j := by simp [R,hood,mem]
      rw [← e] at p
      have y := (mem_filter.mp p).2
      simpa [hood,mem] using y
    · intro g
      have q := (clique h lt no (rich d L hi hl) (mem i) (mem j)).mpr g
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
  · have eq : χ (L i) (L j)=1 := (coverage h lt no (rich d L hi hl) (mem i) (mem j) q).1
    change chart L (L i) j=1 at eq
    rw [hl,β] at eq
    have a : A i*A j=A j*A i := by split_ifs at eq <;> first | assumption | contradiction
    simp [q,a]

end
end ProbeSpace

open Matrix QUniform in
open scoped Matrix in
theorem flat_transverse_six_of_no_star {r m : ℕ} {A B : Fam r m} {c : ℝ}
    (ns : ProbeSpace.NoStars) (rich : ProbeSpace.Rich A) (hr : r=64) (hc : c*r=7) (hab : flat_transverse_pair A B c)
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
  obtain ⟨R,h⟩ := ProbeSpace.classify ns rich hr H
  exact flat_transverse_response_of_compression (by omega) (by linarith)
    (by rw [hc,p]; norm_num) (by rw [p,q];norm_num) hab (fun i j => (h i j).1)
    (flat_transverse_group_positive R H.ha (fun j i => (h j i).2))
