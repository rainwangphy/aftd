import AFTD.Prelude
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace

/-!
# op3583_volterra_negative

Topic: combinatorics   Node: 20e8f410fbd7

Provenance: original. Related work: Related work: OP-3583, arXiv:2612.17520, Conjecture 4.3. The pointwise comparison of the paper for order five encounters sign failures at higher orders. This scalar result permits cancellation over all radii.

Let G be a positive radial weight with log derivative a in (0,1), 0≤a′≤8(1−a)² on [0,∞), or let G=1 and a=0. Let J(s,t) and Z(s,t) start from zero at t=s and solve J′=aJ+Z, Z′=1−(2−a)Z. For finite real masses v at nonnegative times u satisfying ∑vᵢG(uᵢ)=0, the quadratic form with symmetric kernel 1+J(min uᵢ uⱼ,max uᵢ uⱼ) is nonpositive.
-/

open Finset
namespace PowerSweep
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 3500

def store (a W Z : ℝ) := Z^2 + (W-a*Z)^2/(2*a*(1-a))

lemma terminal (a W Z : ℝ) (ha : a<1) (h : 0<a ∨ a=0 ∧ W=0) :
    W^2 ≤ store a W Z := by
  rcases h with p|⟨rfl,rfl⟩
  · have b : 0<1-a := sub_pos.mpr ha
    have s : 0 ≤ store a W Z := by unfold store; positivity
    have e : (a^2+2*a*(1-a))*store a W Z-W^2 =
        (2*a*(1-a)*Z-a*(W-a*Z))^2/(2*a*(1-a)) := by
      unfold store
      field_simp
      ring
    have n : 0≤(a^2+2*a*(1-a))*store a W Z-W^2 := by rw [e]; positivity
    nlinarith only [n,mul_nonneg (sq_nonneg (1-a)) s]
  simp [store,sq_nonneg]

lemma flux {a Y Z J : ℝ → ℝ} {x u : ℝ} (B : ℝ)
    (pa : 0<a x) (ha : a x<1) (da : HasDerivAt a u x)
    (pu : 0≤u) (lu : u≤8*(1-a x)^2)
    (dy : HasDerivAt Y (-a x*Y x) x)
    (dz : HasDerivAt Z (B-(2-a x)*Z x) x)
    (dj : HasDerivAt J (a x*J x+Z x) x) :
    ∃ d, HasDerivAt (fun t => store (a t) (B-Y t) (Z t)-2*Y t*J t) d x ∧ d≤0 := by
  have b : 0<1-a x := sub_pos.mpr ha
  have hb : 2*a x*(1-a x) ≠ 0 := by positivity
  have dn := ((hasDerivAt_const x B).sub dy).sub (da.mul dz)
  have dd := (da.const_mul 2).mul ((hasDerivAt_const x (1:ℝ)).sub da)
  refine ⟨_, ((dz.pow 2).add ((dn.pow 2).div dd hb)).sub ((dy.const_mul 2).mul dj), ?_⟩
  dsimp
  let R := B-Y x-a x*Z x
  let L := (4*(1-a x)*Z x-(2-u/(2*a x*(1-a x)))*R)^2 +
    u*(8*(1-a x)^2-u)/(4*(a x)^2*(1-a x)^2)*R^2
  have hL : 0≤L := by
    have : 0≤8*(1-a x)^2-u := sub_nonneg.mpr lu
    unfold L
    positivity
  apply nonpos_of_mul_nonpos_right _ (show 0<4*(1-a x) by positivity)
  apply le_trans _ (neg_nonpos.mpr hL)
  apply le_of_eq
  unfold L R
  field_simp
  ring

variable {ι : Type} (G a : ℝ → ℝ) (J Z : ℝ → ℝ → ℝ)
structure Data : Prop where
  pg : ∀ t, 0≤ t → 0<G t
  dg : ∀ t, 0≤ t → HasDerivAt G (a t*G t) t
  upper : ∀ t, 0≤ t → a t<1
  lower : (∀ t, 0≤ t → 0<a t) ∨ (a=fun _ => 0) ∧ (G=fun _ => 1)
  da : ∀ t, 0≤ t → ∃ v, HasDerivAt a v t ∧ 0≤v ∧ v≤8*(1-a t)^2
  init : ∀ s, 0≤ s → J s s=0 ∧ Z s s=0
  dj : ∀ s t, 0≤ s → s≤ t → HasDerivAt (J s) (a t*J s t+Z s t) t
  dz : ∀ s t, 0≤ s → s≤ t → HasDerivAt (Z s) (1-(2-a t)*Z s t) t

def ker (s t : ℝ) := J (min s t) (max s t)
def acc (v u : ι → ℝ) (S : Finset ι) (t : ℝ) :=
  ∑ i ∈ S, v i * J (u i) t
def run (v u : ι → ℝ) (S : Finset ι) (t : ℝ) :=
  (∑ i ∈ S, v i*G (u i))/G t
def energy (v u : ι → ℝ) (S : Finset ι) (t : ℝ) :=
  store (a t) ((∑ i ∈ S, v i)-run G v u S t) (acc Z v u S t) -
    2*run G v u S t*acc J v u S t
def bill (v u : ι → ℝ) (S : Finset ι) :=
  ∑ i ∈ S, ∑ j ∈ S, v i*v j * ker J (u i) (u j)

variable {G a J Z} (h : Data G a J Z) (v u : ι → ℝ) (hu : ∀ i, 0≤ u i)
include h hu

lemma down (S : Finset ι) (x : ℝ) (px : 0≤x) (hs : ∀ i∈S, u i ≤ x) :
    ∃ d, HasDerivAt (energy G a J Z v u S) d x ∧ d≤0 := by
  let B := ∑ i∈S, v i
  let Y := run G v u S
  let K := acc J v u S
  let L := acc Z v u S
  have dy : HasDerivAt Y (-a x*Y x) x := by
    have p := h.pg x px
    unfold Y run
    convert (hasDerivAt_const x (∑ i ∈ S, v i*G (u i))).div (h.dg x px) p.ne' using 1 <;> try rfl
    field_simp
    ring
  have dz : HasDerivAt L (B-(2-a x)*L x) x := by
    unfold L acc B
    rw [mul_sum,←sum_sub_distrib]
    apply HasDerivAt.fun_sum
    intro i hi
    convert (h.dz (u i) x (hu i) (hs i hi)).const_mul (v i) using 1 <;> try rfl
    ring
  have dj : HasDerivAt K (a x*K x+L x) x := by
    unfold K L acc
    rw [mul_sum,←sum_add_distrib]
    apply HasDerivAt.fun_sum
    intro i hi
    convert (h.dj (u i) x (hu i) (hs i hi)).const_mul (v i) using 1 <;> try rfl
    ring
  rcases h.lower with l|⟨l,r⟩
  · obtain ⟨w,da,pw,lw⟩ := h.da x px
    exact flux B (l x px) (h.upper x px) da pw lw dy dz dj
  have y : Y x=B := by simp [Y,run,r,B]
  have eq : energy G a J Z v u S = fun t => L t^2-2*Y t*K t := by
    ext t
    simp [energy,store,L,Y,K,l]
  rw [eq]
  refine ⟨_,(dz.pow 2).sub ((dy.const_mul 2).mul dj),?_⟩
  dsimp
  rw [l,y]
  dsimp
  nlinarith [sq_nonneg (L x)]

lemma decrease (S : Finset ι) (t : ℝ) (pt : 0≤t) (hs : ∀ i∈S, u i ≤ t) :
    AntitoneOn (energy G a J Z v u S) (Set.Ici t) := by
  have q (x : ℝ) (hx : x ∈ Set.Ici t) :=
    down h v u hu S x (pt.trans hx) (fun i hi => (hs i hi).trans hx)
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact fun x hx => (q x hx).choose_spec.1.continuousAt.continuousWithinAt
  · exact fun x hx => (q x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt
  intro x hx
  obtain ⟨d,hd,n⟩ := q x (interior_subset hx)
  rwa [hd.deriv]

lemma jump [DecidableEq ι] (S : Finset ι) (i : ι) (hi : i∉S) (hs : ∀ j∈S, u j ≤ u i) :
    energy G a J Z v u (insert i S) (u i)+bill J v u (insert i S) =
    energy G a J Z v u S (u i)+bill J v u S := by
  classical
  have e := h.init (u i) (hu i)
  have eg := h.pg (u i) (hu i)
  have er : run G v u (insert i S) (u i)=v i+run G v u S (u i) := by
    unfold run
    rw [sum_insert hi,add_div,mul_div_cancel_right₀ _ eg.ne']
  have eq (f : ℝ → ℝ → ℝ) (ef : f (u i) (u i)=0) :
      acc f v u (insert i S) (u i)=acc f v u S (u i) := by simp [acc,sum_insert hi,ef]
  have kk : ker J (u i) (u i)=0 := by simp [ker,e.1]
  have sc : (∑ j ∈ S, v i*v j*ker J (u i) (u j)) = v i*acc J v u S (u i) := by
    rw [acc,mul_sum]
    apply sum_congr rfl
    intro j hj
    simp [ker,min_eq_right (hs j hj),max_eq_left (hs j hj),mul_assoc]
  have sr : (∑ j ∈ S, v j*v i*ker J (u j) (u i)) = v i*acc J v u S (u i) := by
    rw [←sc]
    apply sum_congr rfl
    intro j hj
    rw [ker,ker,min_comm,max_comm,mul_comm (v j)]
  unfold energy bill
  rw [er,eq Z e.2,eq J e.1,sum_insert hi,sum_insert hi,sum_insert hi,kk]
  simp_rw [sum_insert hi]
  rw [sum_add_distrib,sc,sr,show v i+∑ j∈S, v j-(v i+run G v u S (u i)) =
    (∑ j∈S, v j)-run G v u S (u i) by ring]
  ring

lemma bound (S : Finset ι) (t : ℝ) (pt : 0≤t) (ht : ∀ i∈S, u i≤t) :
    energy G a J Z v u S t+bill J v u S ≤ 0 := by
  classical
  induction S using Finset.strongInductionOn generalizing t with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hn
    · simp [energy,bill,run,store,acc]
    obtain ⟨i,hi,mx⟩ := S.exists_max_image u hn
    have hs (j) (hj : j∈S.erase i) : u j≤ u i := mx j (mem_of_mem_erase hj)
    have b := ih (S.erase i) (erase_ssubset hi) (u i) (hu i) hs
    rw [←jump h v u hu _ i (notMem_erase _ _) hs,insert_erase hi] at b
    exact le_trans (add_le_add_left (decrease h v u hu S (u i) (hu i) mx
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (ht i hi)) (ht i hi)) _) b

end
end PowerSweep
set_option maxHeartbeats 2200000

open Polynomial Finset in
theorem op3583_volterra_negative {ι : Type} [Fintype ι] (G a : ℝ → ℝ)
    (J Z : ℝ → ℝ → ℝ) (h : PowerSweep.Data G a J Z)
    (v u : ι → ℝ) (hu : ∀ i, 0≤u i) (mom : ∑ i, v i*G (u i)=0) :
    (∑ i, ∑ j, v i*v j*(1+PowerSweep.ker J (u i) (u j))) ≤ 0 := by
  classical
  let t := ∑ i, u i
  have pt : 0≤t := sum_nonneg (fun i _ => hu i)
  have top (i : ι) (_ : i∈(univ:Finset ι)) : u i≤t :=
    single_le_sum (fun j _ => hu j) (mem_univ _)
  have b := PowerSweep.bound h v u hu univ t pt top
  have zero : PowerSweep.run G v u univ t=0 := by simp [PowerSweep.run,mom]
  have z : 0<a t ∨ a t=0 ∧ ∑ i, v i=0 := by
    rcases h.lower with l|⟨l,r⟩
    · exact Or.inl (l t pt)
    exact Or.inr ⟨by rw [l],by simpa [r] using mom⟩
  have c := PowerSweep.terminal _ _ (PowerSweep.acc Z v u univ t) (h.upper t pt) z
  rw [PowerSweep.energy,zero,sub_zero,mul_zero,zero_mul,sub_zero] at b
  simp_rw [mul_add,mul_one,sum_add_distrib]
  rw [←sum_mul_sum,←sq]
  exact le_trans (add_le_add_left c _) b
