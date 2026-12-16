import AFTD.Prelude
import AFTD.Kb.Physics.CradleIntervalWeightAdjustment
import AFTD.Kb.Physics.CradleParityIntervalDiscrepancy
import AFTD.Kb.Physics.SpringChainLowBandRounding
import AFTD.Kb.Physics.SpringChainQuadraticRotationRounding
import AFTD.Kb.Physics.CradleParityWeightSelection
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.PerfectCradleReferenceRounding
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt

/-!
# spring_chain_deep_parity_rounding

Topic: classical_mechanics   Node: 6eec89d82e4e

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Enumerate the initial segment of one parity under the threshold, apply quadratic rotation rounding once on it, then set the zero label back to zero. Use the interval discrepancy on the positive windows and the product estimate on the opposite parity.

Take a quadratic spectrum u with n≥10¹¹, B≥16 and a scale s giving f=su with CradleLowPick.Ref spacing parameter G≥10¹⁰. Suppose sπ=A∑1/b₂ⱼ₊₁ for A=q+√2 positive, q integral. For threshold T≤3n·100G/5 and parity h=0 or 1, an input within 4 of f starting at zero and unchanged on S={f≤T, parity h} can be rounded there to the lattice of that parity, preserving zero and the bound 4. The product adjustment on the opposite parity has size at most 10⁷/G. On each positive parity window in S of length L at u≤tnB for 0≤t≤10⁻¹¹ and A(10⁹(1/n+t)+8t²L)≤1/√L, the rounding uses representatives of size ≤3/2 differing from centered ones at ≤4004√L labels, with centered interval discrepancy ≤1000√L.
-/

open Finset CradleLowPick CradleScale
set_option maxHeartbeats 3800000
set_option maxRecDepth 3400
namespace CradlePrefix
open CradleCuts hiding P
variable {n h : ℕ} {T G s : ℝ} {f : Vec n}

lemma enumerate (hf : StrictMono f) (h : ℕ) (T : ℝ) :
    ∃ (F : ℕ → Fin (n+1)) (m : ℕ),
    (∀ i < m, (F i).val=2*i+h ∧ f (F i) ≤ T) ∧
    (∀ i (j : Fin (n+1)), j.val=2*i+h → f j ≤ T → i < m ∧ F i=j) := by
  let F := fun i : ℕ => (⟨min (2*i+h) n,by omega⟩ : Fin (n+1))
  let P := fun i => 2*i+h ≤ n ∧ f (F i) ≤ T
  have ex : ∃ i, ¬P i := ⟨n+1,by unfold P;omega⟩
  let m := Nat.find ex
  refine ⟨F,m,fun i hi => ?_,fun i j hj u => ?_⟩
  · have l : P i := not_not.mp (Nat.find_min ex hi)
    exact ⟨min_eq_left l.1,l.2⟩
  have e : F i=j := Fin.ext (by simp [F,←hj,Nat.le_of_lt_succ j.isLt])
  refine ⟨?_,e⟩
  by_contra! no
  apply Nat.find_spec ex
  have r : 2*m+h ≤ n := by omega
  have l : F m ≤ j := by simp only [F,Fin.le_def,min_eq_left r];omega
  exact ⟨r,(hf.monotone l).trans u⟩

lemma restricted {m : ℕ} (E : Fin m → Fin (n+1)) (hh : h ≤ 1)
    (ind : ∀ i, (E i).val=2*i.val+h)
    (y v : Vec n) (r : ℕ → ℝ)
    (eq : ∀ i, v (E i)-y (E i)=if (E i).val=0 then 0 else -2*r i.val)
    (small : ∀ i < m, |r i| ≤ 3/2)
    (cost : ∀ a b : ℕ, a < b → b ≤ m →
      |∑ i ∈ Ico a b, r i| ≤ 11000*Real.sqrt ((b-a:ℕ):ℝ)) :
    ∀ i j : Fin m, i ≤ j →
      |∑ l ∈ Icc i j, (v (E l)-y (E l))| ≤ 10^5*Real.sqrt ((j.val:ℝ)+1-i.val) := by
  intro i j ij
  let I := Icc i j
  have re : I.image Fin.val=Ico i.val (j.val+1) := by
    ext a
    simp only [I,mem_image,mem_Icc,mem_Ico,Fin.le_def]
    constructor
    · rintro ⟨x,⟨a,b⟩,rfl⟩
      omega
    rintro ⟨l,u⟩
    exact ⟨⟨a,by omega⟩,⟨l,by simp;omega⟩,rfl⟩
  let L := (j.val:ℝ)+1-i.val
  have sub : ((j.val+1-i.val:ℕ):ℝ)=L := by
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
  have il : (i.val:ℝ) ≤ j.val := by exact_mod_cast (show i.val ≤ j.val from ij)
  have rl : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr (by unfold L;linarith)
  have a := cost i.val (j.val+1) (by omega) (by omega)
  rw [sub,←re,sum_image Fin.val_injective.injOn] at a
  let d := fun l => (v (E l)-y (E l))+2*r l.val
  have d0 (l : Fin m) (hl : l.val≠0) : d l=0 := by
    unfold d
    rw [eq,if_neg (by rw [ind];omega)]
    ring
  have bd : |∑ l ∈ I, d l| ≤ 3 := by
    by_cases z : ∃ l ∈ I, l.val=0
    · obtain ⟨l,hl,el⟩ := z
      rw [sum_eq_single_of_mem l hl (by intro k _ ne;exact d0 k (by rw [←el];exact Fin.val_ne_of_ne ne))]
      unfold d
      rw [eq]
      split
      · rw [zero_add,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
        linarith only [small l.val l.isLt]
      rw [show -2*r l.val+2*r l.val=0 by ring,abs_zero];norm_num
    rw [sum_eq_zero (fun l hl => d0 l (fun e => z ⟨l,hl,e⟩)),abs_zero];norm_num
  unfold d at bd
  rw [sum_add_distrib,←mul_sum,abs_le] at bd
  rw [abs_le] at a ⊢
  change -(10^5*Real.sqrt L) ≤ (∑ l ∈ I, (v (E l)-y (E l))) ∧
    (∑ l ∈ I, (v (E l)-y (E l))) ≤ 10^5*Real.sqrt L
  constructor <;> linarith only [bd.1,bd.2,a.1,a.2,rl]
end CradlePrefix

theorem spring_chain_deep_parity_rounding {n : ℕ} {B : ℝ}
    {b d : ℕ → ℝ} (pn : 10^11 ≤ n) (pb : 16 ≤ B)
    (c : CradleSegment.Chain (2*n) b) (g : CradleSegment.Flat n B b)
    (profile : CradleSegment.Profile n b d)
    {u : Fin (n+1) → ℝ} (mu : StrictMono u) (u0 : u 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2))
    {A s G T : ℝ} (q : ℤ) (pA : 0 < A) (tune : A=q+Real.sqrt 2)
    (mult : s*Real.pi=A*(∑ l ∈ Finset.range n, 1/b (2*l+1)))
    (ref : CradleLowPick.Ref (fun j => s*u j) s G)
    (pg : 10^10 ≤ G) (st : T ≤ 3*((n:ℝ)*100*G)/5)
    (h : ℕ) (hh : h ≤ 1) (y : Fin (n+1) → ℝ) (y0 : y 0=0)
    (near : CradleLowPick.Near (fun j => s*u j) y) :
    let f := fun j => s*u j
    let S := (Finset.univ : Finset (Fin (n+1))).filter (fun j => j.val%2=h ∧ f j ≤ T)
    let P := CradleLowPick.fixed n (-((-1:ℝ)^h))
    (∀ i ∈ S, y i=f i) →
    ∃ v : Fin (n+1) → ℝ, v 0=0 ∧ CradleLowPick.Near f v ∧
      (∀ i ∉ S, v i=y i) ∧ (∀ i ∈ S, ∃ r : ℤ, v i=(i.val:ℝ)+2*(r:ℝ)) ∧
      Disjoint P S ∧ (∀ j, |CradleSelect.adjust P S y v j| ≤ 10^7/G) ∧
      ∀ (F : ℕ → Fin (n+1)) (k L : ℕ) (t : ℝ),
        1 ≤ L → 0 ≤ t → t ≤ 1/10^11 →
        A*(10^9*(1/(n:ℝ)+t)+8*t^2*L) ≤ 1/Real.sqrt L →
        (∀ l ∈ Finset.Ico k (k+L), (F l).val=2*l+h ∧ 0 < (F l).val ∧
          f (F l) ≤ T ∧ u (F l) ≤ t*(n*B)) →
        ∃ a r : ℕ → ℝ,
          let I := Finset.Ico k (k+L)
          (∀ l ∈ I, -1/2 ≤ a l ∧ a l < 1/2) ∧
          (∀ l ∈ I, |r l| ≤ 3/2) ∧
          ((I.filter (fun l => r l ≠ a l)).card:ℝ) ≤ 4004*Real.sqrt L ∧
          (∀ α γ : ℝ, -1/2 ≤ α → α ≤ γ → γ ≤ 1/2 →
            |((I.filter (fun l => α ≤ a l ∧ a l < γ)).card:ℝ) -
              (γ-α)*L| ≤ 1000*Real.sqrt L) ∧
          ∀ l ∈ I, (∃ z : ℤ, f (F l)= (F l).val+2*(z:ℝ)+2*r l) ∧ v (F l)=f (F l)-2*r l := by
  intro f S P fresh
  have mf : StrictMono f := CradleLowPick.mono ref (self f)
  have my := CradleLowPick.mono ref near
  obtain ⟨E,m,idx,inv⟩ := CradlePrefix.enumerate mf h T
  let b₀ := fun i => (s*u (E i)-(E i).val)/2
  let a := fun i => b₀ i-⌊b₀ i+1/2⌋
  have ran (i) (_hi : i < m) : -1/2 ≤ a i ∧ a i < 1/2 := by
    unfold a
    constructor <;> linarith only [Int.floor_le (b₀ i+1/2), Int.lt_floor_add_one (b₀ i+1/2)]
  obtain ⟨r,size,_,rep⟩ := spring_chain_quadratic_rotation_rounding pn pb c g profile mu u0 V E h
    (N:=m) (fun i hi => (idx i hi).1) A s q pA tune mult a ran
    (fun i _ => ⟨⌊b₀ i+1/2⌋,rfl⟩) 0 (by simp)
  let v := fun j => if j ∈ S then (if j.val=0 then 0 else f j-2*r (j.val/2)) else y j
  have fix (j) (hj : j ∉ S) : v j=y j := if_neg hj
  have get (j) (hj : j ∈ S) : j.val/2 < m ∧ E (j.val/2)=j := by
    obtain ⟨e,w⟩ := (mem_filter.mp hj).2
    exact inv (j.val/2) j (by omega) w
  have nearV : Near f v := by
    intro j
    by_cases e : j ∈ S
    · have eq := (get j e).1
      unfold v
      rw [if_pos e]
      split
      · rename_i z
        have hj : j=0 := Fin.ext z
        simp [hj,f,u0]
      rw [show f j-2*r (j.val/2)-f j = -2*r (j.val/2) by ring,abs_mul]
      norm_num
      linarith only [(size _ eq).1]
    rw [fix j e];exact near j
  have lattice (j) (hj : j ∈ S) : ∃ z : ℤ, v j=(j.val:ℝ)+2*(z:ℝ) := by
    obtain ⟨hm,e⟩ := get j hj
    unfold v
    rw [if_pos hj]
    split
    · rename_i h
      exact ⟨0,by simp [h]⟩
    have t := (size _ hm).2
    rw [e] at t
    exact t
  have dis : Disjoint P S := by
    rw [disjoint_left]
    intro j hp hs
    have e := (infix_set _ _ _).mp hp
    change (-1:ℝ)^j.val = -((-1:ℝ)^h) at e
    rw [cradle_parity_interval_discrepancy_neg_one_pow_eq,(mem_filter.mp hs).2.1] at e
    have nz : (-1:ℝ)^h ≠ 0 := pow_ne_zero _ (by norm_num)
    exact nz (by linarith only [e])
  refine ⟨v,by simp [v,y0],nearV,fix,lattice,dis,?_,?_⟩
  · let J := fun i : Fin m => E i.val
    have ij (i : Fin m) : (J i).val=2*i.val+h := (idx _ i.isLt).1
    have inj : Function.Injective J := by
      intro i j e
      have r := congrArg Fin.val e
      rw [ij,ij] at r
      exact Fin.ext (by omega)
    have js (i : Fin m) : J i ∈ S := mem_filter.mpr ⟨mem_univ _,
      by rw [ij];omega,(idx _ i.isLt).2⟩
    have image : univ.image J=S := by
      ext i
      rw [mem_image]
      constructor
      · rintro ⟨k,_,rfl⟩;exact js _
      intro e
      exact ⟨⟨i.val/2,(get i e).1⟩,mem_univ _,(get i e).2⟩
    have lw (i : Fin m) : low f G (J i) := (((mem_filter.mp (js i)).2.2).trans st)
    have sep (i j : Fin m) (le : i ≤ j) : G*((j.val:ℝ)-i.val) ≤ y (J j)-y (J i) := by
      rcases le.eq_or_lt with e|e
      · simp [e]
      have lt : J i < J j := by rw [Fin.lt_def,ij,ij];omega
      apply le_trans _ (space ref near (inside ref (lw _)) (inside ref (lw _)) lt)
      apply mul_le_mul_of_nonneg_left _ (gp ref).le
      have h : j.val+(J i).val ≤ (J j).val+i.val := by rw [ij,ij];omega
      have r : (j.val:ℝ)+(J i).val ≤ (J j).val+i.val := by exact_mod_cast h
      linarith
    have far (i) (hi : i ∈ P) (j) : G ≤ |y i-y (J j)| := by
      have ne : J j≠i := fun e => disjoint_left.mp dis hi (e ▸ js j)
      rw [abs_sub_comm]
      exact (le_mul_of_one_le_right (gp ref).le (sep_one ne)).trans
        (CradleLowPick.extend ref near (lw j) ne)
    have eq (i : Fin m) : v (J i)-y (J i) = if (J i).val=0 then 0 else -2*r i.val := by
      rw [fresh _ (js i)]
      unfold v
      rw [if_pos (js i),show (J i).val/2=i.val by rw [ij];omega]
      split
      · rename_i h
        have z : J i=0 := Fin.ext h
        simp [z,f,u0]
      ring
    have cost := CradlePrefix.restricted J hh ij y v r eq (fun i hi => (size i hi).1)
      (fun a b x z => (rep a b x z).1)
    have w := cradle_interval_weight_adjustment J inj (by norm_num : (1:ℝ) ≤ 10^5)
      (by linarith : 3200*(10:ℝ)^5 ≤ G) (fun i => show 0 ≤ y i by simpa only [y0] using my.monotone (Fin.zero_le i)) sep far (fun i => by rw [fresh _ (js i)];exact nearV _) cost
    rw [image] at w
    exact fun i => (w i).trans (div_le_div_of_nonneg_right (by norm_num) (gp ref).le)
  intro F k L t pL t0 ut good meet
  let I := Ico k (k+L)
  have included (l) (hl : l ∈ I) : l < m ∧ E l=F l :=
    inv l _ (meet l hl).1 (meet l hl).2.2.1
  have last : k+L-1 ∈ I := mem_Ico.mpr ⟨by omega,by omega⟩
  have ul : k+L ≤ m := by have := (included _ last).1;omega
  have lastu := (meet _ last).2.2.2
  rw [←(included _ last).2] at lastu
  have re := (rep k (k+L) (by omega) ul).2
  rw [Nat.add_sub_cancel_left] at re
  obtain ⟨cnt,hist⟩ := re t t0 ut lastu good
  refine ⟨a,r,fun l h => ran _ (included l h).1,fun l h => (size l (included l h).1).1,
    cnt,hist,fun l hl => ?_⟩
  obtain ⟨h1,h2,h3,_⟩ := meet l hl
  have mem : F l ∈ S := mem_filter.mpr ⟨mem_univ _,by rw [h1];omega,h3⟩
  have z : (F l).val/2=l := by omega
  obtain ⟨k,e⟩ := (size _ (included l hl).1).2
  rw [(included l hl).2] at e
  exact ⟨⟨k,by unfold f;linarith only [e]⟩,by unfold v;rw [if_pos mem,if_neg h2.ne',z]⟩
