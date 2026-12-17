import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainTightRotationRounding
import AFTD.Kb.Physics.SpringChainDeepParityRounding
import AFTD.Kb.Physics.CradleParityIntervalDiscrepancy
import AFTD.Kb.Physics.SpringChainTightTuning
import AFTD.Kb.Physics.CradleThreeGapCarrierGrid
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# spring_chain_three_gap_deep_grid

Topic: classical_mechanics   Node: 9e193838f5df

Provenance: helper lemma. OP-3551, uniform component contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Cap three, the central quadratic segment and reflected polynomial comparison.

For n≥10⁶⁰ take a tight central quadratic reference with gaps in [2,11/2] at the tuned scale s. Set T=n/10⁴⁴ and L=n/100. There is a strictly increasing grid v starting at zero, unchanged from su for u>T and at distance ≤1.002 everywhere. Its gaps are 1 or 3 through the last label with u≤T and lie in [0.01,5] throughout. The shift sum on each parity interval of length H costs ≤10²⁶√H. For X=u/L and Y=v/(sL) the normalized growth, shift and fixed-node conditions and all small-window repair and cosine phase inputs of the dyadic drift bound hold.
-/

section
open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 3500
namespace CradleThree
lemma cut {m : ℕ} {r : ℕ → ℝ} (cost : ∀ a l : ℕ, a < l → l ≤ m →
      |∑ t ∈ Finset.Ico a l, r t| ≤ 10^25*Real.sqrt ((l-a:ℕ):ℝ))
    (i j : ℕ) :
    |∑ t ∈ Finset.Ico i j, (if t < m then r t else 0)| ≤ 10^25*Real.sqrt ((j-i:ℕ):ℝ) := by
  have eq : (Ico i j).filter (fun t => t < m) = Ico i (min j m) := by
    ext k;simp [lt_min_iff,and_assoc]
  rw [←sum_filter,eq]
  by_cases h : i < min j m
  · apply (cost i (min j m) h (min_le_right _ _)).trans
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast
      (Nat.sub_le_sub_right (min_le_left j m) i))) (by norm_num)
  rw [Ico_eq_empty_of_le (le_of_not_gt h),sum_empty,abs_zero]
  positivity

end CradleThree

theorem spring_chain_three_gap_repairs {n : ℕ} {B : ℝ} {b d : ℕ → ℝ}
    (pn : 10^50 ≤ n) (pb : 20001/20000 ≤ B) (sb : B ≤ 20003/20000)
    (c : CradleSegment.Chain (2*n) b) (g : CradleSegment.Flat n B b) (f : CradleSegment.Profile n b d)
    {u : Fin (n+1) → ℝ} (mono : StrictMono u) (u0 : u 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2))
    (s : ℝ) (tune : s*Real.pi=(1+(Real.sqrt 2-1)/8)*(∑ j ∈ Finset.range n, 1/b (2*j+1))) :
    let A := 1+(Real.sqrt 2-1)/8
    let T := (n:ℝ)/10^44
    let X := fun j => u j/((n:ℝ)/100)
    ∃ v : Fin (n+1) → ℝ, v 0=0 ∧
      (∀ j, |v j-s*u j| ≤ 501/500) ∧ (∀ j, T < u j → v j=s*u j) ∧
      (∀ j, u j ≤ T → ∃ z : ℤ, v j=(j.val:ℝ)+2*(z:ℝ)) ∧
      (∀ σ : ℝ, σ^2=1 → ∀ i j : Fin (n+1), i ≤ j →
        |∑ l ∈ Finset.Icc i j, (if (-1:ℝ)^l.val=σ then v l-s*u l else 0)| ≤
          10^26*Real.sqrt ((j.val:ℝ)+1-i.val)) ∧
      ∀ (F : ℕ → Fin (n+1)) (h k L : ℕ) (t : ℝ),
        h ≤ 1 → 1 ≤ L → 0 ≤ t → t ≤ 1/10^50 →
        A*(10^19*(1/(n:ℝ)+t)+8*t^2*L) ≤ 1/Real.sqrt L →
        (∀ l ∈ Finset.Ico k (k+L), (F l).val=2*l+h ∧ 0 < (F l).val ∧ X (F l) ≤ t) →
        ∃ a r : ℕ → ℝ,
          let I := Finset.Ico k (k+L)
          (∀ l ∈ I, -1/2 ≤ a l ∧ a l < 1/2) ∧
          (∀ l ∈ I, |r l| ≤ 3/2) ∧
          ((I.filter (fun l => r l ≠ a l)).card:ℝ) ≤ 10^25*Real.sqrt L ∧
          (∀ α γ : ℝ, -1/2 ≤ α → α ≤ γ → γ ≤ 1/2 →
            |((I.filter (fun l => α ≤ a l ∧ a l < γ)).card:ℝ) -
              (γ-α)*L| ≤ 8000*Real.sqrt L) ∧
          ∀ l ∈ I, (∃ z : ℤ, s*u (F l)= (F l).val+2*(z:ℝ)+2*r l) ∧ v (F l)=s*u (F l)-2*r l := by
  intro A T X
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have lp : 0 < (n:ℝ)/100 := by positivity
  choose E m idx inv using fun h => CradlePrefix.enumerate mono h T
  let x := fun h i => (s*u (E h i)-(E h i).val)/2
  let a := fun h i => x h i-⌊x h i+1/2⌋
  have ran (h i) (_hi : i < m h) : -1/2 ≤ a h i ∧ a h i < 1/2 := by
    unfold a
    constructor <;> linarith only [Int.floor_le (x h i+1/2),Int.lt_floor_add_one (x h i+1/2)]
  have deep (h i) (hi : i < m h) : u (E h i) ≤ (n:ℝ)/10^42 := by
    apply (idx h i hi).2.trans
    unfold T;linarith
  choose r size rep using fun h => spring_chain_tight_rotation_rounding pn pb sb c g f mono u0 V
    (E h) h (N:=m h) (fun i hi => (idx h i hi).1) (deep h) A s rfl tune (a h) (ran h)
    (fun i _ => ⟨⌊x h i+1/2⌋,rfl⟩)
  let R := fun h k => if k < m h then r h k else 0
  let v := fun j : Fin (n+1) => s*u j-2*R (j.val%2) (j.val/2)
  have cost (h i j) : |∑ k ∈ Ico i j, R h k| ≤ 10^25*Real.sqrt ((j-i:ℕ):ℝ) :=
    CradleThree.cut (fun a l al lm => (rep h a l al lm).1) i j
  have short (j) : |v j-s*u j| ≤ 501/500 := by
    have e (h i) : |R h i| ≤ 501/1000 := by
      unfold R
      split
      · exact (size _ _ ‹_›).1
      norm_num
    unfold v
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [e (j.val%2) (j.val/2)]
  have grid (j) (low : u j ≤ T) : ∃ z : ℤ, v j=(j.val:ℝ)+2*(z:ℝ) := by
    obtain ⟨lt,eq⟩ := inv (j.val%2) (j.val/2) j (by omega) low
    have h := (size _ _ lt).2
    rw [eq] at h
    unfold v R
    rw [if_pos lt]
    exact h
  have start : v 0=0 := by
    have low : u 0 ≤ T := by rw [u0];unfold T;positivity
    obtain ⟨z,e⟩ := grid 0 low
    simp only [Fin.val_zero,Nat.cast_zero,zero_add] at e
    have sm := short 0
    rw [u0,mul_zero,sub_zero] at sm
    have l : (-1:ℤ)<z := by exact_mod_cast (show (-1:ℝ)<z by linarith [abs_le.mp sm])
    have u : z<(1:ℤ) := by exact_mod_cast (show (z:ℝ)<1 by linarith [abs_le.mp sm])
    rw [e,show z=0 by omega];norm_num
  refine ⟨v,start,short,?_,grid,?_,?_⟩
  · intro j hi
    have l : ¬j.val/2 < m (j.val%2) := by
      intro lt
      obtain ⟨h,e⟩ := idx _ _ lt
      have eq : E (j.val%2) (j.val/2)=j := Fin.ext (by omega)
      rw [eq] at e
      exact hi.not_ge e
    simp [v,R,l]
  · apply cradle_parity_interval_discrepancy (by norm_num : (0:ℝ) ≤ 10^26)
      (fun j => v j-s*u j) (fun h k => -2*R h k) (fun j => by unfold v;ring)
    intro h _ i j _ _
    rw [←mul_sum,abs_mul,show |(-2:ℝ)|=2 by norm_num]
    linarith only [cost h i j,Real.sqrt_nonneg ((j-i:ℕ):ℝ)]
  intro F h k L t hh pL pt ht good meet
  let I := Ico k (k+L)
  have included (l) (hl : l ∈ I) : l < m h ∧ E h l=F l := by
    apply inv h l _ (meet l hl).1
    have e := (div_le_iff₀ lp).mp (meet l hl).2.2
    unfold T
    linarith only [e,mul_le_mul_of_nonneg_right ht lp.le,np]
  have last : k+L-1 ∈ I := mem_Ico.mpr ⟨by omega,by omega⟩
  have ul : k+L ≤ m h := by have := (included _ last).1;omega
  have lastu := (div_le_iff₀ lp).mp (meet _ last).2.2
  rw [←(included _ last).2] at lastu
  have re := (rep h k (k+L) (by omega) ul).2
  rw [Nat.add_sub_cancel_left] at re
  obtain ⟨cnt,hist⟩ := re t pt (by linarith) lastu good
  refine ⟨a h,r h,fun l hl => ran _ _ (included l hl).1,
    fun l hl => (size h l (included l hl).1).1.trans (by norm_num),cnt,hist,fun l hl => ?_⟩
  obtain ⟨h1,_,_⟩ := meet l hl
  obtain ⟨lt,eq⟩ := included l hl
  obtain ⟨z,e⟩ := (size _ _ lt).2
  rw [eq] at e
  refine ⟨⟨z,by linarith only [e]⟩,?_⟩
  unfold v R
  rw [show (F l).val/2=l by omega,show (F l).val%2=h by omega,if_pos lt]
end

section
open Finset
set_option maxHeartbeats 3500000
set_option maxRecDepth 3000

namespace CradleThree
variable {n : ℕ}

lemma telescope (u : Fin (n+1) → ℝ) {a b : ℝ}
    (gap : ∀ j : Fin n, a ≤ u j.succ-u j.castSucc ∧ u j.succ-u j.castSucc ≤ b)
    (i j : Fin (n+1)) (ij : i ≤ j) :
    a*((j.val:ℝ)-i.val) ≤ u j-u i ∧ u j-u i ≤ b*((j.val:ℝ)-i.val) := by
  have lo : Monotone (fun k => u k-a*k.val) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro l
    simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
    linarith only [(gap l).1]
  have hi : Monotone (fun k => b*k.val-u k) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro l
    simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
    linarith only [(gap l).2]
  constructor <;> linarith only [lo ij,hi ij]

lemma spacing {x y a b : ℝ} (hx : |a-x| ≤ 501/500)
    (hy : |b-y| ≤ 501/500) (lo : 102/100 ≤ y-x) (hi : y-x ≤ 297/100)
    (p : ∃ j : ℤ, b-a=1+2*(j:ℝ)) : b-a=1 ∨ b-a=3 := by
  obtain ⟨j,ej⟩ := p
  have l : (-1:ℤ)<j := by
    exact_mod_cast (show (-1:ℝ)<j by linarith [abs_le.mp hx,abs_le.mp hy])
  have u : j<(2:ℤ) := by
    exact_mod_cast (show (j:ℝ)<2 by linarith [abs_le.mp hx,abs_le.mp hy])
  rcases (show j=0 ∨ j=1 by omega) with e|e <;> rw [e] at ej <;> norm_num at ej <;> simp [ej]

lemma scaled {u : Fin (n+1) → ℝ} {s : ℝ} (ps : 51/100 ≤ s) (ss : s ≤ 54/100)
    (gap : ∀ j : Fin n, 2 ≤ u j.succ-u j.castSucc ∧ u j.succ-u j.castSucc ≤ 11/2)
    (j : Fin n) :
    102/100 ≤ s*u j.succ-s*u j.castSucc ∧ s*u j.succ-s*u j.castSucc ≤ 297/100 := by
  have sp : 0 ≤ s := by linarith
  constructor <;> linarith only [ps,ss,mul_le_mul_of_nonneg_left (gap j).1 sp,
    mul_le_mul_of_nonneg_left (gap j).2 sp]
end CradleThree

theorem cradle_three_gap_grid_spacing {n : ℕ} {u v : Fin (n+1) → ℝ} {s T : ℝ}
    (ps : 51/100 ≤ s) (ss : s ≤ 54/100) (mu : StrictMono u)
    (gap : ∀ j : Fin n, 2 ≤ u j.succ-u j.castSucc ∧ u j.succ-u j.castSucc ≤ 11/2)
    (short : ∀ j, |v j-s*u j| ≤ 501/500)
    (fixed : ∀ j, T < u j → v j=s*u j)
    (grid : ∀ j, u j ≤ T → ∃ z : ℤ, v j=(j.val:ℝ)+2*(z:ℝ)) :
    (∀ i : Fin n, u i.succ ≤ T → v i.succ-v i.castSucc=1 ∨ v i.succ-v i.castSucc=3) ∧
    (∀ i j : Fin (n+1), i ≤ j →
      ((j.val:ℝ)-i.val)/100 ≤ v j-v i ∧ v j-v i ≤ 5*((j.val:ℝ)-i.val)) ∧
    StrictMono v := by
  have low (i : Fin n) (l : u i.succ ≤ T) :
      v i.succ-v i.castSucc=1 ∨ v i.succ-v i.castSucc=3 := by
    obtain ⟨a,h⟩ := grid i.castSucc ((mu i.castSucc_lt_succ).le.trans l)
    obtain ⟨b,g⟩ := grid i.succ l
    obtain ⟨p,q⟩ := CradleThree.scaled ps ss gap i
    apply CradleThree.spacing (short _) (short _) p q
    refine ⟨b-a,?_⟩
    rw [g,h,Fin.val_castSucc,Fin.val_succ];push_cast;ring
  have step (i : Fin n) : 1/100 ≤ v i.succ-v i.castSucc ∧ v i.succ-v i.castSucc ≤ 5 := by
    by_cases l : u i.succ ≤ T
    · rcases low i l with h|h <;> constructor <;> linarith only [h]
    rw [fixed _ (lt_of_not_ge l)]
    obtain ⟨p,q⟩ := CradleThree.scaled ps ss gap i
    constructor <;> linarith only [p,q,abs_le.mp (short i.castSucc)]
  refine ⟨low,?_,Fin.strictMono_iff_lt_succ.mpr ?_⟩
  · intro i j h
    obtain ⟨l,r⟩ := CradleThree.telescope v step i j h
    exact ⟨by linarith only [l],r⟩
  intro i
  linarith only [(step i).1]
end

open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

theorem spring_chain_three_gap_deep_grid {n : ℕ} {B s : ℝ} {b d : ℕ → ℝ}
    (pn : 10^60 ≤ n) (pb : 20001/20000 ≤ B) (sb : B ≤ 20003/20000)
    (ps : 51/100 ≤ s) (ss : s ≤ 54/100)
    (c : CradleSegment.Chain (2*n) b) (g : CradleSegment.Flat n B b) (f : CradleSegment.Profile n b d)
    {u : Fin (n+1) → ℝ} (mono : StrictMono u) (u0 : u 0=0)
    (gap : ∀ j : Fin n, 2 ≤ u j.succ-u j.castSucc ∧ u j.succ-u j.castSucc ≤ 11/2)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2))
    (tune : s*Real.pi=(1+(Real.sqrt 2-1)/8)*(∑ j ∈ Finset.range n, 1/b (2*j+1))) :
    let A := 1+(Real.sqrt 2-1)/8
    let L := (n:ℝ)/100
    let S := ∑ j ∈ Finset.range n, 2*(L/(2*b (2*j+1)))
    let T := (n:ℝ)/10^44
    let X := fun j => u j/L
    ∃ v : Fin (n+1) → ℝ,
    let Y := fun j => v j/(s*L)
    v 0=0 ∧ StrictMono v ∧
    (∀ j, |v j-s*u j| ≤ 501/500) ∧ (∀ j, T < u j → v j=s*u j) ∧
    (∀ i : Fin n, u i.succ ≤ T → v i.succ-v i.castSucc=1 ∨ v i.succ-v i.castSucc=3) ∧
    (∀ i j : Fin (n+1), i ≤ j → ((j.val:ℝ)-i.val)/100 ≤ s*u j-s*u i) ∧
    (∀ i j : Fin (n+1), i ≤ j →
      ((j.val:ℝ)-i.val)/100 ≤ v j-v i ∧ v j-v i ≤ 5*((j.val:ℝ)-i.val)) ∧
    (∀ σ : ℝ, σ^2=1 → ∀ i j : Fin (n+1), i ≤ j →
      |∑ l ∈ Finset.Icc i j, (if (-1:ℝ)^l.val=σ then v l-s*u l else 0)| ≤
        10^26*Real.sqrt ((j.val:ℝ)+1-i.val)) ∧
    (∀ j, (j.val:ℝ) ≤ n*X j ∧ n*X j ≤ 1000*j.val) ∧
    (∀ j, (j.val:ℝ) ≤ n*Y j ∧ n*Y j ≤ 1000*j.val) ∧
    (∀ j, |X j| ≤ 800) ∧
    (∀ j, |S*(Y j-X j)| ≤ 4) ∧
    (∀ j, 1/10^25 ≤ Y j → Y j=X j) ∧
    ∀ (F : ℕ → Fin (n+1)) (h k L : ℕ) (t : ℝ),
      h ≤ 1 → 1 ≤ L → 0 ≤ t → t ≤ 1/10^50 →
      A*(10^19*(1/(n:ℝ)+t)+8*t^2*L) ≤ 1/Real.sqrt L →
      (∀ l ∈ Finset.Ico k (k+L), (F l).val=2*l+h ∧ 0 < (F l).val ∧ X (F l) ≤ t) →
      ∃ s v : ℕ → ℝ,
        let I := Finset.Ico k (k+L)
        (∀ l ∈ I, -1/2 ≤ s l ∧ s l < 1/2) ∧
        (∀ l ∈ I, |v l| ≤ 3/2) ∧
        ((I.filter (fun l => v l ≠ s l)).card:ℝ) ≤ 10^25*Real.sqrt L ∧
        (∀ α γ : ℝ, -1/2 ≤ α → α ≤ γ → γ ≤ 1/2 →
          |((I.filter (fun l => α ≤ s l ∧ s l < γ)).card:ℝ) -
            (γ-α)*L| ≤ 8000*Real.sqrt L) ∧
        ∀ l ∈ I, (∃ z : ℤ, A*S*X (F l)=Real.pi*((F l).val+2*(z:ℝ)+2*v l)) ∧
          S*(Y (F l)-X (F l))= -(2*Real.pi*(1/A)*v l) := by
  intro A L S T X
  have nr : 10^60 ≤ (n:ℝ) := by exact_mod_cast pn
  have np : 0 < (n:ℝ) := by linarith
  have lp : 0<L := by unfold L;positivity
  have sp : 0<s := by linarith
  have a1 : 21/20 ≤ A := CradleSmallTurn.ap.1
  have ap : 0 < A := by linarith
  have tune' : A*S=Real.pi*(s*L) := by
    have e : S=L*(∑ j ∈ range n, 1/b (2*j+1)) := by
      unfold S
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [e,mul_left_comm,←show s*Real.pi=A*_ from tune]
    ring
  have ax (j) : A*S*X j=Real.pi*(s*u j) := by rw [tune'];unfold X;field_simp
  obtain ⟨v,v0,short,fixed,grid,cost,rep⟩ := spring_chain_three_gap_repairs
    (by omega) pb sb c g f mono u0 V s tune
  obtain ⟨low,vs,mv⟩ := cradle_three_gap_grid_spacing ps ss mono gap short fixed grid
  let Y := fun j => v j/(s*L)
  have ay (j) : A*S*Y j=Real.pi*v j := by rw [tune'];unfold Y;field_simp
  have shift (j) : S*(Y j-X j)=Real.pi*(v j-s*u j)/A := by
    rw [eq_div_iff ap.ne']
    linear_combination ay j - ax j
  have loc (j) : (j.val:ℝ) ≤ n*X j ∧ n*X j ≤ 1000*j.val := by
    have a := CradleThree.telescope u gap 0 j (Fin.zero_le j)
    simp only [u0,sub_zero,Fin.val_zero,Nat.cast_zero] at a
    rw [show (n:ℝ)*X j=100*u j by unfold X L;field_simp]
    constructor <;> linarith only [a,Nat.cast_nonneg (α:=ℝ) j.val]
  have su (i j : Fin (n+1)) (le : i ≤ j) : ((j.val:ℝ)-i.val)/100 ≤ s*u j-s*u i := by
    have g := CradleThree.telescope (fun t => s*u t) (CradleThree.scaled ps ss gap) i j le
    have l : (i.val:ℝ) ≤ j.val := by exact_mod_cast le
    linarith only [g.1,l]
  refine ⟨v,v0,mv,short,fixed,low,su,vs,cost,loc,?_,?_,?_,?_,?_⟩
  · intro j
    have a := vs 0 j (Fin.zero_le j)
    simp only [v0,sub_zero,Fin.val_zero,Nat.cast_zero] at a
    rw [show (n:ℝ)*Y j=100*v j/s by unfold Y L;field_simp]
    rw [le_div_iff₀ sp,div_le_iff₀ sp]
    have h := Nat.cast_nonneg (α:=ℝ) j.val
    constructor <;> linarith only [a,mul_le_mul_of_nonneg_right ps h,mul_le_mul_of_nonneg_right ss h,h]
  · intro j
    have a := CradleThree.telescope u gap 0 j (Fin.zero_le j)
    simp only [u0,sub_zero,Fin.val_zero,Nat.cast_zero] at a
    have jn : (j.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have up : 0 ≤ u j := by linarith [Nat.cast_nonneg (α:=ℝ) j.val]
    rw [abs_of_nonneg (show 0 ≤ X j from div_nonneg up lp.le),div_le_iff₀ lp]
    unfold L;linarith
  · intro j
    rw [shift,abs_div,abs_of_pos ap,abs_mul,abs_of_pos Real.pi_pos,div_le_iff₀ ap]
    linarith only [a1,mul_le_mul Real.pi_lt_four.le (short j) (abs_nonneg _) (by norm_num)]
  · intro j large
    have h : T < u j := by
      by_contra! e
      have q := (le_div_iff₀ (mul_pos sp lp)).mp large
      unfold T at e
      unfold L at q
      linarith only [q,nr,mul_le_mul_of_nonneg_left e sp.le,mul_le_mul_of_nonneg_right ps np.le,
        mul_le_mul_of_nonneg_right ss np.le,(abs_le.mp (short j)).2]
    change Y j=X j
    unfold Y X
    rw [fixed j h]
    field_simp
  intro F h k Q t hh hQ pt ht good locF
  obtain ⟨a,r,sa,sr,cnt,hist,eq⟩ := rep F h k Q t hh hQ pt ht good locF
  refine ⟨a,r,sa,sr,cnt,hist,fun l hl => ?_⟩
  obtain ⟨⟨z,ez⟩,e⟩ := eq l hl
  refine ⟨⟨z,by rw [ax,ez]⟩,?_⟩
  rw [shift,e]
  ring
