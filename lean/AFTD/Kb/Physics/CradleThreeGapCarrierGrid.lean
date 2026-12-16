import AFTD.Prelude
import AFTD.Kb.Physics.CradleCyclicCardinalDecay
import AFTD.Kb.Physics.CradleNearRotationDiscrepancy
import AFTD.Kb.Physics.CradleTrigonometricCardinalDecay
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F

/-!
# cradle_three_gap_carrier_grid

Topic: classical_mechanics   Node: bc0237bb2678

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. At the inner indices the lifted integers increase strictly. When the ceiling is unchanged the residual h decreases by A−1>1/20, so the branch cannot go from zero to one. The endpoint padding gives wrap separation. For discrepancy split the sawtooth into sixteen residue classes in reverse order to use cradle_near_rotation_discrepancy. Write the summands as twice a centered sawtooth plus a constant and a threshold indicator. One exceptional branch, the zero label and the two padded labels cost an absolute constant. Split cyclic intervals where wrapping occurs.

For M≥4 and 0≤τ≤1 take A=1+(√2−1)/8 and Kⱼ=j+2⌈j(A−1)/2⌉, hⱼ=Kⱼ−jA. For 0<|j|<M set bⱼ=(Kⱼ−rⱼ−τ)/A with integral rⱼ either 0 when hⱼ≤2τ+1/100 or 1 when hⱼ≥2τ−1/100. Except at most one index require rⱼ=0 below 2τ and 1 otherwise. Put b₀=(1−τ)/A, b_{±M}=±(M+1/4). Then the nodes and target −τ/A meet the displacement, scaled sine separation and cyclic interval hypotheses of cradle_cyclic_cardinal_decay with C=10⁸.
-/

open Finset
set_option maxHeartbeats 3600000
set_option maxRecDepth 3400
namespace CradleSmallTurn
open Real
noncomputable section

def A := 1+(Real.sqrt 2-1)/8
def k (j : ℤ) := j+2*⌈(j:ℝ)*(A-1)/2⌉
def h (j : ℤ) := (k j:ℝ)-(j:ℝ)*A
def step (t : ℝ) (j : ℤ) : ℤ := if h j < 2*t then 0 else 1
def ideal (t : ℝ) (j : ℤ) := (h j-t-(step t j:ℝ))/A

lemma ap : 21/20 ≤ A ∧ A ≤ 11/10 := by
  have q := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have p := Real.sqrt_nonneg 2
  unfold A;constructor <;> nlinarith
lemma pa : 0 < A := by linarith [ap.1]

lemma phase (j : ℤ) : 0 ≤ h j ∧ h j < 2 := by
  unfold h k;push_cast
  constructor <;> linarith only [Int.le_ceil ((j:ℝ)*(A-1)/2),
    Int.ceil_lt_add_one ((j:ℝ)*(A-1)/2)]

variable {t : ℝ}
lemma idrange (p : 0 ≤ t) (q : t ≤ 1) (j) : |ideal t j| ≤ 1 := by
  unfold ideal step
  rw [abs_div,abs_of_pos pa,div_le_iff₀ pa,abs_le]
  have a := phase j
  split <;> push_cast <;> constructor <;> linarith [ap.1]

lemma stride (p : 0 ≤ t) (q : t ≤ 1) (u : ℤ) (H : ℕ) (ph : 1 ≤ H) :
    |∑ i : Fin H, ideal t (u-16*(i.val:ℤ))| ≤ 3000*√(H:ℝ) := by
  let l := fun i : Fin H => u-16*(i.val:ℤ)
  let d := fun i => h (l i)/2-1/2
  let r := fun j : ℤ => ⌈(j:ℝ)*(A-1)/2⌉
  have ran (i) : -1/2 ≤ d i ∧ d i < 1/2 := by
    unfold d;constructor <;> linarith [(phase (l i)).1,(phase (l i)).2]
  have rot (i : Fin H) : ∃ z : ℤ,
      |d i- (h u/2-1/2)-(i.val:ℝ)*(√2-1)-(z:ℝ)| ≤ 1/√(H:ℝ) := by
    refine ⟨r (l i)-r u,?_⟩
    have a (j) : h j=2*(r j:ℝ)-(j:ℝ)*(A-1) := by
      unfold h k r;push_cast;ring
    have z : d i-(h u/2-1/2)-(i.val:ℝ)*(√2-1)-((r (l i)-r u:ℤ):ℝ)=0 := by
      unfold d
      rw [a,a,show (l i:ℝ)=(u:ℝ)-16*(i.val:ℝ) by unfold l;push_cast;rfl,Int.cast_sub (r (l i)) (r u)]
      unfold A;ring
    rw [z,abs_zero];positivity
  obtain ⟨m,c⟩ := cradle_near_rotation_discrepancy ph d (h u/2-1/2) ran rot
  specialize c (t-1/2) (1/2) (by linarith) (by linarith) le_rfl
  let S := (univ : Finset (Fin H)).filter (fun i => t-1/2 ≤ d i ∧ d i < 1/2)
  have cnt : |(S.card:ℝ)-(1/2-(t-1/2))*H| ≤ 1000*√(H:ℝ) := c
  have e (i : Fin H) :
      A*ideal t (l i)=(2*d i+(1-t))-(if t-1/2 ≤ d i ∧ d i < 1/2 then 1 else 0) := by
    have eq : (t-1/2 ≤ d i ∧ d i < 1/2) ↔ ¬ h (l i)<2*t := by
      rw [and_iff_left (ran i).2,not_lt];unfold d;constructor <;> intro <;> linarith
    unfold ideal step
    rw [mul_div_cancel₀ _ pa.ne']
    by_cases sl : h (l i)<2*t
    · rw [if_pos sl,if_neg (fun ht => eq.mp ht sl),Int.cast_zero];unfold d;ring
    rw [if_neg sl,if_pos (eq.mpr sl),Int.cast_one];unfold d;ring
  have f : A*(∑ i : Fin H, ideal t (l i))=
      2*(∑ i,d i)+(H:ℝ)*(1-t)-(S.card:ℝ) := by
    rw [mul_sum,sum_congr rfl (fun i _ => e i),sum_sub_distrib,sum_add_distrib,←mul_sum,
      ←sum_filter,sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul,mul_one]
  change |∑ i : Fin H, ideal t (l i)| ≤ _
  apply le_trans (b:=A*|∑ i : Fin H, ideal t (l i)|)
    (le_mul_of_one_le_left (abs_nonneg _) (by linarith [ap.1]))
  rw [←abs_of_pos pa,←abs_mul,f,abs_le]
  constructor <;> linarith only [abs_le.mp cnt,abs_le.mp m]

lemma interval (p : 0 ≤ t) (q : t ≤ 1) (S : Finset ℤ)
    (convex : ∀ i ∈ S, ∀ j ∈ S, ∀ d : ℤ, i ≤ d → d ≤ j → d ∈ S) :
    |∑ j ∈ S, ideal t j| ≤ 48000*√(S.card:ℝ) := by
  let T := Ico (0:ℤ) 16
  have ct : T.card=16 := by rw [show T=Ico (0:ℤ) 16 from rfl,Int.card_Ico];decide
  have f (j : ℤ) (_ : j ∈ S) : j%16 ∈ T := by rw [mem_Ico];omega
  rw [←sum_fiberwise_of_maps_to (g:=fun j => j%16) f]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (b:=∑ _c ∈ T, 3000*√(S.card:ℝ))
  swap
  · rw [sum_const,ct,nsmul_eq_mul];push_cast;linarith
  apply sum_le_sum
  intro c _
  let U := S.filter (fun j => j%16=c)
  by_cases emp : U.Nonempty
  swap
  · change |∑ j ∈ U, ideal t j| ≤ _
    rw [not_nonempty_iff_eq_empty.mp emp,sum_empty,abs_zero];positivity
  let u := U.max' emp
  let v := U.min' emp
  have pu : u ∈ U := max'_mem _ _
  have pv : v ∈ U := min'_mem _ _
  have uv : v ≤ u := min'_le _ _ pu
  obtain ⟨su,eu⟩ := mem_filter.mp pu
  obtain ⟨sv,ev⟩ := mem_filter.mp pv
  let H := ((u-v)/16).toNat+1
  let a := fun i : Fin H => u-16*(i.val:ℤ)
  have mem (i) (_ : i ∈ univ) : a i ∈ U := by
    have hi := i.isLt
    unfold H at hi
    unfold a
    exact mem_filter.mpr ⟨convex v sv u su _ (by omega) (by omega),by omega⟩
  have inj : Function.Injective a := by
    intro i j e;unfold a at e;exact Fin.ext (by omega)
  have eq : (univ.image a)=U := by
    ext j;rw [mem_image]
    refine ⟨?_,fun h => ?_⟩
    · rintro ⟨i,hi,rfl⟩;exact mem _ hi
    have x : v ≤ j := min'_le _ _ h
    have y : j ≤ u := le_max' _ _ h
    have z := (mem_filter.mp h).2
    refine ⟨⟨((u-j)/16).toNat,by unfold H;omega⟩,mem_univ _,?_⟩
    unfold a;dsimp;omega
  have le : H ≤ S.card := by
    have g := card_le_card (show U ⊆ S from filter_subset _ _)
    rw [←eq,card_image_of_injective _ inj,card_univ,Fintype.card_fin] at g
    exact g
  change |∑ j ∈ U, ideal t j| ≤ _
  rw [←eq,sum_image inj.injOn]
  exact (stride p q u H (by unfold H;omega)).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by exact_mod_cast le)) (by norm_num))

end
end CradleSmallTurn

open Finset CradleCard Real
set_option maxHeartbeats 2900000
namespace CradleSmallWrap

def interval (S : Finset ℤ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ d : ℤ, i ≤ d → d ≤ j → d ∈ S

variable {M : ℕ} {d : ℤ → ℝ}

lemma cost
    (reg : ∀ S : Finset ℤ, S ⊆ I M → interval S →
      |∑ j ∈ S, d j| ≤ 50000*√(S.card:ℝ))
    (S : Finset ℤ) (seg : interval S)
    (s : ∀ j ∈ S, -(2*(M:ℤ)) ≤ j ∧ j ≤ 2*(M:ℤ)) :
    |∑ j ∈ S, d (W M j)| ≤ 150000*√(S.card:ℝ) := by
  have term (T : Finset ℤ) (sub : T ⊆ S) (st : interval T)
      (r : ℤ) (f : ∀ j ∈ T, W M j=j+r) :
      |∑ j ∈ T,d (W M j)| ≤ 50000*√(S.card:ℝ) := by
    let F := fun i : ℤ => i+r
    have inj : Function.Injective F := fun i j h => add_right_cancel h
    have si : T.image F ⊆ I M := by
      intro k hk
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
      dsimp only [F]
      rw [←f i hi,I,mem_Icc]
      have h := s i (sub hi)
      unfold W
      split_ifs <;> omega
    have it : interval (T.image F) := by
      intro i hi j hj k l u
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
      unfold F at *
      exact mem_image.mpr ⟨k-r,st a ha b hb _ (by omega) (by omega),by omega⟩
    have e := reg _ si it
    rw [sum_image inj.injOn,card_image_of_injective _ inj] at e
    rw [sum_congr rfl (fun j hj => congrArg d (f j hj))]
    exact e.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt
      (by exact_mod_cast card_le_card sub : (T.card:ℝ) ≤ S.card)) (by norm_num))
  let A := S.filter (fun i => i < -(M:ℤ))
  let U := S.filter (fun i => ¬ i < -(M:ℤ))
  let B := U.filter (fun i => (M:ℤ) < i)
  let C := U.filter (fun i => ¬(M:ℤ) < i)
  have a := term A (filter_subset _ _) (by
    intro i hi j hj k l u
    simp only [A,mem_filter] at hi hj ⊢
    exact ⟨seg i hi.1 j hj.1 _ l u,by omega⟩) (2*(M:ℤ)+1) (by
    intro j hj;rw [W,if_pos (mem_filter.mp hj).2])
  have b := term B ((filter_subset _ _).trans (filter_subset _ _)) (by
    intro i hi j hj k l u
    simp only [B,U,mem_filter] at hi hj ⊢
    exact ⟨⟨seg i hi.1.1 j hj.1.1 _ l u,by omega⟩,by omega⟩) (-(2*(M:ℤ)+1)) (by
    intro j hj
    simp only [B,U,mem_filter] at hj
    rw [W,if_neg hj.1.2,if_pos hj.2,sub_eq_add_neg])
  have c := term C ((filter_subset _ _).trans (filter_subset _ _)) (by
    intro i hi j hj k l u
    simp only [C,U,mem_filter] at hi hj ⊢
    exact ⟨⟨seg i hi.1.1 j hj.1.1 _ l u,by omega⟩,by omega⟩) 0 (by
    intro j hj
    simp only [C,U,mem_filter] at hj
    rw [W,if_neg hj.1.2,if_neg hj.2,add_zero])
  have e : (∑ j ∈ S, d (W M j))=(∑ j ∈ A,d (W M j))+
      ((∑ j ∈ B,d (W M j))+(∑ j ∈ C,d (W M j))) := by
    rw [show (∑ j ∈ B,d (W M j))+(∑ j ∈ C,d (W M j))=∑ j ∈ U,d (W M j) from
      sum_filter_add_sum_filter_not _ _ _]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  rw [e,abs_le];constructor <;> linarith only [abs_le.mp a,abs_le.mp b,abs_le.mp c]

lemma cyclic
    (reg : ∀ S : Finset ℤ, S ⊆ I M → interval S →
      |∑ j ∈ S, d j| ≤ 50000*√(S.card:ℝ))
    (m : ℤ) (hm : m ∈ I M) (i j : Fin M) (ij : i ≤ j) :
    |∑ l ∈ Icc i j, (d (W M (m+((l.val:ℤ)+1))) - d (W M (m-((l.val:ℤ)+1))))| ≤
      10^8*√((j.val:ℝ)+1-i.val) := by
  let T := Icc i j
  have card : (T.card:ℝ)=(j.val:ℝ)+1-i.val := by
    rw [show T=Icc i j from rfl,Fin.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
  have mm := mem_Icc.mp hm
  let f := fun i : Fin M => m+((i.val:ℤ)+1)
  let g := fun i : Fin M => m-((i.val:ℤ)+1)
  have a : Function.Injective f := by intro k l e;unfold f at e;exact Fin.ext (by omega)
  have b : Function.Injective g := by intro k l e;unfold g at e;exact Fin.ext (by omega)
  have up := cost reg (T.image f) (by
    intro c hc d hd z l u
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
    rw [mem_Icc] at hp hq
    unfold f at *
    refine mem_image.mpr ⟨⟨(z-m-1).toNat,by omega⟩,mem_Icc.mpr ?_,?_⟩
    · simp only [Fin.le_def];omega
    dsimp;omega) (by
      intro j hj;obtain ⟨k,_,rfl⟩ := mem_image.mp hj;unfold f;omega)
  have dn := cost reg (T.image g) (by
    intro c hc d hd z l u
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
    rw [mem_Icc] at hp hq
    unfold g at *
    refine mem_image.mpr ⟨⟨(m-z-1).toNat,by omega⟩,mem_Icc.mpr ?_,?_⟩
    · simp only [Fin.le_def];omega
    dsimp;omega) (by
      intro j hj;obtain ⟨k,_,rfl⟩ := mem_image.mp hj;unfold g;omega)
  rw [sum_image a.injOn,card_image_of_injective _ a,card] at up
  rw [sum_image b.injOn,card_image_of_injective _ b,card] at dn
  rw [sum_sub_distrib]
  apply le_trans (abs_sub _ _)
  exact (add_le_add up dn).trans (by linarith only [Real.sqrt_nonneg ((j.val:ℝ)+1-i.val)])
end CradleSmallWrap

open Finset CradleCard
set_option maxHeartbeats 3000000
set_option maxRecDepth 3200
namespace CradleSmallTurn
open Real
noncomputable section
variable {M : ℕ} {t : ℝ} {r : ℤ → ℤ}
def inner (M : ℕ) := (Ioo (-(M:ℤ)) (M:ℤ)).erase 0
def rule (t : ℝ) (r : ℤ → ℤ) (j : ℤ) :=
  (r j=0 ∧ h j ≤ 2*t+1/100) ∨ (r j=1 ∧ 2*t-1/100 ≤ h j)
def node (r : ℤ → ℤ) (j : ℤ) : ℤ := if j=0 then 1 else k j-r j
def freq (M : ℕ) (t : ℝ) (r : ℤ → ℤ) (j : ℤ) :=
  if j= -(M:ℤ) then -(M:ℝ)-1/4 else
    if j=(M:ℤ) then (M:ℝ)+1/4 else if j=0 then (1-t)/A else ((k j:ℝ)-(r j:ℝ)-t)/A

lemma raw (j : ℤ) (s : rule t r j) : 0 ≤ r j ∧ r j ≤ 1 := by
  rcases s with ⟨s,_⟩|⟨s,_⟩ <;> omega

lemma signed (j : ℤ) (s : rule t r j) :
    (0 < j → 2 ≤ node r j) ∧ (j < 0 → node r j ≤ -1) := by
  have b := raw j s
  have h := ap.1
  constructor
  · intro p
    have a : (0:ℝ) < (j:ℝ)*(A-1)/2 := by
      have : 0 < A-1 := by linarith
      positivity
    have q := Int.le_ceil ((j:ℝ)*(A-1)/2)
    have z : (0:ℤ) < ⌈(j:ℝ)*(A-1)/2⌉ := by exact_mod_cast (a.trans_le q)
    rw [node,if_neg p.ne',k];omega
  intro p
  have a : (j:ℝ)*(A-1)/2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (by exact_mod_cast p.le) (by linarith)) (by norm_num)
  have z : ⌈(j:ℝ)*(A-1)/2⌉ ≤ 0 := Int.ceil_le.mpr (by simpa)
  rw [node,if_neg p.ne,k];omega

lemma lifted {i j : ℤ} (ij : i < j) (si : i ≠ 0 → rule t r i) (sj : j ≠ 0 → rule t r j) :
    node r i < node r j := by
  by_cases iz : i=0
  · subst i
    have g := (signed _ (sj ij.ne')).1 ij
    rw [node,if_pos rfl];omega
  by_cases jz : j=0
  · subst j
    have g := (signed _ (si ij.ne)).2 ij
    rw [show node r 0=1 by simp [node]];omega
  specialize si iz
  specialize sj jz
  have e : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
  have l : ⌈(i:ℝ)*(A-1)/2⌉ ≤ ⌈(j:ℝ)*(A-1)/2⌉ :=
    Int.ceil_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show (i:ℝ) ≤ j by linarith) (by linarith [ap.1] : 0≤A-1)) (by norm_num : (0:ℝ)≤2))
  have u : k i < k j := by unfold k;omega
  rw [node,node,if_neg iz,if_neg jz]
  by_contra! bad
  rcases si with ⟨a,b⟩|⟨a,b⟩ <;> rcases sj with ⟨f,g⟩|⟨f,g⟩ <;> try omega
  have w : k j=k i+1 := by omega
  unfold h at b g
  rw [w,Int.cast_add,Int.cast_one] at g
  linarith only [b,g,ap.1,mul_le_mul_of_nonneg_right e pa.le]

lemma shifted {j : ℤ} (p : 0 ≤ t) (q : t ≤ 1) (ok : ∀ j ∈ inner M, rule t r j)
    (hj : j ∈ I M) : |freq M t r j-(j:ℝ)| ≤ 1 := by
  unfold freq
  split
  · rename_i l;rw [l,Int.cast_neg,Int.cast_natCast,abs_le];constructor <;> linarith
  split
  · rename_i l;rw [l];norm_num
  split
  · rename_i l
    rw [l,Int.cast_zero,sub_zero,abs_div,abs_of_pos pa,div_le_iff₀ pa,abs_le]
    constructor <;> linarith [ap.1]
  have mem : j ∈ inner M := by simp only [inner,mem_erase,mem_Ioo];rw [I,mem_Icc] at hj;omega
  have g := phase j
  rw [div_sub' pa.ne',abs_div,abs_of_pos pa,div_le_iff₀ pa,abs_le]
  rcases ok j mem with ⟨e,f⟩|⟨e,f⟩ <;> rw [e] <;> push_cast <;>
    unfold h at f g <;> constructor <;> linarith [ap.1]

lemma inside {j : ℤ} (l : -(M:ℤ)<j) (u : j<(M:ℤ)) :
    freq M t r j=((node r j:ℝ)-t)/A := by
  rw [freq,if_neg l.ne',if_neg u.ne,node]
  split <;> push_cast <;> rfl

lemma distance {j : ℤ} (pm : 4 ≤ M) (p : 0 ≤ t) (q : t ≤ 1) (ok : ∀ j ∈ inner M, rule t r j)
    (hj : j ∈ I M) : -(M:ℝ)-1/4 ≤ freq M t r j ∧ freq M t r j ≤ M+1/4 := by
  have x := abs_le.mp (shifted p q ok hj)
  rw [I,mem_Icc] at hj
  rcases hj.1.eq_or_lt with l|l
  · rw [←l,freq,if_pos rfl];constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) M]
  rcases hj.2.eq_or_lt with u|u
  · rw [u,freq,if_neg (by omega),if_pos rfl];constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) M]
  have a : -(M:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (show -(M:ℤ)+1 ≤ j by omega)
  have b : (j:ℝ)+1 ≤ M := by exact_mod_cast (show j+1 ≤ (M:ℤ) by omega)
  constructor <;> linarith

lemma apart {i j : ℤ} (p : 0 ≤ t) (q : t ≤ 1) (ok : ∀ j ∈ inner M, rule t r j)
    (hi : i ∈ I M) (hj : j ∈ I M) (l : i < j) :
    1/4 ≤ freq M t r j - freq M t r i := by
  have a := abs_le.mp (shifted p q ok hi)
  have b := abs_le.mp (shifted p q ok hj)
  rw [I,mem_Icc] at hi hj
  have e : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
  rcases hi.1.eq_or_lt with m|m
  · rw [←m,show freq M t r (-(M:ℤ))= -(M:ℝ)-1/4 by rw [freq,if_pos rfl]]
    rw [←m,Int.cast_neg,Int.cast_natCast] at e;linarith
  rcases hj.2.eq_or_lt with n|n
  · rw [n,show freq M t r (M:ℤ)=(M:ℝ)+1/4 by rw [freq,if_neg (by omega),if_pos rfl]]
    rw [n,Int.cast_natCast] at e;linarith
  have lt := lifted (t:=t) (r:=r) l
    (fun z => ok _ (mem_erase.mpr ⟨z,mem_Ioo.mpr ⟨m,l.trans n⟩⟩))
    (fun z => ok _ (mem_erase.mpr ⟨z,mem_Ioo.mpr ⟨m.trans l,n⟩⟩))
  have o : (node r i:ℝ)+1 ≤ node r j := by exact_mod_cast (show node r i+1 ≤ node r j by omega)
  rw [inside (m.trans l) n,inside m (l.trans n),←sub_div,le_div_iff₀ pa]
  linarith [ap.2]

lemma sine {x : ℝ} (l : 1/4 ≤ |x|) (u : |x| ≤ K M-1/4) :
    1/4 ≤ K M * |S M x| := by
  have pk := kp M
  have pp := Real.pi_pos
  have lo : 0 ≤ π*|x|/K M := by positivity
  have hi : π*|x|/K M ≤ π := by
    rw [div_le_iff₀ pk]
    exact mul_le_mul_of_nonneg_left (by linarith) pp.le
  have e : |S M x|= |sin (π*|x|/K M)| := by
    rw [S]
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,mul_neg,neg_div,Real.sin_neg,abs_neg]
  rw [e]
  rcases le_or_gt (π*|x|/K M) (π/2) with v|v
  · have r := Real.mul_abs_le_abs_sin (show |π*|x|/K M| ≤ π/2 by rw [abs_of_nonneg lo];exact v)
    rw [abs_of_nonneg lo] at r
    have g : K M*(2/π*(π*|x|/K M))=2*|x| := by field_simp
    linarith only [g,l,mul_le_mul_of_nonneg_left r pk.le]
  have r := Real.mul_abs_le_abs_sin
    (show |π-π*|x|/K M| ≤ π/2 by rw [abs_of_nonneg (by linarith)];linarith)
  rw [abs_of_nonneg (by linarith),Real.sin_pi_sub] at r
  have g : K M*(2/π*(π-π*|x|/K M))=2*(K M-|x|) := by field_simp
  linarith only [g,u,mul_le_mul_of_nonneg_left r pk.le]
end
end CradleSmallTurn

open Finset CradleCard
set_option maxHeartbeats 4100000
set_option maxRecDepth 3300
namespace CradleSmallTurn
open Real
variable {M : ℕ} {t : ℝ} {r : ℤ → ℤ}

lemma anchor {j : ℤ} (p : 0 ≤ t) (q : t ≤ 1) (pm : 4 ≤ M)
    (ok : ∀ j ∈ inner M, rule t r j) (hj : j ∈ (I M).erase 0) :
    1/4 ≤ K M*|S M (-t/A-freq M t r j)| := by
  have m : (4:ℝ) ≤ M := by exact_mod_cast pm
  obtain ⟨ne,hj⟩ := mem_erase.mp hj
  have b := distance pm p q ok hj
  have w : -1 ≤ -t/A ∧ -t/A ≤ 0 := by
    rw [le_div_iff₀ pa,div_le_iff₀ pa];constructor <;> linarith [ap.1]
  apply CradleSmallTurn.sine
  swap
  · unfold K;rw [abs_le];constructor <;> linarith
  rw [I,mem_Icc] at hj
  rcases hj.1.eq_or_lt with a|a
  · rw [←a,freq,if_pos rfl]
    exact le_trans (by linarith) (le_abs_self _)
  rcases hj.2.eq_or_lt with d|d
  · rw [d,freq,if_neg (by omega),if_pos rfl]
    exact le_trans (by linarith) (neg_le_abs _)
  have g := signed _ (ok j (mem_erase.mpr ⟨ne,mem_Ioo.mpr ⟨a,d⟩⟩))
  have z : (1:ℤ) ≤ |node r j| := by
    rcases lt_or_gt_of_ne ne with e|e
    · exact (show 1 ≤ -node r j by linarith only [g.2 e]).trans (neg_le_abs _)
    exact (show 1 ≤ node r j by linarith only [g.1 e]).trans (le_abs_self _)
  have e : (1:ℝ) ≤ |(node r j:ℝ)| := by exact_mod_cast z
  rw [inside a d,←sub_div,show -t-((node r j:ℝ)-t)= -(node r j:ℝ) by ring,abs_div,
    abs_neg,abs_of_pos pa,le_div_iff₀ pa]
  linarith [ap.2]

lemma osc (p : 0 ≤ t) (q : t ≤ 1) (ok : ∀ j ∈ inner M, rule t r j)
    (ex : ((inner M).filter (fun j => r j ≠ step t j)).card ≤ 1)
    (S : Finset ℤ) (sub : S ⊆ I M) (convex : CradleSmallWrap.interval S) :
    |∑ j ∈ S, (freq M t r j-(j:ℝ))| ≤ 50000*√(S.card:ℝ) := by
  by_cases h : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp h,sum_empty,abs_zero];positivity
  let E := (inner M).filter (fun j => r j ≠ step t j)
  let T := insert 0 (insert (-(M:ℤ)) (insert (M:ℤ) E))
  have size : T.card ≤ 4 := by
    have g (i : ℤ) (V : Finset ℤ) : (insert i V).card ≤ V.card+1 := card_insert_le _ _
    unfold T
    change E.card ≤ 1 at ex
    exact (g _ _).trans (by
      have := g (-(M:ℤ)) (insert (M:ℤ) E)
      have := g (M:ℤ) E
      omega)
  let u := fun j : ℤ => (freq M t r j-(j:ℝ))-ideal t j
  have sup (j) (hj : j ∈ S) (n : j ∉ T) : u j=0 := by
    have ht := mem_Icc.mp (sub hj)
    simp only [T,mem_insert,not_or] at n
    have a : -(M:ℤ)<j := by omega
    have b : j<(M:ℤ) := by omega
    have eq : r j=step t j := by
      by_contra ne
      exact n.2.2.2 (mem_filter.mpr ⟨mem_erase.mpr ⟨n.1,mem_Ioo.mpr ⟨a,b⟩⟩,ne⟩)
    unfold u
    rw [inside a b,node,if_neg n.1,eq,Int.cast_sub]
    unfold ideal CradleSmallTurn.h
    have ap := pa
    field_simp;ring
  have small : |∑ j ∈ S, u j| ≤ 8 := by
    rw [←sum_subset (inter_subset_left (s₂:=T) : S ∩ T ⊆ S)
      (fun i hi no => sup i hi (fun ht => no (mem_inter.mpr ⟨hi,ht⟩)))]
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply le_trans (b:=∑ _j ∈ S ∩ T, (2:ℝ))
    · apply sum_le_sum
      intro j hj
      exact (abs_sub _ _).trans (by linarith only [idrange p q j,shifted p q ok (sub (mem_inter.mp hj).1)])
    rw [sum_const,nsmul_eq_mul]
    have a : ((S ∩ T).card:ℝ) ≤ 4 := by exact_mod_cast
      (card_le_card (show S ∩ T ⊆ T from inter_subset_right)).trans size
    linarith
  have a := interval p q S convex
  have l := Real.one_le_sqrt.mpr (show (1:ℝ) ≤ S.card by
    exact_mod_cast (show 1 ≤ S.card from card_pos.mpr h))
  unfold u at small;rw [sum_sub_distrib] at small
  rw [abs_le]
  constructor <;> linarith only [l,abs_le.mp small,abs_le.mp a]
end CradleSmallTurn

open CradleSmallTurn

open Finset

theorem cradle_three_gap_carrier_grid {M : ℕ} (pm : 4 ≤ M)
    (τ : ℝ) (lo : 0 ≤ τ) (hi : τ ≤ 1) (r : ℤ → ℤ) :
    let A := 1+(Real.sqrt 2-1)/8
    let K := fun j : ℤ => j+2*⌈(j:ℝ)*(A-1)/2⌉
    let h := fun j : ℤ => (K j:ℝ)-(j:ℝ)*A
    let J := (Finset.Ioo (-(M:ℤ)) (M:ℤ)).erase 0
    let b := fun j : ℤ => if j= -(M:ℤ) then -(M:ℝ)-1/4 else
      if j=(M:ℤ) then (M:ℝ)+1/4 else if j=0 then (1-τ)/A else
      ((K j:ℝ)-(r j:ℝ)-τ)/A
    let d := fun j : ℤ => b j-(j:ℝ)
    (∀ j ∈ J, (r j=0 ∧ h j ≤ 2*τ+1/100) ∨ (r j=1 ∧ 2*τ-1/100 ≤ h j)) →
    (J.filter (fun j => r j ≠ if h j < 2*τ then 0 else 1)).card ≤ 1 →
    (∀ j ∈ CradleCard.I M, |b j-(j:ℝ)| ≤ 1) ∧
    (∀ j ∈ (CradleCard.I M).erase 0, 1/4 ≤ CradleCard.K M*|CradleCard.S M (-τ/A-b j)|) ∧
    (∀ m ∈ CradleCard.I M, ∀ j ∈ (CradleCard.I M).erase m,
      1/4 ≤ CradleCard.K M*|CradleCard.S M (b m-b j)|) ∧
    ∀ m ∈ CradleCard.I M, ∀ i j : Fin M, i ≤ j →
      |∑ l ∈ Finset.Icc i j, (d (CradleCard.W M (m+((l.val:ℤ)+1)))-
        d (CradleCard.W M (m-((l.val:ℤ)+1))))| ≤ 10^8*Real.sqrt ((j.val:ℝ)+1-i.val) := by
  intro A' K' h' J b d ok ex
  change ∀ j ∈ inner M, rule τ r j at ok
  change ((inner M).filter (fun j => r j ≠ step τ j)).card ≤ 1 at ex
  refine ⟨fun j hj => shifted lo hi ok hj,fun j hj => anchor lo hi pm ok hj,?_,?_⟩
  · intro m hm j hj
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    change 1/4 ≤ K M*|S M (freq M τ r m-freq M τ r j)|
    apply CradleSmallTurn.sine
    · rcases lt_or_gt_of_ne ne with e|e
      · exact (apart lo hi ok hj hm e).trans (le_abs_self _)
      exact (apart lo hi ok hm hj e).trans (by rw [abs_sub_comm];exact le_abs_self _)
    have a := distance pm lo hi ok hm
    have c := distance pm lo hi ok hj
    rw [abs_le];unfold K;constructor <;> linarith
  exact CradleSmallWrap.cyclic (osc lo hi ok ex)
