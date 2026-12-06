import AFTD.Prelude
import AFTD.Kb.Tcs.CycleWithPendantPaths
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.SimpleWalkPendantAllCoreLoadFormula
import AFTD.Kb.Tcs.SimpleWalkTwoPendantCoreSuperposition
import AFTD.Kb.Tcs.CyclePendantPathsDirectedHitKernel
import AFTD.Kb.Tcs.WeightedTranslatesAbsoluteDeviationBound
import AFTD.Kb.Tcs.FiniteSymmetricSumSumType
import AFTD.Kb.Tcs.CycleResistanceTriangleAndDiscreteRadius
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.SimpleWalkArbitraryTwoPathIndexBlocks
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.Potential
import AFTD.Kb.Tcs.C

/-!
# cycle_pendant_paths_relocation_cost

Topic: graphs   Node: 353ba6b1fc3b

Provenance: helper lemma. AFTD fixed-order unicyclic hitting-time-index question OP-3056, following the all-pairs index in arXiv:2611.34295, Section 3.

Relocating arbitrarily many cycle arms to a common root costs at most (3g+T)S+A, where S is the unordered length-weighted resistance sum and A is the unordered length-weighted dispersion of the loaded cycle potential at the roots.
-/

open Finset
namespace CycleMany
noncomputable def weight {g k : ℕ} (L : Fin k → ℕ) (r : Fin k → Fin g) (x y : V g k L) : ℚ :=
  (edges g L:ℚ)*resistance L r x y+|potential L r y-potential L r x|

theorem res_symm {g k : ℕ} (hg : 0<g) (L : Fin k → ℕ) (r : Fin k → Fin g) (x y : V g k L) :
    resistance L r x y=resistance L r y x := by
  rcases x with ⟨i,d⟩|v <;> rcases y with ⟨j,e⟩|w <;> simp only [resistance]
  · by_cases h : i=j
    · simp only [h,if_true,abs_sub_comm]
    · simp only [if_neg h,if_neg (Ne.symm h)]
      rw [CycleMetric.symm g hg (root L r (.inl ⟨i,d⟩))];ring
  all_goals rw [CycleMetric.symm g hg];ring

theorem weight_symm {g k : ℕ} (hg : 0<g) (L : Fin k → ℕ) (r : Fin k → Fin g) (x y : V g k L) :
    weight L r x y=weight L r y x := by
  unfold weight
  rw [res_symm hg L r x y,abs_sub_comm]

theorem weightIndex {g k : ℕ} (hg : 3≤g) (L : Fin k → ℕ) (r : Fin k → Fin g) :
    simple_walk_hitting_time_index (cycle_with_pendant_paths g k L r)=
      (∑ x,∑ y,weight L r x y)/2 := by
  have hit := (all g hg k L r).2.2
  unfold simple_walk_hitting_time_index
  congr 1
  apply sum_congr rfl;intro x _
  apply sum_congr rfl;intro y _
  unfold weight
  apply SplitArmBlocks.Max
  · linarith only [hit x y]
  · rw [res_symm (by omega) L r x y]
    linarith only [hit y x]

noncomputable def coreBlock {g k : ℕ} (L : Fin k → ℕ) (r : Fin k → Fin g) :=
  ∑ v : Fin g,∑ w : Fin g,weight L r (.inr v) (.inr w)

noncomputable def armBlock {g k : ℕ} (L : Fin k → ℕ) (r : Fin k → Fin g) :=
  ∑ i : Fin k, ∑ d : Fin (L i), ∑ j : Fin k,∑ e : Fin (L j),weight L r (.inl ⟨i,d⟩) (.inl ⟨j,e⟩)

noncomputable def rowsBlock {g k : ℕ} (L : Fin k → ℕ) (r : Fin k → Fin g) :=
  ∑ i : Fin k, ∑ d : Fin (L i),∑ v : Fin g,weight L r (.inl ⟨i,d⟩) (.inr v)

theorem blockIndex {g k : ℕ} (hg : 3≤g) (L : Fin k → ℕ) (r : Fin k → Fin g) :
    simple_walk_hitting_time_index (cycle_with_pendant_paths g k L r)=
      armBlock L r/2+coreBlock L r/2+rowsBlock L r := by
  rw [weightIndex hg]
  have e := finite_symmetric_sum_sum_type (weight L r) (weight_symm (by omega) L r)
  dsimp only [armBlock,coreBlock,rowsBlock]
  simpa only [Fintype.sum_sigma] using e

theorem transR {g : ℕ} (hg : 0<g) (o s v : Fin g) : CycleMetric.R g (v+(o-s)) o=CycleMetric.R g v s := by
  letI : NeZero g := ⟨hg.ne'⟩
  unfold CycleMetric.R;rw [show v+(o-s)-o=v-s by abel]

theorem rowShift {g : ℕ} (hg : 0<g) (s o : Fin g) (f : ℚ → ℚ) :
    (∑ v : Fin g,f (CycleMetric.R g v s))=∑ v : Fin g,f (CycleMetric.R g v o) := by
  letI : NeZero g := ⟨hg.ne'⟩
  have e := Equiv.sum_comp (Equiv.addRight (o-s)) (fun v : Fin g => f (CycleMetric.R g v o))
  simpa only [Equiv.coe_addRight,transR hg] using e

theorem pairShift {g : ℕ} (hg : 0<g) (s o : Fin g) (f : ℚ → ℚ) :
    (∑ xy : Fin g × Fin g,f (CycleMetric.R g xy.2 s-CycleMetric.R g xy.1 s))=
      ∑ xy : Fin g × Fin g,f (CycleMetric.R g xy.2 o-CycleMetric.R g xy.1 o) := by
  letI : NeZero g := ⟨hg.ne'⟩
  let e := Equiv.addRight (o-s)
  have h := Equiv.sum_comp (e.prodCongr e)
      (fun xy : Fin g × Fin g => f (CycleMetric.R g xy.2 o-CycleMetric.R g xy.1 o))
  simpa only [Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,e,Equiv.coe_addRight,transR hg] using h

def mass {k : ℕ} (L : Fin k → ℕ) : ℚ := ∑ i,(L i:ℚ)

theorem sameP {g k : ℕ} (L : Fin k → ℕ) (o v : Fin g) : P L (fun _ => o) v=mass L*CycleMetric.R g v o := by
  unfold P mass; rw [sum_mul]

theorem core_bound {g k : ℕ} (hg : 0<g) (L : Fin k → ℕ) (r : Fin k → Fin g) (o : Fin g) (hm : 0 < mass L) :
    coreBlock L r ≤ coreBlock L (fun _ => o) := by
  let f (j : Fin k) (xy : Fin g×Fin g) := CycleMetric.R g xy.2 (r j)-CycleMetric.R g xy.1 (r j)
  let b (xy : Fin g×Fin g) := CycleMetric.R g xy.2 o-CycleMetric.R g xy.1 o
  have e := weighted_translates_absolute_deviation_bound (fun i => (L i:ℚ)) f b (mass L) 0 0
    (fun _ => Nat.cast_nonneg _) rfl hm (le_refl _) (fun i => pairShift hg (r i) o (fun v => |mass L*v-0|))
  simp only [sub_zero,mul_zero,add_zero,f,b,mul_sub,sum_sub_distrib,Fintype.sum_prod_type] at e
  dsimp only [coreBlock,weight,resistance,root,depth,potential,localTerm]
  simp only [add_zero,zero_add,sameP,sum_add_distrib]
  dsimp only [P];linarith only [e]
end CycleMany

open Finset
namespace CycleMany

theorem row_bound {g k : ℕ} (hg : 0<g) (L : Fin k → ℕ) (r : Fin k → Fin g) (o : Fin g)
    (hm : 0 < mass L) (i : Fin k) (d : Fin (L i)) :
    (∑ v : Fin g,weight L r (.inl ⟨i,d⟩) (.inr v)) ≤
    (∑ v : Fin g,weight L (fun _ => o) (.inl ⟨i,d⟩) (.inr v))+(g:ℚ)*P L r (r i) := by
  let q := localTerm (g:=g) L (edges g L) (.inl ⟨i,d⟩)
  let dep := depth (g:=g) L (.inl ⟨i,d⟩)
  let e := (edges g L:ℚ)
  have hc : 0≤P L r (r i) := sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (CycleMetric.radius g hg _ _).1
  have h := weighted_translates_absolute_deviation_bound (fun i => (L i:ℚ)) (fun j v => CycleMetric.R g v (r j))
    (fun v => CycleMetric.R g v o) (mass L) q (P L r (r i)) (fun _ => Nat.cast_nonneg _) rfl hm hc
    (fun j => rowShift hg (r j) o (fun t => |mass L*t-q|))
  change (∑ v, |P L r v-P L r (r i)-q|) ≤ (∑ v,|mass L*CycleMetric.R g v o-q|)+_ at h
  rw [Fintype.card_fin] at h
  have f (s : Fin k → Fin g) (v : Fin g) :
      weight L s (.inl ⟨i,d⟩) (.inr v)=e*(dep+CycleMetric.R g v (s i))+|P L s v-P L s (s i)-q| := by
    change e*(dep+0+CycleMetric.R g (s i) v)+|P L s v+0-(P L s (s i)+q)|=_
    rw [CycleMetric.symm g hg (s i) v,sub_add_eq_sub_sub];simp only [add_zero]
  simp only [f,sameP,diagR hg,mul_zero,sub_zero,sum_add_distrib]
  rw [rowShift hg (r i) o (fun t => e*(dep+t))]
  linarith only [h]

theorem rows_bound {g k : ℕ} (hg : 0<g) (L : Fin k → ℕ) (r : Fin k → Fin g) (o : Fin g)
    (hm : 0 < mass L) : rowsBlock L r ≤ rowsBlock L (fun _ => o)+(g:ℚ)*∑ i,(L i:ℚ)*P L r (r i) := by
  have h := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun d _ => row_bound hg L r o hm i d))
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  unfold rowsBlock; rw [mul_sum]; refine h.trans_eq ?_
  congr 1
  apply sum_congr rfl;intro i _;ring

theorem pair_bound {g k : ℕ} (hg : 0<g) (L : Fin k → ℕ) (r : Fin k → Fin g) (o : Fin g)
    (i j : Fin k) (d : Fin (L i)) (e : Fin (L j)) :
    weight L r (.inl ⟨i,d⟩) (.inl ⟨j,e⟩) ≤ weight L (fun _ => o) (.inl ⟨i,d⟩) (.inl ⟨j,e⟩)+
      ((edges g L:ℚ)*CycleMetric.R g (r i) (r j)+|P L r (r i)-P L r (r j)|) := by
  let f := localTerm (g:=g) L (edges g L)
  let u : V g k L := .inl ⟨i,d⟩
  let v : V g k L := .inl ⟨j,e⟩
  have absStep : |P L r (r j)+f v-(P L r (r i)+f u)| ≤ |f v-f u|+|P L r (r i)-P L r (r j)| := by
    rw [abs_sub_comm (P L r (r i)) (P L r (r j))]
    convert abs_add_le (f v-f u) (P L r (r j)-P L r (r i)) using 1
    congr 1;ring
  have e' : resistance L r u v ≤ resistance L (fun _ => o) u v+CycleMetric.R g (r i) (r j) := by
    by_cases h : i=j
    · subst j;simp [resistance,u,v,diagR hg]
    · simp [resistance,u,v,h,root,diagR hg]
  have prod := mul_le_mul_of_nonneg_left e' (Nat.cast_nonneg (α:=ℚ) (edges g L))
  rw [mul_add] at prod
  change (edges g L:ℚ)*resistance L r u v+|P L r (r j)+f v-(P L r (r i)+f u)| ≤
    (edges g L:ℚ)*resistance L (fun _ => o) u v+|P L (fun _ => o) o+f v-(P L (fun _ => o) o+f u)|+_
  simp only [sameP,diagR hg,mul_zero,zero_add]
  linarith only [prod,absStep]

theorem arms_bound {g k : ℕ} (hg : 0<g) (L : Fin k → ℕ) (r : Fin k → Fin g) (o : Fin g) :
    armBlock L r ≤ armBlock L (fun _ => o)+∑ i,∑ j,(L i:ℚ)*L j*
      ((edges g L:ℚ)*CycleMetric.R g (r i) (r j)+|P L r (r i)-P L r (r j)|) := by
  let c (i j : Fin k) := (edges g L:ℚ)*CycleMetric.R g (r i) (r j)+|P L r (r i)-P L r (r j)|
  have one (i j) (d : Fin (L i)) (e : Fin (L j)) :
      weight L r (.inl ⟨i,d⟩) (.inl ⟨j,e⟩)≤weight L (fun _ => o) (.inl ⟨i,d⟩) (.inl ⟨j,e⟩)+c i j := pair_bound hg L r o i j d e
  have h := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun d _ =>
    sum_le_sum (s:=univ) (fun j _ => sum_le_sum (s:=univ) (fun e _ => one i j d e))))
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  unfold armBlock;refine h.trans_eq ?_
  congr 1;apply sum_congr rfl;intro i _;rw [mul_sum];apply sum_congr rfl;intro j _;ring

end CycleMany

open Finset
namespace CycleMany

theorem zero_weight {g k : ℕ} (hg : 3≤g) (L : Fin k → ℕ) (r : Fin k → Fin g) (o : Fin g)
    (hm : mass L=0) :
    simple_walk_hitting_time_index (cycle_with_pendant_paths g k L r)=
    simple_walk_hitting_time_index (cycle_with_pendant_paths g k L (fun _ => o)) := by
  have hL (i : Fin k) : L i=0 := by
    have h := single_le_sum (s:=univ) (f:=fun i => (L i:ℚ)) (fun j _ => Nat.cast_nonneg _) (mem_univ i)
    change (L i:ℚ) ≤ mass L at h
    rw [hm] at h;exact_mod_cast Nat.eq_zero_of_le_zero (by exact_mod_cast h : L i≤0)
  have wo (x y : V g k L) : weight L r x y=weight L (fun _ => o) x y := by
    rcases x with ⟨i,d⟩|v
    · have hd := d.isLt;have hi := hL i;omega
    rcases y with ⟨j,e⟩|w
    · have he := e.isLt;have hj := hL j;omega
    simp [weight,resistance,potential,root,depth,localTerm,P,hL]
  rw [weightIndex hg,weightIndex hg];simp_rw [wo]

theorem relocation {g k : ℕ} (hg : 3≤g) (L : Fin k → ℕ) (r : Fin k → Fin g) (o : Fin g) :
    let S := ∑ i,∑ j,(L i:ℚ)*L j*CycleMetric.R g (r i) (r j)
    let A := ∑ i,∑ j,(L i:ℚ)*L j*|P L r (r i)-P L r (r j)|
    simple_walk_hitting_time_index (cycle_with_pendant_paths g k L r) ≤
      simple_walk_hitting_time_index (cycle_with_pendant_paths g k L (fun _ => o))+
        (3*(g:ℚ)+mass L)*(S/2)+A/2 := by
  let S := ∑ i,∑ j,(L i:ℚ)*L j*CycleMetric.R g (r i) (r j)
  let A := ∑ i,∑ j,(L i:ℚ)*L j*|P L r (r i)-P L r (r j)|
  have hM : 0 ≤ mass L := sum_nonneg fun j _ => Nat.cast_nonneg _
  have hS : 0≤S := sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (CycleMetric.radius g (by omega) _ _).1
  have hA : 0≤A := sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (abs_nonneg _)
  change _ ≤ _+(3*(g:ℚ)+mass L)*(S/2)+A/2
  rcases hM.eq_or_lt with hm|hm
  · rw [zero_weight hg L r o hm.symm]
    have hterm : 0 ≤ (3*(g:ℚ)+mass L)*(S/2) := by positivity
    linarith only [hterm,hA]
  have sumP : (∑ i,(L i:ℚ)*P L r (r i))=S := by
    unfold P S;simp_rw [mul_sum];simp only [mul_assoc]
  have split : (∑ i,∑ j,(L i:ℚ)*L j*((edges g L:ℚ)*CycleMetric.R g (r i) (r j)+|P L r (r i)-P L r (r j)|)) =
      (edges g L:ℚ)*S+A := by
    dsimp only [S,A];simp_rw [mul_add,sum_add_distrib];congr 1
    rw [mul_sum];apply sum_congr rfl;intro i _;rw [mul_sum];apply sum_congr rfl;intro j _;ring
  have he : (edges g L:ℚ)=(g:ℚ)+mass L := by simp [edges,mass,Nat.cast_sum]
  have ha := arms_bound (by omega) L r o
  have hc := core_bound (by omega) L r o hm
  have hr := rows_bound (by omega) L r o hm
  rw [split,he] at ha
  rw [sumP] at hr
  rw [blockIndex hg,blockIndex hg];linarith only [ha,hc,hr]

end CycleMany

open Finset

open Finset in
theorem cycle_pendant_paths_relocation_cost (g k : ℕ) (hg : 3≤g)
    (L : Fin k → ℕ) (r : Fin k → Fin g) (o : Fin g) :
    let T : ℚ := ∑ i,(L i : ℚ)
    let R := fun i j : Fin k =>
      let d : ℚ := (r i-r j).val
      d*((g:ℚ)-d)/g
    let P := fun i => ∑ j,(L j:ℚ)*R i j
    let S := (∑ i, ∑ j, (L i:ℚ)*L j*R i j)/2
    let A := (∑ i, ∑ j, (L i:ℚ)*L j*|P i-P j|)/2
    simple_walk_hitting_time_index (cycle_with_pendant_paths g k L r) ≤
      simple_walk_hitting_time_index (cycle_with_pendant_paths g k L (fun _ => o))+
        (3*(g:ℚ)+T)*S+A := by
  exact CycleMany.relocation hg L r o
