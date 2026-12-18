import AFTD.Prelude
import AFTD.Kb.Tcs.QubitFourObservablesSeparateHollowSupports
import AFTD.Kb.Tcs.QubitDiagonalLocalMinimumTwoBlocks
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C

/-!
# qubit_orthogonal_family_from_two_classes

Topic: quantum   Node: 7cd2f34faeb6

Provenance: helper lemma. OP-3544. IN-2261, testing the proposed local escape implication for the row-dispersion approach to the critical scalar compression problem motivated by arXiv:2612.14414 equation (3). Experiments 67017, 67019, 67023, 67024 and 67026.

Take two classes of 65536 coordinates each. Suppose the symmetric blocks A and B, the off-block matrices V and two full support weights u and v satisfy the stated trace and orthogonality conditions. Appending the four normalized support tests and the common signed matchings from any collection of disjoint perfect matchings gives trace-orthogonal matrices with squared Frobenius norm 131072.
-/

namespace QMask
open Matrix Complex Finset QWindow QCarry
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {J S : Type} [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]
local notation "Sq" => Matrix J J ℂ
structure Links (S J : Type) where
  run : S → J → J
  flip : ∀ s i, run s (run s i) = i
  move : ∀ s i, run s i ≠ i
  sep : ∀ i, Function.Injective fun s => run s i

lemma getLinks (h : Fintype.card J=65536) :
    ∃ (s : Finset (Fin 16 → ZMod 2)), s.card = 65530 ∧ Nonempty (Links (↥s) J) := by
  let H := Fin 16 → ZMod 2
  have he : Fintype.card J = Fintype.card H := by
    rw [h,Fintype.card_fun,ZMod.card,Fintype.card_fin]; decide
  let e := Fintype.equivOfCardEq he
  have hc : 65530 ≤ (univ.erase (0:H)).card := by
    rw [card_erase_of_mem (mem_univ _),card_univ,← he,h]; decide
  obtain ⟨s,hs,hc'⟩ := exists_subset_card_eq hc
  refine ⟨s,hc',⟨fun a i => e.symm (e i + a.val), ?_, ?_, ?_⟩⟩
  · intro a i
    have hz : a.val + a.val = 0 := by
      funext j; exact (by decide : ∀ x : ZMod 2, x+x=0) (a.val j)
    simp [add_assoc,hz]
  · intro a i hi
    have u := congrArg e hi
    have z := (mem_erase.mp (hs a.property)).1
    simp [z] at u
  · intro i a b h'
    apply Subtype.ext
    exact add_left_cancel (e.symm.injective h')

variable (L : Links S J)
def sign (i j : J) : ℂ := if Fintype.equivFin J i < Fintype.equivFin J j then I else -I
def matchM (s : S) : Sq :=
  Matrix.of fun i j => if L.run s i = j then sign i j else 0
lemma sign_flip {i j : J} (h : i≠j) : sign j i = -sign i j := by
  rcases lt_or_gt_of_ne ((Fintype.equivFin J).injective.ne h) with l | l
  · simp [sign,l,not_lt.mpr l.le]
  · simp [sign,l,not_lt.mpr l.le]
lemma fixed (s : S) (i : J) : matchM L s i i = 0 := by simp [matchM,L.move]
lemma symm (s : S) (i j : J) : L.run s i = j ↔ L.run s j = i := by
  constructor <;> rintro rfl <;> exact L.flip _ _
lemma skew (s : S) (i j : J) : matchM L s j i = -matchM L s i j := by
  by_cases h : L.run s i=j
  · have n : i ≠ j := h ▸ (L.move s i).symm
    simp only [matchM,of_apply,if_pos h,if_pos ((symm L s i j).mp h),sign_flip n]
  · simp [matchM,h,mt (symm L s i j).mpr h]
lemma mh (s : S) : (matchM L s)ᴴ = matchM L s := by
  ext i j
  rw [conjTranspose_apply,skew L s i j]
  simp only [matchM,of_apply,sign]; split_ifs <;> simp
lemma orth {H : Sq} (hs : ∀ i j, H j i = H i j) (s : S) :
    (matchM L s * H).trace = 0 := by
  have a : (matchM L s * H).trace = -(matchM L s * H).trace := by
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply,← sum_neg_distrib]
    conv_lhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [skew L s i j,hs j i,neg_mul]
  linear_combination (norm := ring) a / 2

lemma mm (s t : S) : (matchM L s * matchM L t).trace =
    if s=t then (Fintype.card J:ℂ) else 0 := by
  have d (i : J) : (matchM L s * matchM L t) i i = if s=t then 1 else 0 := by
    rw [← mh L t]
    simp only [Matrix.mul_apply,conjTranspose_apply,matchM,of_apply,ite_mul,zero_mul,
      Fintype.sum_ite_eq]
    by_cases h : s=t
    · subst t; unfold sign; split_ifs <;> simp_all
    · simp [h,(L.sep i).ne (Ne.symm h)]
  simp only [Matrix.trace,diag_apply,d]
  by_cases h : s=t <;> simp [h]

lemma row (i j k : J) :
    (∑ t, conj (matchM L t i j) * matchM L t i k) =
      if j=k ∧ (∃ t, L.run t i = j) then (1:ℂ) else 0 := by
  by_cases e : ∃ t, L.run t i = j
  · obtain ⟨t,rfl⟩ := e
    rw [sum_eq_single_of_mem t (mem_univ _)]
    · by_cases h : L.run t i=k
      · subst k
        simp only [matchM,of_apply,if_pos rfl,sign]; split_ifs <;> simp_all
      · simp [matchM,h]
    · intro u _ hu
      have z : L.run u i ≠ L.run t i := fun h => hu (L.sep i h)
      simp [matchM,z]
  · push Not at e
    simp [matchM,e]

lemma gap (i : J) :
    ∑ j, ∑ k, normSq ((if j=k then 1 else 0) -
      ((if i=j ∧ i=k then 1 else 0) + ∑ t, conj (matchM L t i j) * matchM L t i k)) =
    (Fintype.card J:ℝ) - 1 - Fintype.card S := by
  let hit := univ.image (fun t => L.run t i)
  have hit_iff (j) : j ∈ hit ↔ ∃ t, L.run t i=j := by simp [hit]
  have piece (j k : J) :
      normSq ((if j=k then 1 else 0) - ((if i=j ∧ i=k then 1 else 0) +
        ∑ t, conj (matchM L t i j) * matchM L t i k)) =
        if j=k then 1 - (if i=j then 1 else 0) - (if j ∈ hit then 1 else 0) else 0 := by
    simp only [row,hit_iff]
    by_cases h : j=k
    · subst k
      by_cases e : i=j
      · subst j; simp [L.move]
      · by_cases u : ∃ t, L.run t i = j <;> simp [e,u]
    · have z : ¬(i=j ∧ i=k) := fun ⟨e,d⟩ => h (e.symm.trans d)
      simp [h,z]
  simp_rw [piece]
  simp only [sum_ite_irrel, Fintype.sum_ite_eq, sum_sub_distrib]
  have ch : hit.card = Fintype.card S :=
    (card_image_of_injective _ (L.sep i)).trans card_univ
  simp [sum_boole,ch]
end
end QMask

namespace QGuard
open Matrix Complex Finset QWindow QCarry QMask
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 330000
set_option backward.isDefEq.respectTransparency false
variable {J S : Type} [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]
local notation "Sq" => Matrix J J ℂ
local notation "Big" => Matrix (J ⊕ J) (J ⊕ J) ℂ

lemma btrace (A B C D : Sq) : (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace,Fintype.sum_sum_type]
lemma tt (A B C D : Sq) :
    (twin A B * twin C D).trace = (A*C).trace + (B*D).trace := by
  simp [twin,fromBlocks_multiply,btrace]
lemma tb (A B V : Sq) : (twin A B * bridge V).trace = 0 := by
  simp [twin,bridge,fromBlocks_multiply,btrace]
lemma bt (A B V : Sq) : (bridge V * twin A B).trace = 0 := by
  rw [trace_mul_comm,tb]
lemma bb (A B : Sq) :
    (bridge A * bridge B).trace = (A*Bᴴ).trace + (Aᴴ*B).trace := by
  simp [bridge,fromBlocks_multiply,btrace]
lemma bij (A B : Sq) :
    (bridge A * bridge B).trace =
    ∑ i, ∑ j, (A i j * conj (B i j) + conj (A i j) * B i j) := by
  rw [bb,trace_mul_comm Aᴴ]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
    sum_add_distrib]
  simp [mul_comm]
lemma rightB (A B : Sq) (h : (A * Bᴴ).trace = 0) :
    (bridge A * bridge B).trace = 0 ∧ (bridge A * bridge (I • B)).trace = 0 := by
  have q := congrArg (starRingEnd ℂ) h
  rw [← Complex.star_def,← Matrix.trace_conjTranspose,conjTranspose_mul,
    conjTranspose_conjTranspose,trace_mul_comm,star_zero] at q
  simp [bb,h,q,Matrix.mul_smul]
lemma go (u v : J → ℝ) (i j : Fin 4) (h : i≠j) :
    (guard u v i * guard u v j).trace=0 := by
  have z (A : Sq) : (bridge A * bridge (I • A)).trace = 0 := by
    rw [bb,conjTranspose_smul,Matrix.mul_smul,Matrix.mul_smul,
      trace_smul,trace_smul,trace_mul_comm Aᴴ,Complex.star_def,Complex.conj_I]
    simp
  have w (A : Sq) : (bridge (I • A) * bridge A).trace = 0 := by rw [trace_mul_comm,z]
  have enum (x : Fin 4) : x=0 ∨ x=1 ∨ x=2 ∨ x=3 := by fin_cases x <;> simp
  rcases enum i with rfl|rfl|rfl|rfl <;> rcases enum j with rfl|rfl|rfl|rfl <;>
    first | exact (h rfl).elim | simp only [guard, Matrix.cons_val, tb, bt, z, w, tt, Matrix.mul_zero, Matrix.zero_mul, trace_zero, add_zero]

lemma gt (u v : J → ℝ) (A B : Sq)
    (h : (A * bar u).trace=0) (k : (B * bar v).trace=0) (i : Fin 4) :
    (twin A B * guard u v i).trace = 0 := by
  fin_cases i
  · change (twin A B * twin (bar u) 0).trace=0; simp [tt,h]
  · change (twin A B * twin 0 (bar v)).trace=0; simp [tt,k]
  · exact tb _ _ _
  · exact tb _ _ _
lemma gb (u v : J → ℝ) (A : Sq) (h : (A * (out u v)ᴴ).trace = 0) (i : Fin 4) :
    (bridge A * guard u v i).trace = 0 := by
  fin_cases i
  · exact bt _ _ _
  · exact bt _ _ _
  · exact (rightB _ _ h).1
  · exact (rightB _ _ h).2


end
end QGuard

namespace QGuard
open Matrix Complex Finset QWindow QCarry QMask
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 330000
set_option backward.isDefEq.respectTransparency false
variable {J S : Type} [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]
local notation "Sq" => Matrix J J ℂ
local notation "Big" => Matrix (J ⊕ J) (J ⊕ J) ℂ

def scale {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (131072 / (M * M).trace.re)
def units (u v : J → ℝ) (k : Fin 4) : Big :=
  (scale (guard u v k):ℂ) • guard u v k

lemma pos {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) (h : Mᴴ=M) (hn : M≠0) :
    0 < scale M ∧ ((scale M:ℂ) • M * ((scale M:ℂ) • M)).trace = 131072 := by
  let d := ∑ i, ∑ j, normSq (M i j)
  have q : (M*M).trace = (d:ℂ) := by
    rw [show M*M=M*Mᴴ by rw [h]]
    simp [Matrix.trace, Matrix.mul_apply,d,Complex.mul_conj]
  have ex : ∃ i j, M i j ≠ 0 := by
    by_contra! e; exact hn (Matrix.ext e)
  obtain ⟨i,j,hij⟩ := ex
  have hp : 0 < d :=
    sum_pos' (fun k _ => sum_nonneg fun l _ => normSq_nonneg _)
      ⟨i,mem_univ _,sum_pos' (fun l _ => normSq_nonneg _) ⟨j,mem_univ _,normSq_pos.mpr hij⟩⟩
  have e : scale M ^2 * d = 131072 := by
    unfold scale
    rw [q,ofReal_re,Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hp.ne']
  constructor
  · unfold scale; rw [q,ofReal_re]; positivity
  · rw [Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,q,smul_eq_mul,smul_eq_mul,
      ← mul_assoc,← sq]
    exact_mod_cast e

lemma unitNorm (u v : J → ℝ) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i≠0)
    (ij : ∃ i j : J, i≠j) (k l : Fin 4) :
    (units u v k * units u v l).trace = if k=l then 131072 else 0 := by
  by_cases h : k=l
  · subst l; rw [if_pos rfl]
    exact (pos _ (gh u v k) (gn u v hu hv ij k)).2
  · simp [units,h,Matrix.mul_smul,Matrix.smul_mul,go u v k l h]

def masks (L : Links S J) (t : S) : Big := twin (matchM L t) (matchM L t)


end
end QGuard

namespace QGuard
open Matrix Complex Finset QWindow QCarry QMask
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 330000
set_option backward.isDefEq.respectTransparency false
variable {J S : Type} [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]
local notation "Sq" => Matrix J J ℂ
local notation "Big" => Matrix (J ⊕ J) (J ⊕ J) ℂ

lemma totals (A B : Sq) (V : J → Sq) (L : Links S J) (u v : J → ℝ)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i≠0) (hj : Fintype.card J=65536)
    (sa : ∀ i j, A j i=A i j) (sb : ∀ i j, B j i=B i j)
    (la : (A * bar u).trace=0) (lb : (B * bar v).trace=0)
    (lc : ∀ i, (V i * (out u v)ᴴ).trace = 0)
    (ls : (A*A).trace + (B*B).trace = 131072)
    (lv : ∀ i j, (bridge (V i) * bridge (V j)).trace=if i=j then 131072 else 0) :
    let F := team A B V (Sum.elim (units u v) (masks L))
    ∀ i j, (F i * F j).trace = if i=j then 131072 else 0 := by
  intro F
  have ij : ∃ i j : J, i≠j := by
    haveI := Fintype.one_lt_card_iff_nontrivial.mp (show 1<Fintype.card J by omega)
    exact exists_pair_ne J
  have d (i) : (twin A B * units u v i).trace = 0 := by
    simp [units,Matrix.mul_smul,gt u v A B la lb]
  have c (i j) : (bridge (V i) * units u v j).trace = 0 := by
    simp [units,Matrix.mul_smul,gb u v _ (lc i)]
  have m (s) : (masks L s * twin A B).trace=0 := by
    simp [masks,tt,orth L sa,orth L sb]
  have e (s j) : (masks L s * units u v j).trace=0 := by
    simp [masks,units,Matrix.mul_smul,gt u v _ _ (orth L (barS u) s) (orth L (barS v) s)]
  have p (s t) : (masks L s * masks L t).trace = if s=t then 131072 else 0 := by
    by_cases h : s=t <;> norm_num [masks,tt,mm,h,hj]
  have q (s i) : (masks L s * bridge (V i)).trace=0 := tb _ _ _
  have dual (H K : Big) (r : (H*K).trace=0) : (K*H).trace=0 := (trace_mul_comm K H).trans r
  rintro (⟨⟩|i|i|i) (⟨⟩|j|j|j) <;>
    simp only [F,team,Sum.elim_inl,Sum.elim_inr,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,
      ite_true,ite_false,if_true,if_false,lv,p,unitNorm u v hu hv ij,d,m,c,e,q,tb,bt,
      dual _ _ (d _),dual _ _ (m _),dual _ _ (c _ _),dual _ _ (e _ _),dual _ _ (q _ _),
      tt,ls]
end
end QGuard

theorem qubit_orthogonal_family_from_two_classes {J S : Type} [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]
    (A B : Matrix J J ℂ) (V : J → Matrix J J ℂ) (L : QMask.Links S J) (u v : J → ℝ)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i≠0) (hj : Fintype.card J=65536)
    (sa : ∀ i j, A j i=A i j) (sb : ∀ i j, B j i=B i j)
    (la : (A * QGuard.bar u).trace=0) (lb : (B * QGuard.bar v).trace=0)
    (lc : ∀ i, (V i * (QGuard.out u v).conjTranspose).trace = 0)
    (ls : (A*A).trace + (B*B).trace = 131072)
    (lv : ∀ i j, (QWindow.bridge (V i) * QWindow.bridge (V j)).trace=if i=j then 131072 else 0) :
    let F := QWindow.team A B V (Sum.elim (QGuard.units u v) (QGuard.masks L))
    ∀ i j, (F i * F j).trace = if i=j then 131072 else 0 := by exact QGuard.totals A B V L u v hu hv hj sa sb la lb lc ls lv
