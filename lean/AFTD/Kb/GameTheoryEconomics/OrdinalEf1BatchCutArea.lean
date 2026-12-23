import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ordinal_ef1_batch_cut_area

Topic: fair_division   Node: 7da7c883ece4

Provenance: helper lemma. OP-4259, IN-2621. Auxiliary finite inequalities for the cut model in experiments 75010 and 75256, motivated by the owner-change metric of arXiv:2612.18859. The hypotheses on the charges are conditional.

On a finite ordered set, let h=g+1. Each choice of 2h distinct endpoints costs at most R in endpoint charges b plus mass a strictly inside the alternating intervals. Suppose one interval of mass at most ε contains 2h charges at least P. On bins S with mass at most ε and charges in [0,P], four times (2h−1) times the sum of a times b is at most (R+3ε)².
-/

open Finset
set_option maxHeartbeats 2000000

namespace BatchCutArea

variable {ι : Type} [LinearOrder ι]

-- Integrate a bound on the mass above each height by peeling off the lowest level.
private lemma layers (a : ι → ℝ)
    (S : Finset ι) (b : ι → ℝ) (P D : ℝ) (hp : 0 ≤ P) (hd : 2*P ≤ D)
    (between : ∀ i ∈ S, 0 ≤ b i ∧ b i ≤ P)
    (test : ∀ T ⊆ S, T.Nonempty → ∀ t : ℝ, 0 ≤ t → (∀ i ∈ T, t ≤ b i) →
      (∑ i ∈ T, a i) + 2*t ≤ D) :
    (∑ i ∈ S, a i*b i) ≤ P*(D-P) := by
  classical
  induction S using Finset.strongInductionOn generalizing b P D with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|ne
    · rw [e,sum_empty]
      exact mul_nonneg hp (by linarith)
    obtain ⟨i,hi,minimal⟩ := exists_min_image S b ne
    obtain ⟨lo,up⟩ := between i hi
    have mass := test S (by rfl) ne (b i) lo minimal
    have smaller := ih (S.erase i) (erase_ssubset hi) (fun j => b j-b i)
      (P-b i) (D-2*b i) (by linarith) (by linarith)
      (fun j hj => ⟨sub_nonneg.mpr (minimal j (mem_of_mem_erase hj)),
        sub_le_sub (between j (mem_of_mem_erase hj)).2 le_rfl⟩)
    have step : (∑ j ∈ S.erase i, a j*(b j-b i)) ≤ (P-b i)*(D-2*b i-(P-b i)) := by
      apply smaller
      intro T hT nt t ht bt
      have l := test T (hT.trans (erase_subset _ _)) nt (t+b i) (add_nonneg ht lo)
        (fun j hj => (le_sub_iff_add_le.mp (bt j hj)))
      linarith only [l]
    have eq : (∑ j ∈ S.erase i, a j*(b j-b i)) =
        (∑ j ∈ S, a j*b j) - (∑ j ∈ S, a j)*b i := by
      have e := sum_erase_add S (fun j => a j * (b j-b i)) hi
      simp only [sub_self,mul_zero,add_zero] at e
      rw [e]
      simp only [mul_sub,sum_sub_distrib,←sum_mul]
    rw [eq] at step
    linarith only [step,mul_le_mul_of_nonneg_right mass lo,sq_nonneg (b i)]

private lemma endpoints (g : ℕ) (b : ι → ℝ) (K : Finset ι) (P : ℝ)
    (size : K.card = 2*g+2) (high : ∀ i ∈ K, P ≤ b i)
    (x y : ι) (xy : x<y) (t : ℝ) (tx : t ≤ b x) (ty : t ≤ b y) :
    ∃ H ⊆ K, H.card = 2*g ∧ x ∉ H ∧ y ∉ H ∧
      2*t+2*(g:ℝ)*P ≤ ∑ i ∈ insert x (insert y H), b i := by
  have remove (s : Finset ι) (i : ι) : s.card ≤ (s.erase i).card + 1 := by
    by_cases h : i ∈ s
    · rw [card_erase_of_mem h]; omega
    rw [erase_eq_of_notMem h]; omega
  have enough : 2*g ≤ ((K.erase x).erase y).card := by
    have hx := remove K x
    have hy := remove (K.erase x) y
    omega
  obtain ⟨H,sub,c⟩ := exists_subset_card_eq enough
  have h : H ⊆ K := sub.trans ((erase_subset _ _).trans (erase_subset _ _))
  have nx : x ∉ H := fun e => (mem_erase.mp (mem_of_mem_erase (sub e))).1 rfl
  have ny : y ∉ H := fun e => (mem_erase.mp (sub e)).1 rfl
  refine ⟨H,h,c,nx,ny,?_⟩
  have l := sum_le_sum (s:=H) (f:=fun _ => P) (g:=b) (fun i hi => high i (h hi))
  rw [sum_const,nsmul_eq_mul,c] at l
  push_cast at l
  rw [sum_insert (by simp [xy.ne,nx]),sum_insert ny]
  linarith

variable [LocallyFiniteOrder ι]

private lemma core {g : ℕ} {x y l r : ι} {H : Finset ι} (inside : H ⊆ Icc l r)
    (c : H.card = 2*g) (xout : x ∉ H) (i : ι) (hi : i ∉ Icc l r) (left : x < i) (right : i < y) :
    let E := insert x (insert y H)
    i ∉ E ∧ (E.filter (fun j => j < i)).card % 2 = 1 := by
  have ni : i ∉ H := fun h => hi (inside h)
  intro E
  refine ⟨by simp [E,left.ne',right.ne,ni],?_⟩
  simp only [E,filter_insert,if_pos left,if_neg (not_lt.mpr right.le)]
  by_cases u : i < l
  · have emp : H.filter (fun j => j < i) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro j hj
      have w := mem_filter.mp hj
      exact (not_lt.mpr (mem_Icc.mp (inside w.1)).1) (w.2.trans u)
    simp [emp]
  · have ir : r < i := lt_of_not_ge fun e => hi (mem_Icc.mpr ⟨le_of_not_gt u,e⟩)
    have full : H.filter (fun j => j < i) = H :=
      filter_true_of_mem fun j hj => lt_of_le_of_lt (mem_Icc.mp (inside hj)).2 ir
    rw [full,card_insert_of_notMem xout,c]
    omega

private lemma discard {T : Finset ι} {x y l r : ι} (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (U : Finset ι) (cover : ∀ i ∈ T, i≠x → i≠y → i ∉ Icc l r → i ∈ U) :
    (∑ i ∈ T, a i) ≤ (∑ i ∈ U, a i) + (∑ i ∈ Icc l r, a i) + a x + a y := by
  classical
  have sub : T ⊆ ((U ∪ Icc l r) ∪ {x}) ∪ {y} := by
    intro i hi
    simp only [mem_union,mem_singleton]
    by_cases tx : i=x
    · exact Or.inl (Or.inr tx)
    by_cases ty : i=y
    · exact Or.inr ty
    by_cases h : i ∈ Icc l r
    · exact Or.inl (Or.inl (Or.inr h))
    exact Or.inl (Or.inl (Or.inl (cover _ hi tx ty h)))
  have uni (A B : Finset ι) : (∑ i ∈ A ∪ B, a i) ≤ (∑ i ∈ A, a i)+(∑ i ∈ B, a i) := by
    have h := sum_union_inter (s₁:=A) (s₂:=B) (f:=a)
    exact le_trans (le_add_of_nonneg_right (sum_nonneg (s:=A ∩ B) fun i _ => ha i)) (le_of_eq h)
  refine (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => ha i)).trans ?_
  have h₁ := uni U (Icc l r)
  have h₂ := uni (U ∪ Icc l r) {x}
  have h₃ := uni ((U ∪ Icc l r) ∪ {x}) {y}
  rw [sum_singleton] at h₂ h₃
  linarith only [h₁,h₂,h₃]

end BatchCutArea
open BatchCutArea

theorem ordinal_ef1_batch_cut_area {ι : Type} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrder ι]
    (g : ℕ) (a b : ι → ℝ) (R P ε : ℝ) (l r : ι) (K S : Finset ι)
    (ha : ∀ i, 0 ≤ a i) (hp : 0 ≤ P) (he : 0 ≤ ε)
    (inside : K ⊆ Finset.Icc l r) (cost : (∑ i ∈ Finset.Icc l r, a i) ≤ ε)
    (size : K.card = 2*g+2) (high : ∀ i ∈ K, P ≤ b i)
    (keep : ∀ i ∈ S, a i ≤ ε ∧ 0 ≤ b i ∧ b i ≤ P)
    (batch : ∀ E : Finset ι, E.card = 2*g+2 →
      (∑ i ∈ E, b i) + (∑ i ∈ Finset.univ.filter
        (fun i => i ∉ E ∧ (E.filter (fun j => j < i)).card % 2 = 1), a i) ≤ R) :
    4*(2*(g:ℝ)+1)*(∑ i ∈ S, a i*b i) ≤ (R+3*ε)^2 := by
  let D := R+3*ε-2*(g:ℝ)*P
  let mid := fun E : Finset ι =>
    Finset.univ.filter (fun i => i ∉ E ∧ (E.filter (fun j => j < i)).card % 2 = 1)
  have peak : 2*P+ε ≤ D := by
    have l := K.card_nsmul_le_sum b P high
    rw [size,nsmul_eq_mul] at l
    push_cast at l
    have z : 0 ≤ ∑ i ∈ mid K, a i := sum_nonneg fun i _ => ha i
    have h : (∑ i ∈ K, b i) + (∑ i ∈ mid K, a i) ≤ R := batch K size
    dsimp [D]
    linarith only [z,l,h,he]
  have pk : 2*P ≤ D := by linarith only [peak,he]
  have lev (T : Finset ι) (sub : T ⊆ S) (nt : T.Nonempty) (t : ℝ) (_ : 0 ≤ t)
      (ht : ∀ i ∈ T, t ≤ b i) : (∑ i ∈ T, a i) + 2*t ≤ D := by
    obtain ⟨x,hx,lo⟩ := exists_min_image T id nt
    obtain ⟨y,hy,up⟩ := exists_max_image T id nt
    simp only [id_eq] at lo up
    obtain ⟨ax,_,bx⟩ := keep x (sub hx)
    have ay := (keep y (sub hy)).1
    rcases (lo y hy).eq_or_lt with xy|xy
    · have sing : T={x} := eq_singleton_iff_unique_mem.mpr
        ⟨hx,fun i hi => le_antisymm ((up i hi).trans_eq xy.symm) (lo i hi)⟩
      rw [sing,sum_singleton]
      linarith only [peak,ht x hx,bx,ax]
    obtain ⟨H,hK,c,nx,ny,paid⟩ := endpoints g b K P size high x y xy t (ht x hx) (ht y hy)
    let E := insert x (insert y H)
    have card : E.card = 2*g+2 := by simp [E,xy.ne,nx,ny,c]
    have charge : (∑ i ∈ E, b i) + (∑ i ∈ mid E, a i) ≤ R := batch E card
    have cover (i : ι) (hi : i ∈ T) (xi : i≠x) (yi : i≠y) (out : i ∉ Icc l r) :
        i ∈ mid E := by
      exact mem_filter.mpr ⟨mem_univ _,BatchCutArea.core (hK.trans inside) c nx i out
        ((lo i hi).lt_of_ne (Ne.symm xi)) ((up i hi).lt_of_ne yi)⟩
    have mass := BatchCutArea.discard a ha (mid E) cover
    change 2*t+2*(g:ℝ)*P ≤ ∑ i ∈ E, b i at paid
    dsimp [D]
    linarith only [mass,paid,charge,cost,ax,ay]
  have area := layers a S b P D hp pk (fun i hi => (keep i hi).2) lev
  have h := mul_le_mul_of_nonneg_left area (by positivity : 0 ≤ 4*(2*(g:ℝ)+1))
  dsimp [D] at h
  linarith only [h,sq_nonneg (R+3*ε-2*(2*(g:ℝ)+1)*P)]
