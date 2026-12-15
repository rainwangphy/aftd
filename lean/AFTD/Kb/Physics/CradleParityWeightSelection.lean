import AFTD.Prelude
import AFTD.Kb.Physics.CradlePairedProductLinearization
import AFTD.Kb.Physics.CradleBalancedPoleRounding
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.F

/-!
# cradle_parity_weight_selection

Topic: classical_mechanics   Node: 3f41c8bbf797

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

Let P,S,J be subsets of indices 0 to n with J contained in P. Take G≥3200, C>0, natural L with L+1≤G, offsets p, and a strictly increasing nonnegative real list u. Within S and within J require separation by G, as well as between P and S. Consecutive members of S have u gaps at most 10⁸ G. Take a sequence of rows A indexed by sites 0 to n. On J the squared norm at row zero is ≤C² and squared distances of rows i≤l<2ᴸ are ≤C²(l−i)/2ᴸ. Each row i<2ᴸ has sum of absolute values at most C(L+1) on J and C on P minus J. There exists v equal to u outside S, equal to p plus even integers on S, with each |vᵢ−uᵢ|≤4. Define hⱼ=2(∏_{i∈S}|uⱼ²−uᵢ²|/|uⱼ²−vᵢ²|−1) for j in P and zero otherwise. Then |hⱼ|≤96/G for all j and |∑ⱼAᵢⱼhⱼ|≤3·10⁷C/G for every i<2ᴸ.
-/

namespace CradleSelect
open CradleCuts CradleScale Finset
noncomputable section
set_option maxHeartbeats 2400000
variable {n m d L : ℕ} {P S J : Finset (Fin (n+1))}
  {u v : Vec n} {C G : ℝ}

def adjust (P S : Finset (Fin (n+1))) (u v : Vec n) (j) :=
  if j ∈ P then 2*((∏ i ∈ S, |u j^2-u i^2|/|u j^2-v i^2|)-1) else 0

structure Control (A : ℕ → Vec n) (P J : Finset (Fin (n+1))) (C : ℝ) (L : ℕ) : Prop where
  start : ∑ j ∈ J, (A 0 j)^2 ≤ C^2
  inc : ∀ i l : ℕ, i ≤ l → l < 2^L →
    ∑ j ∈ J, (A l j-A i j)^2 ≤ C^2*(((l:ℝ)-i)/2^L)
  total : ∀ i, i < 2^L → ∑ j ∈ J, |A i j| ≤ C*((L:ℝ)+1)
  rest : ∀ i, i < 2^L → ∑ j ∈ P \ J, |A i j| ≤ C

theorem enum {S : Finset (Fin (n+1))} (f : Fin (n+1) → ℝ) (h : S.card=m) :
    ∑ i, f (S.orderEmbOfFin h i) = ∑ i ∈ S, f i := by
  exact (sum_image (f:=f) (S.orderEmbOfFin h).injective.injOn (s:=univ)).symm.trans
    (congrArg (fun U => ∑ i ∈ U, f i) (image_orderEmbOfFin_univ S h))

theorem adj (p : Vec n) (A : ℕ → Vec n)
    (ctrl : Control A P J C L) (sub : J ⊆ P)
    (pg : 3200 ≤ G) (pc : 0 < C) (lg : (L:ℝ)+1 ≤ G)
    (positive : ∀ i, 0 ≤ u i) (mono : StrictMono u)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G ≤ |u i-u j|)
    (dist : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → G ≤ |u i-u j|)
    (far : ∀ i ∈ P, ∀ j ∈ S, G ≤ |u i-u j|)
    (consec : ∀ i ∈ S, ∀ j ∈ S, i < j → (∀ l ∈ S, i < l → j ≤ l) →
      u j-u i ≤ 10^8*G) (sz : S.card=m+1) :
    ∃ v : Vec n, (∀ i ∉ S, v i=u i) ∧ (∀ i ∈ S, ∃ r : ℤ, v i=p i+2*(r:ℝ)) ∧
      (∀ i, |v i-u i| ≤ 4) ∧ (∀ i, |adjust P S u v i| ≤ 96/G) ∧
      ∀ i, i < 2^L → |∑ j, A i j*adjust P S u v j| ≤ 3*10^7*C/G := by
  classical
  let Y := S.orderEmbOfFin sz
  let X := J.orderEmbOfFin rfl
  let y := fun i => u (Y i)
  let x := fun j => u (X j)
  have py (i) := positive (Y i)
  have px (j) := positive (X j)
  have hy : Monotone y := (mono.comp Y.strictMono).monotone
  have t : 0 < G := by linarith
  have ys (i) : Y i ∈ S := orderEmbOfFin_mem S sz _
  have xj (j) : X j ∈ J := orderEmbOfFin_mem J rfl _
  have dy (i j) (ne : i ≠ j) : G ≤ |y i-y j| := sep _ (ys i) _ (ys j) (Y.injective.ne ne)
  have dx (i j) (ne : i ≠ j) : G ≤ |x i-x j| := dist _ (xj i) _ (xj j) (X.injective.ne ne)
  have gap (i : Fin m) : y i.succ-y i.castSucc ≤ 10^8*G := by
    apply consec _ (ys _) _ (ys _) (Y.strictMono Fin.castSucc_lt_succ)
    intro l hl a
    obtain ⟨j,rfl⟩ : l ∈ Set.range Y := by rw [show Set.range Y=↑S from range_orderEmbOfFin S sz];exact hl
    apply Y.monotone
    have q : i.castSucc < j := (Y.lt_iff_lt).mp a
    exact q
  let F := fun i j => A i (X j)
  have base : ∑ k, (F 0 k)^2 ≤ C^2 := by
    rw [show (∑ k, (F 0 k)^2) = ∑ j ∈ J, (A 0 j)^2 from enum (fun j => (A 0 j)^2) rfl]
    exact ctrl.start
  have diff (i l : ℕ) (il : i≤l) (hl : l<2^L) :
      ∑ k, (F l k-F i k)^2 ≤ C^2*(((l:ℝ)-i)/2^L) := by
    exact (enum (fun j => (A l j-A i j)^2) (S:=J) rfl).trans_le (ctrl.inc i l il hl)
  obtain ⟨b,coset,cs,wave⟩ := cradle_balanced_pole_rounding x y (fun i => p (Y i)) t pc px py dx
    (fun j i => far _ (sub (xj j)) _ (ys i)) hy gap F base diff
  let v := fun i => if h : i ∈ S then b ((S.orderIsoOfFin sz).symm ⟨i,h⟩) else u i
  have vb (i) : v (Y i)=b i := by
    have h : (⟨Y i,ys i⟩ : S) = S.orderIsoOfFin sz i := rfl
    unfold v;rw [dif_pos (ys i),h,OrderIso.symm_apply_apply]
  have sur (i) (hi : i ∈ S) : ∃ l, Y l=i := by
    change i ∈ Set.range Y
    rw [show Set.range Y=↑S from range_orderEmbOfFin S sz]
    exact hi
  have stop (i) (hi : i ∉ S) : v i = u i := dif_neg hi
  let D := fun j => ∑ i, (b i-y i)*(1/(u j-y i)+1/(-u j-y i))
  have local_est (j) (hj : j ∈ P) :
      |adjust P S u v j| ≤ 96/G ∧ |adjust P S u v j-2*D j| ≤ 10000/G^2 := by
    have h := cradle_paired_product_linearization (x:=u j) pg (positive j) py hy dy
      (fun i => far j hj _ (ys i)) cs
    dsimp only at h
    have e : (∏ i ∈ S, |u j^2-u i^2|/|u j^2-v i^2|) =
        ∏ i, |u j^2-y i^2|/|u j^2-b i^2| := by
      rw [←image_orderEmbOfFin_univ S sz,prod_image (S.orderEmbOfFin sz).injective.injOn]
      exact prod_congr rfl fun i _ => by rw [show S.orderEmbOfFin sz i=Y i from rfl,vb]
    unfold adjust
    rw [if_pos hj,e,←mul_sub,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    unfold D
    constructor <;> linarith only [h.1,h.2,show 96/G=2*(48/G) by ring,
      show 10000/G^2=2*(5000/G^2) by ring]
  have bound (i) : |adjust P S u v i| ≤ 96/G := by
    by_cases h : i ∈ P
    · exact (local_est i h).1
    unfold adjust;rw [if_neg h,abs_zero];positivity
  refine ⟨v,stop,?_,?_,bound,?_⟩
  · intro i hi
    obtain ⟨j,rfl⟩ := sur i hi
    rw [vb]
    exact coset j
  · intro i
    by_cases h : i ∈ S
    · obtain ⟨j,rfl⟩ := sur i h
      rw [vb];exact CradleBalance.short cs j
    rw [stop i h];norm_num
  intro i hi
  have w : |∑ j ∈ J, A i j*D j| ≤ 10^7*C/G := by
    rw [←enum _ (S:=J) rfl]
    exact wave i hi
  have error : |∑ j ∈ J, A i j*(adjust P S u v j-2*D j)| ≤ 10000*C/G := by
    calc
      _ ≤ ∑ j ∈ J, |A i j*(adjust P S u v j-2*D j)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ J, |A i j| *(10000/G^2) := by
        refine sum_le_sum fun j hj => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (local_est _ (sub hj)).2 (abs_nonneg _)
      _ ≤ _ := by
        rw [←sum_mul]
        have h := (ctrl.total i hi).trans (mul_le_mul_of_nonneg_left lg pc.le)
        refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 10000/G^2)).trans_eq ?_
        field_simp
  have rest : |∑ j ∈ P \ J, A i j*adjust P S u v j| ≤ 96*C/G := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j ∈ P \ J, |A i j| *(96/G) := by
        refine sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (bound _) (abs_nonneg _)
      _ ≤ _ := by
        rw [←sum_mul]
        refine (mul_le_mul_of_nonneg_right (ctrl.rest i hi) (by positivity : 0 ≤ 96/G)).trans_eq ?_
        ring
  have eq : (∑ j, A i j*adjust P S u v j) =
      (∑ j ∈ P \ J, A i j*adjust P S u v j) +
      ((∑ j ∈ J, A i j*(adjust P S u v j-2*D j)) + 2*(∑ j ∈ J, A i j*D j)) := by
    rw [mul_sum,←sum_add_distrib]
    have h : (∑ j, A i j*adjust P S u v j) = ∑ j ∈ P, A i j*adjust P S u v j := by
      symm
      exact sum_subset (subset_univ _) fun j _ hj => by simp [adjust,hj]
    rw [h,←sum_sdiff sub]
    congr 1
    exact sum_congr rfl fun j _ => by ring
  rw [eq,abs_le]
  rw [abs_le] at w error rest
  have h : 96*C/G+10000*C/G+2*(10^7*C/G) ≤ 3*10^7*C/G := by
    rw [←mul_div_assoc,←add_div,←add_div]
    exact div_le_div_of_nonneg_right (by linarith only [pc]) t.le
  constructor <;> linarith only [w.1,w.2,error.1,error.2,rest.1,rest.2,h]

theorem choose (p : Vec n) (A : ℕ → Vec n)
    (ctrl : Control A P J C L) (sub : J ⊆ P)
    (pg : 3200 ≤ G) (pc : 0 < C) (lg : (L:ℝ)+1 ≤ G)
    (positive : ∀ i, 0 ≤ u i) (mono : StrictMono u)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G ≤ |u i-u j|)
    (dist : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → G ≤ |u i-u j|)
    (far : ∀ i ∈ P, ∀ j ∈ S, G ≤ |u i-u j|)
    (consec : ∀ i ∈ S, ∀ j ∈ S, i < j → (∀ l ∈ S, i < l → j ≤ l) →
      u j-u i ≤ 10^8*G) :
    ∃ v : Vec n, (∀ i ∉ S, v i=u i) ∧ (∀ i ∈ S, ∃ r : ℤ, v i=p i+2*(r:ℝ)) ∧
      (∀ i, |v i-u i| ≤ 4) ∧ (∀ i, |adjust P S u v i| ≤ 96/G) ∧
      ∀ i, i < 2^L → |∑ j, A i j*adjust P S u v j| ≤ 3*10^7*C/G := by
  rcases S.eq_empty_or_nonempty with h|h
  · have t : 0 < G := by linarith
    have hz (i) : adjust P S u u i=0 := by simp [adjust,h]
    exact ⟨u,fun _ _ => rfl,by simp [h],by simp,by simp only [hz,abs_zero];intro;positivity,
      by simp only [hz,mul_zero,sum_const_zero,abs_zero];intros;positivity⟩
  have hc : 0 < S.card := card_pos.mpr h
  exact adj p A ctrl sub pg pc lg positive mono sep dist far consec (m:=S.card-1) (by omega)

end
end CradleSelect

open Finset

theorem cradle_parity_weight_selection {n L : ℕ} {P S J : Finset (Fin (n+1))}
    {C G : ℝ} {u : Fin (n+1) → ℝ}
    (p : Fin (n+1) → ℝ) (A : ℕ → Fin (n+1) → ℝ)
    (start : ∑ j ∈ J, (A 0 j)^2 ≤ C^2)
    (inc : ∀ i l : ℕ, i ≤ l → l < 2^L →
      ∑ j ∈ J, (A l j-A i j)^2 ≤ C^2*(((l:ℝ)-i)/2^L))
    (total : ∀ i, i < 2^L → ∑ j ∈ J, |A i j| ≤ C*((L:ℝ)+1))
    (rest : ∀ i, i < 2^L → ∑ j ∈ P \ J, |A i j| ≤ C)
    (sub : J ⊆ P) (pg : 3200 ≤ G) (pc : 0 < C) (lg : (L:ℝ)+1 ≤ G)
    (positive : ∀ i, 0 ≤ u i) (mono : StrictMono u)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G ≤ |u i-u j|)
    (dist : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → G ≤ |u i-u j|)
    (far : ∀ i ∈ P, ∀ j ∈ S, G ≤ |u i-u j|)
    (consec : ∀ i ∈ S, ∀ j ∈ S, i < j → (∀ l ∈ S, i < l → j ≤ l) →
      u j-u i ≤ 10^8*G) :
    ∃ v : Fin (n+1) → ℝ, (∀ i ∉ S, v i=u i) ∧ (∀ i ∈ S, ∃ r : ℤ, v i=p i+2*(r:ℝ)) ∧
      (∀ i, |v i-u i| ≤ 4) ∧
      let h := fun j => if j ∈ P then 2*((∏ i ∈ S, |u j^2-u i^2|/|u j^2-v i^2|)-1) else 0
      (∀ i, |h i| ≤ 96/G) ∧ ∀ i, i < 2^L → |∑ j, A i j*h j| ≤ 3*10^7*C/G := by
  exact CradleSelect.choose p A ⟨start,inc,total,rest⟩ sub pg pc lg positive mono
    sep dist far consec
