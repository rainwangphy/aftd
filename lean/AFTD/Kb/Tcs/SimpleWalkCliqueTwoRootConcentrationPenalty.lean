import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkCliqueTwoPathIndexFormula
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex

/-!
# simple_walk_clique_two_root_concentration_penalty

Topic: graphs   Node: 4454551b1929

Provenance: helper lemma. Directed hitting times and distance layers for OP-2435, arXiv:2611.34295, section 3.

On a clique with two pendant paths at arbitrary roots, moving the first path to the second attachment loses at most ab[4+2(M+a+b)/p] in hitting-time index, with M the total number of edges. Decompose the unordered pairs by their locations and bound the change in each block.
-/

open Finset

private noncomputable def cliqueConcentrationDepth (i : ℕ) : ℚ := ((i+1 : ℕ) : ℚ)

private noncomputable def cliqueConcentrationQ (M : ℚ) (q i : ℕ) : ℚ :=
  cliqueConcentrationDepth i * (M-2*(q : ℚ)+cliqueConcentrationDepth i)

private noncomputable def cliqueConcentrationWithin (M : ℚ) (q : ℕ) : ℚ :=
  M*(∑ j ∈ range q, ∑ i ∈ range j, ((j : ℚ)-(i : ℚ))) +
    ∑ j ∈ range q, ∑ i ∈ range j, |cliqueConcentrationQ M q j-cliqueConcentrationQ M q i|

private theorem cliqueConcentrationPendantRootSum (p : ℕ) (r : Fin p) (a b : ℚ) :
    (∑ x : Fin p, if x=r then a else b) = a+((p : ℚ)-1)*b := by
  have hp : 1 ≤ p := Nat.zero_lt_of_lt r.isLt
  rw [← Finset.sum_erase_add univ (fun x => if x=r then a else b) (mem_univ r)]
  simp only [ite_true, if_pos rfl]
  have he : (∑ x ∈ (univ : Finset (Fin p)).erase r, if x=r then a else b) =
      ∑ _x ∈ (univ : Finset (Fin p)).erase r, b := Finset.sum_congr rfl
    (fun x hx => if_neg (Finset.mem_erase.mp hx).1)
  rw [he]
  simp only [sum_const,card_erase_of_mem (mem_univ r),card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_sub hp,Nat.cast_one]
  ring

private theorem cliqueConcentrationPendant_clique_core_dispersion_bound (p : ℕ) (L : Fin p → ℚ) (hn : ∀ v, 0 ≤ L v) :
    (∑ x, ∑ y, |L x-L y|) ≤ 2*((p : ℚ)-1)*(∑ v, L v) := by
  classical
  let T : ℚ := ∑ v, L v
  have row (x : Fin p) : (∑ y, |L x-L y|) ≤ ((p : ℚ)-1)*L x + (T-L x) := by
    have hp : 1 ≤ p := Nat.zero_lt_of_lt x.isLt
    have he := Finset.sum_erase_add (univ : Finset (Fin p)) L (mem_univ x)
    change (∑ y ∈ univ.erase x, L y)+L x=T at he
    rw [← Finset.sum_erase_add (univ : Finset (Fin p)) (fun y => |L x-L y|) (mem_univ x)]
    simp only [sub_self,abs_zero,add_zero]
    calc
      _ ≤ ∑ y ∈ univ.erase x, (L x+L y) := by
        apply Finset.sum_le_sum
        intro y _
        exact abs_le.mpr ⟨by linarith only [hn x],by linarith only [hn y]⟩
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_erase_of_mem (mem_univ x),Finset.card_univ,
          Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub hp,Nat.cast_one]; linarith only [he]
  have hi := Finset.sum_le_sum (s := univ) (fun x _ => row x)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hi
  dsimp only [T] at hi
  linarith only [hi]

private theorem cliqueConcentrationPendant_clique_single_root_dispersion (p : ℕ) (r : Fin p) (T : ℚ) (ht : 0 ≤ T) :
    let L := fun x : Fin p => if x=r then T else 0
    (∑ x, ∑ y, |L x-L y|) = 2*((p : ℚ)-1)*T := by
  let L := fun x : Fin p => if x=r then T else 0
  have row (x : Fin p) : (∑ y, |L x-L y|) = if x=r then ((p : ℚ)-1)*T else T := by
    by_cases hx : x=r
    · subst x; rw [if_pos rfl]
      have he (y : Fin p) : |L r-L y| = if y=r then 0 else T := by
        by_cases hy : y=r <;> simp [L,hy,abs_of_nonneg ht]
      simp_rw [he]; rw [cliqueConcentrationPendantRootSum]; ring
    · rw [if_neg hx]
      have he (y : Fin p) : |L x-L y| = if y=r then T else 0 := by
        by_cases hy : y=r <;> simp [L,hx,hy,abs_of_nonneg ht]
      simp_rw [he]; rw [cliqueConcentrationPendantRootSum]; ring
  change (∑ x, ∑ y, |L x-L y|) = _
  simp_rw [row]; rw [cliqueConcentrationPendantRootSum]; ring

private theorem cliqueConcentrationPendant_clique_arm_potential_penalty (p : ℕ) (x : Fin p) (L : Fin p → ℚ)
    (T c : ℚ) (hn : ∀ v, 0 ≤ L v) (hs : ∑ v, L v = T) :
    (∑ v : Fin p, |2*(L x-L v)/(p : ℚ)-c|) ≤
      |-c|+((p : ℚ)-1)*|2*T/(p : ℚ)-c|+2*(T-L x) := by
  classical
  let z (v : Fin p) := 2*(L x-L v)/(p : ℚ)
  let z₀ (v : Fin p) := if v=x then (0 : ℚ) else 2*T/(p : ℚ)
  have hp : (0 : ℚ) < p := by exact_mod_cast (Nat.zero_lt_of_lt x.isLt)
  have hlx : L x ≤ T := hs ▸ Finset.single_le_sum (fun v _ => hn v) (mem_univ x)
  have hz (v : Fin p) : z v ≤ z₀ v := by
    by_cases h : v=x
    · subst v; simp [z,z₀]
    · simp only [z,z₀,if_neg h]
      exact div_le_div_of_nonneg_right (by linarith only [hn v,hlx]) hp.le
  have point (v : Fin p) : |z v-c| ≤ |z₀ v-c|+(z₀ v-z v) := by
    have h := abs_sub_le (z v) (z₀ v) c
    rw [abs_of_nonpos (sub_nonpos.mpr (hz v))] at h
    linarith only [h]
  have hsumZ : (∑ v, z v) = (2/(p : ℚ))*((p : ℚ)*L x-T) := by
    simp only [z, div_eq_mul_inv, ←Finset.sum_mul, ←Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hs]; ring
  have hsumZ₀ : (∑ v, z₀ v) = ((p : ℚ)-1)*(2*T/(p : ℚ)) := by
    unfold z₀; rw [cliqueConcentrationPendantRootSum]; ring
  have hsumAbs : (∑ v, |z₀ v-c|) = |-c|+((p : ℚ)-1)*|2*T/(p : ℚ)-c| := by
    have he (v : Fin p) : |z₀ v-c| = if v=x then |-c| else |2*T/(p : ℚ)-c| := by
      by_cases hv : v=x <;> simp [z₀,hv]
    simp_rw [he]; rw [cliqueConcentrationPendantRootSum]
  have hi := Finset.sum_le_sum (s := univ) (fun v _ => point v)
  rw [sum_add_distrib,sum_sub_distrib,hsumZ₀,hsumZ,hsumAbs] at hi
  change (∑ v, |z v-c|) ≤ _
  apply hi.trans
  apply le_of_eq
  field_simp
  ring

private noncomputable def cliqueConcentrationCliqueArmMass {p : ℕ} (a b : ℕ) (r s x : Fin p) : ℚ :=
  (if x=r then (a : ℚ) else 0) + (if x=s then (b : ℚ) else 0)

private noncomputable def cliqueConcentrationCliqueHalfCommute {p : ℕ} (M : ℚ) (x y : Fin p) : ℚ :=
  if x=y then 0 else 2*M/(p : ℚ)

private noncomputable def cliqueConcentrationCliqueArmDip {p : ℕ} (L : Fin p → ℚ) (x y : Fin p) : ℚ :=
  2*(L x-L y)/(p : ℚ)

private noncomputable def cliqueConcentrationCliqueWithinCore {p : ℕ} (M : ℚ) (L : Fin p → ℚ) : ℚ :=
  (∑ x, ∑ y, (cliqueConcentrationCliqueHalfCommute M x y+|cliqueConcentrationCliqueArmDip L x y|))/2

private noncomputable def cliqueConcentrationCliquePathMixed {p : ℕ} (M : ℚ) (L : Fin p → ℚ) (r : Fin p) (q : ℕ) : ℚ :=
  ∑ i : Fin q, ∑ v : Fin p, (cliqueConcentrationCliqueHalfCommute M r v +
    (M*cliqueConcentrationDepth i.val + |cliqueConcentrationCliqueArmDip L r v-cliqueConcentrationQ M q i.val|))

private noncomputable def cliqueConcentrationCliquePathCross {p : ℕ} (M : ℚ) (L : Fin p → ℚ) (r s : Fin p) (a b : ℕ) : ℚ :=
  ∑ i : Fin a, ∑ j : Fin b, (cliqueConcentrationCliqueHalfCommute M r s +
    M*(cliqueConcentrationDepth i.val+cliqueConcentrationDepth j.val) +
    |cliqueConcentrationCliqueArmDip L r s+cliqueConcentrationQ M b j.val-cliqueConcentrationQ M a i.val|)

private noncomputable def cliqueConcentrationCliqueSingleMass {p : ℕ} (T : ℚ) (r x : Fin p) : ℚ := if x=r then T else 0

private theorem cliqueConcentrationCliqueMassSum {p : ℕ} (a b : ℕ) (r s : Fin p) :
    (∑ x, cliqueConcentrationCliqueArmMass a b r s x) = (a : ℚ)+b := by
  simp [cliqueConcentrationCliqueArmMass,Finset.sum_add_distrib]

private theorem cliqueConcentrationCliqueConcentratedMass {p : ℕ} (a b : ℕ) (s : Fin p) :
    cliqueConcentrationCliqueArmMass a b s s = cliqueConcentrationCliqueSingleMass ((a : ℚ)+b) s := by
  funext x; by_cases hx : x=s <;> simp [cliqueConcentrationCliqueArmMass,cliqueConcentrationCliqueSingleMass,hx]

private theorem cliqueConcentrationCliqueWithinComparison {p : ℕ} (M : ℚ) (L : Fin p → ℚ) (r : Fin p)
    (T : ℚ) (hL : ∀ v, 0 ≤ L v) (hs : ∑ v, L v = T) :
    cliqueConcentrationCliqueWithinCore M L ≤ cliqueConcentrationCliqueWithinCore M (cliqueConcentrationCliqueSingleMass T r) := by
  have ht : 0 ≤ T := hs ▸ Finset.sum_nonneg (fun v _ => hL v)
  have h (F : Fin p → ℚ) (x y : Fin p) : |cliqueConcentrationCliqueArmDip F x y| = (2/(p : ℚ))*|F x-F y| := by
    rw [cliqueConcentrationCliqueArmDip, show 2*(F x-F y)/(p : ℚ)=(2/(p : ℚ))*(F x-F y) by ring,abs_mul,
      abs_of_nonneg (show 0 ≤ 2/(p : ℚ) by positivity)]
  unfold cliqueConcentrationCliqueWithinCore
  simp only [h,Finset.sum_add_distrib, ← Finset.mul_sum]
  have hw := cliqueConcentrationPendant_clique_core_dispersion_bound p L hL
  rw [hs] at hw
  have hdisp := hw.trans_eq (cliqueConcentrationPendant_clique_single_root_dispersion p r T ht).symm
  have hmul := mul_le_mul_of_nonneg_left hdisp (show 0 ≤ 2/(p:ℚ) by positivity)
  change _ ≤ (2/(p:ℚ))*∑ x, ∑ y, |cliqueConcentrationCliqueSingleMass T r x-cliqueConcentrationCliqueSingleMass T r y| at hmul
  linarith only [hmul]

private noncomputable def cliqueConcentrationCliqueArmReferenceRow (p : ℕ) (M T d Q : ℚ) : ℚ :=
  ((p : ℚ)-1)*(2*M/(p : ℚ)) + ((p : ℚ)*(M*d) +
    (|-Q|+((p : ℚ)-1)*|2*T/(p : ℚ)-Q|))

private theorem cliqueConcentrationCliqueRowBaseSum {p : ℕ} (M : ℚ) (r : Fin p) :
    (∑ v, cliqueConcentrationCliqueHalfCommute M r v) = ((p : ℚ)-1)*(2*M/(p : ℚ)) := by
  have h (v : Fin p) : cliqueConcentrationCliqueHalfCommute M r v = if v=r then 0 else 2*M/(p : ℚ) := by
    unfold cliqueConcentrationCliqueHalfCommute; by_cases h : r=v <;> simp [h,Ne.symm,eq_comm]
  simp_rw [h]; rw [cliqueConcentrationPendantRootSum]; ring

private theorem cliqueConcentrationCliqueMixedComparison {p : ℕ} (M : ℚ) (L : Fin p → ℚ) (r : Fin p)
    (q : ℕ) (T : ℚ) (hL : ∀ v, 0 ≤ L v) (hs : ∑ v, L v = T) :
    cliqueConcentrationCliquePathMixed M L r q ≤
      (∑ i : Fin q, cliqueConcentrationCliqueArmReferenceRow p M T (cliqueConcentrationDepth i.val) (cliqueConcentrationQ M q i.val)) +
        (q : ℚ)*(2*(T-L r)) := by
  have hrow (i : Fin q) :
      (∑ v, (cliqueConcentrationCliqueHalfCommute M r v +
        (M*cliqueConcentrationDepth i.val + |cliqueConcentrationCliqueArmDip L r v-cliqueConcentrationQ M q i.val|))) ≤
      cliqueConcentrationCliqueArmReferenceRow p M T (cliqueConcentrationDepth i.val) (cliqueConcentrationQ M q i.val) + 2*(T-L r) := by
    simp only [Finset.sum_add_distrib,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      cliqueConcentrationCliqueRowBaseSum,cliqueConcentrationCliqueArmReferenceRow]
    have hz := cliqueConcentrationPendant_clique_arm_potential_penalty p r L T (cliqueConcentrationQ M q i.val) hL hs
    dsimp only [cliqueConcentrationCliqueArmDip]
    linarith only [hz]
  have hi := Finset.sum_le_sum (s := univ) (fun i _ => hrow i)
  unfold cliqueConcentrationCliquePathMixed
  rw [Finset.sum_add_distrib,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hi
  exact hi

private theorem cliqueConcentrationCliqueMixedConcentrated {p : ℕ} (M T : ℚ) (r : Fin p) (q : ℕ) :
    cliqueConcentrationCliquePathMixed M (cliqueConcentrationCliqueSingleMass T r) r q =
      ∑ i : Fin q, cliqueConcentrationCliqueArmReferenceRow p M T (cliqueConcentrationDepth i.val) (cliqueConcentrationQ M q i.val) := by
  unfold cliqueConcentrationCliquePathMixed
  apply Finset.sum_congr rfl
  intro i _
  have hz (v : Fin p) : |cliqueConcentrationCliqueArmDip (cliqueConcentrationCliqueSingleMass T r) r v-cliqueConcentrationQ M q i.val| =
      if v=r then |-cliqueConcentrationQ M q i.val| else |2*T/(p : ℚ)-cliqueConcentrationQ M q i.val| := by
    by_cases hv : v=r <;> simp [cliqueConcentrationCliqueArmDip,cliqueConcentrationCliqueSingleMass,hv]
  simp only [Finset.sum_add_distrib,cliqueConcentrationCliqueRowBaseSum,Finset.sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,hz,cliqueConcentrationPendantRootSum,cliqueConcentrationCliqueArmReferenceRow]

private theorem cliqueConcentrationCliqueCrossComparison {p : ℕ} (M T : ℚ) (L : Fin p → ℚ) (r s : Fin p)
    (a b : ℕ) (hm : 0 ≤ M) (hL : ∀ v, 0 ≤ L v) (hs : ∑ v, L v = T) :
    cliqueConcentrationCliquePathCross M L r s a b ≤ cliqueConcentrationCliquePathCross M (cliqueConcentrationCliqueSingleMass T s) s s a b +
      (a : ℚ)*(b : ℚ)*(2*(M+T)/(p : ℚ)) := by
  have hp : 0 < (p : ℚ) := by exact_mod_cast (Nat.zero_lt_of_lt r.isLt)
  have hle (v : Fin p) : L v ≤ T := hs ▸ Finset.single_le_sum (fun w _ => hL w) (mem_univ v)
  have hcomm : cliqueConcentrationCliqueHalfCommute M r s ≤ 2*M/(p : ℚ) := by
    unfold cliqueConcentrationCliqueHalfCommute; split_ifs <;> first | exact le_rfl | positivity
  have hdiff : |L r-L s| ≤ T := abs_le.mpr ⟨by linarith only [hle s,hL r],by linarith only [hle r,hL s]⟩
  have hd : |cliqueConcentrationCliqueArmDip L r s| ≤ 2*T/(p : ℚ) := by
    rw [cliqueConcentrationCliqueArmDip,abs_div,abs_mul,abs_of_pos hp,abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 2)]
    gcongr
  let base := fun (i : Fin a) (j : Fin b) => M*(cliqueConcentrationDepth i.val+cliqueConcentrationDepth j.val) +
    |cliqueConcentrationQ M b j.val - cliqueConcentrationQ M a i.val|
  have zero : cliqueConcentrationCliquePathCross M (cliqueConcentrationCliqueSingleMass T s) s s a b = ∑ i, ∑ j, base i j := by
    simp [cliqueConcentrationCliquePathCross,cliqueConcentrationCliqueHalfCommute,cliqueConcentrationCliqueArmDip,base]
  have row (i : Fin a) (j : Fin b) :
      cliqueConcentrationCliqueHalfCommute M r s + M*(cliqueConcentrationDepth i.val+cliqueConcentrationDepth j.val) +
        |cliqueConcentrationCliqueArmDip L r s+cliqueConcentrationQ M b j.val-cliqueConcentrationQ M a i.val| ≤
      base i j + 2*(M+T)/(p : ℚ) := by
    have h := abs_add_le (cliqueConcentrationCliqueArmDip L r s) (cliqueConcentrationQ M b j.val-cliqueConcentrationQ M a i.val)
    rw [← add_sub_assoc] at h
    dsimp only [base]
    rw [mul_add (2:ℚ) M T,add_div]
    linarith only [h,hd,hcomm]
  have hh := Finset.sum_le_sum (s := univ) (fun i _ =>
    Finset.sum_le_sum (s := univ) (fun j _ => row i j))
  rw [zero]
  unfold cliqueConcentrationCliquePathCross
  simp only [Finset.sum_add_distrib,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh ⊢
  linarith only [hh]

theorem simple_walk_clique_two_root_concentration_penalty
    (a b p : ℕ) (r s : Fin p) (ha : 0<a) (hb : 0<b) :
    let G := (⊤ : SimpleGraph (Fin p))
    let M : ℚ := (G.edgeFinset.card+(a+b) : ℕ)
    let atRoot := fun x : Fin p => tree_attach_pendant_path a (tree_attach_pendant_path b G s) (.inr x)
    simple_walk_hitting_time_index (atRoot r) ≤ simple_walk_hitting_time_index (atRoot s) +
      (a : ℚ)*(b : ℚ)*(4+2*(M+(a : ℚ)+b)/(p : ℚ)) := by
  let G := (⊤ : SimpleGraph (Fin p))
  let M : ℚ := (G.edgeFinset.card+(a+b) : ℕ)
  let T : ℚ := (a : ℚ)+b
  let L := cliqueConcentrationCliqueArmMass a b r s
  let U := fun x : Fin p => tree_attach_pendant_path a (tree_attach_pendant_path b G s) (.inr x)
  change simple_walk_hitting_time_index (U r) ≤ simple_walk_hitting_time_index (U s) + _
  by_cases eq : r=s
  · subst r; apply le_add_of_nonneg_right; positivity
  have hn (v) : 0 ≤ L v := by
    dsimp [L,cliqueConcentrationCliqueArmMass]; split_ifs <;> positivity
  have hsum : ∑ v, L v = T := cliqueConcentrationCliqueMassSum a b r s
  have hr : L r = a := by simp [L,cliqueConcentrationCliqueArmMass,eq]
  have hs : L s = b := by simp [L,cliqueConcentrationCliqueArmMass,Ne.symm eq]
  have hc := cliqueConcentrationCliqueWithinComparison M L s T hn hsum
  have h₁ := cliqueConcentrationCliqueMixedComparison M L r a T hn hsum
  have h₂ := cliqueConcentrationCliqueMixedComparison M L s b T hn hsum
  have hx := cliqueConcentrationCliqueCrossComparison M T L r s a b (by dsimp [M]; positivity) hn hsum
  rw [hr] at h₁; rw [hs] at h₂
  have g1 := simple_walk_clique_two_path_index_formula a b p r s ha hb
  have g2 := simple_walk_clique_two_path_index_formula a b p s s ha hb
  change simple_walk_hitting_time_index (U r) = cliqueConcentrationWithin M a+cliqueConcentrationWithin M b+cliqueConcentrationCliqueWithinCore M L+
    cliqueConcentrationCliquePathMixed M L r a + cliqueConcentrationCliquePathMixed M L s b + cliqueConcentrationCliquePathCross M L r s a b at g1
  change simple_walk_hitting_time_index (U s) = cliqueConcentrationWithin M a+cliqueConcentrationWithin M b+
    cliqueConcentrationCliqueWithinCore M (cliqueConcentrationCliqueArmMass a b s s)+cliqueConcentrationCliquePathMixed M (cliqueConcentrationCliqueArmMass a b s s) s a+
    cliqueConcentrationCliquePathMixed M (cliqueConcentrationCliqueArmMass a b s s) s b+cliqueConcentrationCliquePathCross M (cliqueConcentrationCliqueArmMass a b s s) s s a b at g2
  rw [cliqueConcentrationCliqueConcentratedMass,cliqueConcentrationCliqueMixedConcentrated,cliqueConcentrationCliqueMixedConcentrated] at g2
  change simple_walk_hitting_time_index (U r) ≤ simple_walk_hitting_time_index (U s) +
    (a : ℚ)*(b : ℚ)*(4+2*(M+(a : ℚ)+b)/(p : ℚ))
  dsimp only [T] at h₁ h₂ hc hx
  rw [← add_assoc M] at hx
  ring_nf at h₁ h₂ hx ⊢
  linarith only [g1,g2,h₁,h₂,hc,hx]
