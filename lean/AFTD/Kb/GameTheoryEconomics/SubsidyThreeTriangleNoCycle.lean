import AFTD.Prelude

/-!
# subsidy_three_triangle_no_cycle

Topic: fair_division   Node: dccddf803435

Provenance: helper lemma. OP-4525, IN-2862. Cut grid proof for three monotone valuations.

Take three real three by three valuation matrices in sequence. Each step moves a single good from bundle j+1 to j for a different j in {0,1}, meaning each receiving entry rises and each giving entry falls by between zero and one, with other columns fixed. There cannot be three different duplicate labels, one per state, each used twice in an assignment earning more than every permutation at that state by strictly more than one.
-/

namespace SubsidyTriangle

theorem outside : ∀ i j : Fin 3, ∃ a : Fin 3, a ≠ i ∧ a ≠ j := by decide

theorem uniqueOutside : ∀ x y a b : Fin 3,
    x ≠ y → a ≠ x → a ≠ y → b ≠ x → b ≠ y → a = b := by decide

theorem splitDup (d : Fin 3 → Fin 3) (k : Fin 3)
    (hd : (Finset.univ.filter fun i => d i = k).card = 2) :
    ∃ e m : Fin 3, d e ≠ k ∧ (∀ i, i ≠ e → d i = k) ∧ m ≠ k ∧ m ≠ d e := by
  obtain ⟨x,y,hxy,h⟩ := Finset.card_eq_two.mp hd
  have hmem (i : Fin 3) : d i = k ↔ i = x ∨ i = y := by
    simpa using (show i ∈ Finset.univ.filter (fun j => d j = k) ↔
      i ∈ ({x,y} : Finset (Fin 3)) by rw [h])
  obtain ⟨e,hx,hy⟩ := outside x y
  obtain ⟨m,hk,he⟩ := outside k (d e)
  refine ⟨e,m,fun g => (hmem e).mp g |>.elim hx hy,?_,hk,he⟩
  intro i hi
  rw [hmem]
  by_contra! hno
  exact hi (uniqueOutside x y i e hxy hno.1 hno.2 hx hy)

theorem improve {v : Fin 3 → Fin 3 → ℝ} {d : Fin 3 → Fin 3} {e m k : Fin 3}
    (he : d e ≠ k) (hd : ∀ i, i ≠ e → d i = k) (hm : m ≠ k) (hne : m ≠ d e)
    (hw : ∀ π : Equiv.Perm (Fin 3), (∑ i, v i (π i)) + 1 < ∑ i, v i (d i))
    (a : Fin 3) (ha : a ≠ e) : 1 < v a k - v a m := by
  let p (i : Fin 3) := if i = a then m else d i
  have notM (i : Fin 3) : m ≠ d i := by
    by_cases h : i = e
    · exact h.symm ▸ hne
    rw [hd i h]
    exact hm
  have hp : Function.Injective p := by
    intro i j h
    dsimp only [p] at h
    split_ifs at h with hi hj hj
    · exact hi.trans hj.symm
    · exact (notM j h).elim
    · exact (notM i h.symm).elim
    · by_cases ie : i = e
      · by_contra ij
        exact he (ie ▸ h.trans (hd j (fun je => ij (ie.trans je.symm))))
      by_cases je : j = e
      · exact (he (je ▸ h.symm.trans (hd i ie))).elim
      exact uniqueOutside a e i j ha hi ie hj je
  let π : Equiv.Perm (Fin 3) := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp)
  have eq : (∑ i, v i (d i)) - (∑ i, v i (π i)) = v a k - v a m := by
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single a]
    · change v a (d a) - v a (p a) = _
      simp [p,hd a ha]
    · intro i _ hi
      change v i (d i) - v i (p i) = 0
      simp [p,hi]
    · simp
  rw [← eq]
  linarith only [hw π]

theorem span {v : Fin 3 → ℝ} {l r : Fin 2} (hlr : l ≠ r) (j : Fin 3)
    (hL : (if j = l.succ then (-1:ℝ) else 0) ≤ v 1 - v 0 ∧
      v 1 - v 0 ≤ (if j = l.castSucc then (1:ℝ) else 0))
    (hR : (if j = r.succ then (-1:ℝ) else 0) ≤ v 2 - v 1 ∧
      v 2 - v 1 ≤ (if j = r.castSucc then (1:ℝ) else 0))
    (s t : Fin 3) : v s - v t ≤ 1 := by
  have low : (-1:ℝ) ≤ (if j = l.succ then (-1:ℝ) else 0) +
      (if j = r.succ then (-1:ℝ) else 0) := by
    split_ifs with a b b
    · exact (hlr (Fin.succ_injective _ (a.symm.trans b))).elim
    all_goals norm_num
  have high : (if j = l.castSucc then (1:ℝ) else 0) +
      (if j = r.castSucc then (1:ℝ) else 0) ≤ 1 := by
    split_ifs with a b b
    · exact (hlr (Fin.castSucc_injective _ (a.symm.trans b))).elim
    all_goals norm_num
  have h10 : v 1 - v 0 ≤ 1 := hL.2.trans (by split <;> norm_num)
  have h01 : v 0 - v 1 ≤ 1 := by
    have := le_trans (show (-1:ℝ) ≤ _ from by split <;> norm_num) hL.1
    linarith
  have h21 : v 2 - v 1 ≤ 1 := hR.2.trans (by split <;> norm_num)
  have h12 : v 1 - v 2 ≤ 1 := by
    have := le_trans (show (-1:ℝ) ≤ _ from by split <;> norm_num) hR.1
    linarith
  have h02 : v 0 - v 2 ≤ 1 := by linarith only [hL.1,hR.1,low]
  have h20 : v 2 - v 0 ≤ 1 := by linarith only [hL.2,hR.2,high]
  fin_cases s <;> fin_cases t <;> simp_all only [Fin.isValue, sub_self] <;>
    first | assumption | norm_num

theorem midBound {v : Fin 3 → Fin 3 → Fin 3 → ℝ} {l r : Fin 2}
    (hlr : l ≠ r)
    (hleft : ∀ i j, (if j = l.succ then (-1:ℝ) else 0) ≤ v 1 i j - v 0 i j ∧
      v 1 i j - v 0 i j ≤ (if j = l.castSucc then (1:ℝ) else 0))
    (hright : ∀ i j, (if j = r.succ then (-1:ℝ) else 0) ≤ v 2 i j - v 1 i j ∧
      v 2 i j - v 1 i j ≤ (if j = r.castSucc then (1:ℝ) else 0))
    (x y a b i j : Fin 3) (hxy : x ≠ y) (hab : a ≠ b)
    (h0 : 1 < v 0 i x - v 0 i a) (h2 : 1 < v 2 j y - v 2 j b) :
    -1 < v 1 i x - v 1 i a + (v 1 j y - v 1 j b) := by
  have hp : ¬(x = l.succ ∧ a = l.castSucc ∧ y = r.castSucc ∧ b = r.succ) := by
    rintro ⟨rfl,rfl,rfl,rfl⟩
    fin_cases l <;> fin_cases r <;> first | exact hlr rfl | exact hxy rfl | exact hab rfl
  have b0 := (hleft i x).1
  have b1 := (hleft i a).2
  have b2 := (hright j y).2
  have b3 := (hright j b).1
  split_ifs at b0 b1 b2 b3 <;> first
    | exact (hp ⟨by assumption,by assumption,by assumption,by assumption⟩).elim
    | linarith only [h0,h2,b0,b1,b2,b3]

end SubsidyTriangle

theorem subsidy_three_triangle_no_cycle
    (w : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (l r : Fin 2) (hlr : l ≠ r)
    (hleft : ∀ i j, (if j = l.succ then (-1:ℝ) else 0) ≤ w 1 i j - w 0 i j ∧
      w 1 i j - w 0 i j ≤ (if j = l.castSucc then (1:ℝ) else 0))
    (hright : ∀ i j, (if j = r.succ then (-1:ℝ) else 0) ≤ w 2 i j - w 1 i j ∧
      w 2 i j - w 1 i j ≤ (if j = r.castSucc then (1:ℝ) else 0))
    (k : Fin 3 → Fin 3) (hk : Function.Injective k)
    (d : Fin 3 → Fin 3 → Fin 3)
    (hd : ∀ t, (Finset.univ.filter fun i => d t i = k t).card = 2)
    (hw : ∀ t, ∀ π : Equiv.Perm (Fin 3),
      (∑ i, w t i (π i)) + 1 < ∑ i, w t i (d t i)) : False := by
  choose e m hm using fun t => SubsidyTriangle.splitDup (d t) (k t) (hd t)
  have good (t i : Fin 3) (hi : i ≠ e t) : 1 < w t i (k t) - w t i (m t) :=
    SubsidyTriangle.improve (hm t).1 (hm t).2.1 (hm t).2.2.1 (hm t).2.2.2 (hw t) i hi
  have span (s t i j : Fin 3) : w s i j - w t i j ≤ 1 :=
    SubsidyTriangle.span (v := fun a => w a i j) hlr j (hleft i j) (hright i j) s t
  have noPair (s t : Fin 3) (h1 : m s = k t) (h2 : m t = k s) : False := by
    obtain ⟨i,his,hit⟩ := SubsidyTriangle.outside (e s) (e t)
    have a := good s i his
    have b := good t i hit
    rw [h1] at a
    rw [h2] at b
    linarith only [a,b,span s t i (k s),span t s i (k t)]
  have km (t : Fin 3) := (hm t).2.2.1
  have im : Function.Injective m := by
    intro s t hst
    by_contra ne
    obtain ⟨u,hu⟩ := Finite.injective_iff_surjective.mp hk (m s)
    have us : u ≠ s := fun h => km s (hu.symm.trans (congrArg k h))
    have ut : u ≠ t := fun h => km t (hst.symm.trans (hu.symm.trans (congrArg k h)))
    have g := SubsidyTriangle.uniqueOutside (k s) (k t) (m u) (k u) (hk.ne ne)
      (fun h => noPair u s h hu.symm)
      (fun h => noPair u t h (hst.symm.trans hu.symm))
      (hk.ne us) (hk.ne ut)
    exact km u g
  have bound (i j : Fin 3) (hi : i ≠ e 0) (hj : j ≠ e 2) :
      -1 < w 1 i (k 0) - w 1 i (m 0) + (w 1 j (k 2) - w 1 j (m 2)) :=
    SubsidyTriangle.midBound hlr hleft hright (k 0) (k 2) (m 0) (m 2) i j
      (hk.ne (by decide)) (im.ne (by decide)) (good 0 i hi) (good 2 j hj)
  let K : Equiv.Perm (Fin 3) := Equiv.ofBijective k (Finite.injective_iff_bijective.mp hk)
  let M : Equiv.Perm (Fin 3) := Equiv.ofBijective m (Finite.injective_iff_bijective.mp im)
  have he : Function.Injective e := by
    by_contra hbad
    rw [Finite.injective_iff_surjective] at hbad
    unfold Function.Surjective at hbad
    push Not at hbad
    obtain ⟨i,hi⟩ := hbad
    have eq : (∑ t, w 1 i (k t)) = ∑ t, w 1 i (m t) :=
      (Equiv.sum_comp K (w 1 i)).trans (Equiv.sum_comp M (w 1 i)).symm
    simp only [Fin.sum_univ_three] at eq
    linarith only [eq,good 1 i (hi 1).symm,bound i i (hi 0).symm (hi 2).symm]
  let E : Equiv.Perm (Fin 3) := Equiv.ofBijective e (Finite.injective_iff_bijective.mp he)
  let R : Equiv.Perm (Fin 3) := K.trans M.symm
  let A : Equiv.Perm (Fin 3) := R.trans E
  have ha (t : Fin 3) : A t = e (R t) := rfl
  have hr (t : Fin 3) : m (R t) = k t := M.apply_symm_apply (K t)
  have hrt (t : Fin 3) : R t ≠ t := fun g => km t ((congrArg m g).symm.trans (hr t))
  have hat (t : Fin 3) : A t ≠ e t := by rw [ha]; exact he.ne (hrt t)
  have hmain (t : Fin 3) (ht : t ≠ 1) : d 1 (A t) = m t := by
    rw [ha]
    by_cases u : R t = 1
    · rw [u]
      exact SubsidyTriangle.uniqueOutside (k 1) (m 1) (d 1 (e 1)) (m t)
        (km 1).symm (hm 1).1 (hm 1).2.2.2.symm
        (fun h => noPair t 1 h ((congrArg m u).symm.trans (hr t))) (im.ne ht)
    rw [(hm 1).2.1 _ (he.ne u)]
    exact SubsidyTriangle.uniqueOutside (k t) (k (R t)) (k 1) (m t)
      (hk.ne (hrt t).symm) (hk.ne ht.symm) (hk.ne (Ne.symm u)) (km t)
      (fun h => noPair t (R t) h (hr t))
  have h1 : d 1 (A 1) = k 1 := (hm 1).2.1 _ (hat 1)
  have wrong := hw 1 (A.symm.trans K)
  rw [← Equiv.sum_comp A (fun i => w 1 i ((A.symm.trans K) i)),
    ← Equiv.sum_comp A (fun i => w 1 i (d 1 i))] at wrong
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at wrong
  change (∑ t, w 1 (A t) (k t)) + 1 < ∑ t, w 1 (A t) (d 1 (A t)) at wrong
  rw [Fin.sum_univ_three, Fin.sum_univ_three,hmain 0 (by decide),hmain 2 (by decide),h1] at wrong
  linarith only [wrong,bound (A 0) (A 2) (hat 0) (hat 2)]
