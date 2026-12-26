import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.RwCakeEnvyFreeIntervals
import AFTD.Kb.GameTheoryEconomics.CakeFourBoundedDensityQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeFourRunnerTieCriterion
import AFTD.Kb.GameTheoryEconomics.CakeFourComparableRivalsQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeCountableFieldReduction
import AFTD.Kb.GameTheoryEconomics.BoundedEnvyFreeTwoIntervalsThree
import AFTD.Kb.GameTheoryEconomics.CakeCountableOrderAutomorphismCriterion
import AFTD.Kb.GameTheoryEconomics.CakeFourBoundedDensityFieldAllocation
import AFTD.Kb.GameTheoryEconomics.CakeTwoStockMarginQueryBound
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsInfinitesimalCriterion
import AFTD.Kb.GameTheoryEconomics.CakeFourSeparatedRivalsCriterion
import AFTD.Kb.GameTheoryEconomics.CakeTwoIntervalsOrderedFieldCriterion
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsQueryBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# cake_four_runner_gap_query_bound

Topic: fair_division   Node: 3c601663b416

Provenance: original. Related work: OP-4191, IN-2741, session 10. See https://www.cs.toronto.edu/~nisarg/publication.html and state/campaigns/bounded_envy_free_two_intervals/session10f.md. The starting reduction is cake_four_separated_rivals_criterion.

For every natural M there is a deterministic four-agent cake protocol with a finite query bound depending only on M, giving complete envy-free division with at most two intervals per agent on the following profiles, for every legal run. Agents 2 and 3 have identical measures. For every subdivision of [0,1] into four consecutive quarters each worth one fourth to agent 2, and for each of agents 0 and 1 separately, order the four quarter values from largest to smallest as a, b, c, d. Require a-b at most M times b-c. Equivalently, on omitting any one quarter H, if U is any best remaining quarter, the value of H minus the value of U is at most M times the difference between U and each other remaining quarter.
-/

namespace CakeRunnerQuery
open CakeLift.Runner CakeThin CakeApart CakeStrict Finset
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 3500
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {M : ℕ}

def V (F : Fin 4 → K → K) (x : ℕ → K) (i j : Fin 4) :=
  F i (x (j.val+1))-F i (x j.val)

def Shape (M : ℕ) (v : Fin 4 → K) :=
  ∀ H J U W, H≠J → U≠H → U≠J → W≠H → W≠J → U≠W →
    v J ≤ v U → v W ≤ v U → v H-v U ≤ M*(v U-v W)

def Separate (M : ℕ) (F : Fin 4 → K → K) :=
  ∀ x : ℕ → K, x 0=0 → x 4=1 → (∀ j : Fin 4, x j.val ≤ x (j.val+1)) →
    (∀ j : Fin 4, V F x 2 j = 1/4) →
    ∀ i : Fin 4, i=0 ∨ i=1 → Shape M (V F x i)

lemma splitTop (F : Fin 4 → K → K) (x : ℕ → K) (z : x 0=0) (o : x 4=1)
    (inc : ∀ j : Fin 4, x j.val ≤ x (j.val+1))
    (eq : ∀ j : Fin 4, V F x 2 j = 1/4) (same : F 3=F 2)
    (H : Fin 4) (hi : ∀ i : Fin 4, i=0 ∨ i=1 → ∀ j, V F x i j ≤ V F x i H)
    (i U : Fin 4) (ii : i=0 ∨ i=1) (uh : U≠H) (hit : V F x i H ≤ V F x i U) :
    CakeBack.Solved F := by
  obtain ⟨a,ia⟩ : ∃ a : Fin 4, (i=0 ∧ a=1) ∨ (i=1 ∧ a=0) := by
    rcases ii with rfl|rfl
    exacts [⟨1,.inl ⟨rfl,rfl⟩⟩,⟨0,.inr ⟨rfl,rfl⟩⟩]
  have ne : i≠a := by omega
  obtain ⟨π,pi,pa⟩ := CakeRivals.pairPerm ne uh
  refine ⟨4,x,π.symm,z,o,fun j h => inc ⟨j,h⟩,?_,?_⟩
  · intro j
    simp only [Equiv.symm_apply_eq]
    rw [Finset.filter_eq', if_pos (mem_univ _),card_singleton]; decide
  intro b c
  simp only [Equiv.symm_apply_eq]
  rw [sum_ite_eq' univ,sum_ite_eq' univ,if_pos (mem_univ _),if_pos (mem_univ _)]
  change V F x b (π c) ≤ V F x b (π b)
  by_cases bi : b=i
  · subst b
    rw [pi]
    exact (hi i ii _).trans hit
  by_cases ba : b=a
  · subst b
    rw [pa]
    exact hi a (by omega) _
  have h : b=2 ∨ b=3 := by omega
  rcases h with rfl|rfl
  · exact (eq _).trans_le (eq _).ge
  have e (j) : V F x 3 j = V F x 2 j := by simp only [V,same]
  rw [e,e,eq,eq]

lemma mark_bounds (j : ℕ) (h : j ≤ 4) :
    0 ≤ marks (K:=K) 4 j ∧ marks (K:=K) 4 j ≤ 1 := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (by positivity),?_⟩
  exact (div_le_one (by positivity : (0:K)<(4:ℕ))).mpr (by exact_mod_cast h)

lemma projectClose {H J U W : L K} (c : close H J U W)
    (bH : bare H) (bJ : bare J) (bU : bare U) (bW : bare W)
    (w : W ≤ U) (M : ℕ) :
    st J ≤ st U ∧ st W ≤ st U ∧ (((M:K)+1)*(st U-st W) ≤ st H-st U) := by
  have a := c 0
  have b := (c (M+1)).1
  rw [max_eq_left w,min_eq_right w] at a b
  have h : bare (((M+1:ℕ) : L K)*(U-W)) := by
    intro j hj
    rw [←nsmul_eq_mul,map_nsmul,map_sub,bU _ hj,bW _ hj,sub_zero,smul_zero]
  have k : bare (H-U) := fun j hj => by rw [map_sub,bH _ hj,bU _ hj,sub_zero]
  have r := project h k b.le
  rw [←nsmul_eq_mul,map_nsmul,map_sub,map_sub,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at r
  have v := a.2
  norm_num at v
  exact ⟨project bJ bU (le_of_lt v),project bW bU w,r⟩

lemma projectBad (F : Fin 4 → K → K) (sep : Separate M F) (same : F 3=F 2)
    (E : Fin 4 → L K ≃o L K) (dup : copy E)
    (fix : ∀ i, E i 0=0 ∧ E i 1=1)
    (x : ℕ → K) (z : x 0=0) (o : x 4=1)
    (inc : ∀ j : Fin 4, x j.val ≤ x (j.val+1))
    (pv : ∀ i j, st (CakeApart.value E i j) = V F x i j)
    (bad : ¬ CakeBack.Solved (fun i => ⇑(E i))) : CakeBack.Solved F := by
  obtain ⟨H,top⟩ := CakeLift.Application.commonTop E dup bad
  obtain ⟨J,hj,rare⟩ : ∃ J : Fin 4, H≠J ∧ Rare E H J := by
    by_cases h : H.val+1 < 4
    · exact ⟨⟨H.val+1,h⟩,by intro e; have a := congrArg Fin.val e; simp at a, rightPair E dup H ⟨_,h⟩ top rfl bad⟩
    exact ⟨2,by intro e; subst H; exact h (by decide),leftPair E dup H 2 top (by omega) bad⟩
  obtain ⟨i,U,W,ii,uh,uj,wh,wj,uw,c⟩ := rare
  have clean (i j : Fin 4) : bare (CakeApart.value E i j) := by
    have aux (l) (hl : l ≤ 4) : bare (E i (marks 4 l)) := by
      obtain ⟨a,b⟩ := mark_bounds (K:=L K) l hl
      exact CakeStrict.finite _ ((fix i).1.symm.trans_le ((E i).monotone a))
        (((E i).monotone b).trans_eq (fix i).2)
    intro k hk
    change coord k (E i (marks 4 (j.val+1))-E i (marks 4 j.val)) = 0
    rw [map_sub,aux _ j.isLt k hk,aux _ j.isLt.le k hk,sub_zero]
  have hi (i : Fin 4) (f : i=0 ∨ i=1) (j : Fin 4) : V F x i j ≤ V F x i H := by
    by_cases h : j=H
    · subst j; exact le_rfl
    rw [←pv,←pv]
    exact project (clean i j) (clean i H) (top i f j h).le
  have eq (j : Fin 4) : V F x 2 j = 1/4 := by
    have b : CakeApart.value E 2 j = 1/4 := by
      have a : E 2 = OrderIso.refl _ := dup 0
      simp [CakeApart.value,scores,marks,a]
      ring
    have v : (4:ℕ) • CakeApart.value E 2 j = 1 := by rw [b,nsmul_eq_mul]; norm_num
    have r := congrArg (st : L K →+ K) v
    rw [map_nsmul,nsmul_eq_mul,pv,s1] at r
    norm_num at r
    linarith only [r]
  have aux (U W : Fin 4) (uh : U≠H) (uj : U≠J) (wh : W≠H) (wj : W≠J) (uw : U≠W)
      (c : close (CakeApart.value E i H) (CakeApart.value E i J) (CakeApart.value E i U)
        (CakeApart.value E i W)) (w : CakeApart.value E i W ≤ CakeApart.value E i U) :
      CakeBack.Solved F := by
    obtain ⟨a,b,d⟩ := projectClose c (clean i H) (clean i J) (clean i U) (clean i W) w M
    simp only [pv] at a b d
    have r := sep x z o inc eq i ii H J U W hj uh uj wh wj uw a b
    apply splitTop F x z o inc eq same H hi i U ii uh
    have w : V F x i U=V F x i W := by linarith only [d,b,r]
    rw [w,sub_self,mul_zero] at r
    linarith only [r,w]
  rcases le_total (CakeApart.value E i W) (CakeApart.value E i U) with w|w
  · exact aux U W uh uj wh wj uw c w
  apply aux W U wh wj uh uj uw.symm _ w
  unfold CakeLift.Runner.close at c ⊢
  rwa [max_comm (CakeApart.value E i W) (CakeApart.value E i U),
       min_comm (CakeApart.value E i W) (CakeApart.value E i U)]

lemma normal [Countable K] (F : Fin 4 → K → K)
    (basic : ∀ i, Monotone (F i) ∧ F i 0 = 0 ∧ F i 1 = 1)
    (onto : ∀ i (x : K), 0 ≤ x → x ≤ 1 → ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ F i y = x)
    (same : F 3=F 2) (sep : Separate M F) : CakeBack.Solved F := by
  have reg (i) : Regular (F i) := ⟨(basic i).1,(basic i).2.1,(basic i).2.2,onto i⟩
  obtain ⟨A,a0,a1,pa⟩ := lift_map _ (reg 2)
  obtain ⟨B,b0,b1,pb⟩ := lift_map _ (reg 0)
  obtain ⟨C,c0,c1,pc⟩ := lift_map _ (reg 1)
  let D : Fin 4 → L K ≃o L K := ![B,C,A,A]
  have a (i : Fin 4) : D i 0 = 0 := by
    fin_cases i
    exacts [b0,c0,a0,a0]
  have b (i : Fin 4) : D i 1 = 1 := by
    fin_cases i
    exacts [b1,c1,a1,a1]
  have pr (i : Fin 4) (x : L K) (l : 0 ≤ x) (r : x ≤ 1) : st (D i x) = F i (st x) := by
    fin_cases i
    · exact pb _ l r
    · exact pc _ l r
    · exact pa _ l r
    change st (A x) = F 3 (st x)
    rw [same]
    exact pa _ l r
  have l : A.symm 0 = 0 := A.symm_apply_eq.mpr a0.symm
  have r : A.symm 1 = 1 := A.symm_apply_eq.mpr a1.symm
  let E (i : Fin 4) := A.symm.trans (D i)
  have fix (i) : E i 0 = 0 ∧ E i 1 = 1 := by
    change D i (A.symm 0) = 0 ∧ D i (A.symm 1) = 1
    rw [l,r,a,b]
    trivial
  by_cases h : CakeBack.Solved (fun i => ⇑(E i))
  · apply CakeMutualQuery.projectAwards F D a b pr
    obtain ⟨m,t,o,z,v,inc,cnt,ef⟩ := h
    exact ⟨m,A.symm ∘ t,o,(congrArg A.symm z).trans l,(congrArg A.symm v).trans r,
      fun j jh => A.symm.monotone (inc j jh),cnt,ef⟩
  have dup : copy E := by
    intro j
    have q : D j.succ.succ=A := by fin_cases j <;> rfl
    apply OrderIso.ext
    funext y
    change D j.succ.succ (A.symm y) = y
    rw [q,A.apply_symm_apply]
  let x (j : ℕ) := A.symm (marks 4 j)
  have w (j) (hj : j ≤ 4) : 0 ≤ x j ∧ x j ≤ 1 := by
    obtain ⟨u,v⟩ := mark_bounds (K:=L K) j hj
    exact ⟨l.symm.trans_le (A.symm.monotone u),(A.symm.monotone v).trans_eq r⟩
  obtain ⟨z,o,inc⟩ := mesh (K:=L K) (N:=4) (by decide)
  apply projectBad F sep same E dup fix (fun j => st (x j)) _ _ _ _ h
  · simp only [x,z,l,map_zero]
  · simp only [x,o,r,s1]
  · intro j
    exact smono (w _ j.isLt.le).1 (A.symm.monotone (inc j.val)) (w _ j.isLt).2
  intro i j
  change st (D i (x (j.val+1))-D i (x j.val)) = _
  rw [map_sub,pr i _ (w _ j.isLt).1 (w _ j.isLt).2,pr i _ (w _ j.isLt.le).1 (w _ j.isLt.le).2]
  rfl
end
end CakeRunnerQuery

namespace CakeRunnerQuery
open TwoIntervals Filter CakeField
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 3500
def Class (M : ℕ) (μ : TwoIntervals.Profile 4) : Prop := μ 2 = μ 3 ∧
  ∀ x : ℕ → ℝ, x 0=0 → x 4=1 → (∀ j : Fin 4, x j.val ≤ x (j.val+1)) →
    (∀ j : Fin 4, (μ 2).real (Set.Icc (x j.val) (x (j.val+1))) = 1/4) →
    ∀ i : Fin 4, i=0 ∨ i=1 →
      Shape M (fun j => (μ i).real (Set.Icc (x j.val) (x (j.val+1))))

variable {D : ℕ → TwoIntervals.Profile 4 → Prop} {K : Subfield Hyperreal}
  {F : Fin 4 → K → K} {M : ℕ}

lemma twins (bad : ∀ k, ¬ Win (D k) 0) (cap : Captures D K F)
    (cl : ∀ k μ, D k μ → Class M μ) : F 3 = F 2 := by
  funext x
  obtain ⟨a,ha⟩ := rep x
  obtain ⟨b,hb⟩ := rep (F 3 x)
  obtain ⟨c,hc⟩ := rep (F 2 x)
  apply Subtype.ext
  rw [←hb,←hc,eqv]
  apply CakeField.pure bad
  have X := cap 3 x a b ha hb
  have Y := cap 2 x a c ha hc
  unfold Knows at *
  filter_upwards [X,Y] with k X Y
  intro μ hm hp
  rw [←X μ hm hp,←Y μ hm hp]
  unfold val
  rw [(cl k μ hp).1]

lemma separate (bad : ∀ k, ¬ Win (D k) 0) (cap : Captures D K F)
    (cl : ∀ k μ, D k μ → Class M μ) : Separate M F := by
  intro x z o inc eq i ii
  choose a ha using fun j => rep (x j)
  choose y hy using fun i j => rep (F i (x j))
  let v (r j : Fin 4) := y r (j.val+1) - y r j.val
  have hv (r j : Fin 4) : H (v r j) = (V F x r j).val := by
    unfold v
    rw [←CakeDensityQuery.g_eq,map_sub,CakeDensityQuery.g_eq,CakeDensityQuery.g_eq,hy,hy]
    rfl
  have z' : H (a 0) = H 0 := (ha _).trans (by rw [z]; rfl)
  have o' : H (a 4) = H 1 := (ha _).trans (by rw [o]; rfl)
  have x0 (j : ℕ) (h : j ≤ 4) : 0 ≤ x j := by
    induction j with
    | zero => exact z.ge
    | succ j ih => exact (ih (by omega)).trans (inc ⟨j,h⟩)
  have x1 (j : ℕ) (h : j ≤ 4) : x j ≤ 1 := by
    induction h using Nat.decreasingInduction with
    | self => exact o.le
    | of_succ j h ih => exact (inc ⟨j,h⟩).trans ih
  have same : ∀ᶠ k in U, ∀ j : Fin 4, v 2 j k = 1/4 := by
    rw [eventually_all]
    intro j
    have a : H (((4:ℕ):Seq)*v 2 j) = H 1 := by
      rw [←CakeDensityQuery.g_eq,←CakeDensityQuery.g_eq,map_mul,CakeDensityQuery.num,map_one,
          CakeDensityQuery.g_eq,hv,eq]
      rw [Subfield.coe_div,Subfield.coe_one]
      norm_num [show ((4:K):Hyperreal)=4 by exact map_natCast K.subtype 4]
    filter_upwards [eqv.mp a] with k r
    simp only [Pi.mul_apply,Pi.natCast_apply,Pi.one_apply] at r
    norm_num at r
    linarith only [r]
  have pay : ∀ᶠ k in U, ∀ (r j : Fin 4) μ, is_cake_profile μ → D k μ →
      (0 ≤ a j.val k ∧ a j.val k ≤ a (j.val+1) k ∧ a (j.val+1) k ≤ 1) ∧
        (μ r).real (Set.Icc (a j.val k) (a (j.val+1) k)) = v r j k := by
    rw [eventually_all]
    intro r
    rw [eventually_all]
    intro j
    exact CakeDensityQuery.row cap r (ha _) (ha _) (hy _ _) (hy _ _)
      (x0 _ j.isLt.le) (inc j) (x1 _ j.isLt)
  have sh : ∀ᶠ k in U, Shape M (fun j => v i j k) := by
    filter_upwards [pay,same,eqv.mp z',eqv.mp o'] with k p w h0 h1
    obtain ⟨μ,m,h⟩ := possible bad k
    have e : (fun j => v i j k) =
        (fun j : Fin 4 => (μ i).real (Set.Icc (a j.val k) (a (j.val+1) k))) :=
      funext fun j => (p i j μ m h).2.symm
    rw [e]
    exact (cl k μ h).2 (fun j => a j k) h0 h1 (fun j => (p 2 j μ m h).1.2.1)
      (fun j => (p 2 j μ m h).2.trans (w j)) i ii
  intro T J R W tj rt rj wt wj rw j w
  have le₁ : ∀ᶠ k in U, v i J k ≤ v i R k := lev.mp (by rw [hv,hv]; exact j)
  have le₂ : ∀ᶠ k in U, v i W k ≤ v i R k := lev.mp (by rw [hv,hv]; exact w)
  have ans : H (v i T-v i R) ≤ H (((M:ℕ):Seq)*(v i R-v i W)) := by
    apply lev.mpr
    filter_upwards [sh,le₁,le₂] with k f a b
    simpa only [Pi.sub_apply,Pi.mul_apply,Pi.natCast_apply] using f T J R W tj rt rj wt wj rw a b
  simp only [←CakeDensityQuery.g_eq,map_mul,map_sub,CakeDensityQuery.num] at ans
  simp only [CakeDensityQuery.g_eq,hv] at ans
  exact ans
lemma bound (M : ℕ) : ∃ T, Win (Class M) T := by
  by_contra fail
  rw [not_exists] at fail
  obtain ⟨D,v,bad,cl,ops⟩ := CakeDensityQuery.historyIn (n:=4) (by decide) (Class M) fail
  obtain ⟨K,eq⟩ := make_field v bad ops
  haveI : Countable K := by
    have a : (K : Set Hyperreal).Countable := by rw [eq]; exact Set.countable_range _
    exact a.to_subtype
  obtain ⟨F,cap⟩ := make_cdf eq ops
  obtain ⟨m,t,o,h0,h1,inc,cnt,ef⟩ := normal F (good bad cap)
    (CakeField.onto bad cap eq ops) (twins bad cap cl) (separate bad cap cl)
  exact transfer bad cap m t o h0 h1 inc cnt ef
end
end CakeRunnerQuery

theorem cake_four_runner_gap_query_bound (M : ℕ) :
    ∃ (T : ℕ) (p : RwCakeProtocol 4), rw_cake_queries_le T p ∧
      ∀ μ : Fin 4 → MeasureTheory.Measure ℝ, is_cake_profile μ → μ 2 = μ 3 →
        (∀ x : ℕ → ℝ, x 0=0 → x 4=1 → (∀ j : Fin 4, x j.val ≤ x (j.val+1)) →
          (∀ j : Fin 4, (μ 2).real (Set.Icc (x j.val) (x (j.val+1))) = 1/4) →
          ∀ i : Fin 4, i=0 ∨ i=1 →
            let v (j : Fin 4) := (μ i).real (Set.Icc (x j.val) (x (j.val+1)))
            ∀ H J U W, H≠J → U≠H → U≠J → W≠H → W≠J → U≠W →
              v J ≤ v U → v W ≤ v U → v H-v U ≤ M*(v U-v W)) →
        rw_cake_envy_free_intervals 2 μ p := by
  obtain ⟨T,p,hp,h⟩ := CakeRunnerQuery.bound M
  exact ⟨T,p,hp,fun μ hm e r => h μ hm ⟨e,r⟩⟩
