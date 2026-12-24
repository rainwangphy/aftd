import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsInfinitesimalCriterion
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsOneGapQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsInteriorQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsFavoriteGapQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsInitialGapQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeTwoStockMarginQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeTwoIntervalsOrderedFieldCriterion
import AFTD.Kb.GameTheoryEconomics.BoundedEnvyFreeTwoIntervalsThree
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.RwCakeEnvyFreeIntervals
import AFTD.Kb.GameTheoryEconomics.CakePieceValue
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cake_two_rivals_short_award_criterion

Topic: fair_division   Node: e9139e5767d2

Provenance: original. Related work: OP-4191, session 8, IN-2708. Public goals at https://www.cs.toronto.edu/~nisarg/publication.html. Uses the countable-field criterion and finite table comparison in cake_two_rivals_infinitesimal_criterion, with cake_two_rivals_one_gap_query_bound. The experiments 77132 and 77135 tested the use of a single short award and 77144 led to the one-large-gap rule.

For every positive natural n (implicit and hypothesis 0<n), the following statements are equivalent.
First, there are a natural number T and a deterministic protocol p for n+2 agents with at most T queries on every path. For every profile μ of atomless probability measures on the unit interval with μ(j.succ.succ)=μ(k.succ.succ) for every j,k in Fin n, every legal run gives a complete envy-free allocation with at most two intervals per agent.
Second, consider an arbitrary countable linearly ordered field K and order automorphisms E_i of K for i in Fin (n+2), each fixing 0 and 1, with E(j.succ.succ) the identity for every j in Fin n. Call indices 0 and 1 rivals and let V(i,j)=E_i((j.val+1)/(n+2))−E_i(j.val/(n+2)), where addition precedes casting and division is in K. A partition means a natural k, marks t from the naturals to K with t(0)=0, t(k)=1 and t(l) ≤ t(l+1) for l<k, and labels o from Fin k to Fin (n+2) with at most two indices of each label. For any f from K to K write v(f,j) for the sum of f(t(l.val+1))−f(t(l.val)) over l in Fin k with o(l)=j. Assume the following two conditions.
(1) There is an H in Fin (n+2) with V(i,j)<V(i,H) for both rivals i and all j≠H. For this H there is an S≠H such that for both rivals i and every j distinct from H and S, 2V(i,j)<V(i,H)+V(i,S). For that same H and every rival i and positive natural m, some j≠H satisfies m(V(i,H)−V(i,j))<1 in K.
(2) In every partition and for every label x such that each other label y satisfies v(id,z)≤v(id,y) for all labels z, one of the following holds. Either for both rivals i and all y≠x one has v(E_i,y)<v(E_i,x), or for each rival i there is some y with v(E_i,x)<v(E_i,y).
Then there is a partition for which v(E_i,j)≤v(E_i,i) for all i,j.
-/

namespace CakeSign
open CakeBack CakeThin TwoIntervals CakeOrbit CakeRivals Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2600
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {n k : ℕ} {F : A n → K → K} {t : ℕ → K} {o : Fin k → A n}

def pay (t : ℕ → K) (o : Fin k → A n) (f : K → K) (j : A n) :=
  ∑ i : Fin k, if o i = j then f (t (i.val+1)) - f (t i.val) else 0

def Short (F : A n → K → K) :=
  ∀ (k : ℕ) (t : ℕ → K) (o : Fin k → A n), t 0 = 0 → t k = 1 →
    (∀ l < k, t l ≤ t (l+1)) →
    (∀ j, (univ.filter fun i => o i = j).card ≤ 2) →
    ∀ x, (∀ y, y ≠ x → ∀ z, pay t o id z ≤ pay t o id y) →
    (∀ i, rival i → ∀ y, y ≠ x → pay t o (F i) y < pay t o (F i) x) ∨
    (∀ i, rival i → ∃ y, pay t o (F i) x < pay t o (F i) y)

omit [IsStrictOrderedRing K] in
lemma assign (copies : ∀ j : Fin n, F j.succ.succ = id)
    (lo : t 0=0) (hi : t k=1) (inc : ∀ l < k, t l ≤ t (l+1))
    (cnt : ∀ j, (univ.filter fun i => o i = j).card ≤ 2)
    {x b c : A n} (tops : ∀ y, y ≠ x → ∀ z, pay t o id z ≤ pay t o id y)
    (bc : b≠c) (other : ∀ i, i≠b → i≠c → ordinary 0 1 i)
    (best : ∀ y, pay t o (F b) y ≤ pay t o (F b) x)
    (alt : ∃ y, y≠x ∧ pay t o (F c) x ≤ pay t o (F c) y) : Solved F := by
  obtain ⟨z,zx,e⟩ := alt
  obtain ⟨y,hy,m⟩ := (univ.erase x).exists_max_image (pay t o (F c)) ⟨z,by simp [zx]⟩
  obtain ⟨π,bx,cy⟩ := pairPerm bc (mem_erase.mp hy).1.symm
  refine ⟨k,t,π.symm ∘ o,lo,hi,inc,?_,?_⟩
  · intro j
    simpa only [Function.comp_apply,Equiv.symm_apply_eq] using cnt (π j)
  intro i j
  simp only [Function.comp_apply,Equiv.symm_apply_eq]
  change pay t o (F i) (π j) ≤ pay t o (F i) (π i)
  by_cases ib : i=b
  · subst i; rw [bx]; exact best _
  by_cases ic : i=c
  · subst i; rw [cy]
    by_cases jx : π j=x
    · rw [jx]; exact e.trans (m z (by simp [zx]))
    exact m _ (by simp [jx])
  have ne : π i ≠ x := by rw [←bx]; exact π.injective.ne ib
  obtain ⟨l,il⟩ := orig (other _ ib ic)
  have eq : F i = id := by rw [il,copies]
  rw [eq]
  exact tops _ ne _

omit [IsStrictOrderedRing K] in
lemma rule (copies : ∀ j : Fin n, F j.succ.succ = id) (bad : ¬ Solved F) :
    Short F := by
  intro k t o lo hi inc cnt x tops
  have aux (b c : A n) (bc : b≠c) (other : ∀ i, i≠b → i≠c → ordinary 0 1 i)
      (best : ∀ y, pay t o (F b) y ≤ pay t o (F b) x) :
      ∀ y, y ≠ x → pay t o (F c) y < pay t o (F c) x := by
    intro y yx
    by_contra! h
    exact bad (assign copies lo hi inc cnt tops bc other best ⟨y,yx,h⟩)
  have toWeak (i : A n) (p : ∀ y, y≠x → pay t o (F i) y < pay t o (F i) x) :
      ∀ y, pay t o (F i) y ≤ pay t o (F i) x := by
    intro y
    by_cases e : y=x
    · rw [e]
    exact (p y e).le
  by_cases one : ∃ i, rival i ∧ ∀ y, pay t o (F i) y ≤ pay t o (F i) x
  · left
    have z := aux 0 1 Fin.zero_ne_one (fun _ h j => ⟨h,j⟩)
    have w := aux 1 0 Fin.zero_ne_one.symm (fun _ h j => ⟨j,h⟩)
    obtain ⟨i,r,h⟩ := one
    have a : ∀ y, y≠x → pay t o (F 0) y < pay t o (F 0) x := by
      rcases r with rfl|rfl
      · exact w (toWeak _ (z h))
      exact w h
    intro j hj
    rcases hj with rfl|rfl
    · exact a
    exact z (toWeak _ a)
  right
  push Not at one
  exact one

def Tiny (v : A n → A n → K) (H : A n) :=
  ∀ i, rival i → ∀ m : ℕ, 0 < m → ∃ j, j ≠ H ∧ (m:K)*(v i H-v i j) < 1

lemma necessary (hn : 0 < n) (a : A n) (good : Valid F)
    (copies : ∀ j : Fin n, F j.succ.succ = F a)
    (equal : ∀ i j, scores F a i = scores F a j) (bad : ¬ Solved F)
    {H : A n} (top : Lead (scores F) H) : Tiny (scores F) H := by
  intro i hi m hm
  by_contra! big
  let r := 4*m
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨t,w,e,comp,fail⟩ := shadow F a good copies equal bad (3*m) (CakeHole.cap n r)
  apply fail
  have easy : CakeHole.One (w 0) (w 1) r := by
    intro J hJ
    have jh : J=H := by
      by_contra ne
      exact (hJ H (Ne.symm ne)).1.not_ge ((comp.ord 0 J H).mp (top 0 (.inl rfl) J ne).le)
    subst J
    have gp (j : A n) (ne : j ≠ H) : w i j + 2*(1/(r:ℝ)) ≤ w i H := by
      have l := big j ne
      have b : 3 ≤ ((3*m:ℕ):K)*(scores F i H + scores F i H - 2*scores F i j) := by
        push_cast
        linarith only [l]
      have d := comp.big i H H j b
      push_cast at d
      have pr : 0 < (r:ℝ) := by exact_mod_cast hr
      rw [←mul_div_assoc,mul_one,←le_sub_iff_add_le',div_le_iff₀ pr]
      unfold r
      push_cast
      linarith only [d]
    rcases hi with rfl|rfl
    · exact .inl gp
    exact .inr gp
  by_cases possible : ∃ μ, is_cake_profile μ ∧ CakeInitial.Table μ a (cell t) (w 0) (w 1)
  · obtain ⟨μ,h,_,V,W⟩ := possible
    have whole (i : A n) : TwoIntervals.val μ i (0,1)=1 := by
      simp only [TwoIntervals.val,MeasureTheory.Measure.real,(h i).2.2,ENNReal.toReal_one]
    have mass (i : A n) : ∑ j : A n, TwoIntervals.val μ i (cell t j) = 1 :=
      (CakeHole.total e h i).trans (whole _)
    have ub (i j : A n) : TwoIntervals.val μ i (cell t j) ≤ 1 :=
      (e.legal.le h i j).trans_eq (whole i)
    unfold CakeHole.cap
    rcases CakeHole.splitGap hr (w 0) (w 1) easy (by rw [←funext V]; exact mass 0)
        (by rw [←funext W]; exact mass 1) (by intro j; rw [←V]; exact ub _ _)
        (by intro j; rw [←W]; exact ub _ _) with sep|ratio
    · apply longer (le_max_right _ _)
      exact CakeSwitch.matrix (A₀:=a) hn (by unfold CakeHole.parameter; positivity)
        e.legal _ _ sep (fun _ _ g => g)
    apply longer (le_max_left _ _)
    exact CakeHole.dispatch a e.legal _ _ ratio (fun _ _ g => g)
  exact empty (fun μ h g => possible ⟨μ,h,g⟩) a

def Check (n : ℕ) :=
  ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Countable K]
    (E : A n → K ≃o K), (∀ j : Fin n, E j.succ.succ = OrderIso.refl K) →
    (∀ i, E i 0 = 0 ∧ E i 1 = 1) →
    (let F (i : A n) := ⇑(E i)
     (∃ H, Lead (scores F) H ∧ (∃ S, S≠H ∧ Gain (scores F) H S) ∧ Tiny (scores F) H) ∧ Short F) →
    Solved (fun i => ⇑(E i))

lemma combine (hn : 0 < n) : Uniform n ↔ Check n := by
  rw [equivalence hn]
  constructor
  · intro test K _ _ _ _ E copies fix _
    exact CakeThin.strict hn E copies fix (.inr test)
  intro test K _ _ _ _ E copies fix cond
  obtain ⟨H,first,gain,_⟩ := cond
  by_contra bad
  apply bad
  apply test K E copies fix
  refine ⟨⟨H,first,gain,?_⟩,rule (fun j => by simp [copies]) bad⟩

  let a := (⟨0,hn⟩ : Fin n).succ.succ
  let F (i : A n) := ⇑(E i)
  let G (i : A n) (x : K) := F i (max 0 (min 1 x))
  have g (i) : Monotone (F i) ∧ F i 0 = 0 ∧ F i 1 = 1 := ⟨(E i).monotone,fix i⟩
  have onto (i) (x : K) (l : 0≤x) (r : x≤1) : ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ F i y = x := by
    obtain ⟨y,e⟩ := (E i).surjective x
    exact ⟨y,(E i).le_iff_le.mp (by rw [(fix i).1,e]; exact l),
      (E i).le_iff_le.mp (by rw [(fix i).2,e]; exact r),e⟩
  have same (i : A n) (x) (l : 0 ≤ x) (r : x ≤ 1) : G i x = F i x := by
    unfold G
    rw [min_eq_right r,max_eq_right l]
  have valid : Valid G := by
    intro i
    refine ⟨fun _ _ h => (g i).1 (max_le_max le_rfl (min_le_min le_rfl h)),
      (same i 0 le_rfl zero_le_one).trans (g i).2.1,
      (same i 1 zero_le_one le_rfl).trans (g i).2.2,?_,?_⟩
    · intro x
      exact ⟨(g i).2.1.symm.trans_le ((g i).1 (le_max_left _ _)),
        ((g i).1 (max_le zero_le_one (min_le_left _ _))).trans_eq (g i).2.2⟩
    intro x h e
    obtain ⟨y,l,r,f⟩ := onto i x h e
    exact ⟨y,l,r,(same i y l r).trans f⟩
  have sameG (j : Fin n) : G j.succ.succ = G a := by
    funext x
    simp only [G,F,a,copies]
  have bound (j : ℕ) (hj : j≤n+2) : 0 ≤ marks (K:=K) (n+2) j ∧ marks (K:=K) (n+2) j ≤ 1 := by
    have p : 0 < ((n+2:ℕ):K) := by positivity
    exact ⟨div_nonneg (Nat.cast_nonneg j) p.le,(div_le_one p).mpr (by exact_mod_cast hj)⟩
  have sc : scores G = scores F := by
    funext i j
    unfold scores
    rw [same i _ (bound _ j.isLt).1 (bound _ j.isLt).2,
      same i _ (bound _ j.isLt.le).1 (bound _ j.isLt.le).2]
  have equal (i j) : scores G a i = scores G a j := by
    rw [sc]
    simp only [scores,a,F,copies,OrderIso.refl_apply,marks,Nat.cast_add_one]
    ring
  by_cases yes : Solved G
  · exfalso
    apply bad
    obtain ⟨m,t,o,z,u,inc,cnt,ef⟩ := yes
    have lo (j) (hj : j ≤ m) : 0 ≤ t j := by
      induction j with
      | zero => exact z.ge
      | succ j ih => exact (ih (by omega)).trans (inc j hj)
    have hi (j) (hj : j ≤ m) : t j ≤ 1 := by
      induction hj using Nat.decreasingInduction with
      | self => exact u.le
      | of_succ j h ih => exact (inc j h).trans ih
    change Solved F
    refine ⟨m,t,o,z,u,inc,cnt,?_⟩
    intro i j
    have e (r : Fin m) : G i (t (r.val+1)) - G i (t r.val) =
        F i (t (r.val+1)) - F i (t r.val) := by
      rw [same i _ (lo _ r.isLt) (hi _ r.isLt),same i _ (lo _ r.isLt.le) (hi _ r.isLt.le)]
    simpa only [e] using ef i j
  change Tiny (scores F) H
  rw [←sc]
  apply necessary hn a valid sameG equal yes
  rwa [sc]
end
end CakeSign

theorem cake_two_rivals_short_award_criterion {n : ℕ} (hn : 0 < n) :
    (∃ (T : ℕ) (p : RwCakeProtocol (n+2)), rw_cake_queries_le T p ∧
      ∀ μ : Fin (n+2) → MeasureTheory.Measure ℝ, is_cake_profile μ →
        (∀ j k : Fin n, μ j.succ.succ = μ k.succ.succ) →
        rw_cake_envy_free_intervals 2 μ p) ↔
    ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Countable K]
      (E : Fin (n+2) → K ≃o K), (∀ j : Fin n, E j.succ.succ = OrderIso.refl K) →
      (∀ i, E i 0 = 0 ∧ E i 1 = 1) →
      ((let V (i j : Fin (n+2)) :=
          E i (((j.val+1 : ℕ) : K)/((n+2 : ℕ) : K)) - E i ((j.val : K)/((n+2 : ℕ) : K))
        ∃ H, (∀ i, i=0 ∨ i=1 → ∀ j, j≠H → V i j < V i H) ∧
         (∃ S, S≠H ∧ ∀ i, i=0 ∨ i=1 → ∀ j, j≠H → j≠S → 2*V i j < V i H + V i S) ∧
         ∀ i, i=0 ∨ i=1 → ∀ m : ℕ, 0 < m →
           ∃ j, j≠H ∧ (m:K)*(V i H - V i j) < 1) ∧
       ∀ (k : ℕ) (t : ℕ → K) (o : Fin k → Fin (n+2)), t 0=0 → t k=1 →
         (∀ l < k, t l ≤ t (l+1)) →
         (∀ j, (Finset.univ.filter fun l => o l = j).card ≤ 2) →
         let v (f : K → K) (j : Fin (n+2)) :=
           ∑ l : Fin k, if o l = j then f (t (l.val+1)) - f (t l.val) else 0
         ∀ x, (∀ y, y≠x → ∀ z, v id z ≤ v id y) →
          (∀ i, i=0 ∨ i=1 → ∀ y, y≠x → v (E i) y < v (E i) x) ∨
          (∀ i, i=0 ∨ i=1 → ∃ y, v (E i) x < v (E i) y)) →
      ∃ (k : ℕ) (t : ℕ → K) (o : Fin k → Fin (n+2)), t 0 = 0 ∧ t k = 1 ∧
        (∀ l < k, t l ≤ t (l+1)) ∧
        (∀ i, (Finset.univ.filter fun l => o l = i).card ≤ 2) ∧
        ∀ i j, (∑ l : Fin k, if o l = j then E i (t (l.val+1)) - E i (t l.val) else 0) ≤
          ∑ l : Fin k, if o l = i then E i (t (l.val+1)) - E i (t l.val) else 0 := by
  exact CakeSign.combine hn
