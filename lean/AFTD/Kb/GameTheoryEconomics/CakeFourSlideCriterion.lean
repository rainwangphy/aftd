import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeFourSeparatedRivalsCriterion
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsShortAwardCriterion
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsInfinitesimalCriterion
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsQueryBound
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.RwCakeEnvyFreeIntervals
import AFTD.Kb.GameTheoryEconomics.CakeTwoIntervalsOrderedFieldCriterion
import AFTD.Kb.GameTheoryEconomics.CakeTwoStockMarginQueryBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cake_four_slide_criterion

Topic: fair_division   Node: 1a51ac3670cf

Provenance: helper lemma. OP-4191, IN-2741, session 10 (December 26). The case of cake_four_one_pair_query_bound left by cake_four_separated_rivals_criterion. See state/campaigns/bounded_envy_free_two_intervals/session10b.md.

The following two assertions are equivalent. First, there are a natural number T and a deterministic four-agent cake protocol with at most T queries on every path that ends in a complete envy-free division with at most two intervals per agent on every legal run for every profile of four atomless probability measures in which agents 2 and 3 have the same measure (agents are numbered from 0). Second, take any countable linearly ordered field K and four order automorphisms E_i of K fixing 0 and 1, with E_2 and E_3 the identity, and value an interval by its increment. Suppose conditions (a) and (b) hold; then there is a division of [0,1] into finitely many consecutive intervals, at most two per label, with every row i weakly preferring its own label i. (a) On the four quarters [j/4,(j+1)/4], rows 0 and 1 have a common strict favorite H, and in each of these two rows every quarter adjacent to H is worth strictly less than some other quarter different from H. (b) Consider any division of [0,1] by weakly increasing marks t(0)=0,...,t(k)=1 with labels from Fin 4, at most two intervals per label, and two distinct labels x,y such that each of the other two labels has the largest total length of all four labels and is worth in each of rows 0 and 1 at most the average of x and y; call this property P. Then either rows 0 and 1 both strictly prefer x to y, or both strictly prefer y to x. Moreover, if two consecutive intervals have labels x and then y, and the mark between them is moved to any s between the two neighboring marks (inclusive) so that P still holds for x,y, then both rows strictly prefer x to y before the move if and only if both do after the move.
-/

namespace CakeSlideTest
open CakeBack CakeThin CakeSign CakeRivals Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {k : ℕ} {F : Fin 4 → K → K} {t : ℕ → K} {o : Fin k → Fin 4}

/-- a legal division with at most two intervals per label -/
def Legal (t : ℕ → K) (o : Fin k → Fin 4) :=
  t 0 = 0 ∧ t k = 1 ∧ (∀ l < k, t l ≤ t (l+1)) ∧
    ∀ j, (univ.filter fun i => o i = j).card ≤ 2

/-- every label outside `x,y` is a longest one and costs at most the average of `x,y` -/
def Pair (F : Fin 4 → K → K) (t : ℕ → K) (o : Fin k → Fin 4) (x y : Fin 4) :=
  ∀ z, z ≠ x → z ≠ y → (∀ w, pay (n:=2) t o id w ≤ pay (n:=2) t o id z) ∧
    ∀ i, i=0 ∨ i=1 → 2 * pay (n:=2) t o (F i) z ≤ pay (n:=2) t o (F i) x + pay (n:=2) t o (F i) y

def Likes (F : Fin 4 → K → K) (t : ℕ → K) (o : Fin k → Fin 4) (x y : Fin 4) :=
  ∀ i, i=0 ∨ i=1 → pay (n:=2) t o (F i) y < pay (n:=2) t o (F i) x

lemma four (b c x y : Fin 4) (bc : b ≠ c) (xy : x ≠ y) :
    ∃ π : Equiv.Perm (Fin 4), π b = x ∧ π c = y := by
  exact CakeRivals.pairPerm bc xy

lemma settle (copies : ∀ j : Fin 2, F j.succ.succ = id) (L : Legal t o)
    {x y : Fin 4} (xy : x ≠ y) (P : Pair F t o x y) {b c : Fin 4} (bc : b ≠ c)
    (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (B : pay (n:=2) t o (F b) y ≤ pay (n:=2) t o (F b) x)
    (C : pay (n:=2) t o (F c) x ≤ pay (n:=2) t o (F c) y) : Solved F := by
  obtain ⟨π,bx,cy⟩ := four b c x y bc xy
  obtain ⟨lo,hi,inc,cnt⟩ := L
  refine ⟨k,t,π.symm ∘ o,lo,hi,inc,?_,?_⟩
  · intro j
    simpa only [Function.comp_apply,Equiv.symm_apply_eq] using cnt (π j)
  intro i j
  simp only [Function.comp_apply,Equiv.symm_apply_eq]
  change pay (n:=2) t o (F i) (π j) ≤ pay (n:=2) t o (F i) (π i)
  by_cases ib : i=b
  · subst i; rw [bx]
    by_cases h : π j = x
    · rw [h]
    by_cases g : π j = y
    · rw [g]; exact B
    linarith [(P _ h g).2 b hb]
  by_cases ic : i=c
  · subst i; rw [cy]
    by_cases h : π j = x
    · rw [h]; exact C
    by_cases g : π j = y
    · rw [g]
    linarith [(P _ h g).2 c hc]
  have n₁ : π i ≠ x := by rw [←bx]; exact π.injective.ne ib
  have n₂ : π i ≠ y := by rw [←cy]; exact π.injective.ne ic
  have eq : F i = id := by
    have : i = 2 ∨ i = 3 := by omega
    rcases this with rfl|rfl
    · exact copies 0
    exact copies 1
  rw [eq]
  exact (P _ n₁ n₂).1 _

lemma agree (copies : ∀ j : Fin 2, F j.succ.succ = id) (bad : ¬ Solved F) (L : Legal t o)
    {x y : Fin 4} (xy : x ≠ y) (P : Pair F t o x y) : Likes F t o x y ∨ Likes F t o y x := by
  have h₁ : ¬ (pay (n:=2) t o (F 0) y ≤ pay (n:=2) t o (F 0) x ∧
      pay (n:=2) t o (F 1) x ≤ pay (n:=2) t o (F 1) y) := fun h =>
    bad (settle copies L xy P (b:=0) (c:=1) (by decide) (.inl rfl) (.inr rfl) h.1 h.2)
  have h₂ : ¬ (pay (n:=2) t o (F 1) y ≤ pay (n:=2) t o (F 1) x ∧
      pay (n:=2) t o (F 0) x ≤ pay (n:=2) t o (F 0) y) := fun h =>
    bad (settle copies L xy P (b:=1) (c:=0) (by decide) (.inr rfl) (.inl rfl) h.1 h.2)
  rcases le_total (pay (n:=2) t o (F 0) y) (pay (n:=2) t o (F 0) x) with h|h
  · left
    have g : pay (n:=2) t o (F 1) y < pay (n:=2) t o (F 1) x := lt_of_not_ge fun g => h₁ ⟨h,g⟩
    rintro i (rfl|rfl)
    · exact lt_of_not_ge fun q => h₂ ⟨g.le,q⟩
    exact g
  right
  have g : pay (n:=2) t o (F 1) x < pay (n:=2) t o (F 1) y := lt_of_not_ge fun g => h₂ ⟨g,h⟩
  rintro i (rfl|rfl)
  · exact lt_of_not_ge fun q => h₁ ⟨q,g.le⟩
  exact g

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Moving one mark changes only the two labels beside it. -/
lemma move (f : K → K) (m : ℕ) (hm : m+1 < k) (s : K) (z : Fin 4) :
    pay (n:=2) (Function.update t (m+1) s) o f z = pay (n:=2) t o f z +
      (if o ⟨m,by omega⟩ = z then f s - f (t (m+1)) else 0) -
      (if o ⟨m+1,hm⟩ = z then f s - f (t (m+1)) else 0) := by
  have h (i : Fin k) :
      (if o i = z then f (Function.update t (m+1) s (i.val+1)) -
        f (Function.update t (m+1) s i.val) else 0) =
      (if o i = z then f (t (i.val+1)) - f (t i.val) else 0) +
      (if i = ⟨m,by omega⟩ then
        (if o ⟨m,by omega⟩ = z then f s - f (t (m+1)) else 0) else 0) -
      (if i = ⟨m+1,hm⟩ then
        (if o ⟨m+1,hm⟩ = z then f s - f (t (m+1)) else 0) else 0) := by
    by_cases a : i = ⟨m,by omega⟩
    · subst a
      by_cases c : o ⟨m,by omega⟩ = z <;> simp [c]
    by_cases b : i = ⟨m+1,hm⟩
    · subst b
      by_cases c : o ⟨m+1,hm⟩ = z <;> simp [c]
    have a' : i.val ≠ m := fun e => a (Fin.ext e)
    have b' : i.val ≠ m+1 := fun e => b (Fin.ext e)
    simp [a,b,a',b']
  unfold pay
  rw [sum_congr rfl (fun i _ => h i), sum_sub_distrib, sum_add_distrib,
    sum_ite_eq', sum_ite_eq']
  simp

omit [IsStrictOrderedRing K] in
lemma legal_move (L : Legal t o) (m : ℕ) (hm : m+1 < k) {s : K} (a : t m ≤ s) (b : s ≤ t (m+2)) :
    Legal (Function.update t (m+1) s) o := by
  obtain ⟨lo,hi,inc,cnt⟩ := L
  refine ⟨by simp [lo],by rw [Function.update_of_ne (by omega)]; exact hi,?_,cnt⟩
  intro l hl
  by_cases e : l = m
  · subst e; simpa using a
  by_cases g : l = m+1
  · subst g; simpa using b
  rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
  exact inc l hl

lemma cross (E : Fin 4 → K ≃o K) (copies : ∀ j : Fin 2, E j.succ.succ = OrderIso.refl K)
    (bad : ¬ Solved (fun i => ⇑(E i))) (L : Legal t o) {x y : Fin 4} (xy : x ≠ y)
    (m : ℕ) (hm : m+1 < k) (ox : o ⟨m,by omega⟩ = x) (oy : o ⟨m+1,hm⟩ = y) {p q : K}
    (p₁ : t m ≤ p) (q₂ : q ≤ t (m+2))
    (P : Pair (fun i => ⇑(E i)) (Function.update t (m+1) p) o x y)
    (Q : Pair (fun i => ⇑(E i)) (Function.update t (m+1) q) o x y)
    (A : Likes (fun i => ⇑(E i)) (Function.update t (m+1) p) o y x)
    (B : Likes (fun i => ⇑(E i)) (Function.update t (m+1) q) o x y) : False := by
  have mx (f : K → K) (r : K) : pay (n:=2) (Function.update t (m+1) r) o f x =
      pay (n:=2) t o f x + (f r - f (t (m+1))) := by
    rw [move f m hm r x,ox,oy,if_pos rfl,if_neg xy.symm,sub_zero]
  have my (f : K → K) (r : K) : pay (n:=2) (Function.update t (m+1) r) o f y =
      pay (n:=2) t o f y - (f r - f (t (m+1))) := by
    rw [move f m hm r y,ox,oy,if_pos rfl,if_neg xy,add_zero]
  have mz (f : K → K) (r : K) (z) (a : z ≠ x) (b : z ≠ y) :
      pay (n:=2) (Function.update t (m+1) r) o f z = pay (n:=2) t o f z := by
    rw [move f m hm r z,ox,oy,if_neg a.symm,if_neg b.symm,sub_zero,add_zero]
  obtain ⟨r,hr⟩ := (E 0).surjective
    ((pay (n:=2) t o (E 0) y - pay (n:=2) t o (E 0) x)/2 + E 0 (t (m+1)))
  have a₀ := A 0 (.inl rfl)
  have b₀ := B 0 (.inl rfl)
  simp only [mx,my] at a₀ b₀
  have pr : p < r := (E 0).lt_iff_lt.mp (by rw [hr]; linarith)
  have rq : r < q := (E 0).lt_iff_lt.mp (by rw [hr]; linarith)
  have R : Pair (fun i => ⇑(E i)) (Function.update t (m+1) r) o x y := by
    intro z zx zy
    obtain ⟨P₁,P₂⟩ := P z zx zy
    obtain ⟨Q₁,_⟩ := Q z zx zy
    constructor
    · intro w
      have g := P₁ w
      have h := Q₁ w
      rw [mz _ _ z zx zy] at g h ⊢
      by_cases wx : w = x
      · subst w
        rw [mx] at h ⊢
        simp only [id] at h ⊢
        linarith
      by_cases wy : w = y
      · subst w
        rw [my] at g ⊢
        simp only [id] at g ⊢
        linarith
      rw [mz _ _ w wx wy] at g ⊢
      exact g
    intro i hi
    have g := P₂ i hi
    simp only [mx,my,mz _ _ z zx zy] at g ⊢
    linarith
  have C : ∀ j : Fin 2, (fun i => ⇑(E i)) j.succ.succ = id := by
    intro j; funext u; simp [copies j]
  rcases agree C bad (legal_move L m hm (p₁.trans pr.le) (rq.le.trans q₂)) xy R with h|h
  all_goals
    have g := h 0 (.inl rfl)
    simp only [mx,my] at g
    rw [hr] at g
    linarith

lemma slide (E : Fin 4 → K ≃o K) (copies : ∀ j : Fin 2, E j.succ.succ = OrderIso.refl K)
    (bad : ¬ Solved (fun i => ⇑(E i))) (L : Legal t o) {x y : Fin 4} (xy : x ≠ y)
    (m : ℕ) (hm : m+1 < k) (ox : o ⟨m,by omega⟩ = x) (oy : o ⟨m+1,hm⟩ = y) {s : K}
    (s₁ : t m ≤ s) (s₂ : s ≤ t (m+2))
    (P : Pair (fun i => ⇑(E i)) t o x y)
    (Q : Pair (fun i => ⇑(E i)) (Function.update t (m+1) s) o x y) :
    Likes (fun i => ⇑(E i)) t o x y ↔
      Likes (fun i => ⇑(E i)) (Function.update t (m+1) s) o x y := by
  have C : ∀ j : Fin 2, (fun i => ⇑(E i)) j.succ.succ = id := by
    intro j; funext u; simp [copies j]
  have self : Function.update t (m+1) (t (m+1)) = t := Function.update_eq_self _ _
  have clash {T : ℕ → K} (a : Likes (fun i => ⇑(E i)) T o x y)
      (b : Likes (fun i => ⇑(E i)) T o y x) : False :=
    lt_asymm (a 0 (.inl rfl)) (b 0 (.inl rfl))
  have t₁ := L.2.2.1 m (by omega)
  have t₂ := L.2.2.1 (m+1) hm
  constructor
  · intro a
    refine (agree C bad (legal_move L m hm s₁ s₂) xy Q).resolve_right fun b => ?_
    exact cross E copies bad L xy m hm ox oy s₁ t₂ Q (by rwa [self]) b (by rwa [self])
  intro a
  refine (agree C bad L xy P).resolve_right fun b => ?_
  exact cross E copies bad L xy m hm ox oy t₁ s₂ (by rwa [self]) Q (by rwa [self]) a

/-- the closed test: a hard profile on which no slide ever changes the common choice -/
def Closed (E : Fin 4 → K ≃o K) :=
  ∀ (k : ℕ) (t : ℕ → K) (o : Fin k → Fin 4), Legal t o → ∀ x y, x ≠ y →
    Pair (fun i => ⇑(E i)) t o x y →
    (Likes (fun i => ⇑(E i)) t o x y ∨ Likes (fun i => ⇑(E i)) t o y x) ∧
    ∀ (m : ℕ) (hm : m+1 < k) (s : K), o ⟨m,by omega⟩ = x → o ⟨m+1,hm⟩ = y →
      t m ≤ s → s ≤ t (m+2) → Pair (fun i => ⇑(E i)) (Function.update t (m+1) s) o x y →
      (Likes (fun i => ⇑(E i)) t o x y ↔
        Likes (fun i => ⇑(E i)) (Function.update t (m+1) s) o x y)

lemma closed (E : Fin 4 → K ≃o K) (copies : ∀ j : Fin 2, E j.succ.succ = OrderIso.refl K)
    (bad : ¬ Solved (fun i => ⇑(E i))) : Closed E := by
  intro k t o L x y xy P
  refine ⟨agree (by intro j; funext u; simp [copies j]) bad L xy P,?_⟩
  intro m hm s ox oy a b Q
  exact slide E copies bad L xy m hm ox oy a b P Q

def Test :=
  ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Countable K]
    (E : Fin 4 → K ≃o K), CakeApart.copy E → (∀ i, E i 0=0 ∧ E i 1=1) →
    CakeApart.Hard E → Closed E → Solved (fun i => ⇑(E i))

lemma final : CakeThin.Uniform 2 ↔ Test := by
  rw [CakeApart.reduce]
  constructor
  · intro h K _ _ _ _ E c f g _
    exact h K E c f g
  intro h K _ _ _ _ E c f g
  by_contra bad
  exact bad (h K E c f g (closed E c bad))
end
end CakeSlideTest

theorem cake_four_slide_criterion :
    (∃ (T : ℕ) (p : RwCakeProtocol 4), rw_cake_queries_le T p ∧
      ∀ μ : Fin 4 → MeasureTheory.Measure ℝ, is_cake_profile μ →
        μ 2 = μ 3 → rw_cake_envy_free_intervals 2 μ p) ↔
    ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Countable K]
    (E : Fin 4 → K ≃o K), (∀ j : Fin 2, E j.succ.succ = OrderIso.refl K) →
    (∀ i, E i 0=0 ∧ E i 1=1) →
    (let V (i j : Fin 4) := E i (((j.val+1:ℕ):K)/((4 : ℕ):K)) - E i ((j.val:K)/((4 : ℕ):K))
      ∃ H, (∀ i, i=0 ∨ i=1 → ∀ j, j≠H → V i j < V i H) ∧
        ∀ i, i=0 ∨ i=1 → ∀ j : Fin 4, H.val+1=j.val ∨ j.val+1=H.val →
          ∃ r, r≠H ∧ V i j < V i r) →
    (∀ (k : ℕ) (t : ℕ → K) (o : Fin k → Fin 4),
      (t 0=0 ∧ t k=1 ∧ (∀ l < k, t l ≤ t (l+1)) ∧
        ∀ j, (Finset.univ.filter fun l => o l=j).card ≤ 2) →
      let v (u : ℕ → K) (f : K → K) (j : Fin 4) :=
        ∑ l : Fin k, if o l=j then f (u (l.val+1)) - f (u l.val) else 0
      let P (u : ℕ → K) (x y : Fin 4) := ∀ z, z≠x → z≠y →
        (∀ w, v u id w ≤ v u id z) ∧
          ∀ i, i=0 ∨ i=1 → 2 * v u (E i) z ≤ v u (E i) x + v u (E i) y
      let L (u : ℕ → K) (x y : Fin 4) := ∀ i, i=0 ∨ i=1 → v u (E i) y < v u (E i) x
      ∀ x y, x≠y → P t x y → (L t x y ∨ L t y x) ∧
        ∀ (m : ℕ) (hm : m+1 < k) (s : K), o ⟨m,Nat.lt_of_succ_lt hm⟩=x → o ⟨m+1,hm⟩=y →
          t m ≤ s → s ≤ t (m+2) → P (Function.update t (m+1) s) x y →
          (L t x y ↔ L (Function.update t (m+1) s) x y)) →
    ∃ (k : ℕ) (x : ℕ → K) (o : Fin k → Fin 4), x 0=0 ∧ x k=1 ∧
      (∀ j < k, x j ≤ x (j+1)) ∧
      (∀ i, (Finset.univ.filter fun j => o j=i).card ≤ 2) ∧
      ∀ i j, (∑ r : Fin k, if o r=j then E i (x (r.val+1)) - E i (x r.val) else 0) ≤
        ∑ r : Fin k, if o r=i then E i (x (r.val+1)) - E i (x r.val) else 0 := by
  exact CakeApart.protocol.symm.trans CakeSlideTest.final
