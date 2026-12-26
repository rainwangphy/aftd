import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeMassSplitGame
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.CakeBudgetGuarantee
import AFTD.Kb.GameTheoryEconomics.BoundedEnvyFreeTwoIntervalsThree
import AFTD.Kb.GameTheoryEconomics.CakeMassStop
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.CakePieceValue

/-!
# cake_mass_split_game_to_protocol

Topic: fair_division   Node: d2d21976d622

Provenance: helper lemma. step towards cake_cut_minimax_threshold

If the player wins the discrete mass split game with error ε, cap C, and budget B from the all-ones column, then there exists a deterministic Robertson-Webb cake protocol p of depth at most n*B on every path whose every legal run on every cake profile μ uses at most B Cuts and satisfies the safe budget guarantee with error ε and cap C.
-/

namespace CakeMassCompile
open MeasureTheory Finset
open TwoIntervals (val splitval point)
noncomputable section
variable {n B d m k : ℕ} {ε : ℝ} {C : WithTop ℕ}
abbrev Row (n : ℕ) := Fin n → ℝ
abbrev Measures (n : ℕ) := Fin n → Measure ℝ
variable {P Q : Measures n → Prop}

def Win (ε : ℝ) (C : WithTop ℕ) (B d : ℕ) (P : Measures n → Prop) :=
  ∃ p : RwCakeProtocol n, rw_cake_queries_le d p ∧
    ∀ μ, is_cake_profile μ → P μ →
      cake_budget_guarantee ε C true μ p (fun _ b => b ≤ B)

lemma Win.relax (h : Win ε C B d Q) (imp : ∀ μ, is_cake_profile μ → P μ → Q μ) :
    Win ε C B d P := by
  obtain ⟨p,b,g⟩ := h
  exact ⟨p,b,fun μ hm q => g μ hm (imp μ hm q)⟩

lemma impossible (i : Fin n) (h : ¬∃ μ, is_cake_profile μ ∧ P μ) : Win ε C B d P := by
  exact ⟨.leaf 0 (fun _ => 0) (fun _ => i),by simp [rw_cake_queries_le],
    fun μ hm q => (h ⟨μ,hm,q⟩).elim⟩

lemma ask (i : Fin n) (x y : ℝ)
    (step : ∀ r, Win ε C B d (fun μ => P μ ∧ val μ i (x,y) = r)) :
    Win ε C B (d+1) P := by
  unfold Win at step
  choose next b g using step
  exact ⟨.eval i x y next,b,fun μ hm q => g _ μ hm ⟨q,rfl⟩⟩

lemma collect (S : Finset (Fin n)) (x y : ℝ)
    (step : ∀ v : Row n, Win ε C B d (fun μ => P μ ∧ ∀ j ∈ S, val μ j (x,y) = v j)) :
    Win ε C B (d+S.card) P := by
  induction S using Finset.induction_on generalizing P with
  | empty =>
    rw [card_empty,Nat.add_zero]
    exact (step 0).relax (fun μ _ q => ⟨q,by simp⟩)
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi,←Nat.add_assoc]
    apply ask i x y
    intro r
    apply ih
    intro v
    apply (step (Function.update v i r)).relax
    rintro μ _ ⟨⟨q,h⟩,e⟩
    refine ⟨q,fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl|h'
    · rw [Function.update_self,h]
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi h')]
    exact e j h'

lemma safeMark (i : Fin n) {l r a : ℝ} (lo : 0 ≤ l) (lr : l ≤ r) (hi : r ≤ 1)
    (ha : ∀ μ, is_cake_profile μ → P μ → 0 ≤ a ∧ a ≤ val μ i (l,r))
    (step : ∀ x, l ≤ x → x ≤ r →
      Win ε C B d (fun μ => P μ ∧ val μ i (l,x) = a)) :
    Win ε C (B+1) (d+1) P := by
  classical
  have feasible (μ : Measures n) (hμ : is_cake_profile μ) (q : P μ) :
      ∃ y, l ≤ y ∧ y ≤ 1 ∧ (μ i).real (Set.Icc l y) = a := by
    obtain ⟨h,g,_⟩ := hμ i
    obtain ⟨y,e,f,w⟩ := point (μ i) lr (ha μ hμ q).1 (ha μ hμ q).2
    exact ⟨y,e,f.trans hi,w⟩
  have branch : ∀ o : Option ℝ, ∃ p : RwCakeProtocol n, rw_cake_queries_le d p ∧
      ∀ μ, is_cake_profile μ → P μ →
      (match o with
       | none => ∀ y, l ≤ y → y ≤ 1 → val μ i (l,y) ≠ a
       | some y => l ≤ y ∧ y ≤ 1 ∧ val μ i (l,y) = a) →
      cake_budget_guarantee ε C true μ p (fun _ b => b ≤ B) := by
    intro o
    cases o with
    | none =>
      obtain ⟨p,b,_⟩ := step l le_rfl lr
      refine ⟨p,b,fun μ hm q bad => ?_⟩
      obtain ⟨y,e,f,w⟩ := feasible μ hm q
      exact (bad y e f w).elim
    | some y =>
      obtain ⟨p,b,g⟩ := step (max l (min y r)) (le_max_left _ _) (max_le lr (min_le_right _ _))
      refine ⟨p,b,fun μ hm q h => g μ hm ⟨q,?_⟩⟩
      change l ≤ y ∧ y ≤ 1 ∧ val μ i (l,y) = a at h
      rw [max_eq_right (le_min h.1 lr)]
      rcases le_total y r with e|e
      · rw [min_eq_left e,h.2.2]
      rw [min_eq_right e]
      have nn : 0 ≤ val μ i (r,y) := measureReal_nonneg
      linarith [splitval hm i lr e,(ha μ hm q).2,h.2.2]
  choose next b g using branch
  refine ⟨.cut i l a next,b,fun μ hm q => ?_⟩
  rw [cake_budget_guarantee]
  simp only [Nat.add_le_add_iff_right]
  exact ⟨fun _ => ⟨lo,feasible μ hm q⟩,
    fun y h1 h2 e => g (some y) μ hm q ⟨h1,h2,e⟩,g none μ hm q⟩

lemma reveal (i : Fin n) {l r a : ℝ} (lo : 0 ≤ l) (lr : l ≤ r) (hi : r ≤ 1)
    (ha : ∀ μ, is_cake_profile μ → P μ → 0 ≤ a ∧ a ≤ val μ i (l,r))
    (step : ∀ x, l ≤ x → x ≤ r → ∀ v : Row n, v i = a →
      Win ε C B d (fun μ => P μ ∧ ∀ j, val μ j (l,x) = v j)) :
    Win ε C (B+1) (d+n) P := by
  let S := (Finset.univ : Finset (Fin n)).erase i
  have e : S.card + 1 = n := by
    simpa [S] using Finset.card_erase_add_one (Finset.mem_univ i)
  rw [show d+n = d+S.card+1 by omega]
  apply safeMark i lo lr hi ha
  intro x hx hy
  apply collect S l x
  intro v
  apply (step x hx hy (Function.update v i a) (by simp)).relax
  rintro μ _ ⟨⟨q,h⟩,w⟩
  refine ⟨q,fun j => ?_⟩
  by_cases e : j = i
  · subst j; simpa using h
  rw [Function.update_of_ne e]
  exact w j (Finset.mem_erase.mpr ⟨e,Finset.mem_univ _⟩)

def records (t : ℕ → ℝ) (s : List (Row n)) (μ : Measures n) :=
  ∀ (l : ℕ) (h : l < s.length) (i : Fin n), val μ i (t l,t (l+1)) = s[l] i

lemma existsBound (g : Fin m → Fin k) (q : ℕ) :
    ∃ j : ℕ, ∀ hj : j < m, q ≤ (g ⟨j,hj⟩).val := by
  exact ⟨m,fun h => (Nat.lt_irrefl _ h).elim⟩

open scoped Classical in
def cutoff (g : Fin m → Fin k) (q : ℕ) := Nat.find (existsBound g q)

variable {g : Fin m → Fin k}

lemma cutoff_le (g : Fin m → Fin k) (q : ℕ) : cutoff g q ≤ m := by
  classical
  exact Nat.find_min' (existsBound g q) (fun h => (Nat.lt_irrefl _ h).elim)

lemma cutoff_mono (g : Fin m → Fin k) : Monotone (cutoff g) := by
  classical
  intro p q h
  unfold cutoff
  exact Nat.find_mono (fun _ h' hj => h.trans (h' hj))

lemma before (hg : Monotone g) (q : ℕ) (l : Fin m) :
    l.val < cutoff g q ↔ (g l).val < q := by
  classical
  rw [←not_le,←not_le]
  apply not_congr
  constructor
  · intro h
    exact le_trans (Nat.find_spec (existsBound g q) (lt_of_le_of_lt h l.isLt))
      (hg (show (⟨cutoff g q,lt_of_le_of_lt h l.isLt⟩ : Fin m) ≤ l from h))
  intro h
  exact Nat.find_min' (existsBound g q) (fun _ => h)

lemma cutoff_zero (g : Fin m → Fin k) : cutoff g 0 = 0 := by
  classical
  exact Nat.eq_zero_of_le_zero (Nat.find_min' (existsBound g 0) (fun _ => Nat.zero_le _))

lemma cutoff_end (g : Fin m → Fin k) : cutoff g k = m := by
  classical
  apply le_antisymm (cutoff_le g k)
  by_contra! h
  exact (not_le_of_gt (g ⟨cutoff g k,h⟩).isLt) (Nat.find_spec (existsBound g k) h)

lemma sumBefore (f : ℕ → ℝ) (r : ℕ) (hr : r ≤ m) :
    (∑ l : Fin m, if l.val < r then f l.val else 0) = ∑ l ∈ range r, f l := by
  rw [Fin.sum_univ_eq_sum_range (fun l => if l < r then f l else 0)]
  calc
    _ = ∑ l ∈ range r, if l < r then f l else 0 := by
      symm
      apply sum_subset (range_mono hr)
      intro j _ h
      exact if_neg (fun e => h (mem_range.mpr e))
    _ = _ := sum_congr rfl (fun _ h => if_pos (mem_range.mp h))

variable {μ : Measures n} {t : ℕ → ℝ} {s : List (Row n)}

lemma prefixVal (hm : is_cake_profile μ) (mt : Monotone t) (i : Fin n) (r : ℕ) :
    val μ i (t 0,t r) = ∑ l ∈ range r, val μ i (t l,t (l+1)) := by
  induction r with
  | zero =>
    obtain ⟨ha,hb,_⟩ := hm i
    simp [TwoIntervals.val,Measure.real]
  | succ r ih =>
    rw [sum_range_succ,←ih]
    exact (splitval hm i (mt (Nat.zero_le r)) (mt (Nat.le_succ r))).symm

lemma untilBlock (hm : is_cake_profile μ) (mt : Monotone t) (w : records t s μ)
    {g : Fin s.length → Fin k} (hg : Monotone g) (i : Fin n) (q : ℕ) :
    val μ i (t 0,t (cutoff g q)) =
      ∑ l : Fin s.length, if (g l).val < q then s.get l i else 0 := by
  rw [prefixVal hm mt,←sumBefore _ _ (cutoff_le g q)]
  apply sum_congr rfl
  intro l _
  simp only [before hg,w _ l.isLt i,List.get_eq_getElem]

lemma oneBlock (hm : is_cake_profile μ) (mt : Monotone t) (w : records t s μ)
    {g : Fin s.length → Fin k} (hg : Monotone g) (i : Fin n) (r : Fin k) :
    val μ i (t (cutoff g r),t (cutoff g (r.val+1))) =
      ∑ l : Fin s.length, if g l = r then s.get l i else 0 := by
  have h := splitval hm i (mt (Nat.zero_le (cutoff g r)))
    (mt (cutoff_mono g (Nat.le_succ r.val)))
  rw [eq_sub_of_add_eq' h,untilBlock hm mt w hg,untilBlock hm mt w hg,←sum_sub_distrib]
  apply sum_congr rfl
  intro l _
  rcases lt_trichotomy (g l) r with e|e|e
  · rw [if_pos (show (g l).val < r.val+1 by omega),if_pos (show (g l).val < r.val from e),
      if_neg e.ne,sub_self]
  · simp [e]
  · rw [if_neg (show ¬(g l).val < r.val+1 by omega),if_neg (show ¬(g l).val < r.val by omega),
      if_neg e.ne',sub_zero]

lemma bundle (hm : is_cake_profile μ) (mt : Monotone t) (w : records t s μ)
    {g : Fin s.length → Fin k} (hg : Monotone g) (o : Fin k → Fin n) (i j : Fin n) :
    cake_piece_value μ k (fun r => t (cutoff g r)) o i j =
      ∑ l : Fin s.length, if o (g l) = j then s.get l i else 0 := by
  rw [cake_piece_value,←sum_fiberwise Finset.univ g (fun l => if o (g l) = j then s.get l i else 0)]
  apply sum_congr rfl
  intro r _
  change (if o r = j then val μ i (t (cutoff g r),t (cutoff g (r.val+1))) else 0) = _
  rw [oneBlock hm mt w hg,←sum_filter]
  split_ifs with h
  · apply sum_congr rfl
    intro l hl
    rw [(mem_filter.mp hl).2,h,if_pos rfl]
  · symm
    apply sum_eq_zero
    intro l hl
    rw [(mem_filter.mp hl).2,if_neg h]

lemma stop (z : t 0 = 0) (o' : t s.length = 1) (mt : Monotone t)
    (h : cake_mass_stop ε C s) : Win ε C B d (records t s) := by
  obtain ⟨k,g,o,hg,b,e⟩ := h
  refine ⟨.leaf k (fun r => t (cutoff g r)) o,by simp [rw_cake_queries_le],?_⟩
  intro μ hm w
  rw [cake_budget_guarantee]
  refine ⟨Nat.zero_le _,by rw [cutoff_zero,z],by rw [cutoff_end,o'],?_,b,?_⟩
  · exact fun j _ => mt (cutoff_mono g (Nat.le_succ j))
  intro i j
  rw [bundle hm mt w hg,bundle hm mt w hg]
  exact e i j

def ins (t : ℕ → ℝ) (c : ℕ) (x : ℝ) (j : ℕ) : ℝ :=
  if j ≤ c then t j else if j = c+1 then x else t (j-1)

lemma insLeft {j c : ℕ} {x : ℝ} (h : j ≤ c) : ins t c x j = t j := if_pos h

lemma insHere {c : ℕ} {x : ℝ} : ins t c x (c+1) = x := by simp [ins]

lemma insRight {j c : ℕ} {x : ℝ} (h : c < j) : ins t c x (j+1) = t j := by
  simp [ins,show ¬j+1 ≤ c by omega,h.ne']

lemma insMono (mt : Monotone t) {c : ℕ} {x : ℝ} (lo : t c ≤ x) (hi : x ≤ t (c+1)) :
    Monotone (ins t c x) := by
  apply monotone_nat_of_le_succ
  intro j
  rcases lt_trichotomy j c with e|e|e
  · rw [insLeft e.le,insLeft e]
    exact mt (Nat.le_succ j)
  · subst j
    rw [insLeft le_rfl,insHere]
    exact lo
  rw [insRight e]
  by_cases h : j = c+1
  · rw [h,insHere]
    exact hi
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  rw [insRight (by omega)]
  exact mt (Nat.le_succ v)

variable {L R : List (Row n)} {u v : Row n}

lemma center (w : records t (L ++ u :: R) μ) (i : Fin n) :
    val μ i (t L.length,t (L.length+1)) = u i := by
  have h := w L.length (by simp) i
  rw [List.getElem_append_right le_rfl,getElem_congr_idx (Nat.sub_self L.length),List.getElem_cons_zero] at h
  exact h

lemma refined (hm : is_cake_profile μ) (w : records t (L ++ u :: R) μ)
    {x : ℝ} (lo : t L.length ≤ x) (hi : x ≤ t (L.length+1))
    (e : ∀ i, val μ i (t L.length,x) = v i) :
    records (ins t L.length x) (L ++ v :: (u-v) :: R) μ := by
  intro j hj i
  simp only [List.length_append,List.length_cons] at hj
  rcases lt_trichotomy j L.length with lt|eq|gt
  · have h := w j (by simp; omega) i
    rw [List.getElem_append_left lt] at h
    rw [insLeft lt.le,insLeft lt,List.getElem_append_left lt]
    exact h
  · subst j
    rw [insLeft le_rfl,insHere,List.getElem_append_right le_rfl,getElem_congr_idx (Nat.sub_self L.length),List.getElem_cons_zero]
    exact e i
  rw [insRight gt,List.getElem_append_right gt.le]
  by_cases he : j = L.length+1
  · subst j
    rw [insHere,getElem_congr_idx (Nat.add_sub_cancel_left L.length 1),List.getElem_cons_succ,List.getElem_cons_zero,Pi.sub_apply]
    rw [eq_sub_of_add_eq' (splitval hm i lo hi),e,center w]
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have lt : L.length < a := by omega
  have h := w a (by simp; omega) i
  rw [List.getElem_append_right lt.le] at h
  rw [insRight lt,getElem_congr_idx (Nat.succ_sub lt.le),List.getElem_cons_succ]
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (show a - L.length ≠ 0 by omega)
  rw [getElem_congr_idx hb,List.getElem_cons_succ] at h ⊢
  exact h

lemma compile {B : ℕ} (h : cake_mass_split_game ε C B s) (z : t 0 = 0) (o : t s.length = 1)
    (mt : Monotone t) : Win ε C B (n*B) (records t s) := by
  induction B generalizing s t with
  | zero => exact stop z o mt h
  | succ B ih =>
    rcases h with stopNow|⟨L,u,R,rfl,i,a,al,ah,next⟩
    · exact stop z o mt stopNow
    rw [Nat.mul_succ]
    apply reveal i (l := t L.length) (r := t (L.length+1)) (a := a)
    · rw [←z]; exact mt (Nat.zero_le _)
    · exact mt (Nat.le_succ _)
    · rw [←o]; exact mt (by simp)
    · intro μ _ w
      rw [center w]
      exact ⟨al,ah⟩
    intro x lo hi v vi
    by_cases real : ∃ μ, is_cake_profile μ ∧
        (records t (L ++ u :: R) μ ∧ ∀ j, val μ j (t L.length,x) = v j)
    · obtain ⟨μ,hm,w,e⟩ := real
      have hv : ∀ j, 0 ≤ v j ∧ v j ≤ u j := by
        intro j
        rw [←e j,←center w j,←splitval hm j lo hi]
        exact ⟨measureReal_nonneg,le_add_of_nonneg_right measureReal_nonneg⟩
      have start : ins t L.length x 0 = 0 := by rw [insLeft (Nat.zero_le _),z]
      have last : ins t L.length x (L ++ v :: (u-v) :: R).length = 1 := by
        rw [show (L ++ v :: (u-v) :: R).length = (L ++ u :: R).length + 1 by
          simp only [List.length_append,List.length_cons]; omega]
        rw [insRight (by simp),o]
      apply (ih (next v vi hv) start last (insMono mt lo hi)).relax
      exact fun _ hm' q => refined hm' q.1 lo hi q.2
    exact impossible i real

end
end CakeMassCompile

/-- A winning strategy in the discrete mass split game compiles into a safe Robertson-Webb cake cutting protocol of depth at most n*B on all cake profiles. -/
theorem cake_mass_split_game_to_protocol (n B : ℕ) (C : WithTop ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (h : cake_mass_split_game ε C B [fun _ : Fin n => (1 : ℝ)]) :
    ∃ p : RwCakeProtocol n, rw_cake_queries_le (n*B) p ∧
      ∀ μ, is_cake_profile μ → cake_budget_guarantee ε C true μ p (fun _ b => b ≤ B) := by
  let t : ℕ → ℝ := fun r => r
  have mt : Monotone t := fun i j hij => Nat.cast_le.mpr hij
  obtain ⟨p,b,g⟩ := CakeMassCompile.compile h (t := t) (by simp [t]) (by simp [t]) mt
  refine ⟨p,b,fun μ hm => g μ hm ?_⟩
  intro j hj i
  have e : j = 0 := by simpa using hj
  subst j
  simp [t,TwoIntervals.val,MeasureTheory.Measure.real,(hm i).2.2]
