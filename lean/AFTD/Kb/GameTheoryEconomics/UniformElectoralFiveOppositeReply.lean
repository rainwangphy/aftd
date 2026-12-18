import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsUniformElectoralSpe
import AFTD.Kb.GameTheoryEconomics.IsValidCandidateAction
import AFTD.Kb.GameTheoryEconomics.UniformElectoralPayoff
import AFTD.Kb.GameTheoryEconomics.UniformElectoralShare
import AFTD.Kb.GameTheoryEconomics.SequentialElectoralPlay

/-!
# uniform_electoral_five_opposite_reply

Topic: equilibria   Node: 425c0eb92233

Provenance: helper lemma. OP-3782. Uniform version of the election in arXiv:2612.23214, Section 2 and Section 4.5, Remark 3. Its nonuniform five-player example excludes this outcome. It leaves the uniform question open. This is part of an existence proof for the median outcome. Exact checks of candidate replies in experiments 66994 and 66995 motivated the proof.

For any position x in the unit interval other than the median, there is a valid position y opposite x across the median with the following properties. The two positions, ordered as left and right, satisfy UEl.counter. This means the right position is (3+2l)/4 if the left position l is below 1/6, or (3−2l)/4 if l is at least 1/6, or one of these rules holds after reflection about the median. In the uniform election with entrants 1/2, x and y, the payoff of y is at least one half. It is one if x lies in [1/6,5/6].
-/

namespace UEl
noncomputable section
abbrev sh := uniform_electoral_share
def win (xs : List ℝ) (a : ℝ) : Prop := ∀ t ∈ xs, sh xs t ≤ sh xs a
def solo (xs : List ℝ) (a : ℝ) : Prop :=
  ∀ t ∈ xs, sh (xs ++ [a]) t < sh (xs ++ [a]) a
def value (xs : List ℝ) (a : ℝ) : ℝ :=
  if xs.all (fun y => decide (sh xs y ≤ sh xs a)) then
    1 / ((xs.map (sh xs)).count (sh xs a) : ℝ)
  else -1
lemma val_win {xs : List ℝ} {a : ℝ} (h : 0 ≤ value xs a) : win xs a := by
  unfold value at h
  split at h
  · rename_i g
    simpa [List.all_eq_true,win] using g
  · norm_num at h

lemma val_of_win {xs : List ℝ} {a : ℝ} (h : win xs a) :
    value xs a = 1 / ((xs.map (sh xs)).count (sh xs a) : ℝ) := by
  have e : (xs.all fun y => decide (sh xs y ≤ sh xs a)) = true := by
    simpa [List.all_eq_true,win] using h
  exact if_pos e

lemma val_solo {xs : List ℝ} {a : ℝ} (h : solo xs a) :
    value (xs ++ [a]) a = 1 := by
  have w : win (xs ++ [a]) a := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact (h t ht).le
    rw [List.mem_singleton.mp ht]
  rw [val_of_win w,List.map_append,List.count_append]
  have z : (xs.map (sh (xs ++ [a]))).count (sh (xs ++ [a]) a) = 0 := by
    rw [List.count_eq_zero]
    rintro ha
    obtain ⟨t,ht,e⟩ := List.mem_map.mp ha
    exact (h t ht).ne e
  simp [z]

lemma val_pair {xs : List ℝ} {u v : ℝ}
    (g : win (xs ++ [u,v]) u) (h : win (xs ++ [u,v]) v) :
    value (xs ++ [u,v]) v < 1 := by
  have e := le_antisymm (h u (by simp)) (g v (by simp))
  rw [val_of_win h,List.map_append,List.count_append]
  simp only [List.map_cons,List.map_nil,e,List.count_cons_self,List.count_nil]
  rw [div_lt_iff₀ (by positivity)]
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) ((xs.map (sh (xs ++ [u,v]))).count (sh (xs ++ [u,v]) v))]

lemma perm {xs ys : List ℝ} (p : xs.Perm ys) : sh xs = sh ys := by
  funext a
  let L := fun y t : ℝ => if y < a then max ((a+y)/2) t else t
  let R := fun y t : ℝ => if a < y then min ((a+y)/2) t else t
  let : LeftCommutative L := ⟨by
    intro x y t
    unfold L
    split_ifs <;> first | rfl | exact max_left_comm _ _ _⟩
  let : LeftCommutative R := ⟨by
    intro x y t
    unfold R
    split_ifs <;> first | rfl | exact min_left_comm _ _ _⟩
  change (xs.foldr R 1 - xs.foldr L 0) / (xs.count a : ℝ) =
    (ys.foldr R 1 - ys.foldr L 0) / (ys.count a : ℝ)
  rw [p.foldr_eq (f := R),p.foldr_eq (f := L),p.count_eq]
lemma val_perm {xs ys : List ℝ} (p : xs.Perm ys) (a : ℝ) : value xs a = value ys a := by
  unfold value
  rw [perm p,p.all_eq,(p.map _).count_eq]


lemma mi (a b c : ℝ) :
    min ((a+b)/2) ((a+c)/2) = if b < c then (a+b)/2 else (a+c)/2 := by
  split
  · apply min_eq_left; linarith
  · apply min_eq_right; linarith
lemma ma (a b c : ℝ) :
    max ((a+b)/2) ((a+c)/2) = if c < b then (a+b)/2 else (a+c)/2 := by
  split
  · apply max_eq_left; linarith
  · apply max_eq_right; linarith
lemma mi1 {a b : ℝ} (h : a ≤ 1) (k : b ≤ 1) :
    min ((a+b)/2) 1 = (a+b)/2 := min_eq_left (by linarith)
lemma ma0 {a b : ℝ} (h : 0 ≤ a) (k : 0 ≤ b) :
    max ((a+b)/2) 0 = (a+b)/2 := max_eq_left (by linarith)
lemma ltinfo {a b : ℝ} (h : a < b) : a < b ∧ ¬ b < a ∧ a ≠ b ∧ b ≠ a :=
  ⟨h,not_lt.mpr h.le,h.ne,h.ne'⟩


abbrev m : ℝ := 1/2
lemma ml : 0 ≤ m := by norm_num [m]
lemma mr : m ≤ 1 := by norm_num [m]

def good (x y : ℝ) : Prop :=
  (6*x < 1 ∧ 4*y = 3+2*x) ∨ (6*x ≥ 1 ∧ 4*y = 3-2*x) ∨
  (6*(1-y) < 1 ∧ 4*x = 2*y-1) ∨ (6*(1-y) ≥ 1 ∧ 4*x = 3-2*y)

def counter (x y : ℝ) : Prop :=
  0 ≤ x ∧ x < m ∧ m < y ∧ y ≤ 1 ∧ good x y

abbrev choice (x : ℝ) := 0 ≤ x ∧ x ≤ 1

noncomputable def lower (x y t : ℝ) := if y < x then max ((x+y)/2) t else t
noncomputable def upper (x y t : ℝ) := if x < y then min ((x+y)/2) t else t
lemma sh3 (a b c z : ℝ) : sh [a,b,c] z =
    (upper z a (upper z b (upper z c (1))) -
     lower z a (lower z b (lower z c (0)))) /
    (([a,b,c] : List ℝ).count z : ℝ) := rfl
lemma sh4 (a b c d z : ℝ) : sh [a,b,c,d] z =
    (upper z a (upper z b (upper z c (upper z d (1)))) -
     lower z a (lower z b (lower z c (lower z d (0))))) /
    (([a,b,c,d] : List ℝ).count z : ℝ) := rfl
lemma sh5 (a b c d e z : ℝ) : sh [a,b,c,d,e] z =
    (upper z a (upper z b (upper z c (upper z d (upper z e (1))))) -
     lower z a (lower z b (lower z c (lower z d (lower z e (0)))))) /
    (([a,b,c,d,e] : List ℝ).count z : ℝ) := rfl


lemma low_self (a t : ℝ) : lower a a t = t := if_neg (lt_irrefl a)
lemma up_self (a t : ℝ) : upper a a t = t := if_neg (lt_irrefl a)

lemma between {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (e : a < b) :
    a ≠ b ∧ b ≠ a ∧
    (∀ t, lower a b t = t) ∧ (∀ t, lower b a t = max ((b+a)/2) t) ∧
    (∀ t, upper a b t = min ((a+b)/2) t) ∧ (∀ t, upper b a t = t) ∧
    (max ((b+a)/2) 0 = (b+a)/2) ∧ (min ((a+b)/2) 1 = (a+b)/2) ∧
    (∀ c : ℝ, max ((c+a)/2) ((c+b)/2) = (c+b)/2) ∧
    (∀ c : ℝ, min ((c+a)/2) ((c+b)/2) = (c+a)/2) ∧
    (∀ c : ℝ, max ((c+b)/2) ((c+a)/2) = (c+b)/2) ∧
    (∀ c : ℝ, min ((c+b)/2) ((c+a)/2) = (c+a)/2) :=
  ⟨e.ne,e.ne',fun _ => if_neg e.not_gt,fun _ => if_pos e,
    fun _ => if_pos e,fun _ => if_neg e.not_gt,
    max_eq_left (by linarith),min_eq_left (by linarith),
    fun _ => max_eq_right (by linarith),fun _ => min_eq_left (by linarith),
    fun _ => max_eq_left (by linarith),fun _ => min_eq_right (by linarith)⟩

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2400000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

lemma formula {x y : ℝ} (hx0 : 0 ≤ x) (oxm : x < m) (omy : m < y) (hy1 : y ≤ 1) :
    sh [m,x,y] m = (y-x)/2 ∧ sh [m,x,y] x = (x+m)/2 ∧ sh [m,x,y] y = 1-(y+m)/2 := by
  have hm0 := ml
  have hm1 := mr
  have hx1 := oxm.le.trans hm1
  have hy0 := hm0.trans omy.le
  simp (disch := assumption) only [sh,uniform_electoral_share,List.foldr_cons,
    List.foldr_nil,List.count_cons,List.count_nil,beq_iff_eq,mi1,ma0,mi,ma,
    lt_self_iff_false, if_true, if_false,Nat.cast_add,Nat.cast_zero,Nat.cast_one,
    add_zero, zero_add,div_one, sub_zero, and_true, true_and, le_refl, ltinfo oxm, ltinfo (oxm.trans omy), ltinfo omy]
  ring

lemma reply {x : ℝ} (hx : choice x) (hne : x ≠ m) :
    ∃ y, choice y ∧ (counter x y ∨ counter y x) ∧ 1/2 ≤ value [m,x,y] y ∧
      (6*x ≥ 1 ∧ 6*(1-x) ≥ 1 → value [m,x,y] y = 1) := by
  obtain ⟨hx0,hx1⟩ := hx
  rcases lt_or_gt_of_ne hne with oxm|omx
  · by_cases hs : 6*x < 1
    · let y := (3+2*x)/4
      have hy : m < y := by unfold y m; linarith
      have hy1 : y ≤ 1 := by unfold y; linarith
      refine ⟨y,⟨ml.trans hy.le,hy1⟩,.inl ⟨hx0,oxm,hy,hy1,.inl ⟨hs,by unfold y;ring⟩⟩,?_,?_⟩
      · obtain ⟨a,b,c⟩ := formula hx0 oxm hy hy1
        have e : (y-x)/2 = 1-(y+m)/2 := by unfold y m; ring
        have f : (x+m)/2 < 1-(y+m)/2 := by unfold y m; linarith
        norm_num [value,a,b,c,e,f.le,f.ne]
      · rintro ⟨h,_⟩; linarith
    · let y := (3-2*x)/4
      have hy : m < y := by unfold y; unfold m at *; linarith
      have hy1 : y ≤ 1 := by unfold y; linarith
      refine ⟨y,⟨ml.trans hy.le,hy1⟩,.inl ⟨hx0,oxm,hy,hy1,.inr (.inl ⟨le_of_not_gt hs,
        by unfold y;ring⟩)⟩,?_⟩
      have one : value [m,x,y] y = 1 := by
        apply val_solo (xs:=[m,x])
        obtain ⟨a,b,c⟩ := formula hx0 oxm hy hy1
        simp only [solo,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,List.cons_append,
          List.nil_append,a,b,c]
        unfold y m
        unfold m at oxm
        constructor <;> linarith
      exact ⟨by rw [one];norm_num,fun _ => one⟩
  · have e (y : ℝ) : value [m,x,y] y = value [m,y,x] y :=
      val_perm (List.Perm.cons m (List.Perm.swap y x [])) _
    by_cases hs : 6*(1-x) < 1
    · let y := (2*x-1)/4
      have hy : y < m := by unfold y m; linarith
      have hy0 : 0 ≤ y := by unfold y; linarith
      refine ⟨y,⟨hy0,hy.le.trans mr⟩,.inr ⟨hy0,hy,omx,hx1,.inr (.inr (.inl
        ⟨hs,by unfold y;ring⟩))⟩,?_,?_⟩
      · rw [e]
        obtain ⟨a,b,c⟩ := formula hy0 hy omx hx1
        have g : (x-y)/2 = (y+m)/2 := by unfold y m; ring
        have f : 1-(x+m)/2 < (y+m)/2 := by unfold y m; linarith
        norm_num [value,a,b,c,g,f.le,f.ne]
      · rintro ⟨_,h⟩; linarith
    · let y := (3-2*x)/4
      have hy : y < m := by unfold y; unfold m at *; linarith
      have hy0 : 0 ≤ y := by unfold y; linarith
      refine ⟨y,⟨hy0,hy.le.trans mr⟩,.inr ⟨hy0,hy,omx,hx1,.inr (.inr (.inr
        ⟨le_of_not_gt hs,by unfold y;ring⟩))⟩,?_⟩
      have one : value [m,x,y] y = 1 := by
        apply val_solo (xs:=[m,x])
        obtain ⟨a,b,c⟩ := formula hy0 hy omx hx1
        have pr : sh [m,x,y] = sh [m,y,x] :=
          perm (List.Perm.cons m (List.Perm.swap y x []))
        simp only [solo,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,List.cons_append,
          List.nil_append,pr,a,b,c]
        unfold y m
        unfold m at omx
        constructor <;> linarith
      exact ⟨by rw [one];norm_num,fun _ => one⟩

end
end UEl

theorem uniform_electoral_five_opposite_reply {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hne : x ≠ 1/2) :
    ∃ y, (0 ≤ y ∧ y ≤ 1) ∧ (UEl.counter x y ∨ UEl.counter y x) ∧
      1/2 ≤ UEl.value [1/2,x,y] y ∧
      (6*x ≥ 1 ∧ 6*(1-x) ≥ 1 → UEl.value [1/2,x,y] y = 1) := UEl.reply hx hne
