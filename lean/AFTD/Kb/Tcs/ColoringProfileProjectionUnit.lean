import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionWindow
import AFTD.Kb.Tcs.ColoringProfileProjectionExposed
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileProjectionLower
import AFTD.Kb.Tcs.ColoringProfileProjectionQuadratic
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.ColoringProfileIndepRecurrence
import AFTD.Kb.Tcs.ColoringProfileRunningToNested
import AFTD.Kb.Tcs.ColoringProfileProjectionDeficit
import AFTD.Kb.Tcs.GraphIndepPoly

/-!
# coloring_profile_projection_unit

Topic: information   Node: 657e504fdfd3

Provenance: helper lemma. OP-4256, IN-3388. Toward coloring_profile_projection_adjacent and coloring_profile_nested_shared_optimum for unequal sizes, using the vertex deletion method of OP-3937. Related questions in arXiv:2612.27023 Theorem IV.13 and arXiv:2612.29650 Theorem 11. Remove the output caps in the two terminal unit updates. At a cap failure the least budget uses zero hits. Minimize the two-row deficit over size-preserving replacements and merge one compatible pair of columns at a time. Combine the resulting inequality with quadratic demotion in the orientation with larger first charge. A scalar cutoff splits the two resulting inequalities. Positivity of the terminal discriminants follows by expanding homogeneous polynomials on rectangles. See experiments 91685 and 91709.

Let F be a finite set of rows on Fin n with ColoringProjection.Budget z F E at z>0. Append R,S,T, and let r satisfy IsGraphIndepRadius for the covered graph of the resulting family. Every row of F has cardinality at most that of R. Write s,t,u for the respective cardinalities of R,S,T times z. Assume 2z≤s≤t≤u<1. Suppose there exists a real A with E+l≤(1−s+l)(A+l) for every nonnegative integer multiple l of z at most s, and A+k≤(1−t+k)(1−u+k) for every nonnegative integer multiple k of z at most t. Then z≤r.
-/

namespace ColoringUnit
open Finset ColoringHigh ColoringCritical ColoringProjection
noncomputable section

variable {n : ℕ} {F : Finset (Finset (Fin n))} {R S T : Finset (Fin n)}
  {z E A L s t u : ℝ}

def stable (F : Finset (Finset (Fin n))) (T : Finset (Fin n)) (z B : ℝ) : Prop :=
  ∀ f : Finset (Fin n) → Finset (Fin n), (∀ R ∈ F, (f R).card = R.card) →
    OnQueries (F.image f) T z B

def Range (z s A w : ℝ) : Prop :=
  ((1-s)*A ≤ s+z ∧ A ≤ (1-s)^2 ∧ w ≤ 2-8*A/3) ∨
  ((1-s)*((1-s)*A) ≤ s+z ∧ w ≤ 1-A)

def extend (n : ℕ) : Prop :=
  ∀ {F : Finset (Finset (Fin n))} {R T : Finset (Fin n)} {z A : ℝ},
    let s := (R.card:ℝ)*z
    0 < z → 2*z ≤ s → s+A ≤ 1 → s+z < A →
    Range z s A ((T.card:ℝ)*z) →
    stable F (T ∪ R) z ((1-s)*A) → OnQueries (insert R F) T z A

def step (z E A s : ℝ) : Prop :=
  ∀ l : ℝ, grid z l → l ≤ s → E+l ≤ (1-s+l)*(A+l)

lemma replay (bd : Budget z F E) (f : Finset (Fin n) → Finset (Fin n))
    (hf : ∀ R ∈ F, (f R).card = R.card) : Budget z (F.image f) E := by
  induction bd with
  | empty => rw [image_empty]; exact Budget.empty
  | @add F R E A b al ih =>
    rw [image_insert]
    exact Budget.add (ih fun U hu => hf _ (mem_insert_of_mem hu))
      (by rwa [hf R (mem_insert_self _ _)])

lemma ceiling (zp : 0 < z) (bd : Budget z F E) (sn : 0 ≤ s)
    (sz : ∀ U ∈ F, (U.card:ℝ)*z ≤ s) : E ≤ s+z := by
  cases bd with
  | empty => exact add_nonneg sn zp.le
  | @add F R B A b al =>
    exact al.2.2.1.trans (add_le_add (sz _ (mem_insert_self _ _)) le_rfl)

lemma zeroLoad (sn : 0 ≤ s) (h : step z E A s) : E ≤ (1-s)*A := by
  simpa using h 0 ⟨0,by simp⟩ sn

lemma reduce (zp : 0 < z) (sn : 0 ≤ s) (sl : s < 1) (al : step z E A s) :
    ∃ B : ℝ, B ≤ A ∧ step z E B s ∧
      (B ≤ s+z ∨ (s+z < B ∧ E = (1-s)*B)) := by
  by_cases lo : A ≤ s+z
  · exact ⟨A,le_rfl,al,Or.inl lo⟩
  have ps := sub_pos.mpr sl
  have gridLarge (B : ℝ) (bs : s+z ≤ B) (be : E ≤ (1-s)*B) : step z E B s := by
    intro l gl _
    linarith only [be,mul_nonneg (gl.nonneg zp)
      (show 0 ≤ B-s by linarith only [bs,zp]),sq_nonneg l]
  by_cases cut : E ≤ (1-s)*(s+z)
  · exact ⟨s+z,le_of_not_ge lo,gridLarge _ le_rfl cut,Or.inl le_rfl⟩
  have ba : E/(1-s) ≤ A := (div_le_iff₀' ps).mpr (zeroLoad sn al)
  have bs : s+z < E/(1-s) := (lt_div_iff₀' ps).mpr (not_le.mp cut)
  have eq : E = (1-s)*(E/(1-s)) := (mul_div_cancel₀ _ ps.ne').symm
  exact ⟨_,ba,gridLarge _ bs.le eq.le,Or.inr ⟨bs,eq⟩⟩

lemma put (ext : extend n) (zp : 0 < z) (zl : z < 1)
    (sn : s = (R.card:ℝ)*z) (sz : 2*z ≤ s) (sl : s < 1)
    (cap : s+A ≤ 1) (al : step z E A s)
    (piece : A ≤ s+z ∨ (s+z < A ∧ E = (1-s)*A))
    (room : E = (1-s)*A → s+z < A → Range z s A ((T.card:ℝ)*z))
    (old : stable F (T ∪ R) z E) : OnQueries (insert R F) T z A := by
  subst s
  rcases piece with good|⟨bad,eq⟩
  · have q := old id (fun _ _ => rfl)
    rw [image_id] at q
    apply insertCap zp zl q
    refine ⟨sl,cap,good,?_⟩
    intro i hi
    have ir : i ≤ R.card := hi.trans (card_le_card inter_subset_right)
    have b := al ((i:ℝ)*z) ⟨i,rfl⟩ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ir) zp.le)
    linarith only [b]
  exact ext zp sz cap bad (room eq bad) (by rwa [← eq])

lemma area (zp : 0 < z) (sz : 2*z ≤ s) (st : s ≤ t) (tu : t ≤ u)
    (ul : u < 1) (cap : (1-s)*A ≤ s+z) (ap : s+z < A)
    (al : A ≤ (1-t)*(1-u)) : A ≤ (1-s)^2 ∧ t+u ≤ 2-8*A/3 := by
  have sp : 0 < s := by linarith only [zp,sz]
  have an : 0 < A := by linarith only [ap,sp,zp]
  have top : A ≤ (1-s)^2 := by
    rw [sq]
    exact al.trans (mul_le_mul (by linarith only [st]) (by linarith only [st,tu])
      (by linarith only [ul]) (by linarith only [ul,st,tu]))
  have cut : A ≤ 9/16 := by
    by_contra! gt
    have lower : 1/4 < s := by
      linarith only [mul_lt_mul_of_pos_left gt
        (show 0 < 1-s by linarith only [ul,st,tu]),cap,sz]
    linarith only [top,mul_nonneg (sub_nonneg.mpr lower.le)
      (show 0 ≤ 7/4-s by linarith only [ul,st,tu]),gt]
  refine ⟨top,?_⟩
  have gap : (8*A/3)^2 ≤ (2-t-u)^2 := by
    linarith only [mul_le_mul_of_nonneg_right cut an.le,al,sq_nonneg (t-u)]
  have pos : 0 ≤ 2-t-u := by linarith only [tu,ul]
  have h := le_of_sq_le_sq gap pos
  linarith only [h]

lemma two (ext : extend n) (zp : 0 < z) (zl : z < 1)
    (bd : Budget z F E) (sz : 2*z ≤ (R.card:ℝ)*z)
    (eb : E ≤ (R.card:ℝ)*z+z) (st : (R.card:ℝ)*z ≤ (S.card:ℝ)*z)
    (tu : (S.card:ℝ)*z ≤ (T.card:ℝ)*z) (ul : (T.card:ℝ)*z < 1)
    (front : step z E A ((R.card:ℝ)*z)) (back : step z A L ((S.card:ℝ)*z))
    (lim : L ≤ 1-(T.card:ℝ)*z) : OnQueries (insert S (insert R F)) T z L := by
  let s := (R.card:ℝ)*z
  let t := (S.card:ℝ)*z
  let u := (T.card:ℝ)*z
  change 2*z ≤ s at sz
  change E ≤ s+z at eb
  change s ≤ t at st
  change t ≤ u at tu
  change u < 1 at ul
  change L ≤ 1-u at lim
  have sn : 0 ≤ s := by linarith only [zp,sz]
  have tn := sn.trans st
  have tl := tu.trans_lt ul
  have sl := st.trans_lt tl
  obtain ⟨B,ba,hb,cb⟩ := reduce zp sn sl front
  have low := zeroLoad tn back
  have be : B ≤ (1-t)*(1-u) := ba.trans
    (low.trans (mul_le_mul_of_nonneg_left lim (sub_nonneg.mpr tl.le)))
  have sb : s+B ≤ 1 := by
    linarith only [st,be,mul_nonneg (sub_nonneg.mpr tl.le) (tn.trans tu)]
  have bound : (1-t)*B ≤ t+z := by
    rcases cb with h|⟨a,e⟩
    · linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr tl.le),st,
        mul_nonneg tn (add_nonneg sn zp.le)]
    · linarith only [mul_nonneg (sub_nonneg.mpr st)
        (show 0 ≤ B by linarith only [sn,zp,a]),e,eb,st]
  have room (eq : E = (1-s)*B) (hi : s+z < B) : Range z s B (((T ∪ S).card:ℝ)*z) := by
    have cap : (1-s)*B ≤ s+z := eq ▸ eb
    obtain ⟨l,r⟩ := area zp sz st tu ul cap hi be
    have count := mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ) |>.mpr (card_union_le T S)) zp.le
    rw [Nat.cast_add,add_mul] at count
    exact Or.inl ⟨cap,l,count.trans (by rw [add_comm]; exact r)⟩
  have strong : stable (insert R F) (T ∪ S) z B := by
    intro f hf
    rw [image_insert]
    have e : s = ((f R).card:ℝ)*z := by rw [hf R (mem_insert_self _ _)]
    apply put ext zp zl e sz sl sb hb cb room
    have b := replay bd f (fun U hu => hf _ (mem_insert_of_mem hu))
    exact fun g hg => toQueries zp (safe_budget zp zl (replay b g hg)) _
  have second : step z B L t := by
    intro l gl lt
    exact (add_le_add ba le_rfl).trans (back l gl lt)
  obtain ⟨C,cl,hc,cc⟩ := reduce zp tn tl second
  have lc : t+C ≤ 1 := by linarith only [cl,lim,tu]
  have room' (eq : B = (1-t)*C) (_ : t+z < C) : Range z t C u :=
    Or.inr ⟨by rw [← eq]; exact bound,by linarith only [cl,lim]⟩
  have out := put ext zp zl (show t = (S.card:ℝ)*z from rfl) (sz.trans st)
    tl lc hc cc room' strong
  intro W recW
  obtain ⟨pos,ok⟩ := out W recW
  exact ⟨pos,fun G Q gq qt => (ok G Q gq qt).trans cl⟩

lemma scale {q : ℝ} (zp : 0 < z) (qp : 0 < q) (qb : q ≤ 1) (an : 0 ≤ A)
    (h : step z E A s) : step (q*z) (q*E) (q*A) (q*s) := by
  intro x gx xs
  obtain ⟨i,rfl⟩ := gx
  rw [mul_left_comm] at xs ⊢
  have cmp := (mul_le_mul_iff_right₀ qp).mp xs
  have base := h _ ⟨i,rfl⟩ cmp
  have p : 0 ≤ q*(1-q)*(s-(i:ℝ)*z)*(A+(i:ℝ)*z) :=
    mul_nonneg (mul_nonneg (mul_nonneg qp.le (sub_nonneg.mpr qb))
      (sub_nonneg.mpr cmp)) (add_nonneg an (mul_nonneg (Nat.cast_nonneg _) zp.le))
  linarith only [mul_le_mul_of_nonneg_left base qp.le,p]

lemma endBound (hr : IsGraphIndepRadius (coloring_profile_covered_graph (insert T F)) z)
    (bd : OnQueries F T z E) : 1-(T.card:ℝ)*z ≤ E := by
  obtain ⟨W,_,hw⟩ := coloring_profile_indep_recurrence F z
  obtain ⟨W',ev,hw'⟩ := coloring_profile_indep_recurrence (insert T F) z
  have r : Rec F z W := hw
  have r' : Rec (insert T F) z W' := hw'
  obtain ⟨pos,cap⟩ := bd W r
  have eq := eval_row r r' pos univ
  have zero : W' univ = 0 := ev.trans hr.2.1
  rw [zero,univ_inter] at eq
  have tight := (mul_eq_zero.mp eq.symm).resolve_right (pos (univ \ T)).ne'
  have dis : Disjoint (univ \ T) T :=
    disjoint_left.mpr fun _ hx ht => (mem_sdiff.mp hx).2 ht
  have bound := cap (univ \ T) T dis (fun _ hx => hx)
  linarith only [tight,bound]
end
end ColoringUnit

open Finset ColoringHigh ColoringCritical ColoringProjection ColoringUnit in
set_option maxHeartbeats 900000 in
theorem coloring_profile_projection_unit_reduction {n : ℕ} {F : Finset (Finset (Fin n))}
    {R S T : Finset (Fin n)} {z E r : ℝ}
    (hr : IsGraphIndepRadius
      (coloring_profile_covered_graph (insert T (insert S (insert R F)))) r)
    (zp : 0 < z) (bd : Budget z F E)
    (sizes : ∀ U ∈ F, U.card ≤ R.card)
    (ext : ColoringUnit.extend n) :
    let s := (R.card:ℝ)*z
    let t := (S.card:ℝ)*z
    let u := (T.card:ℝ)*z
    2*z ≤ s → s ≤ t → t ≤ u → u < 1 → UnitSlope z E s t u → z ≤ r := by
  intro s t u sz st tu ul unit
  by_contra! sm
  let q := r/z
  have qp : 0 < q := div_pos hr.1 zp
  have qb : q < 1 := (div_lt_one zp).mpr sm
  have eq : q*z = r := div_mul_cancel₀ _ zp.ne'
  have sn : 0 ≤ s := by linarith only [zp,sz]
  have zl : z < 1 := by linarith only [zp,sz,st,tu,ul]
  obtain ⟨en,b⟩ := shrink zp bd qp qb.le
  obtain ⟨A,ha,hb⟩ := unit
  have front : ColoringUnit.step z E A s := ha
  have back : ColoringUnit.step z A (1-u) t := by
    intro l gl lt
    have a := hb l gl lt
    linarith only [a]
  have an : 0 ≤ A := by
    by_contra! bad
    have a := zeroLoad sn front
    exact (not_lt_of_ge (en.trans a)) (mul_neg_of_pos_of_neg
      (show 0 < 1-s by linarith only [st,tu,ul]) bad)
  have fr := ColoringUnit.scale zp qp qb.le an front
  have ba := ColoringUnit.scale zp qp qb.le (sub_nonneg.mpr ul.le) back
  have f (J : Finset (Fin n)) : q*((J.card:ℝ)*z) = (J.card:ℝ)*r := by rw [← eq]; ring
  unfold s at fr
  unfold t at ba
  rw [eq,f R] at fr
  rw [eq,f S] at ba
  rw [eq] at b
  have sc : 2*r ≤ (R.card:ℝ)*r := by rw [← f R,← eq]; linarith only [mul_le_mul_of_nonneg_left sz qp.le]
  have eb := ColoringUnit.ceiling hr.1 b (show 0 ≤ (R.card:ℝ)*r from mul_nonneg (Nat.cast_nonneg _) hr.1.le)
    (fun U hu => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (sizes U hu)) hr.1.le)
  have st' : (R.card:ℝ)*r ≤ (S.card:ℝ)*r := by
    rw [← f R,← f S]; exact mul_le_mul_of_nonneg_left st qp.le
  have tu' : (S.card:ℝ)*r ≤ (T.card:ℝ)*r := by
    rw [← f S,← f T]; exact mul_le_mul_of_nonneg_left tu qp.le
  have ul' : (T.card:ℝ)*r < 1 := by
    rw [← f T]; linarith only [mul_lt_mul_of_pos_left ul qp,qb]
  have lt : q*(1-u) < 1-(T.card:ℝ)*r := by rw [← f T]; unfold u; linarith only [qb]
  exact lt.not_ge (endBound hr (two ext hr.1 (sm.trans zl) b sc eb st' tu' ul' fr ba lt.le))

namespace ColoringMerge
noncomputable section
open Finset ColoringProjection
open ColoringScan (N includeN)

variable {n : ℕ} {F F' : Finset (Finset (Fin n))} {G I D O : Finset (Fin n)}
  {W W' : Finset (Fin n) → ℝ} {z s b : ℝ} {i o : Fin n}

def cost (F : Finset (Finset (Fin n))) (W : Finset (Fin n) → ℝ)
    (z : ℝ) (G I D O : Finset (Fin n)) (s b : ℝ) :=
  let k := (I.card : ℝ)*z
  (1-s-(charge F W z G D-k))*(1-b-(charge F W z G O-k)) -
    k - charge F W z G I - cross F W z G D O

def Minimal (F : Finset (Finset (Fin n))) (W : Finset (Fin n) → ℝ)
    (z : ℝ) (G I D O : Finset (Fin n)) (s b : ℝ) : Prop :=
  ∀ f : Finset (Fin n) → Finset (Fin n), (∀ A ∈ F, (f A).card = A.card) →
    ∀ W', Rec (F.image f) z W' →
      cost F W z G I D O s b ≤ cost (F.image f) W' z G I D O s b

lemma cost_swap (F : Finset (Finset (Fin n))) (W : Finset (Fin n) → ℝ)
    (z : ℝ) (G I D O : Finset (Fin n)) (s b : ℝ) :
    cost F W z G I D O s b = cost F W z G I O D b s := by
  dsimp only [cost]
  rw [cross_reverse F W z G D O,mul_comm (1-s-_)]

lemma Minimal.swap (mn : Minimal F W z G I D O s b) : Minimal F W z G I O D b s := by
  intro f ff W' r'
  rw [cost_swap F W z G I O D b s,cost_swap _ W' z G I O D b s]
  exact mn f ff W' r'

lemma budget_image {E : ℝ} (bd : Budget z F E) (f : Finset (Fin n) → Finset (Fin n))
    (ff : ∀ A ∈ F, (f A).card = A.card) : Budget z (F.image f) E := by
  induction bd with
  | empty => rw [image_empty]; exact Budget.empty
  | @add F R E L bd al ih =>
    rw [image_insert]
    refine Budget.add (ih fun A hA => ff A (mem_insert_of_mem hA)) ?_
    rw [ff R (mem_insert_self _ _)]
    exact al

lemma hasRec (F : Finset (Finset (Fin n))) (z : ℝ) : ∃ W, Rec F z W := by
  classical
  obtain ⟨V,_,r⟩ := coloring_profile_indep_recurrence F z
  exact ⟨V,r⟩

-- Agreement on an induced graph suffices for all the residuals used there.
lemma agree (r : Rec F z W) (r' : Rec F' z W')
    (eq : ∀ x ∈ G, ∀ y ∈ G, y ∈ N F' x ↔ y ∈ N F x)
    (A : Finset (Fin n)) (ag : A ⊆ G) : W' A = W A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with e|⟨x,hx⟩
    · rw [e,r'.1,r.1]
    have u := erase_ssubset hx
    have v : A.erase x \ N F x ⊂ A := Finset.ssubset_of_subset_of_ssubset sdiff_subset u
    have eq' : A.erase x \ N F' x = A.erase x \ N F x := by
      ext y
      by_cases hy : y ∈ A.erase x
      · simp only [mem_sdiff,eq x (ag hx) y (ag (u.1 hy))]
      simp [hy]
    have old := r.2 (A.erase x) x (notMem_erase x A)
    have new := r'.2 (A.erase x) x (notMem_erase x A)
    rw [insert_erase hx] at old new
    rw [new,old,eq',ih _ u (u.1.trans ag),ih _ v (v.1.trans ag)]

lemma rec_unique (r : Rec F z W) (r' : Rec F z W') : W' = W := by
  funext A
  exact agree r r' (G := A) (fun _ _ _ _ => Iff.rfl) A (Subset.refl _)

lemma minimize (r : Rec F z W) (G I D O : Finset (Fin n)) (s b : ℝ) :
    ∃ f : Finset (Fin n) → Finset (Fin n), (∀ A ∈ F, (f A).card = A.card) ∧
    ∃ V, Rec (F.image f) z V ∧ cost (F.image f) V z G I D O s b ≤ cost F W z G I D O s b ∧
      Minimal (F.image f) V z G I D O s b := by
  classical
  choose V hv using fun X : Finset (Finset (Fin n)) => hasRec X z
  let fs := univ.filter (fun f : Finset (Fin n) → Finset (Fin n) =>
    ∀ A ∈ F, (f A).card = A.card)
  have base : id ∈ fs := mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩
  let val := fun f : Finset (Fin n) → Finset (Fin n) =>
    cost (F.image f) (V (F.image f)) z G I D O s b
  obtain ⟨f,hf,lo⟩ := exists_min_image fs val ⟨id,base⟩
  have ff := (mem_filter.mp hf).2
  refine ⟨f,ff,V _,hv _,?_,?_⟩
  · have e := lo id base
    unfold val at e
    rw [image_id,rec_unique r (hv F)] at e
    exact e
  intro g hg U ru
  have comp : g ∘ f ∈ fs := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro A hA
    exact (hg _ (mem_image_of_mem f hA)).trans (ff A hA)
  have e := lo _ comp
  unfold val at e
  rw [← image_image,rec_unique ru (hv ((F.image f).image g))] at e
  exact e

def move (i o : Fin n) (A : Finset (Fin n)) :=
  if o ∈ A then insert i (A.erase o) else A

lemma move_card (sep : o ∉ N F i) (A : Finset (Fin n)) (hA : A ∈ F) :
    (move i o A).card = A.card := by
  by_cases h : o ∈ A
  · have hi : i ∉ A := fun hi => sep (includeN hA hi h)
    have no : i ∉ A.erase o := fun t => hi (mem_erase.mp t).2
    rw [move,if_pos h,card_insert_of_notMem no,card_erase_add_one h]
  rw [move,if_neg h]

lemma move_other {A : Finset (Fin n)} {x : Fin n} (xi : x ≠ i) (xo : x ≠ o) :
    x ∈ move i o A ↔ x ∈ A := by
  by_cases h : o ∈ A <;> simp [move,h,xi,xo]

lemma move_target (i o : Fin n) (A : Finset (Fin n)) :
    i ∈ move i o A ↔ i ∈ A ∨ o ∈ A := by
  by_cases h : o ∈ A <;> simp [move,h]

lemma move_source (io : i ≠ o) (A : Finset (Fin n)) : o ∉ move i o A := by
  by_cases h : o ∈ A <;> simp [move,h,io.symm]

lemma neighbor_iff (F : Finset (Finset (Fin n))) (x y : Fin n) :
    y ∈ N F x ↔ ∃ A ∈ F, x ∈ A ∧ y ∈ A := by
  simp only [N,mem_biUnion,mem_filter,id_eq,and_assoc]

lemma neighbor_move (F : Finset (Finset (Fin n))) (i o x y : Fin n) :
    y ∈ N (F.image (move i o)) x ↔ ∃ A ∈ F, x ∈ move i o A ∧ y ∈ move i o A := by
  rw [neighbor_iff]
  constructor
  · rintro ⟨B,hB,hx,hy⟩
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hB
    exact ⟨A,hA,hx,hy⟩
  rintro ⟨A,hA,hx,hy⟩
  exact ⟨_,mem_image_of_mem _ hA,hx,hy⟩

lemma neighbor_other (F : Finset (Finset (Fin n))) {x y : Fin n}
    (xi : x ≠ i) (xo : x ≠ o) (yi : y ≠ i) (yo : y ≠ o) :
    y ∈ N (F.image (move i o)) x ↔ y ∈ N F x := by
  simp only [neighbor_move,move_other xi xo,move_other yi yo,neighbor_iff F]

lemma neighbor_drop (F : Finset (Finset (Fin n))) (ig : i ∉ G) (og : o ∉ G)
    {x : Fin n} (xi : x ≠ i) (xo : x ≠ o) {A : Finset (Fin n)} (sub : A ⊆ G) :
    A \ N (F.image (move i o)) x = A \ N F x := by
  ext y
  by_cases hy : y ∈ A
  · have yi : y ≠ i := ne_of_mem_of_not_mem (sub hy) ig
    have yo : y ≠ o := ne_of_mem_of_not_mem (sub hy) og
    simp only [mem_sdiff,neighbor_other F xi xo yi yo]
  simp [hy]

lemma neighbor_target (F : Finset (Finset (Fin n))) (ig : i ∉ G) (og : o ∉ G) :
    G \ N (F.image (move i o)) i = (G \ N F i) \ N F o := by
  ext y
  by_cases hy : y ∈ G
  · have yi : y ≠ i := ne_of_mem_of_not_mem hy ig
    have yo : y ≠ o := ne_of_mem_of_not_mem hy og
    have eq : y ∈ N (F.image (move i o)) i ↔ y ∈ N F i ∨ y ∈ N F o := by
      simp only [neighbor_move,move_target,move_other yi yo,neighbor_iff F]
      constructor
      · rintro ⟨A,hA,h|h,hyA⟩
        · exact Or.inl ⟨A,hA,h,hyA⟩
        exact Or.inr ⟨A,hA,h,hyA⟩
      rintro (⟨A,hA,h,hyA⟩|⟨A,hA,h,hyA⟩)
      · exact ⟨A,hA,Or.inl h,hyA⟩
      exact ⟨A,hA,Or.inr h,hyA⟩
    simp only [mem_sdiff,eq]
    tauto
  simp [hy]

lemma neighbor_source (F : Finset (Finset (Fin n))) (io : i ≠ o) :
    N (F.image (move i o)) o = ∅ := by
  ext y
  simp [neighbor_move,move_source io]

lemma move_agree (r : Rec F z W) (r' : Rec (F.image (move i o)) z W')
    (ig : i ∉ G) (og : o ∉ G) (A : Finset (Fin n)) (sub : A ⊆ G) : W' A = W A := by
  refine agree r r' ?_ A sub
  intro x hx y hy
  exact neighbor_other F (ne_of_mem_of_not_mem hx ig) (ne_of_mem_of_not_mem hx og)
    (ne_of_mem_of_not_mem hy ig) (ne_of_mem_of_not_mem hy og)

lemma move_ratio (r : Rec F z W) (r' : Rec (F.image (move i o)) z W')
    (ig : i ∉ G) (og : o ∉ G) {x : Fin n} (xi : x ≠ i) (xo : x ≠ o) :
    ratio (F.image (move i o)) W' G x = ratio F W G x := by
  rw [ratio,ratio,neighbor_drop F ig og xi xo (Subset.refl G),
    move_agree r r' ig og _ sdiff_subset,move_agree r r' ig og G (Subset.refl G)]

lemma move_covar (r : Rec F z W) (r' : Rec (F.image (move i o)) z W')
    (ig : i ∉ G) (og : o ∉ G) {x y : Fin n}
    (xi : x ≠ i) (xo : x ≠ o) (yi : y ≠ i) (yo : y ≠ o) :
    covar (F.image (move i o)) W' G x y = covar F W G x y := by
  simp only [covar,move_ratio r r' ig og xi xo,move_ratio r r' ig og yi yo,
    neighbor_other F xi xo yi yo]
  rw [neighbor_drop F ig og xi xo (Subset.refl G),neighbor_drop F ig og yi yo sdiff_subset,
    move_agree r r' ig og _ (sdiff_subset.trans sdiff_subset),
    move_agree r r' ig og G (Subset.refl G)]

lemma move_new (r : Rec F z W) (r' : Rec (F.image (move i o)) z W')
    (ig : i ∉ G) (og : o ∉ G) (sep : o ∉ N F i) :
    ratio (F.image (move i o)) W' G i = ratio F W G i * ratio F W G o - covar F W G i o := by
  rw [ratio,neighbor_target F ig og,move_agree r r' ig og _ (sdiff_subset.trans sdiff_subset),
    move_agree r r' ig og G (Subset.refl G),covar,if_neg sep]
  ring

lemma source_ratio (F : Finset (Finset (Fin n))) (V : Finset (Fin n) → ℝ)
    (io : i ≠ o) (pos : 0 < V G) :
    ratio (F.image (move i o)) V G o = 1 := by
  rw [ratio,neighbor_source F io,sdiff_empty,div_self pos.ne']

lemma source_covar (F : Finset (Finset (Fin n))) (V : Finset (Fin n) → ℝ)
    (io : i ≠ o) (pos : 0 < V G) (d : Fin n) :
    covar (F.image (move i o)) V G d o = 0 := by
  have no : o ∉ N (F.image (move i o)) d := by
    intro h
    have t := covNeighbor h
    rw [neighbor_source F io] at t
    exact notMem_empty _ t
  rw [covar,if_neg no,source_ratio F V io pos,mul_one,neighbor_source F io,sdiff_empty,
    ratio,sub_self]

lemma one_update {A : Finset (Fin n)} {a : Fin n} (ha : a ∈ A)
    (z : ℝ) (f g : Fin n → ℝ) (h : ∀ x ∈ A, x ≠ a → f x = g x) :
    z * ∑ x ∈ A, f x = z * ∑ x ∈ A, g x + z * (f a - g a) := by
  have eq : ∑ x ∈ A.erase a, f x = ∑ x ∈ A.erase a, g x :=
    sum_congr rfl fun x hx => h x (mem_erase.mp hx).2 (mem_erase.mp hx).1
  rw [← add_sum_erase A f ha,← add_sum_erase A g ha,eq]
  ring

lemma transfer (r : Rec F z W) (r' : Rec (F.image (move i o)) z W') (pg : 0 < W G)
    (ig : i ∉ G) (og : o ∉ G) (di : Disjoint D I) (doo : Disjoint D O) (io : Disjoint I O)
    (hi : i ∈ I) (ho : o ∈ O) (sep : o ∉ N F i) :
    charge (F.image (move i o)) W' z G D = charge F W z G D ∧
    charge (F.image (move i o)) W' z G I =
      charge F W z G I + z*(ratio F W G i*(ratio F W G o-1)-covar F W G i o) ∧
    charge (F.image (move i o)) W' z G O =
      charge F W z G O - z*(ratio F W G o-1) ∧
    cross (F.image (move i o)) W' z G D O =
      cross F W z G D O - z*(z*∑ d ∈ D, covar F W G d o) := by
  have iO : i ∉ O := disjoint_left.mp io hi
  have oI : o ∉ I := disjoint_left.mp io.symm ho
  have ne : i ≠ o := ne_of_mem_of_not_mem hi oI
  have d_i (d : Fin n) (hd : d ∈ D) : d ≠ i :=
    ne_of_mem_of_not_mem hd (disjoint_left.mp di.symm hi)
  have d_o (d : Fin n) (hd : d ∈ D) : d ≠ o :=
    ne_of_mem_of_not_mem hd (disjoint_left.mp doo.symm ho)
  have pg' : 0 < W' G := by rw [move_agree r r' ig og G (Subset.refl G)]; exact pg
  let v := fun x => ratio (F.image (move i o)) W' G x - 1
  let u := fun x => ratio F W G x - 1
  have same (x : Fin n) (xi : x ≠ i) (xo : x ≠ o) : v x = u x :=
    congrArg (fun a => a-1) (move_ratio r r' ig og xi xo)
  refine ⟨?_,?_,?_,?_⟩
  · exact congrArg (fun t : ℝ => z*t)
      (sum_congr (s₁ := D) (s₂ := D) (f := v) (g := u) rfl fun d hd =>
        same d (d_i d hd) (d_o d hd))
  · have e := one_update hi z v u fun x hx xi => same x xi (ne_of_mem_of_not_mem hx oI)
    change charge _ _ z G I = charge _ _ z G I + z*(v i - u i) at e
    rw [e]
    unfold u v
    rw [move_new r r' ig og sep]
    ring
  · have e := one_update ho z v u fun x hx xo => same x (ne_of_mem_of_not_mem hx iO) xo
    change charge _ _ z G O = charge _ _ z G O + z*(v o - u o) at e
    rw [e]
    unfold u v
    rw [source_ratio F W' ne pg']
    ring
  · let v' := fun y => z*∑ d ∈ D, covar (F.image (move i o)) W' G d y
    let u' := fun y => z*∑ d ∈ D, covar F W G d y
    have same' (y : Fin n) (hy : y ∈ O) (yo : y ≠ o) : v' y = u' y := by
      unfold v' u'
      congr 1
      exact sum_congr rfl fun d hd =>
        move_covar r r' ig og (d_i d hd) (d_o d hd) (ne_of_mem_of_not_mem hy iO) yo
    have e := one_update ho z v' u' same'
    have vo : v' o = 0 := by simp [v',source_covar F W' ne pg']
    rw [vo] at e
    change z * ∑ y ∈ O, v' y = z * ∑ y ∈ O, u' y - z * u' o
    rw [e]
    ring

lemma pair (zp : 0 < z) (r : Rec F z W) (pos : ∀ A, 0 < W A)
    (mn : Minimal F W z G I D O s b) (gi : Disjoint G I) (go : Disjoint G O)
    (di : Disjoint D I) (doo : Disjoint D O) (io : Disjoint I O)
    (cap : s + charge F W z G D - (I.card:ℝ)*z ≤ 1) (hi : i ∈ I) (ho : o ∈ O) :
    (ratio F W G i - 1 + (s + charge F W z G D - (I.card:ℝ)*z))*(ratio F W G o - 1) ≤
      covar F W G i o + z * ∑ d ∈ D, covar F W G d o := by
  by_cases h : o ∈ N F i
  · rw [covar,if_pos h,sub_zero]
    have a := mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr (ratio_ge zp r pos G o))
    have c := mul_nonneg zp.le
      (sum_nonneg (s := D) fun d _ => covar_nonneg zp r pos G d o)
    linarith only [a,c,covRatioPos F pos G i]
  obtain ⟨V,rv⟩ := hasRec (F.image (move i o)) z
  have a := mn (move i o) (move_card h) V rv
  obtain ⟨ed,ei,eo,ec⟩ := transfer r rv (pos G) (disjoint_left.mp gi.symm hi)
    (disjoint_left.mp go.symm ho) di doo io hi ho h
  unfold cost at a
  rw [ed,ei,eo,ec] at a
  apply (mul_le_mul_iff_right₀ zp).mp
  linarith only [a]

lemma sum_pairs (zp : 0 < z) {q : ℝ}
    (each : ∀ i ∈ I, ∀ o ∈ O, (ratio F W G i - 1 + q)*(ratio F W G o - 1) ≤
      covar F W G i o + z * ∑ d ∈ D, covar F W G d o) :
    (charge F W z G I + (I.card:ℝ)*z*q)*charge F W z G O -
      (I.card:ℝ)*z*cross F W z G D O ≤ cross F W z G I O := by
  have inner (o : Fin n) (ho : o ∈ O) :
      (charge F W z G I + (I.card:ℝ)*z*q)*(ratio F W G o-1) ≤
        z * ∑ i ∈ I, covar F W G i o +
          (I.card:ℝ)*z*(z * ∑ d ∈ D, covar F W G d o) := by
    have e := mul_le_mul_of_nonneg_left (sum_le_sum (fun i hi => each i hi o ho)) zp.le
    rw [← sum_mul,sum_add_distrib,sum_add_distrib,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul] at e
    unfold charge
    linarith only [e]
  have e := mul_le_mul_of_nonneg_left (sum_le_sum inner) zp.le
  rw [← mul_sum,sum_add_distrib,← mul_sum (a := (I.card:ℝ)*z)] at e
  simp only [charge,cross] at e ⊢
  linarith only [e]

theorem bound (zp : 0 < z) (r : Rec F z W) (pos : ∀ A, 0 < W A)
    (mn : Minimal F W z G I D O s b) (gi : Disjoint G I) (go : Disjoint G O)
    (di : Disjoint D I) (doo : Disjoint D O) (io : Disjoint I O)
    (cap : s + charge F W z G D - (I.card:ℝ)*z ≤ 1) :
    (charge F W z G I + (I.card:ℝ)*z*(s + charge F W z G D - (I.card:ℝ)*z)) *
      charge F W z G O - (I.card:ℝ)*z*cross F W z G D O ≤ cross F W z G I O :=
  sum_pairs zp fun _ hi _ ho => pair zp r pos mn gi go di doo io cap hi ho

end
end ColoringMerge

namespace ColoringUnitScalar
noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

def upperDisc (d u S B Q Y z : ℝ) :=
  let J := 2-z+2*d*u*B
  4*d*J*(Q+2*d*u-d*S*u^2)-(Y*J+B*d^2*u^2)^2

def lowerDisc (d S B Q Y z l : ℝ) :=
  let J := 1+B*d+z/(2*(1-z))
  let a := 1-d+Q/(2*(1-z))-J*(Y-d)-d*(S+B*d)/2
  let b := J*(Y-2*d)+B*d^2/2
  let c := d*(J-(S+B*d)/2)
  4*(a-l)*c-(b+l)^2

def cap (r : ℝ) : ℝ := (318-106*(r-1))/1000

def discA (L N a q : ℝ) : ℝ :=
  let h := 2*L-7*a/3
  let p := L*N+a*(N-q)
  let d := (L+a)/4
  let s := 2*L-8*a/3
  let j := (2*p-a*q)*h+2*d*a*N
  let c := q*h^2+2*d*N*h-d*s*N
  let k := (a*N+(L-a)*q)*j*h+L*N*a*N*d^2
  4*d*j*c*L*N*p*h-k^2

def discB (L N r m : ℝ) : ℝ :=
  let P := L*N
  let H := P-m
  let d := (47:ℝ)/100
  let u := (8:ℝ)/5
  let y := L*P*r-H^2
  let s := N*H^2-m*r*P
  let j := (2*P*N-m*(r-N))*H+2*d*u*m*r*P
  let a := (r-N)*H^3+2*d*u*P*r*H^2-d*u^2*L*r*s
  let k := y*j+m*r*d^2*u^2*L*P*H*r
  4*d*j*a*L*P*H*r-k^2

def discC (L N r m : ℝ) : ℝ :=
  let P := L*N
  let H := P-m
  let d := (47:ℝ)/100
  let y := L*P*r-H^2
  let E := P*N-m*(r-N)
  let j := 2*E*(H*N+d*m*r)+m*(r-N)*H*N
  let w := N*H^2-m*r*P+d*m*r*H
  let l := 3*(L*((318*N-106*(r-N))/1000)-m)/2
  let a := 2*E*r*H^2*((1-d)*P-l)+H^3*(r-N)*N*P-j*(y-d*L*H*r)-d*w*E*L*r
  let b := j*(y-2*d*L*H*r)+m*r*d^2*E*L*r*H+l*2*E*r*H^2
  let c := d*(j*L*r*H-w*E*L*r)
  4*a*c-b^2

-- Exact homogeneous certificates. Each normalized coefficient is nonnegative.
set_option maxHeartbeats 9000000 in
lemma homogeneousA {x u y v : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hy : 0 ≤ y) (hv : 0 ≤ v) :
    0 ≤ discA (x+u) (y+v) (9*x/16) (y/3) := by
  dsimp only [discA]
  ring_nf
  positivity

set_option maxHeartbeats 12000000 in
lemma homogeneousB {x u y v : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hy : 0 ≤ y) (hv : 0 ≤ v) :
    0 ≤ discB (x+u) (y+v) ((y+v)+y/2) (x*((318*(y+v)-53*y)/1000)) := by
  dsimp only [discB]
  ring_nf
  positivity

set_option maxHeartbeats 14000000 in
lemma homogeneousC {x u y v : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hy : 0 ≤ y) (hv : 0 ≤ v) :
    0 ≤ discC (x+u) (y+v) ((y+v)+y/2) (x*((318*(y+v)-53*y)/1000)) := by
  dsimp only [discC]
  ring_nf
  positivity

lemma secondSigns {m r : ℝ} (mo : 0 ≤ m) (mc : m ≤ cap r)
    (rl : 1 ≤ r) (ru : r ≤ 3/2) :
    0 ≤ discB 1 1 r m ∧ 0 ≤ discC 1 1 r m := by
  have cp : 0 < cap r := by unfold cap; linarith
  let x := m / cap r
  let y := 2*(r-1)
  have hx : 0 ≤ x := div_nonneg mo cp.le
  have hu : 0 ≤ 1-x := sub_nonneg.mpr ((div_le_one cp).mpr mc)
  have hy : 0 ≤ y := by unfold y; linarith
  have hv : 0 ≤ 1-y := by unfold y; linarith
  have xi : x+(1-x)=1 := by ring
  have yi : y+(1-y)=1 := by ring
  have ri : 1+y/2=r := by unfold y; ring
  have mi : x*((318*1-53*y)/1000)=m := by
    rw [show (318*1-53*y)/1000=cap r by unfold cap y; ring]
    exact div_mul_cancel₀ m cp.ne'
  have B := homogeneousB hx hu hy hv
  have C := homogeneousC hx hu hy hv
  rw [xi,yi,ri,mi] at B C
  exact ⟨B,C⟩

lemma firstDisc {A Q : ℝ} (an : 0 ≤ A) (atop : A ≤ 9/16)
    (qn : 0 ≤ Q) (qt : Q ≤ 1/3) :
    let B := A/(1+A-A*Q)
    0 ≤ upperDisc ((1+A)/4) (1/(2-7*A/3)) (2-8*A/3) B Q (A+(1-A)*Q) (B*Q) := by
  have h := homogeneousA (x := 16*A/9) (u := 1-16*A/9) (y := 3*Q) (v := 1-3*Q)
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [show 16*A/9+(1-16*A/9)=1 by ring,show 3*Q+(1-3*Q)=1 by ring,
    show 9*(16*A/9)/16=A by ring,show 3*Q/3=Q by ring] at h
  have p : 0 < 1+A-A*Q := by nlinarith
  have s : 0 < 2-7*A/3 := by linarith
  intro B
  have ident : upperDisc ((1+A)/4) (1/(2-7*A/3)) (2-8*A/3) B Q (A+(1-A)*Q) (B*Q) *
      ((1+A-A*Q)^2*(2-7*A/3)^4) = discA 1 1 A Q := by
    dsimp only [B,upperDisc,discA]
    generalize he : 2-7*A/3 = h₀ at s ⊢
    field_simp
    rw [← he]
    ring
  rw [← ident] at h
  exact nonneg_of_mul_nonneg_left h (by positivity)

lemma secondDisc {m r : ℝ} (mo : 0 ≤ m) (mc : m ≤ cap r)
    (rl : 1 ≤ r) (ru : r ≤ 3/2) :
    let h := 1-m
    let B := m*r/h
    let S := 1-B/h
    let Q := h*(1-1/r)
    let Y := 1/h-h/r
    let z := m*(r-1)
    0 ≤ upperDisc (47/100) (8/5) S B Q Y z ∧
    0 ≤ lowerDisc (47/100) S B Q Y z (3*(cap r-m)/2) := by
  obtain ⟨b,c⟩ := secondSigns mo mc rl ru
  have ml : m ≤ 318/1000 := by unfold cap at mc; linarith
  have rp : 0 < r := by linarith
  have hp : 0 < 1-m := by linarith
  have ep : 0 < 1-m*(r-1) := by nlinarith
  intro h B S Q Y z
  have identB : upperDisc (47/100) (8/5) S B Q Y z * (r*(1-m)^2)^2 = discB 1 1 r m := by
    dsimp only [upperDisc,discB,h,B,S,Q,Y,z]
    field_simp
  have identC : lowerDisc (47/100) S B Q Y z (3*(cap r-m)/2) *
      (2*r*(1-m*(r-1))*(1-m)^2)^2 = discC 1 1 r m := by
    dsimp only [lowerDisc,discC,cap,h,B,S,Q,Y,z]
    field_simp
    ring
  rw [← identB] at b
  rw [← identC] at c
  exact ⟨nonneg_of_mul_nonneg_left b (by positivity),nonneg_of_mul_nonneg_left c (by positivity)⟩

lemma cubicSigns {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) :
    let N := x+u
    let A := 9*x/16
    let S := 2*N-8*A/3
    let D := N-5*A/3
    let d := (N+A)/4
    let c₀ := N^3-N*d*(N+S+D)
    let c₁ := N*d*(S+D)-(N^2+A*d)*(N+2*A)/3-A*d^2
    let c₂ := d*(N^2+2*A*d-S*N/2)
    let c₃ := -(A*d^2)/2
    0 ≤ c₀ ∧ 0 ≤ c₀+c₁/3 ∧ 0 ≤ c₀+2*c₁/3+c₂/3 ∧ 0 ≤ c₀+c₁+c₂+c₃ := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> ring_nf <;> positivity

lemma firstBernstein {A : ℝ} (an : 0 ≤ A) (atop : A ≤ 9/16) :
    let S := 2-8*A/3
    let D := 1-5*A/3
    let d := (1+A)/4
    let c₀ := 1-d*(1+S+D)
    let c₁ := d*(S+D)-(1+A*d)*(1+2*A)/3-A*d^2
    let c₂ := d*(1+2*A*d-S/2)
    let c₃ := -(A*d^2)/2
    0 ≤ c₀ ∧ 0 ≤ c₀+c₁/3 ∧ 0 ≤ c₀+2*c₁/3+c₂/3 ∧ 0 ≤ c₀+c₁+c₂+c₃ := by
  have h := cubicSigns (x := 16*A/9) (u := 1-16*A/9) (by positivity) (by linarith)
  rw [show 16*A/9+(1-16*A/9)=1 by ring,show 9*(16*A/9)/16=A by ring] at h
  simpa only [one_mul,one_pow,mul_one] using h

lemma firstCubic {A p : ℝ} (an : 0 ≤ A) (atop : A ≤ 9/16)
    (pn : 0 ≤ p) (pt : p ≤ 1) :
    let S := 2-8*A/3
    let D := 1-5*A/3
    let d := (1+A)/4
    0 ≤ 1-d-(1+A*d)*(p*((1+2*A)/3-p*d))-
        d*(S+A*p*d)*(1+(1-p)^2)/2-d*D*(1-p) := by
  intro S D d
  let c₀ := 1-d*(1+S+D)
  let c₁ := d*(S+D)-(1+A*d)*(1+2*A)/3-A*d^2
  let c₂ := d*(1+2*A*d-S/2)
  let c₃ := -(A*d^2)/2
  have h : 0 ≤ c₀ ∧ 0 ≤ c₀+c₁/3 ∧ 0 ≤ c₀+2*c₁/3+c₂/3 ∧ 0 ≤ c₀+c₁+c₂+c₃ :=
    firstBernstein an atop
  obtain ⟨h0,h1,h2,h3⟩ := h
  have qn : 0 ≤ 1-p := sub_nonneg.mpr pt
  have cert : 0 ≤ c₀*(1-p)^3 + (c₀+c₁/3)*(3*p*(1-p)^2) +
      (c₀+2*c₁/3+c₂/3)*(3*p^2*(1-p)) + (c₀+c₁+c₂+c₃)*p^3 :=
    add_nonneg (add_nonneg (add_nonneg (mul_nonneg h0 (by positivity))
      (mul_nonneg h1 (by positivity))) (mul_nonneg h2 (by positivity))) (mul_nonneg h3 (by positivity))
  convert cert using 1
  dsimp only [c₀,c₁,c₂,c₃]
  ring

end
end ColoringUnitScalar

namespace ColoringUnitScalar
noncomputable section

def load (Y a p : ℝ) := p*(Y-p*a)

def firstGap (S B Q Y z a p : ℝ) :=
  let q := load Y a p
  Q-(2-z)*q+a*(1-B*q)^2/(S+B*p*a)

def secondGap (S D B Q Y z a p : ℝ) :=
  let q := load Y a p
  1-a-(1+B*a+z/(2*(1-z)))*q-a*(S+B*p*a)/2*(1+(1-p)^2)-
    a*D*(1-p)+Q/(2*(1-z))

variable {S D B Q Y z a p d u l : ℝ}

lemma disc {A B C x : ℝ} (ap : 0 < A) (di : 0 ≤ 4*A*C-B^2) :
    0 ≤ A*x^2+B*x+C := by
  apply (mul_le_mul_iff_right₀ ap).mp
  linarith only [di,sq_nonneg (2*A*x+B)]

lemma firstAt (bp : 0 < B) (sp : 0 < S) (zl : z < 1)
    (dp : 0 < d) (pn : 0 ≤ p) (un : 0 ≤ u)
    (cert : 0 ≤ upperDisc d u S B Q Y z) :
    0 ≤ firstGap S B Q Y z d p := by
  let J := 2-z+2*d*u*B
  have jp : 0 < J := add_pos_of_pos_of_nonneg (by linarith only [zl]) (by positivity)
  have cert₁ : 0 ≤ 4*(d*J)*(Q+2*d*u-d*S*u^2)-(-(Y*J+B*d^2*u^2))^2 := by
    rw [neg_sq,← mul_assoc 4 d J]
    exact cert
  have h := disc (x := p) (mul_pos dp jp) cert₁
  have vp : 0 < S+B*p*d := by positivity
  have t : 2*u*(1-B*load Y d p)-u^2*(S+B*p*d) ≤ (1-B*load Y d p)^2/(S+B*p*d) := by
    apply (le_div_iff₀ vp).mpr
    linarith only [sq_nonneg ((1-B*load Y d p)-u*(S+B*p*d))]
  have bound := mul_le_mul_of_nonneg_left t dp.le
  unfold J at h
  unfold firstGap
  dsimp only
  rw [mul_div_assoc]
  unfold load at *
  linarith only [h,bound]

lemma firstMono (bp : 0 < B) (sp : 0 < S) (zl : z < 1)
    (dp : 0 < d) (pn : 0 ≤ p) (da : d ≤ a)
    (cap : B*load Y d p ≤ 1) :
    firstGap S B Q Y z d p ≤ firstGap S B Q Y z a p := by
  have lm : load Y a p ≤ load Y d p := by
    unfold load
    linarith only [mul_le_mul_of_nonneg_left da (sq_nonneg p)]
  have n := mul_le_mul_of_nonneg_left lm bp.le
  have hsquare := mul_self_le_mul_self (sub_nonneg.mpr cap) (sub_le_sub_left n 1)
  have r : d/(S+B*p*d) ≤ a/(S+B*p*a) := by
    rw [div_le_div_iff₀ (by positivity) (by have ap := dp.trans_le da; positivity)]
    linarith only [mul_le_mul_of_nonneg_left da sp.le]
  have large := mul_le_mul r hsquare (mul_self_nonneg _) (by have ap := dp.trans_le da; positivity)
  unfold firstGap
  dsimp only
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div] at large
  simp only [← sq] at large
  linarith only [large,mul_le_mul_of_nonneg_left lm (show 0 ≤ 2-z by linarith only [zl])]

set_option maxHeartbeats 800000 in
lemma secondAt (bp : 0 < B) (sz : S ≤ 1)
    (zn : 0 ≤ z) (zl : z < 1) (dp : 0 < d) (pn : 0 ≤ p) (pu : p ≤ 1)
    (ln : 0 ≤ l) (cert : 0 ≤ lowerDisc d S B Q Y z l) :
    0 ≤ secondGap S 0 B Q Y z d p := by
  let J := 1+B*d+z/(2*(1-z))
  let a := 1-d+Q/(2*(1-z))-J*(Y-d)-d*(S+B*d)/2
  let b := J*(Y-2*d)+B*d^2/2
  let c := d*(J-(S+B*d)/2)
  have cp : 0 < c := by
    apply mul_pos dp
    unfold J
    linarith only [sz,mul_pos bp dp,div_nonneg zn (show 0 ≤ 2*(1-z) by linarith only [zl])]
  have h := disc (x := 1-p) (B := b+l) (C := a-l) cp (by rw [show 4*c*(a-l)=4*(a-l)*c by ring]; exact cert)
  unfold a b c J at h
  have t := mul_nonneg (mul_nonneg bp.le (sq_nonneg d)) (pow_nonneg (sub_nonneg.mpr pu) 3)
  unfold secondGap load
  dsimp only
  linarith only [h,t,mul_nonneg ln pn]

lemma parabola (bp : 0 < B) (pn : 0 ≤ p) (pu : p ≤ 1)
    (ap : 0 < a) (ad : a ≤ d) (dh : d ≤ 1/2)
    (base : B/8 ≤ secondGap S D B Q Y z 0 p)
    (top : 0 ≤ secondGap S D B Q Y z d p) :
    0 ≤ secondGap S D B Q Y z a p := by
  let c := B*p*(p-(1+(1-p)^2)/2)
  have b : c ≤ B/2 := by
    have v : p*(p-(1+(1-p)^2)/2) ≤ 1/2 := by
      linarith only [mul_le_mul_of_nonneg_left pu pn,pu,mul_nonneg pn (sq_nonneg (1-p))]
    unfold c
    linarith only [mul_le_mul_of_nonneg_left v bp.le]
  have dp := ap.trans_le ad
  have cmp : a*d*c ≤ B/8 := by
    have a' := mul_le_mul (ad.trans dh) dh dp.le (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left b (mul_pos ap dp).le,
      mul_le_mul_of_nonneg_left a' bp.le]
  have left := mul_nonneg (sub_nonneg.mpr ad) (sub_nonneg.mpr (cmp.trans base))
  have right := mul_nonneg ap.le top
  apply (mul_le_mul_iff_right₀ dp).mp
  unfold secondGap load at left right ⊢
  unfold c at left
  dsimp only at left right ⊢
  linarith only [left,right]

lemma base (bp : 0 < B) (qn : 0 ≤ Q) (zq : z = B*Q)
    (zl : z < 1) (yn : 0 ≤ Y) (yu : Y ≤ 1-B/8)
    (bu : B ≤ 1) (_pn : 0 ≤ p) (pu : p ≤ 1) :
    B/8 ≤ secondGap S D B Q Y z 0 p := by
  have y : p*Y ≤ 1-B/8 := by linarith only [mul_le_mul_of_nonneg_right pu yn,yu]
  have cap : B*(p*Y) ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_left (show p*Y ≤ 1 by linarith only [y,bp]) bp.le,bu]
  have den : 0 < 2*(1-z) := by linarith only [zl]
  have pos : 0 ≤ (Q-z*(p*Y))/(2*(1-z)) := by
    apply div_nonneg _ den.le
    rw [zq]
    linarith only [mul_le_mul_of_nonneg_left cap qn]
  rw [sub_div,mul_div_right_comm] at pos
  unfold secondGap load
  dsimp only
  linarith only [pos,y]

lemma curves (bp : 0 < B) (sp : 0 < S) (qn : 0 ≤ Q) (zq : z = B*Q)
    (zl : z < 1) (yn : 0 ≤ Y) (yu : Y ≤ 1-B/8)
    (bu : B ≤ 1) (pn : 0 ≤ p) (pu : p ≤ 1) (dp : 0 < d) (dh : d ≤ 1/2)
    (ap : 0 < a) (un : 0 ≤ u)
    (cert : 0 ≤ upperDisc d u S B Q Y z)
    (small : 0 ≤ secondGap S D B Q Y z d p) :
    0 ≤ firstGap S B Q Y z a p ∨ 0 ≤ secondGap S D B Q Y z a p := by
  rcases le_total a d with h|h
  · exact Or.inr (parabola bp pn pu ap h dh (base bp qn zq zl yn yu bu pn pu) small)
  have cap : B*load Y d p ≤ 1 := by
    have v : load Y d p ≤ 1 := by
      unfold load
      linarith only [mul_le_mul_of_nonneg_right pu yn,yu,bp,mul_nonneg (sq_nonneg p) dp.le]
    linarith only [mul_le_mul_of_nonneg_left v bp.le,bu]
  exact Or.inl ((firstAt bp sp zl dp pn un cert).trans (firstMono bp sp zl dp pn h cap))

end
end ColoringUnitScalar


namespace ColoringUnitScalar
noncomputable section
variable {S D B Q Y z a p m A : ℝ}

lemma rebate (bp : 0 < B) (bu : B ≤ 1) (qn : 0 ≤ Q)
    (zq : z = B*Q) (zl : z < 1) (yu : Y ≤ 1)
    (pn : 0 ≤ p) (pu : p ≤ 1) (an : 0 ≤ a) :
    z/(2*(1-z))*load Y a p ≤ Q/(2*(1-z)) := by
  have h : load Y a p ≤ 1 := by
    unfold load
    linarith only [mul_le_mul_of_nonneg_left yu pn,pu,mul_nonneg (sq_nonneg p) an]
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (show 0 ≤ 2*(1-z) by linarith only [zl])
  rw [zq]
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg bp.le qn),
    mul_le_mul_of_nonneg_right bu qn]

set_option maxHeartbeats 700000 in
lemma cubic {d : ℝ} (ap : 0 < A) (au : A ≤ 9/16) (bp : 0 < B) (ba : B ≤ A)
    (qn : 0 ≤ Q) (zq : z = B*Q) (zl : z < 1)
    (yu : Y ≤ (1+2*A)/3) (ds : d = (1+A)/4)
    (pn : 0 ≤ p) (pu : p ≤ 1) :
    0 ≤ secondGap (2-8*A/3) (1-5*A/3) B Q Y z d p := by
  have dp : 0 < d := by linarith only [ds,ap]
  have reb := rebate bp (show B ≤ 1 by linarith only [ba,au]) qn zq zl
    (show Y ≤ 1 by linarith only [yu,au]) pn pu dp.le
  have top := firstCubic ap.le au pn pu
  dsimp only at top
  rw [← ds] at top
  have s : 0 ≤ p*((1+2*A)/3-p*d) := mul_nonneg pn (by
    linarith only [mul_le_mul_of_nonneg_right pu dp.le,ds,ap])
  have cmp := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left yu pn)
    (show 0 ≤ 1+B*d by positivity)
  have inc := mul_nonneg (mul_nonneg (sub_nonneg.mpr ba) dp.le) s
  have inc' := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ba) pn) (sq_nonneg d))
    (show 0 ≤ 1+(1-p)^2 by positivity)
  unfold secondGap
  dsimp only
  unfold load at *
  linarith only [top,reb,cmp,inc,inc']

def SafePair (z m A S D : ℝ) : Prop :=
  let B := (1-m)*A
  ∀ a p : ℝ, 0 < a → a ≤ 1/2 → 0 ≤ p → p ≤ 1 →
    0 ≤ firstGap S B (z/B) ((A-m)/B) z a p ∨
    0 ≤ secondGap S D B (z/B) ((A-m)/B) z a p

lemma front (mp : 0 < m) (ml : m < 1) (ma : m < A) (au : A ≤ 9/16)
    (zn : 0 ≤ z) (zs : 2*z ≤ m) (eq : (1-m)*A = m+z) :
    SafePair z m A (2-8*A/3) (1-5*A/3) := by
  unfold SafePair
  intro B a p ap ah pn pu
  have ap' := mp.trans ma
  have bp : 0 < B := mul_pos (sub_pos.mpr ml) ap'
  have ba : B ≤ A := by unfold B; linarith only [mul_pos mp ap']
  have bu : B ≤ 1 := by linarith only [ba,au]
  have be : B = m+z := eq
  let Q := z/B
  have qn : 0 ≤ Q := div_nonneg zn bp.le
  have qu : Q ≤ 1/3 := by unfold Q; rw [div_le_iff₀ bp]; linarith only [zs,be]
  have zq : z = B*Q := (mul_div_cancel₀ _ bp.ne').symm
  have y : (A-m)/B = A+(1-A)*Q := by
    rw [div_eq_iff bp.ne']
    change (1-m)*A = m+z at eq
    have eb : (1-m)*A = B := rfl
    linarith only [congrArg (fun x : ℝ => A*x) zq,be,zq,eb,
      congrArg (fun x : ℝ => A*x) be]
  have expr : A/(1+A-A*Q) = B := by
    have den : 0 < 1+A-A*Q := by linarith only [mul_le_mul_of_nonneg_left qu ap'.le,ap']
    rw [div_eq_iff den.ne']
    have eb : (1-m)*A = B := rfl
    linarith only [eb,congrArg (fun x : ℝ => A*x) be,congrArg (fun x : ℝ => A*x) zq]
  have c := firstDisc ap'.le au qn qu
  dsimp only at c
  rw [expr,← zq] at c
  have yu : A+(1-A)*Q ≤ (1+2*A)/3 := by
    linarith only [mul_le_mul_of_nonneg_left qu (show 0 ≤ 1-A by linarith only [au])]
  have yn : 0 ≤ A+(1-A)*Q :=
    add_nonneg ap'.le (mul_nonneg (by linarith only [au]) qn)
  have zl : z < 1 := by linarith only [zs,ml]
  rw [y]
  exact curves bp (by linarith only [au]) qn zq zl yn (by linarith only [yu,ba,au]) bu pn pu
    (by linarith only [ap']) (by linarith only [au]) ap
    (one_div_nonneg.mpr (by linarith only [au])) c
    (cubic ap' au bp ba qn zq zl yu rfl pn pu)

lemma inside {r : ℝ} (rl : 1 ≤ r) (ru : r ≤ 3/2) (ml : m < 1)
    (ok : m*r ≤ (1-m)^3) : m ≤ cap r := by
  let x := r-1
  have xn : 0 ≤ x := by unfold x; linarith only [rl]
  have xu : x ≤ 1/2 := by unfold x; linarith only [ru]
  have h₂ := mul_nonneg xn (sub_nonneg.mpr xu)
  have h₃ := mul_nonneg xn h₂
  have fail : (1-cap r)^3 < r*cap r := by
    unfold cap
    unfold x at *
    linarith only [h₂,h₃,xu,xn]
  by_contra! small
  have le := pow_le_pow_left₀ (sub_nonneg.mpr ml.le)
    (show 1-m ≤ 1-cap r by linarith only [small]) 3
  linarith only [le,ok,fail,mul_lt_mul_of_pos_left small (show 0 < r by linarith only [rl])]

set_option maxHeartbeats 950000 in
lemma back (mp : 0 < m) (ma : m < A) (au : m+A ≤ 1)
    (zn : 0 ≤ z) (zs : 2*z ≤ m) (eq : (1-m)*((1-m)*A) = m+z) :
    SafePair z m A (1-A) 0 := by
  unfold SafePair
  intro B a p ap ah pn pu
  let h := 1-m
  let r := (m+z)/m
  have hp : 0 < h := by unfold h; linarith only [au,ma]
  have ap' := mp.trans ma
  have bp : 0 < B := mul_pos hp ap'
  have ba : B ≤ A := by unfold B; linarith only [mul_pos mp ap']
  have bu : B ≤ 1 := by linarith only [ba,au,mp]
  have be : h*B = m+z := eq
  have re : m*r = m+z := mul_div_cancel₀ _ mp.ne'
  have rl : 1 ≤ r := by unfold r; rw [le_div_iff₀ mp]; linarith only [zn]
  have ru : r ≤ 3/2 := by unfold r; rw [div_le_iff₀ mp]; linarith only [zs]
  have rp : 0 < r := by linarith only [rl]
  have sa : A ≤ h := by unfold h; linarith only [au]
  have ok : m*r ≤ (1-m)^3 := by
    change m*r ≤ h^3
    have hb : h*A = B := rfl
    linarith only [re,be,mul_le_mul_of_nonneg_left sa (sq_nonneg h),
      congrArg (fun x : ℝ => h*x) hb]
  have mc := inside rl ru (sub_pos.mp hp) ok
  have small : m ≤ 318/1000 := by unfold cap at mc; linarith only [mc,rl]
  have ht : h ≥ 2/3 := by unfold h; linarith only [small]
  have bh : B/h = A := by rw [div_eq_iff hp.ne']; exact mul_comm h A
  have hb : m*r/h = B := by rw [div_eq_iff hp.ne']; linarith only [be,re]
  have hz : m*(r-1) = z := by linarith only [re]
  have hq : h*(1-1/r) = z/B := by
    rw [eq_div_iff bp.ne']
    apply (mul_right_cancel₀ rp.ne')
    field_simp
    linarith only [re,be,congrArg (fun x : ℝ => r*x) be]
  have hy : 1/h-h/r = (A-m)/B := by
    have eq' : h/r = m/B := by rw [div_eq_div_iff rp.ne' bp.ne']; linarith only [be,re]
    rw [eq',← bh]
    field_simp
  have y : (A-m)/B ≤ 1-B/8 := by
    rw [div_le_iff₀ bp]
    have t : B ≤ 5*m/2 := by
      linarith only [be,zs,mul_le_mul_of_nonneg_right ht bp.le,mp]
    have bm : B-A+m = m*(1-A) := by unfold B; ring
    linarith only [bm,mul_le_mul_of_nonneg_left (show m ≤ 1-A by linarith only [au]) mp.le,
      mul_self_le_mul_self bp.le t,sq_nonneg m]
  have zl : z < 1 := by linarith only [zs,small]
  have sp : 0 < 1-A := by linarith only [mp,au]
  have c := secondDisc mp.le mc rl ru
  change 0 ≤ upperDisc (47/100) (8/5) (1-(m*r/h)/h) (m*r/h) (h*(1-1/r)) (1/h-h/r)
    (m*(r-1)) ∧ 0 ≤ lowerDisc (47/100) (1-(m*r/h)/h) (m*r/h) (h*(1-1/r))
      (1/h-h/r) (m*(r-1)) (3*(cap r-m)/2) at c
  rw [hb,bh,hq,hy,hz] at c
  have zq : z = B*(z/B) := (mul_div_cancel₀ _ bp.ne').symm
  exact curves bp sp (div_nonneg zn bp.le) zq zl (div_nonneg (sub_nonneg.mpr ma.le) bp.le)
    y bu pn pu (by norm_num) (by norm_num) ap (by norm_num) c.1
    (secondAt bp (by linarith only [ap']) zn zl (by norm_num) pn pu
      (by linarith only [mc]) c.2)

end
end ColoringUnitScalar

namespace ColoringUnitScalar
noncomputable section
variable {S D B Q Y z a p m A S' D' Y' z' m' A' : ℝ}

lemma smaller {q q' : ℝ} (bp : 0 < B) (an : 0 ≤ a) (sn : 0 < S)
    (su : S ≤ S') (du : D ≤ D') (pn : 0 ≤ p) (pu : p ≤ 1) (qpos : 0 ≤ q)
    (qq : q ≤ q') (caps : B*q' ≤ 1)
    (zn : 0 ≤ z') (zz : z' ≤ z) (zl : z < 1) :
    (z'/B-(2-z')*q'+a*(1-B*q')^2/(S'+B*p*a) ≤ z/B-(2-z)*q+a*(1-B*q)^2/(S+B*p*a)) ∧
    (1-a-(1+B*a+z'/(2*(1-z')))*q'-a*(S'+B*p*a)/2*(1+(1-p)^2)-
        a*D'*(1-p)+(z'/B)/(2*(1-z')) ≤
      1-a-(1+B*a+z/(2*(1-z)))*q-a*(S+B*p*a)/2*(1+(1-p)^2)-
        a*D*(1-p)+(z/B)/(2*(1-z))) := by
  have zs := zz.trans_lt zl
  have n := qpos.trans qq
  have c := mul_le_mul_of_nonneg_left qq bp.le
  have t : (1-B*q')^2 ≤ (1-B*q)^2 := by
    rw [sq,sq]
    exact mul_self_le_mul_self (sub_nonneg.mpr caps) (sub_le_sub_left c 1)
  have den : 0 < S+B*p*a := by positivity
  constructor
  · have h := div_le_div₀ (mul_nonneg an (sq_nonneg _))
      (mul_le_mul_of_nonneg_left t an) den (add_le_add su le_rfl)
    have m1 := mul_le_mul (sub_le_sub_left zz 2) qq qpos
      (show 0 ≤ 2-z' by linarith only [zs])
    linarith only [div_le_div_of_nonneg_right zz bp.le,m1,h]
  let r := z/(2*(1-z))
  let r' := z'/(2*(1-z'))
  have de : 0 < 2*(1-z) := by linarith only [zl]
  have rn : 0 ≤ r' := div_nonneg zn (by linarith only [zs])
  have rr : r' ≤ r := div_le_div₀ (zn.trans zz) zz de (by linarith only [zz])
  have plus := mul_nonneg (sub_nonneg.mpr rr) (sub_nonneg.mpr caps)
  have plus' : r'*q'+r/B ≤ r*q'+r/B := by
    linarith only [mul_le_mul_of_nonneg_right rr n]
  have lift : r*q'+r'/B ≤ r'*q'+r/B := by
    apply (mul_le_mul_iff_right₀ bp).mp
    linarith only [plus,mul_div_cancel₀ r bp.ne',mul_div_cancel₀ r' bp.ne']
  have term := mul_le_mul_of_nonneg_left qq (show 0 ≤ 1+B*a+r by
    exact add_nonneg (by positivity) (rn.trans rr))
  have g := mul_nonneg (mul_nonneg an (sub_nonneg.mpr su))
    (show 0 ≤ 1+(1-p)^2 by positivity)
  have d := mul_nonneg (mul_nonneg an (sub_nonneg.mpr du)) (sub_nonneg.mpr pu)
  unfold r r' at lift
  unfold r at term
  rw [div_right_comm z' B,div_right_comm z B]
  linarith only [lift,term,g,d]

lemma reduce (mp : 0 < m') (mm : m' ≤ m) (lo : 0 < A') (alo : A' ≤ A)
    (au : m+A ≤ 1) (eq : (1-m')*A' = (1-m)*A)
    (sn : 0 < S) (su : S ≤ S') (du : D ≤ D')
    (zn : 0 ≤ z') (zz : z' ≤ z) (zl : z < 1) (ok : SafePair z' m' A' S' D') :
    SafePair z m A S D := by
  unfold SafePair
  intro B a p an ah pn pu
  have hp : 0 < 1-m := by linarith only [lo,alo,au]
  have bp : 0 < B := mul_pos hp (lo.trans_le alo)
  have aord : A-m ≤ A'-m' := by
    have bound := mul_nonneg (sub_nonneg.mpr mm) (show 0 ≤ 1-m-A' by linarith only [alo,au])
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [eq,bound]
  let Y := (A-m)/B
  let Y' := (A'-m')/B
  have qq : load Y a p ≤ load Y' a p := by
    unfold load
    exact mul_le_mul_of_nonneg_left (sub_le_sub (div_le_div_of_nonneg_right aord bp.le) le_rfl) pn
  have cap : B*load Y' a p ≤ 1 := by
    have yh : B*Y' = A'-m' := mul_div_cancel₀ _ bp.ne'
    have e : B*load Y' a p ≤ p*(A'-m') := by
      unfold load
      linarith only [congrArg (fun x : ℝ => p*x) yh,mul_nonneg (mul_nonneg bp.le (sq_nonneg p)) an.le]
    linarith only [e,mul_le_mul_of_nonneg_left (show A'-m' ≤ 1 by linarith only [mp,mm,alo,au]) pn,pu]
  have out := ok a p an ah pn pu
  rw [eq] at out
  by_cases n : 0 ≤ load Y a p
  · have c := smaller bp an.le sn su du pn pu n qq cap zn zz zl
    exact out.imp (fun h => h.trans c.1) (fun h => h.trans c.2)
  left
  have lt := not_le.mp n
  exact add_nonneg (sub_nonneg.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 2-z by linarith only [zl]) lt.le) (div_nonneg (zn.trans zz) bp.le)))
    (div_nonneg (mul_nonneg an.le (sq_nonneg _)) (by positivity))

lemma frontAll (mp : 0 < m) (ma : m < A) (au : m+A ≤ 1) (atop : A ≤ 9/16)
    (zn : 0 ≤ z) (zs : 2*z ≤ m) (cap : (1-m)*A ≤ m+z) :
    SafePair z m A (2-8*A/3) (1-5*A/3) := by
  have ap := mp.trans ma
  have ml : m < 1 := by linarith only [ap,au]
  have sp : 0 < 2-8*A/3 := by linarith only [atop]
  let B := (1-m)*A
  have bp : 0 < B := mul_pos (sub_pos.mpr ml) ap
  have zl : z < 1 := by linarith only [zs,ml]
  rcases le_total m B with h|h
  · have zz : B-m ≤ z := by unfold B; linarith only [cap]
    have cert := front mp ml ma atop (sub_nonneg.mpr h)
      (show 2*(B-m) ≤ m by linarith only [zz,zs]) (show (1-m)*A = m+(B-m) by unfold B; ring)
    exact reduce mp le_rfl ap le_rfl au rfl sp le_rfl le_rfl (sub_nonneg.mpr h) zz zl cert
  have dp := sub_pos.mpr (h.trans_lt ml)
  let A' := B/(1-B)
  have e : (1-B)*A' = B := mul_div_cancel₀ _ dp.ne'
  have lo : 0 < A' := div_pos bp dp
  have hi : A' ≤ A := by
    apply (mul_le_mul_iff_right₀ dp).mp
    rw [e]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left h 1) ap.le
  have inc : B < A' := by linarith only [e,mul_pos bp lo]
  have cert := front bp (h.trans_lt ml) inc (hi.trans atop) le_rfl
    (show 2*0 ≤ B by linarith only [bp]) (show (1-B)*A' = B+0 by rw [e,add_zero])
  exact reduce bp h lo hi au e sp (by linarith only [hi]) (by linarith only [hi]) le_rfl zn zl cert

lemma backAll (mp : 0 < m) (ma : m < A) (au : m+A ≤ 1)
    (zn : 0 ≤ z) (zs : 2*z ≤ m) (cap : (1-m)*((1-m)*A) ≤ m+z) :
    SafePair z m A (1-A) 0 := by
  have ap := mp.trans ma
  have ml : m < 1 := by linarith only [ap,au]
  have sp : 0 < 1-A := by linarith only [mp,au]
  let B := (1-m)*A
  have bp : 0 < B := mul_pos (sub_pos.mpr ml) ap
  have zl : z < 1 := by linarith only [zs,ml]
  rcases le_total m ((1-m)*B) with h|h
  · have zz : (1-m)*B-m ≤ z := by unfold B; linarith only [cap]
    have cert := back mp ma au (sub_nonneg.mpr h)
      (show 2*((1-m)*B-m) ≤ m by linarith only [zz,zs])
      (show (1-m)*((1-m)*A) = m+((1-m)*B-m) by unfold B; ring)
    exact reduce mp le_rfl ap le_rfl au rfl sp le_rfl le_rfl (sub_nonneg.mpr h) zz zl cert
  let b := B/(1+B)
  have db : 0 < 1+B := by positivity
  have h1 : b*(1+B) = B := div_mul_cancel₀ _ db.ne'
  have b0 : 0 < b := div_pos bp db
  have bm : b ≤ m := by
    unfold b
    rw [div_le_iff₀ db]
    linarith only [h]
  have dp := sub_pos.mpr (bm.trans_lt ml)
  let A' := B/(1-b)
  have e : (1-b)*A' = B := mul_div_cancel₀ _ dp.ne'
  have lo : 0 < A' := div_pos bp dp
  have hi : A' ≤ A := by
    apply (mul_le_mul_iff_right₀ dp).mp
    rw [e]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left bm 1) ap.le
  have inc : b < A' := by linarith only [e,h1,mul_pos b0 lo,mul_pos b0 bp]
  have cert := back b0 inc ((add_le_add bm hi).trans au) le_rfl
    (show 2*0 ≤ b by linarith only [b0])
    (show (1-b)*((1-b)*A') = b+0 by rw [e]; linarith only [h1])
  exact reduce b0 bm lo hi au e sp (by linarith only [hi]) le_rfl le_rfl zn zl cert

end
end ColoringUnitScalar

namespace ColoringUnit
noncomputable section

def scalar : Prop :=
  ∀ z m A w s b σ k H x y C J : ℝ,
    0 < z → 2*z ≤ m → m+A ≤ 1 → m+z < A → Range z m A w →
    ((s = m ∧ b = 1-A ∧ σ = m) ∨ (s = 1-A ∧ b = m ∧ σ = w)) →
    0 ≤ k → k ≤ m → k ≤ σ → 0 ≤ H → 0 ≤ y → y ≤ x → 0 ≤ C → 0 ≤ J →
    H+x+y ≤ (1-m)*A →
    C ≤ (1-m)*A-H-x →
    (0 < σ+x-k → C+(z*C+C^2/(σ+x-k))/(2*(1-z))+J ≤ (1-m)*A-H-x) →
    (s+x-k ≤ 1 → (H+k*(s+x-k))*y-k*C ≤ J) →
    0 ≤ (1-s-(x-k))*(1-b-(y-k))-k-H-C

end
end ColoringUnit

namespace ColoringUnitScalar
noncomputable section

variable {z m A B s b S D k H x y C J σ : ℝ}

lemma firstRaw {t w r e K V U : ℝ}
    (zp : 0 < z) (zl : z < 1) (mp : 0 < m) (mb : m ≤ b)
    (_tp : 0 < t) (wp : 0 < w) (wt : w ≤ t) (rn : 0 ≤ r)
    (ep : 0 < e) (el : e < 1) (em : e ≤ 2*m)
    (ke : K = w*(e-w)) (vm : m ≤ V) (up : 0 < U) (ub : U ≤ V+r)
    (low : t-K < C) (cut : (z*C+C^2/U)/(2*(1-z)) < K-(b+w)*r) :
    z*(t-K)*V+(t-K)^2 < 2*(1-z)*V*K := by
  have vp := mp.trans_le vm
  have cp : 0 < t-K := by linarith only [wt,ke,mul_lt_mul_of_pos_left el wp,sq_nonneg w]
  have c := cp.trans low
  have km : K ≤ V*(b+w) := by
    have k1 := mul_self_le_mul_self ep.le em
    have a := mul_le_mul vm (show m ≤ b+w by linarith only [mb,wp]) mp.le vp.le
    linarith only [ke,k1,a,sq_nonneg (2*w-e)]
  have dp : 0 < 2*(1-z) := by linarith only [zl]
  have cut' := (div_lt_iff₀ dp).mp cut
  have limit := mul_lt_mul_of_pos_left cut' (add_pos_of_pos_of_nonneg vp rn)
  have sqc : (t-K)^2 ≤ C^2 := by simpa only [sq] using mul_self_le_mul_self cp.le low.le
  have frac := (div_le_iff₀ up).mp (le_refl (C^2/U))
  have sq' := mul_le_mul_of_nonneg_right ub (div_nonneg (sq_nonneg C) up.le)
  linarith only [limit,sqc,frac,sq',
    mul_le_mul_of_nonneg_left low.le (mul_pos zp vp).le,
    mul_nonneg rn (mul_pos zp c).le,
    mul_nonneg (mul_nonneg dp.le rn) (sub_nonneg.mpr km),
    mul_nonneg (mul_nonneg dp.le (sq_nonneg r)) (show 0 ≤ b+w by linarith only [mp,mb,wp])]

set_option maxHeartbeats 900000 in
lemma secondRaw {t w r K V U : ℝ}
    (zp : 0 < z) (zl : z < 1) (kb : k ≤ b)
    (kn : 0 ≤ k) (wp : 0 < w) (tw : t = w+k) (rn : 0 ≤ r)
    (up : 0 < U) (ue : U = σ+w+r) (ub : σ ≤ S) (ud : σ-s ≤ D) (ve : V = S+w)
    (low : t-K+(b+w)*r < C)
    (fail : B-H-(t+r)-C < K-(b+w)*r)
    (cut : (z*C+C^2/U)/(2*(1-z))+J ≤ B-H-(t+r)-C)
    (merge : (H+k*(s+(t+r)-k))*t-k*C ≤ J) :
    z*(t-K)+(1-z)*(2*(B-t)*t-2*(1+t)*K-V*(t^2+k^2)-2*D*k*t) < 0 := by
  have tp : 0 < t := by linarith only [tw,wp,kn]
  have den : 0 < 2*(1-z) := by linarith only [zl]
  have cut' := (div_le_iff₀ den).mp (le_sub_iff_add_le.mpr cut)
  have sqc : 2*U*(t+k)*C-(U*(t+k))^2 ≤ C^2 := by
    linarith only [sq_nonneg (C-U*(t+k))]
  have sq' := (le_div_iff₀ up).mpr (show (2*(t+k)*C-U*(t+k)^2)*U ≤ C^2 by linarith only [sqc])
  have h : z*(t-K+(b+w)*r)+(1-z)*(2*(B-t-r)*t-2*(1+t)*(K-(b+w)*r)
      +2*k*(s+(w+r))*t-U*(t+k)^2) < 0 := by
    rw [show w+r=t+r-k by linarith only [tw]]
    linarith only [cut',mul_le_mul_of_nonneg_left sq' (sub_nonneg.mpr zl.le),
      mul_nonneg zp.le (div_nonneg (sq_nonneg C) up.le),mul_lt_mul_of_pos_left low zp,
      mul_le_mul_of_nonneg_left merge den.le,mul_lt_mul_of_pos_left fail den,
      mul_lt_mul_of_pos_left fail (mul_pos den tp)]
  have orient : -(V+r)*(t^2+k^2)-2*D*k*t ≤ 2*k*(s+(w+r))*t-U*(t+k)^2 := by
    rw [ue,ve]
    linarith only [mul_nonneg (sub_nonneg.mpr ub) (add_nonneg (sq_nonneg t) (sq_nonneg k)),
      mul_nonneg (sub_nonneg.mpr ud) (mul_nonneg kn tp.le)]
  have rcoef : 0 ≤ 2*(1+t)*(b-k)+t^2-k^2 := by
    have cmp := mul_self_le_mul_self kn (show k ≤ t by linarith only [tw,wp])
    linarith only [cmp,mul_nonneg (show 0 ≤ 1+t by linarith only [tp]) (sub_nonneg.mpr kb)]
  have rb := mul_nonneg (mul_nonneg (sub_nonneg.mpr zl.le) rn) rcoef
  have rw' := mul_nonneg (mul_nonneg zp.le rn) (show 0 ≤ b+w by linarith only [kn,kb,wp])
  rw [show w=t-k by linarith only [tw]] at h orient rw'
  linarith only [h,mul_le_mul_of_nonneg_left orient (sub_nonneg.mpr zl.le),rb,rw']

set_option maxHeartbeats 1000000 in
lemma conflict {t w K V : ℝ}
    (zl : z < 1) (bp : 0 < B) (be : B = (1-m)*A) (tp : 0 < t)
    (wp : 0 < w) (kn : 0 ≤ k) (tw : t = w+k) (tb : 2*t ≤ B)
    (ke : K = w*(A-m-w)) (vp : 0 < V) (ve : V = S+w)
    (ok : SafePair z m A S D)
    (gap₁ : z*(t-K)*V+(t-K)^2 < 2*(1-z)*V*K)
    (gap₂ : z*(t-K)+(1-z)*(2*(B-t)*t-2*(1+t)*K-V*(t^2+k^2)-2*D*k*t) < 0) :
    False := by
  let a := t/B
  let p := w/t
  let Y := (A-m)/B
  let Q := z/B
  let q := load Y a p
  have ap : 0 < a := div_pos tp bp
  have ah : a ≤ 1/2 := by unfold a; rw [div_le_iff₀ bp]; linarith only [tb]
  have pp : 0 < p := div_pos wp tp
  have pu : p ≤ 1 := by unfold p; rw [div_le_iff₀ tp]; linarith only [tw,kn]
  have bz : B*Q = z := mul_div_cancel₀ _ bp.ne'
  have bt : B*a = t := mul_div_cancel₀ _ bp.ne'
  have pt : p*t = w := div_mul_cancel₀ _ tp.ne'
  have eq : B*p*a = w := by rw [mul_right_comm,bt,mul_comm,pt]
  have pk : (1-p)*t = k := by linarith only [pt,tw]
  have qk : B*t*q = K := by
    unfold q load
    rw [ke,show B*t*(p*(Y-p*a)) = p*t*(B*Y-B*p*a) by ring,pt,eq]
    unfold Y
    rw [mul_div_cancel₀ _ bp.ne']
  have good := ok a p ap ah pp.le pu
  rw [← be] at good
  rcases good with u|u
  · change 0 ≤ Q-(2-z)*q+a*(1-B*q)^2/(S+B*p*a) at u
    rw [eq,← ve] at u
    have h := mul_nonneg (mul_pos bp (mul_pos tp vp)).le u
    have idn : B*(t*V)*(Q-(2-z)*q+a*(1-B*q)^2/V)
        = z*(t-K)*V+(t-K)^2-2*(1-z)*V*K := by
      rw [← qk,← bz]
      field_simp
      rw [show t = B*a from bt.symm]
      ring
    linarith only [idn,h,gap₁]
  change 0 ≤ 1-a-(1+B*a+z/(2*(1-z)))*q-a*(S+B*p*a)/2*(1+(1-p)^2)-
    a*D*(1-p)+Q/(2*(1-z)) at u
  rw [eq,← ve] at u
  have h := mul_nonneg (mul_pos (mul_pos bp tp)
    (show 0 < 2*(1-z) by linarith only [zl])).le u
  have idn : B*t*(2*(1-z))*(1-a-(1+B*a+z/(2*(1-z)))*q-a*V/2*(1+(1-p)^2)-
      a*D*(1-p)+Q/(2*(1-z))) =
      z*(t-K)+(1-z)*(2*(B-t)*t-2*(1+t)*K-V*(t^2+k^2)-2*D*k*t) := by
    rw [← qk,← pk,← bt]
    have pos := sub_pos.mpr zl
    field_simp
    rw [← bz]
    ring
  linarith only [idn,h,gap₂]

set_option maxHeartbeats 1200000 in
lemma noFailure {w : ℝ} (zp : 0 < z) (sz : 2*z ≤ m) (au : m+A ≤ 1)
    (ma : m+z < A) (ord : (s=m ∧ b=1-A ∧ σ=m) ∨ (s=1-A ∧ b=m ∧ σ=w))
    (kn : 0 ≤ k) (km : k ≤ m) (ks : k ≤ σ)
    (hn : 0 ≤ H) (yn : 0 ≤ y) (yx : y ≤ x) (_cn : 0 ≤ C) (jn : 0 ≤ J)
    (paid : H+x+y ≤ (1-m)*A) (dc : C ≤ (1-m)*A-H-x)
    (quad : 0 < σ+x-k → C+(z*C+C^2/(σ+x-k))/(2*(1-z))+J ≤ (1-m)*A-H-x)
    (merge : s+x-k ≤ 1 → (H+k*(s+x-k))*y-k*C ≤ J)
    (sw : w ≤ S) (sm : m ≤ S) (dn : 0 ≤ D) (dw : S-(1-A) ≤ D)
    (em : A-m ≤ 2*m) (ok : SafePair z m A S D) :
    0 ≤ (1-s-(x-k))*(1-b-(y-k))-k-H-C := by
  by_contra! bad
  let B := (1-m)*A
  let e := A-m
  let t := y
  let l := y-k
  let r := x-y
  let K := l*(e-l)
  let V := S+l
  let U := σ+x-k
  have mp : 0 < m := by linarith only [zp,sz]
  have ap : 0 < A := by linarith only [mp,ma,zp]
  have ml : m < 1 := by linarith only [ap,au]
  have bp : 0 < B := mul_pos (sub_pos.mpr ml) ap
  have ep : 0 < e := by unfold e; linarith only [ma,zp]
  have el : e < 1 := by unfold e; linarith only [mp,au]
  have zl : z < 1 := by linarith only [mp,sz,ml]
  have rn : 0 ≤ r := sub_nonneg.mpr yx
  have mb : m ≤ b := by rcases ord with ⟨_,h,_⟩|⟨_,h,_⟩ <;> linarith only [h,au]
  have kb := km.trans mb
  have ub : σ ≤ S := by rcases ord with ⟨_,_,h⟩|⟨_,_,h⟩ <;> linarith only [h,sm,sw]
  have ud : σ-s ≤ D := by
    rcases ord with ⟨a,_,h⟩|⟨a,_,h⟩ <;> linarith only [a,h,sw,dw,dn]
  have bs : B ≤ 1-s := by
    unfold B
    rcases ord with ⟨a,_,_⟩|⟨a,_,_⟩
    · linarith only [a,mul_nonneg (sub_nonneg.mpr ml.le)
        (show 0 ≤ 1-A by linarith only [au,mp])]
    · linarith only [a,mul_pos mp ap]
  have cv : s+x-k ≤ 1 := by
    unfold B at bs
    linarith only [paid,yn,hn,kn,bs]
  have eq : (1-s-(x-k))*(1-b-(y-k))-k-H-C = B-H-x-C-K+(b+l)*r := by
    unfold B K l e r
    rcases ord with ⟨a,b',_⟩|⟨a,b',_⟩ <;> rw [a,b'] <;> ring
  have fail : B-H-x-C < K-(b+l)*r := by linarith only [eq,bad]
  have kpos : 0 < K := by
    have a := mul_nonneg (show 0 ≤ b+l by unfold l; linarith only [kb,yn]) rn
    change C ≤ B-H-x at dc
    linarith only [fail,dc,a]
  have lp : 0 < l := by
    by_contra! nl
    exact kpos.not_ge (mul_nonpos_of_nonpos_of_nonneg nl (by linarith only [ep,nl]))
  have tp : 0 < y := by unfold l at lp; linarith only [lp,kn]
  have up : 0 < U := by unfold U; linarith only [ks,tp,yx]
  have ue : U = σ+l+r := by unfold U l r; ring
  have low : y-K+(b+l)*r < C := by
    change H+x+y ≤ B at paid
    linarith only [fail,paid]
  have smaller : y-K < C := by
    linarith only [low,mul_nonneg (show 0 ≤ b+l by linarith only [lp,mb,mp]) rn]
  have bound : (z*C+C^2/U)/(2*(1-z))+J ≤ B-H-x-C := by
    have q := quad up
    change C+(z*C+C^2/U)/(2*(1-z))+J ≤ B-H-x at q
    linarith only [q]
  have vm : m ≤ V := by unfold V; linarith only [sm,lp]
  have g₁ := firstRaw zp zl mp mb tp lp (show l ≤ y by unfold l; linarith only [kn])
    rn ep el em (show K = l*(e-l) from rfl) vm up
    (show U ≤ V+r by rw [ue]; unfold V; linarith only [ub]) smaller
    (by linarith only [bound,fail,jn])
  have tw : y = l+k := by unfold l; ring
  have tr : y+r = x := by unfold r; ring
  have g₂ := secondRaw zp zl kb kn lp tw rn up ue ub ud
    (show V = S+l from rfl) low (B := B) (H := H) (J := J)
    (by rw [tr]; exact fail) (by rw [tr]; exact bound) (by rw [tr]; exact merge cv)
  exact conflict zl bp (show B = (1-m)*A from rfl) tp lp kn tw
    (by unfold B; linarith only [paid,hn,yx]) (show K = l*(A-m-l) from rfl)
    (mp.trans_le vm) (show V = S+l from rfl) ok g₁ g₂

end
end ColoringUnitScalar

namespace ColoringUnit
open ColoringUnitScalar
noncomputable section

lemma esmall {m A z : ℝ} (zp : 0 < z) (sz : 2*z ≤ m) (au : m+A ≤ 1)
    (ma : m+z < A) (cap : (1-m)*((1-m)*A) ≤ m+z) : A-m ≤ 2*m := by
  have mp : 0 < m := by linarith only [sz,zp]
  rcases le_or_gt (1/4) m with h|h
  · linarith only [h,au]
  have a : 0 < A := by linarith only [ma,mp,zp]
  have sq : 1/2 ≤ (1-m)*(1-m) := by linarith only [h,sq_nonneg m]
  linarith only [cap,mul_le_mul_of_nonneg_right sq a.le,sz]

lemma check : scalar := by
  intro z m A w s b σ k H x y C J zp sz au ma range ord kn km ks hn yn yx cn jn paid dc quad merger
  have mp : 0 < m := by linarith only [sz,zp]
  have ap : 0 < A := by linarith only [ma,mp,zp]
  have ml : m < 1 := by linarith only [au,ap]
  have inc : m < A := by linarith only [zp,ma]
  rcases range with ⟨cap,top,width⟩|⟨cap,width⟩
  · have above : A ≤ 9/16 := by
      by_contra! gt
      have lower : 1/4 < m := by
        linarith only [mul_lt_mul_of_pos_left gt (sub_pos.mpr ml),cap,sz]
      linarith only [top,mul_nonneg (sub_nonneg.mpr lower.le)
        (show 0 ≤ 7/4-m by linarith only [ml]),gt]
    have em := esmall zp sz au ma (show (1-m)*((1-m)*A) ≤ m+z by
      linarith only [cap,mul_pos mp (mul_pos (sub_pos.mpr ml) ap)])
    exact noFailure zp sz au ma ord kn km ks hn yn yx cn jn paid dc quad merger width
      (by linarith only [above,au]) (by linarith only [above]) (by linarith) em
      (frontAll mp inc au above zp.le sz cap)
  exact noFailure zp sz au ma ord kn km ks hn yn yx cn jn paid dc quad merger width
    (by linarith only [au]) le_rfl (by linarith) (esmall zp sz au ma cap)
    (backAll mp inc au zp.le sz cap)

end
end ColoringUnit

namespace ColoringUnit
open Finset ColoringProjection
noncomputable section

variable {n : ℕ} {F : Finset (Finset (Fin n))} {W : Finset (Fin n) → ℝ}
  {M G I D O : Finset (Fin n)} {z m A w s b σ : ℝ}

lemma bridge_cross (zp : 0 < z) (r : Rec F z W) (pos : ∀ S, 0 < W S)
    (G D O : Finset (Fin n)) : 0 ≤ cross F W z G D O :=
  mul_nonneg zp.le (sum_nonneg fun y _ =>
    mul_nonneg zp.le (sum_nonneg fun x _ => covar_nonneg zp r pos G x y))

lemma bridge_demote (zp : 0 < z) (r : Rec F z W) (pos : ∀ S, 0 < W S)
    (go : Disjoint G O) (D : Finset (Fin n)) :
    cross F W z G D O ≤ charge F W z (G ∪ O) D - charge F W z G D := by
  rw [cross_reverse]
  have h := demote (O := D) zp r pos go
  have t := charge_mono (G := G) (D := O) (O := D) zp r pos
  linarith only [h,mul_nonneg zp.le (sub_nonneg.mpr t)]

-- Demote all of O. The old query estimate pays both the increase at I
-- and the quadratic lower bound on the increase at D.
set_option maxHeartbeats 700000 in
lemma bridge_oriented (sc : scalar) (zp : 0 < z) (zl : z < 1)
    (sz : 2*z ≤ m) (cap : m+A ≤ 1) (bad : m+z < A) (ran : Range z m A w)
    (orientation : (s = m ∧ b = 1-A ∧ σ = m) ∨ (s = 1-A ∧ b = m ∧ σ = w))
    (km : (I.card:ℝ)*z ≤ m) (width : (I.card:ℝ)*z + (D.card:ℝ)*z ≤ σ)
    (r : Rec F z W) (old : OnQueries F M z ((1-m)*A))
    (mn : ColoringMerge.Minimal F W z G I D O s b)
    (gd : Disjoint G D) (go : Disjoint G O) (gi : Disjoint G I)
    (doo : Disjoint D O) (di : Disjoint D I) (io : Disjoint I O)
    (cover : I ∪ D ∪ O ⊆ M) (order : charge F W z G O ≤ charge F W z G D) :
    0 ≤ ColoringMerge.cost F W z G I D O s b := by
  obtain ⟨pos,ok⟩ := old W r
  have gID : Disjoint G (I ∪ D) := disjoint_union_right.mpr ⟨gi,gd⟩
  have gAll := disjoint_union_right.mpr ⟨gID,go⟩
  have idO : Disjoint (I ∪ D) O := disjoint_union_left.mpr ⟨io,doo⟩
  have total := ok G _ gAll cover
  rw [split_charge idO,split_charge di.symm] at total
  have reduced := ok (G ∪ O) (I ∪ D) (disjoint_union_left.mpr ⟨gID,idO.symm⟩)
    (subset_union_left.trans cover)
  rw [split_charge di.symm] at reduced
  have riseI := bridge_demote zp r pos go I
  have riseD := bridge_demote zp r pos go D
  have jn := bridge_cross zp r pos G I O
  have dn : 0 ≤ (D.card:ℝ)*z := by positivity
  refine sc z m A w s b σ ((I.card:ℝ)*z) (charge F W z G I) (charge F W z G D)
    (charge F W z G O) (cross F W z G D O) (cross F W z G I O)
    zp sz cap bad ran orientation (by positivity) km (by linarith only [dn,width])
    (nonneg_charge zp r pos G I) (nonneg_charge zp r pos G O) order
    (bridge_cross zp r pos G D O) jn total ?_ ?_ ?_
  · linarith only [reduced,riseI,riseD,jn]
  · intro up
    have room : (D.card:ℝ)*z + charge F W z G D ≤ σ + charge F W z G D - (I.card:ℝ)*z :=
      by linarith only [width]
    have gain := coloring_profile_projection_quadratic zp zl r pos go up room
    dsimp only at gain
    rw [cross_reverse] at gain
    linarith only [gain,riseI,reduced]
  · exact ColoringMerge.bound zp r pos mn gi go di doo io

lemma bridge_cost (sc : scalar) (zp : 0 < z) (zl : z < 1)
    (sz : 2*z ≤ m) (cap : m+A ≤ 1) (bad : m+z < A) (ran : Range z m A w)
    (row : (I.card:ℝ)*z + (D.card:ℝ)*z = m) (width : (I.card:ℝ)*z + (O.card:ℝ)*z ≤ w)
    (r : Rec F z W) (old : stable F M z ((1-m)*A))
    (gd : Disjoint G D) (go : Disjoint G O) (gi : Disjoint G I)
    (doo : Disjoint D O) (di : Disjoint D I) (io : Disjoint I O)
    (cover : I ∪ D ∪ O ⊆ M) :
    0 ≤ ColoringMerge.cost F W z G I D O m (1-A) := by
  obtain ⟨f,hf,V,rv,lo,mn⟩ := ColoringMerge.minimize r G I D O m (1-A)
  have km : (I.card:ℝ)*z ≤ m := by
    linarith only [row,show 0 ≤ (D.card:ℝ)*z by positivity]
  refine le_trans ?_ lo
  rcases le_total (charge (F.image f) V z G O) (charge (F.image f) V z G D) with ord|ord
  · exact bridge_oriented sc zp zl sz cap bad ran (Or.inl ⟨rfl,rfl,rfl⟩)
      km row.le rv (old f hf) mn gd go gi doo di io cover ord
  rw [ColoringMerge.cost_swap]
  have cover' : I ∪ O ∪ D ⊆ M := by rw [union_right_comm]; exact cover
  exact bridge_oriented sc zp zl sz cap bad ran (Or.inr ⟨rfl,rfl,rfl⟩)
    km width rv (old f hf) mn.swap go gd gi doo.symm io.symm di.symm cover' ord

-- At a full complement the signed cost is the difference between the
-- target charge and the new charge, multiplied by the row denominator.
set_option maxHeartbeats 700000 in
lemma bridge_full {R T : Finset (Fin n)} {W' : Finset (Fin n) → ℝ}
    (sc : scalar) (zp : 0 < z) (zl : z < 1)
    (sz : 2*z ≤ (R.card:ℝ)*z) (cap : (R.card:ℝ)*z+A ≤ 1) (bad : (R.card:ℝ)*z+z < A)
    (ran : Range z ((R.card:ℝ)*z) A ((T.card:ℝ)*z))
    (old : stable F (T ∪ R) z ((1-(R.card:ℝ)*z)*A))
    (r : Rec F z W) (r' : Rec (insert R F) z W') (pos : ∀ S, 0 < W S)
    (den : 0 < 1-(((G ∩ R).card:ℝ)*z + charge F W z (G \ R) (G ∩ R)))
    (pp : 0 < W' G) (sub : univ \ G ⊆ T) :
    charge (insert R F) W' z G (univ \ G) ≤ A := by
  let B := G \ R
  let Q := univ \ G
  let I := Q ∩ R
  let D := G ∩ R
  let O := Q \ R
  obtain ⟨gd,go,gi,doo,di,io,_,card⟩ := partitions G R
  change Disjoint B D at gd
  change Disjoint B O at go
  change Disjoint B I at gi
  change Disjoint D O at doo
  change Disjoint D I at di
  change Disjoint I O at io
  change I.card+D.card = R.card at card
  have cover : I ∪ D ∪ O ⊆ T ∪ R := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · rcases mem_union.mp h with h|h
      · exact mem_union_right _ (mem_inter.mp h).2
      exact mem_union_right _ (mem_inter.mp h).2
    exact mem_union_left _ (sub (mem_sdiff.mp h).1)
  have row : (I.card:ℝ)*z + (D.card:ℝ)*z = (R.card:ℝ)*z := by
    rw [← add_mul,← Nat.cast_add,card]
  have width : (I.card:ℝ)*z + (O.card:ℝ)*z ≤ (T.card:ℝ)*z := by
    rw [← add_mul,← Nat.cast_add,← card_union_of_disjoint io]
    apply mul_le_mul_of_nonneg_right _ zp.le
    exact Nat.cast_le.mpr (card_le_card (union_subset (inter_subset_left.trans sub)
      (sdiff_subset.trans sub)))
  have c := bridge_cost sc zp zl sz cap bad ran row width r old gd go gi doo di io cover
  have e := eval_queries r r' pos G pp
  change (1-((D.card:ℝ)*z + charge F W z B D))*charge (insert R F) W' z G Q =
    charge F W z B I + (I.card:ℝ)*z*((D.card:ℝ)*z + charge F W z B D) +
    (1-((D.card:ℝ)*z + charge F W z B D))*charge F W z B O + cross F W z B D O at e
  change 0 < 1-((D.card:ℝ)*z + charge F W z B D) at den
  change charge (insert R F) W' z G Q ≤ A
  apply (mul_le_mul_iff_right₀ den).mp
  dsimp only [ColoringMerge.cost] at c
  rw [← row] at c
  linarith only [c,e]

lemma extend_of_scalar (n : ℕ) (sc : ColoringUnit.scalar) : ColoringUnit.extend n := by
  intro F R T z A m zp sz cap bad ran old W' r'
  obtain ⟨W,r⟩ := ColoringMerge.hasRec F z
  have initial := old id (fun _ _ => rfl)
  rw [image_id] at initial
  obtain ⟨pos,ok⟩ := initial W r
  have zl : z < 1 := by linarith only [sz,cap,bad,zp]
  have sl : m < 1 := by linarith only [sz,cap,bad,zp]
  have al : A < 1 := by linarith only [sz,cap,zp]
  have room : (1-m)*A < 1-m := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left al (sub_pos.mpr sl)
  have den (G : Finset (Fin n)) :
      0 < 1-(((G ∩ R).card:ℝ)*z + charge F W z (G \ R) (G ∩ R)) := by
    have sep : Disjoint (G \ R) (G ∩ R) :=
      disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_inter.mp hy).2
    have bound := ok _ _ sep (fun _ hx => mem_union_right _ (mem_inter.mp hx).2)
    have cnt : ((G ∩ R).card:ℝ)*z ≤ m :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right)) zp.le
    linarith only [bound,cnt,room]
  have pp (G : Finset (Fin n)) : 0 < W' G := by
    rw [eval_row r r' pos]
    exact mul_pos (den G) (pos _)
  refine ⟨pp,?_⟩
  intro G Q dis qt
  have sub : G ⊆ univ \ Q := fun x hx => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp dis hx⟩
  have eq : univ \ (univ \ Q) = Q := by ext; simp
  have h := bridge_full sc zp zl sz cap bad ran old r r' pos (den (univ \ Q)) (pp _)
    (by rw [eq]; exact qt)
  rw [eq] at h
  refine le_trans ?_ h
  unfold charge
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun y _ =>
    sub_le_sub ((covMonotone zp r' pp _ _ sub).1 y) le_rfl) zp.le

end
end ColoringUnit

open Finset ColoringProjection ColoringCritical in
theorem coloring_profile_projection_unit {n : ℕ} {F : Finset (Finset (Fin n))}
    {R S T : Finset (Fin n)} {z E r : ℝ}
    (hr : IsGraphIndepRadius
      (coloring_profile_covered_graph (insert T (insert S (insert R F)))) r)
    (zp : 0 < z) (bd : Budget z F E)
    (sizes : ∀ U ∈ F, U.card ≤ R.card) :
    let s := (R.card:ℝ)*z
    let t := (S.card:ℝ)*z
    let u := (T.card:ℝ)*z
    2*z ≤ s → s ≤ t → t ≤ u → u < 1 → UnitSlope z E s t u → z ≤ r := by
  exact coloring_profile_projection_unit_reduction hr zp bd sizes
    (ColoringUnit.extend_of_scalar n ColoringUnit.check)
