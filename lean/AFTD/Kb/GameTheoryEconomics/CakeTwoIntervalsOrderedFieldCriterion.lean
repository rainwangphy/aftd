import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeCountableFieldReduction
import AFTD.Kb.GameTheoryEconomics.BoundedEnvyFreeTwoIntervalsThree
import AFTD.Kb.GameTheoryEconomics.HasBoundedEnvyFreeIntervalProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.RwCakeEnvyFreeIntervals
import AFTD.Kb.GameTheoryEconomics.CakePieceValue
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cake_two_intervals_ordered_field_criterion

Topic: fair_division   Node: 96318aab033b

Provenance: original. Related work: OP-4191. Compare arXiv:2405.14068, which verifies fixed protocols in a programming language by piecewise uniform models and linear real arithmetic. Here the protocol may branch arbitrarily on real answers, and its existence is characterized by division over ordered fields.

For every positive natural number n, there exists a single bounded deterministic query protocol on real nonatomic probability cakes for n agents, producing a complete envy-free allocation with at most two intervals per agent for all valid query answers, if and only if the following existence property holds over every linearly ordered field K. For all n nondecreasing functions F_i from K to K satisfying F_i(0)=0 and F_i(1)=1 and taking every value in [0,1] at an argument in [0,1], there exist a natural number m, a sequence t from the naturals into K and an owner map o from Fin m to Fin n. We require t(0)=0, t(m)=1, t(l) ≤ t(l+1) for l<m and at most two indices per owner. For all i,j the sum over l with owner j of F_i(t(l+1)) minus F_i(t(l)) is at most the corresponding sum over l with owner i.
-/

namespace CakeBack
open MeasureTheory Filter Set Topology
noncomputable section

lemma interpolate {ι : Type} (s : Finset ι) (u w : ι → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, u i ≤ u j → w i ≤ w j)
    (z : ∃ i ∈ s, u i = 0 ∧ w i = 0) (o : ∃ i ∈ s, u i = 1 ∧ w i = 1)
    (b : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧ μ (Icc 0 1) = 1 ∧
      ∀ i ∈ s, ∀ j ∈ s, μ.real (Icc (u i) (u j)) = max 0 (w j - w i) := by
  classical
  obtain ⟨i₀,h₀,u₀,w₀⟩ := z
  obtain ⟨i₁,h₁,u₁,w₁⟩ := o
  have hs : s.Nonempty := ⟨i₀,h₀⟩
  let L := max 0 ((s ×ˢ s).sup' (hs.product hs)
    fun p => (w p.1-w p.2)/(u p.1-u p.2))
  have lp : 0 ≤ L := le_max_left _ _
  let f (i : ι) (x : ℝ) := w i - L * max 0 (u i-x)
  let g (x : ℝ) := max 0 (s.sup' hs (fun i => f i x))
  have con : Continuous g := by
    apply continuous_const.max
    exact Continuous.finset_sup'_apply (f:=f) hs fun i _ => by unfold f; fun_prop
  have inc : Monotone g := by
    intro x y xy
    apply max_le_max le_rfl
    apply Finset.sup'_le
    intro i hi
    refine le_trans ?_ (Finset.le_sup' (fun i => f i y) hi)
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (sub_le_sub_left xy _)) lp) _
  have pass (j : ι) (hj : j ∈ s) : g (u j) = w j := by
    apply le_antisymm
    · refine max_le (b j hj).1 (Finset.sup'_le _ _ ?_)
      intro i hi
      unfold f
      rcases le_or_gt (u i) (u j) with ij|ij
      · exact (sub_le_self _ (mul_nonneg lp (le_max_left _ _))).trans (h i hi j hj ij)
      have a : (w i-w j)/(u i-u j) ≤ L :=
        le_trans (Finset.le_sup' (fun p : ι × ι => (w p.1-w p.2)/(u p.1-u p.2))
          (show (i,j) ∈ s ×ˢ s from Finset.mem_product.mpr ⟨hi,hj⟩)) (le_max_right _ _)
      rw [max_eq_right (sub_nonneg.mpr ij.le)]
      linarith [(div_le_iff₀ (sub_pos.mpr ij)).mp a]
    · refine le_trans ?_ (le_max_right _ _)
      have a := Finset.le_sup' (fun i => f i (u j)) hj
      exact le_trans (show w j ≤ f j (u j) by simp [f]) a
  have g0 : g 0 = 0 := by simpa only [u₀,w₀] using pass i₀ h₀
  have g1 : g 1 = 1 := by simpa only [u₁,w₁] using pass i₁ h₁
  let G : StieltjesFunction ℝ := ⟨g,inc,fun _ => con.continuousAt.continuousWithinAt⟩
  have bot : Tendsto G atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
    exact le_antisymm (le_max_left _ _) ((inc hx).trans_eq g0)
  have top : Tendsto G atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    refine le_antisymm (g1.symm.trans_le (inc hx)) ?_
    refine max_le zero_le_one (Finset.sup'_le _ _ ?_)
    intro i hi
    exact (sub_le_self _ (mul_nonneg lp (le_max_left _ _))).trans (b i hi).2
  have meas (x y : ℝ) : G.measure (Icc x y) = ENNReal.ofReal (g y - g x) := by
    have a : Function.leftLim G x = G x :=
      (show ContinuousWithinAt G (Iic x) x from con.continuousAt.continuousWithinAt).leftLim_eq
    rw [G.measure_Icc,a]
  refine ⟨G.measure,⟨by rw [G.measure_univ bot top]; simp⟩,⟨?_⟩,?_,?_⟩
  · intro x
    rw [← Icc_self,meas]
    simp
  · rw [meas,g0,g1]
    simp
  intro i hi j hj
  rw [Measure.real,meas,pass i hi,pass j hj,ENNReal.toReal_ofReal']
  exact max_comm _ _

variable {A B : Type} [Field A] [LinearOrder A] [IsStrictOrderedRing A]
  [Field B] [LinearOrder B] [IsStrictOrderedRing B]

def Agrees (S : Set (A × B)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p.1 ≤ q.1 ↔ p.2 ≤ q.2

def Close (S : Set (A × B)) (z : A × B) : Prop :=
  ∀ p ∈ S, (z.1 ≤ p.1 ↔ z.2 ≤ p.2) ∧ (p.1 ≤ z.1 ↔ p.2 ≤ z.2)

lemma gap {L R : Set B} (hl : L.Finite) (hr : R.Finite)
    (lt : ∀ x ∈ L, ∀ y ∈ R, x < y) : ∃ z, (∀ x ∈ L, x < z) ∧ ∀ y ∈ R, z < y := by
  classical
  by_cases l : L.Nonempty
  · obtain ⟨x,hx,h⟩ := hl.toFinset.exists_max_image id (by simpa)
    simp only [Finite.mem_toFinset,id_eq] at hx h
    by_cases r : R.Nonempty
    · obtain ⟨y,hy,g⟩ := hr.toFinset.exists_min_image id (by simpa)
      simp only [Finite.mem_toFinset,id_eq] at hy g
      obtain ⟨z,xz,zy⟩ := exists_between (lt x hx y hy)
      exact ⟨z,fun a ha => lt_of_le_of_lt (h a ha) xz,fun a ha => lt_of_lt_of_le zy (g a ha)⟩
    exact ⟨x+1,fun a ha => lt_of_le_of_lt (h a ha) (by simp),fun a ha => (r ⟨a,ha⟩).elim⟩
  by_cases r : R.Nonempty
  · obtain ⟨y,hy,g⟩ := hr.toFinset.exists_min_image id (by simpa)
    simp only [Finite.mem_toFinset,id_eq] at hy g
    exact ⟨y-1,fun a ha => (l ⟨a,ha⟩).elim,fun a ha => lt_of_lt_of_le (by simp) (g a ha)⟩
  exact ⟨0,fun a ha => (l ⟨a,ha⟩).elim,fun a ha => (r ⟨a,ha⟩).elim⟩

lemma insert_left {S : Set (A × B)} (hs : S.Finite) (e : Agrees S) (x : A) :
    ∃ y : B, Close S (x,y) := by
  by_cases u : ∃ p ∈ S, p.1 = x
  · obtain ⟨p,hp,rfl⟩ := u
    exact ⟨p.2,fun q hq => ⟨e p hp q hq,e q hq p hp⟩⟩
  let L := {p ∈ S | p.1 < x}
  let R := {p ∈ S | x < p.1}
  have l : L.Finite := hs.sep _
  have r : R.Finite := hs.sep _
  have t : ∀ a ∈ Prod.snd '' L, ∀ b ∈ Prod.snd '' R, a < b := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    exact lt_of_not_ge (fun he => (hp.2.trans hq.2).not_ge ((e q hq.1 p hp.1).mpr he))
  obtain ⟨y,lo,hi⟩ := gap (l.image _) (r.image _) t
  refine ⟨y,?_⟩
  intro p hp
  rcases lt_or_gt_of_ne (show p.1 ≠ x from fun h => u ⟨p,hp,h⟩) with a|a
  · have b := lo _ ⟨p,⟨hp,a⟩,rfl⟩
    exact ⟨iff_of_false a.not_ge b.not_ge,iff_of_true a.le b.le⟩
  have b := hi _ ⟨p,⟨hp,a⟩,rfl⟩
  exact ⟨iff_of_true a.le b.le,iff_of_false a.not_ge b.not_ge⟩

lemma insert_right {S : Set (A × B)} (hs : S.Finite) (e : Agrees S) (y : B) :
    ∃ x : A, Close S (x,y) := by
  have a : Agrees (Prod.swap '' S) := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    exact (e p hp q hq).symm
  obtain ⟨x,hx⟩ := insert_left (hs.image Prod.swap) a y
  refine ⟨x,fun p hp => ?_⟩
  have b := hx _ ⟨p,hp,rfl⟩
  exact ⟨b.1.symm,b.2.symm⟩

def scale (r : ℚ) (x : A × B) : A × B := ((r:A)*x.1,(r:B)*x.2)

def forms (b : Set ℚ) : List (A × B) → Set (A × B)
  | [] => {0}
  | p :: l => image2 (fun r x => scale r p + x) b (forms b l)

lemma fin_forms {b : Set ℚ} (hb : b.Finite) (l : List (A × B)) :
    (forms b l).Finite := by
  induction l with
  | nil => exact finite_singleton _
  | cons p l ih => exact Finite.image2 _ hb ih

def grow (b : Set ℚ) : Set ℚ := b ∪ image2 (fun x y : ℚ => x/y)
    (image2 (· - ·) b b) (image2 (· - ·) b b)

lemma grow_fin {b : Set ℚ} (h : b.Finite) : (grow b).Finite :=
  h.union (Finite.image2 _ (Finite.image2 _ h h) (Finite.image2 _ h h))

lemma grow_in (b : Set ℚ) : b ⊆ grow b := subset_union_left

lemma forms_mono {b c : Set ℚ} (h : b ⊆ c) (l : List (A × B)) : forms b l ⊆ forms c l := by
  induction l with
  | nil => exact Subset.rfl
  | cons p l ih =>
    rintro _ ⟨a,ha,x,hx,rfl⟩
    exact ⟨a,h ha,x,ih hx,rfl⟩

def divdiff (x y : A × B) (r s : ℚ) : A × B :=
  ((x.1-y.1)/((r:A)-s),(x.2-y.2)/((r:B)-s))

lemma diff_in {b : Set ℚ} {l : List (A × B)} {x y : A × B} {r s : ℚ}
    (hx : x ∈ forms b l) (hy : y ∈ forms b l) (hr : r ∈ b) (hs : s ∈ b) :
    divdiff x y r s ∈ forms (grow b) l := by
  induction l generalizing x y with
  | nil =>
    simp [forms] at hx hy
    simp [hx,hy,forms,divdiff]
  | cons p l ih =>
    obtain ⟨a,ha,u,hu,rfl⟩ := hx
    obtain ⟨c,hc,v,hv,rfl⟩ := hy
    refine ⟨(a-c)/(r-s),Or.inr ⟨_,⟨a,ha,c,hc,rfl⟩,_,⟨r,hr,s,hs,rfl⟩,rfl⟩,
      _,ih hu hv,?_⟩
    ext <;> simp [divdiff,scale,div_eq_mul_inv] <;> ring

lemma cmp_lt {A : Type} [Field A] [LinearOrder A] [IsStrictOrderedRing A]
    (a b x : A) {r s : ℚ} (h : s < r) :
    (r:A)*x+a ≤ (s:A)*x+b ↔ x ≤ (b-a)/((r:A)-s) := by
  rw [le_div_iff₀ (sub_pos.mpr (show (s:A) < r by exact_mod_cast h))]
  constructor <;> intro w <;> nlinarith only [w]

lemma cmp_gt {A : Type} [Field A] [LinearOrder A] [IsStrictOrderedRing A]
    (a b x : A) {r s : ℚ} (h : r < s) :
    (r:A)*x+a ≤ (s:A)*x+b ↔ (a-b)/((s:A)-r) ≤ x := by
  rw [div_le_iff₀ (sub_pos.mpr (show (r:A) < s by exact_mod_cast h))]
  constructor <;> intro w <;> nlinarith only [w]

lemma push_agree {b : Set ℚ} {l : List (A × B)}
    (h : Agrees (forms (grow b) l)) {z : A × B}
    (c : Close (forms (grow b) l) z) : Agrees (forms b (z::l)) := by
  rintro _ ⟨r,hr,u,hu,rfl⟩ _ ⟨s,hs,v,hv,rfl⟩
  simp only [Prod.fst_add,Prod.snd_add,scale]
  rcases lt_trichotomy r s with lt|eq|gt
  · rw [cmp_gt _ _ _ lt,cmp_gt _ _ _ lt]
    exact (c _ (diff_in hu hv hs hr)).2
  · rw [eq,add_le_add_iff_left,add_le_add_iff_left]
    exact h _ (forms_mono (grow_in _) _ hu) _ (forms_mono (grow_in _) _ hv)
  rw [cmp_lt _ _ _ gt,cmp_lt _ _ _ gt]
  exact (c _ (diff_in hv hu hr hs)).1

def coeff : ℕ → Set ℚ
  | 0 => {0,1}
  | d+1 => grow (coeff d)

lemma coeff_fin (d : ℕ) : (coeff d).Finite := by
  induction d with
  | zero => simp [coeff]
  | succ _ ih => exact grow_fin ih

lemma coeff_mon : Monotone coeff :=
  monotone_nat_of_le_succ fun _ => grow_in _

lemma mem_base (d : ℕ) : (0:ℚ) ∈ coeff d ∧ (1:ℚ) ∈ coeff d :=
  ⟨coeff_mon (Nat.zero_le d) (by simp [coeff]),coeff_mon (Nat.zero_le d) (by simp [coeff])⟩

lemma form_zero (d : ℕ) (l : List (A × B)) : (0 : A × B) ∈ forms (coeff d) l := by
  induction l with
  | nil => exact rfl
  | cons p l h => exact ⟨0,(mem_base d).1,0,h,by simp [scale]⟩

lemma form_mem (d : ℕ) {l : List (A × B)} {x : A × B} (h : x ∈ l) :
    x ∈ forms (coeff d) l := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    rcases List.mem_cons.mp h with rfl|a
    · exact ⟨1,(mem_base d).2,0,form_zero d l,by simp [scale]⟩
    exact ⟨0,(mem_base d).1,x,ih a,by simp [scale]⟩

abbrev Fits (d : ℕ) (l : List (A × B)) := Agrees (forms (coeff d) l)

lemma weaken {d e : ℕ} {l : List (A × B)} (h : Fits d l) (he : e ≤ d) : Fits e l :=
  fun _ ha _ hb => h _ (forms_mono (coeff_mon he) l ha) _ (forms_mono (coeff_mon he) l hb)

lemma aligned {d : ℕ} {l : List (A × B)} (h : Fits d l)
    {p q : A × B} (a : p ∈ l) (b : q ∈ l) : p.1 ≤ q.1 ↔ p.2 ≤ q.2 :=
  h p (form_mem d a) q (form_mem d b)

lemma moreK {d : ℕ} {l : List (A × B)} (h : Fits (d+1) l) (x : A) :
    ∃ y : B, Fits d ((x,y)::l) := by
  obtain ⟨y,hy⟩ := insert_left (fin_forms (coeff_fin _) l) h x
  exact ⟨y,push_agree h hy⟩

lemma moreR {d : ℕ} {l : List (A × B)} (h : Fits (d+1) l) (y : B) :
    ∃ x : A, Fits d ((x,y)::l) := by
  obtain ⟨x,hx⟩ := insert_right (fin_forms (coeff_fin _) l) h y
  exact ⟨x,push_agree h hx⟩

lemma start (d : ℕ) : Fits d ([(0,0),(1,1)] : List (A × B)) := by
  rintro _ ⟨a,_,_,⟨b,_,u,hu,rfl⟩,rfl⟩ _ ⟨c,_,_,⟨e,_,v,hv,rfl⟩,rfl⟩
  simp [forms] at hu hv
  simp [hu,hv,scale]

lemma difference {l : List (A × B)} {x y : A × B} {d : ℕ}
    (hx : x ∈ forms (coeff d) l) (hy : y ∈ forms (coeff d) l) :
    x-y ∈ forms (coeff (d+1)) l := by
  have a := diff_in hx hy (mem_base d).2 (mem_base d).1
  have b : divdiff x y 1 0 = x-y := by ext <;> simp [divdiff]
  rw [b] at a
  exact a

lemma plus {l : List (A × B)} {x y : A × B} {d : ℕ}
    (hx : x ∈ forms (coeff d) l) (hy : y ∈ forms (coeff d) l) :
    x+y ∈ forms (coeff (d+2)) l := by
  simpa using difference (forms_mono (grow_in _) _ hx) (difference (form_zero d l) hy)

variable {n : ℕ}
abbrev Row (A : Type) (n : ℕ) := A × ℝ × (Fin n → ℝ)
abbrev Table (A : Type) (n : ℕ) := Finset (Row A n)
def Log (F : Fin n → A → A) (s : Table A n) (l : List (A × ℝ)) : Prop :=
  (0,0,(fun _ => 0)) ∈ s ∧ (1,1,(fun _ => 1)) ∈ s ∧
  ∀ p ∈ s, (p.1,p.2.1) ∈ l ∧ ∀ i, (F i p.1,p.2.2 i) ∈ l

def Valid (F : Fin n → A → A) : Prop :=
  ∀ i, Monotone (F i) ∧ F i 0 = 0 ∧ F i 1 = 1 ∧ (∀ x, 0 ≤ F i x ∧ F i x ≤ 1) ∧
    ∀ x, 0 ≤ x → x ≤ 1 → ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ F i y = x

def Matches (s : Table A n) (μ : TwoIntervals.Profile n) : Prop :=
  ∀ (i : Fin n), ∀ p ∈ s, ∀ q ∈ s,
    TwoIntervals.val μ i (p.2.1,q.2.1) = max 0 (q.2.2 i-p.2.2 i)

variable {F : Fin n → A → A} {l : List (A × ℝ)} {s : Table A n} {d : ℕ}
lemma realize (good : Valid F) (h : Fits d l) (a : Log F s l) :
    ∃ μ, is_cake_profile μ ∧ Matches s μ := by
  have z : ((0:A), (0:ℝ)) ∈ l := (a.2.2 _ a.1).1
  have o : ((1:A), (1:ℝ)) ∈ l := (a.2.2 _ a.2.1).1
  have r (i : Fin n) : ∃ ν : Measure ℝ,
      IsProbabilityMeasure ν ∧ NullSingletonClass ν ∧ ν (Icc 0 1) = 1 ∧
      ∀ p ∈ s, ∀ q ∈ s, ν.real (Icc p.2.1 q.2.1) = max 0 (q.2.2 i-p.2.2 i) := by
    refine interpolate s (fun p => p.2.1) (fun p => p.2.2 i) ?_
      ⟨_,a.1,rfl,rfl⟩ ⟨_,a.2.1,rfl,rfl⟩ ?_
    · intro p hp q hq pq
      exact (aligned h ((a.2.2 _ hp).2 i) ((a.2.2 _ hq).2 i)).mp
        ((good i).1 ((aligned h (a.2.2 _ hp).1 (a.2.2 _ hq).1).mpr pq))
    intro p hp
    have u := (good i).2.2.2.1 p.1
    exact ⟨(aligned h z ((a.2.2 _ hp).2 i)).mp u.1,
      (aligned h ((a.2.2 _ hp).2 i) o).mp u.2⟩
  choose μ hm using r
  exact ⟨μ,fun i => ⟨(hm i).1,(hm i).2.1,(hm i).2.2.1⟩,fun i => (hm i).2.2.2⟩

lemma many (I : Finset (Fin n)) (f : Fin n → A) (a : Fits (d+I.card) l) :
    ∃ l' : List (A × ℝ), l ⊆ l' ∧ Fits d l' ∧ ∃ u : Fin n → ℝ, ∀ i ∈ I, (f i,u i) ∈ l' := by
  classical
  induction I using Finset.induction_on generalizing l with
  | empty => exact ⟨l,List.Subset.refl _,by simpa using a,fun _ => 0,by simp⟩
  | @insert i I hi ih =>
    rw [Finset.card_insert_of_notMem hi,← Nat.add_assoc] at a
    obtain ⟨b,hb⟩ := moreK a (f i)
    obtain ⟨m,hm,g,u,e⟩ := ih hb
    refine ⟨m,fun _ hx => hm (List.mem_cons_of_mem _ hx),g,Function.update u i b,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with h|h
    · subst j
      rw [Function.update_self]
      exact hm (by simp)
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi h)]
    exact e j h

lemma extra (a : Log F s l) (x : A) (y : ℝ)
    (h : Fits (d+n) ((x,y)::l)) :
    ∃ (m : List (A × ℝ)) (S : Table A n) (u : Fin n → ℝ),
    Fits d m ∧ Log F S m ∧ s ⊆ S ∧ (x,y,u) ∈ S ∧ l ⊆ m := by
  classical
  obtain ⟨m,hm,g,u,e⟩ := many Finset.univ (fun i => F i x)
    (d:=d) (l:=(x,y)::l) (by simpa using h)
  let p : Row A n := (x,y,u)
  have sub : l ⊆ m := fun _ hx => hm (List.mem_cons_of_mem _ hx)
  refine ⟨m,insert p s,u,g,⟨Finset.mem_insert_of_mem a.1,
    Finset.mem_insert_of_mem a.2.1,?_⟩,Finset.subset_insert _ _,Finset.mem_insert_self _ _,sub⟩
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl|w
  · exact ⟨hm (by simp [p]),fun i => e i (Finset.mem_univ i)⟩
  exact ⟨sub (a.2.2 q w).1,fun i => sub ((a.2.2 q w).2 i)⟩

lemma observeR (a : Log F s l) (h : Fits (d+(n+1)) l) (y : ℝ) :
    ∃ (x : A) (m : List (A × ℝ)) (S : Table A n) (u : Fin n → ℝ),
    Fits d m ∧ Log F S m ∧ s ⊆ S ∧ (x,y,u) ∈ S ∧ l ⊆ m := by
  rw [← Nat.add_assoc] at h
  obtain ⟨x,b⟩ := moreR h y
  exact ⟨x,extra a x y b⟩

lemma observeK (a : Log F s l) (h : Fits (d+(n+1)) l) (x : A) :
    ∃ (y : ℝ) (m : List (A × ℝ)) (S : Table A n) (u : Fin n → ℝ),
    Fits d m ∧ Log F S m ∧ s ⊆ S ∧ (x,y,u) ∈ S ∧ l ⊆ m := by
  rw [← Nat.add_assoc] at h
  obtain ⟨y,b⟩ := moreK h x
  exact ⟨y,extra a x y b⟩

lemma mono_table {s t : Table A n} (h : s ⊆ t) {μ} (e : Matches t μ) : Matches s μ :=
  fun i p hp q hq => e i p (h hp) q (h hq)

def Solved (F : Fin n → A → A) : Prop :=
  ∃ (m : ℕ) (t : ℕ → A) (o : Fin m → Fin n), t 0 = 0 ∧ t m = 1 ∧
    (∀ l < m, t l ≤ t (l+1)) ∧
    (∀ i, (Finset.univ.filter fun l => o l = i).card ≤ 2) ∧
    ∀ i j, (∑ l : Fin m, if o l = j then F i (t (l.val+1)) - F i (t l.val) else 0) ≤
       ∑ l : Fin m, if o l = i then F i (t (l.val+1)) - F i (t l.val) else 0

lemma positions (k : ℕ) (t : ℕ → ℝ) (a : Log F s l) (h : Fits (d+k*(n+1)) l) :
    ∃ (m : List (A × ℝ)) (S : Table A n) (x : ℕ → A) (u : ℕ → Fin n → ℝ),
      Fits d m ∧ Log F S m ∧ s ⊆ S ∧ ∀ j < k, (x j,t j,u j) ∈ S := by
  induction k generalizing s l with
  | zero => exact ⟨l,s,fun _ => 0,fun _ _ => 0,by simpa using h,a,Finset.Subset.refl _,by simp⟩
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc] at h
    obtain ⟨b,m,S,v,g,z,sub,mem,_⟩ := observeR a h (t k)
    obtain ⟨m',S',x,u,g',z',sub',mem'⟩ := ih z g
    refine ⟨m',S',Function.update x k b,Function.update u k v,g',z',sub.trans sub',?_⟩
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with e|e
    · rw [Function.update_of_ne e.ne,Function.update_of_ne e.ne]
      exact mem' j e
    subst j
    rw [Function.update_self,Function.update_self]
    exact sub' mem

lemma within {ι : Type} (I : Finset ι) (f : ι → A × ℝ) (e : ∀ i, f i ∈ forms (coeff 1) l) :
    ∑ i ∈ I, f i ∈ forms (coeff (1+2*I.card)) l := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using form_zero 1 l
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,
      show 1+2*(I.card+1) = 1+2*I.card+2 by omega]
    exact plus (forms_mono (coeff_mon (by omega)) l (e i)) ih

def Runs (s : Table A n) (p : RwCakeProtocol n) : Prop :=
  ∀ μ, is_cake_profile μ → Matches s μ → rw_cake_envy_free_intervals 2 μ p

def reserve (n : ℕ) := 1 + 2*(2*n) + (2*n+1)*(n+1)

lemma leaf (good : Valid F) (a : Log F s l) (h : Fits (reserve n) l)
    (k : ℕ) (t : ℕ → ℝ) (o : Fin k → Fin n) (w : Runs s (.leaf k t o)) : Solved F := by
  classical
  obtain ⟨μ,hm,he⟩ := realize good h a
  have cert := w μ hm he
  rw [rw_cake_envy_free_intervals] at cert
  obtain ⟨t0,t1,inc,cnt,_⟩ := cert
  have kmax : k ≤ 2*n := by
    have b := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => cnt i)
    rw [Finset.sum_card_fiberwise_eq_card_filter] at b
    simpa [Nat.mul_comm] using b
  have budget : 1+2*k + (k+1)*(n+1) ≤ reserve n := by
    unfold reserve
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right (n+1) (Nat.succ_le_succ kmax))
  obtain ⟨m,S,x,u,h',a',sub,mem⟩ :=
    positions (k+1) t a (weaken h budget)
  obtain ⟨ν,hn,hn'⟩ := realize good h' a'
  have ef := w ν hn (mono_table sub hn')
  rw [rw_cake_envy_free_intervals] at ef
  have entry (j) (e : j ≤ k) := a'.2.2 _ (mem j (Nat.lt_succ_of_le e))
  have zero : ((0:A),(0:ℝ)) ∈ m := (a'.2.2 _ a'.1).1
  have one : ((1:A),(1:ℝ)) ∈ m := (a'.2.2 _ a'.2.1).1
  refine ⟨k,x,o,?_,?_,?_,cnt,?_⟩
  · exact le_antisymm ((aligned h' (entry 0 (Nat.zero_le _)).1 zero).mpr t0.le)
      ((aligned h' zero (entry 0 (Nat.zero_le _)).1).mpr t0.ge)
  · exact le_antisymm ((aligned h' (entry k le_rfl).1 one).mpr t1.le)
      ((aligned h' one (entry k le_rfl).1).mpr t1.ge)
  · intro j hj
    exact (aligned h' (entry j hj.le).1 (entry (j+1) hj).1).mpr (inc j hj)
  intro i j
  let p (b : Fin n) (r : Fin k) : A × ℝ :=
    if o r = b then (F i (x (r.val+1)),u (r.val+1) i) - (F i (x r.val),u r.val i) else 0
  have pay (b : Fin n) : (∑ r, p b r) ∈ forms (coeff (1+2*k)) m := by
    have e (r : Fin k) : p b r ∈ forms (coeff 1) m := by
      unfold p
      split
      · exact difference (form_mem 0 ((entry (r.val+1) r.isLt).2 i))
          (form_mem 0 ((entry r.val r.isLt.le).2 i))
      exact form_zero 1 m
    simpa using within Finset.univ _ e
  have first (b) : (∑ r, p b r).1 =
      ∑ r : Fin k, if o r = b then F i (x (r.val+1)) - F i (x r.val) else 0 := by
    rw [Prod.fst_sum]
    apply Finset.sum_congr rfl
    intro r _
    unfold p
    split <;> rfl
  have second (b) : (∑ r, p b r).2 = cake_piece_value ν k t o i b := by
    rw [Prod.snd_sum]
    unfold cake_piece_value
    apply Finset.sum_congr rfl
    intro r _
    unfold p
    split
    · have e := hn' i _ (mem r.val (by omega)) _ (mem (r.val+1) (by omega))
      change u (r.val+1) i - u r.val i = TwoIntervals.val ν i (t r.val,t (r.val+1))
      rw [e]
      exact (max_eq_right (sub_nonneg.mpr ((aligned h' ((entry r.val r.isLt.le).2 i)
        ((entry (r.val+1) r.isLt).2 i)).mp ((good i).1
          ((aligned h' (entry r.val r.isLt.le).1 (entry (r.val+1) r.isLt).1).mpr
            (inc r.val r.isLt)))))).symm
    rfl
  rw [← first j,← first i,h' _ (pay j) _ (pay i),second,second]
  exact ef.2.2.2.2 i j

lemma cmark (good : Valid F) (a : Log F s l) (i : Fin n) {X : A} {x : ℝ} {u : Fin n → ℝ}
    (e : (X,x,u) ∈ s) (h : Fits (d+(n+1)+1) l) (r : ℝ)
    (hx : x ≤ 1) (pos : 0 ≤ r) (lo : r ≤ 1-u i) :
    ∃ (y : ℝ) (m : List (A × ℝ)) (S : Table A n), Fits d m ∧ Log F S m ∧ s ⊆ S ∧
      x ≤ y ∧ y ≤ 1 ∧ ∀ μ, Matches S μ → TwoIntervals.val μ i (x,y) = r := by
  obtain ⟨b,hb⟩ := moreR h (u i+r)
  have old : (F i X,u i) ∈ ((b,u i+r)::l) := List.mem_cons_of_mem _ ((a.2.2 _ e).2 i)
  have oldx : (X,x) ∈ ((b,u i+r)::l) := List.mem_cons_of_mem _ (a.2.2 _ e).1
  have one : ((1:A),(1:ℝ)) ∈ ((b,u i+r)::l) := List.mem_cons_of_mem _ (a.2.2 _ a.2.1).1
  have mark : (b,u i+r) ∈ ((b,u i+r)::l) := by simp
  have xu : X ≤ 1 := (aligned hb oldx one).mpr hx
  have low : F i X ≤ b := (aligned hb old mark).mpr (le_add_of_nonneg_right pos)
  have up : b ≤ 1 := (aligned hb mark one).mpr (show u i+r ≤ 1 by linarith)
  have point : ∃ Y : A, X ≤ Y ∧ Y ≤ 1 ∧ F i Y = b := by
    rcases low.eq_or_lt with he|he
    · exact ⟨X,le_rfl,xu,he⟩
    obtain ⟨Y,_,hY,hb'⟩ := (good i).2.2.2.2 _ (((good i).2.2.2.1 _).1.trans low) up
    exact ⟨Y,le_of_not_gt (fun h' => he.not_ge (hb' ▸ (good i).1 h'.le)),hY,hb'⟩
  obtain ⟨Y,xy,yo,eq⟩ := point
  have ext : Log F s ((b,u i+r)::l) := ⟨a.1,a.2.1,fun p hp =>
    ⟨List.mem_cons_of_mem _ (a.2.2 _ hp).1,
      fun j => List.mem_cons_of_mem _ ((a.2.2 _ hp).2 j)⟩⟩
  obtain ⟨y,m,S,v,g,z,sub,mem,sub'⟩ := observeK ext hb Y
  have new : (Y,y) ∈ m := (z.2.2 _ mem).1
  have val : (b,v i) ∈ m := by rw [← eq]; exact (z.2.2 _ mem).2 i
  have t : v i = u i+r :=
    le_antisymm ((aligned g val (sub' mark)).mp le_rfl) ((aligned g (sub' mark) val).mp le_rfl)
  refine ⟨y,m,S,g,z,sub,(aligned g (sub' oldx) new).mp xy,
    (aligned g new (sub' one)).mp yo,?_⟩
  intro μ matchS
  have q : TwoIntervals.val μ i (x,y) = max 0 (v i-u i) := matchS i _ (sub e) _ mem
  rw [q,t,add_sub_cancel_left,max_eq_right pos]

def depth (n : ℕ) : ℕ → ℕ
  | 0 => reserve n
  | k+1 => depth n k + (n+1) + 1 + (n+1)

lemma simulate (good : Valid F) (q : ℕ) (p : RwCakeProtocol n)
    (a : Log F s l) (h : Fits (depth n q) l)
    (w : Runs s p) (b : rw_cake_queries_le q p) : Solved F := by
  induction q generalizing s l p with
  | zero =>
    cases p with
    | leaf k t o => exact leaf good a h k t o w
    | eval | cut => simp [rw_cake_queries_le] at b
  | succ q ih =>
    rw [depth] at h
    cases p with
    | leaf k t o =>
      have m (j) : reserve n ≤ depth n j := by
        induction j with
        | zero => exact le_rfl
        | succ j e => rw [depth]; omega
      exact leaf good a (weaken h (by have := m q; omega)) k t o w
    | eval i x y next =>
      rw [rw_cake_queries_le] at b
      obtain ⟨X,l',S,u,g,z,sub,e,_⟩ := observeR a h x
      obtain ⟨Y,m,T,v,g',z',sub',e',_⟩ :=
        observeR z (weaken g (Nat.le_succ _)) y
      refine ih _ z' g' ?_ (b (max 0 (v i-u i)))
      intro μ hm ht
      have hs := w μ hm (mono_table (sub.trans sub') ht)
      have r : (μ i).real (Icc x y) = max 0 (v i-u i) := ht i _ (sub' e) _ e'
      rw [rw_cake_envy_free_intervals,r] at hs
      exact hs
    | cut i x r next =>
      rw [rw_cake_queries_le] at b
      obtain ⟨X,l',S,u,g,z,sub,e,_⟩ := observeR a h x
      by_cases ok : x ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1-u i
      · obtain ⟨y,m,T,g',z',sub',xy,yo,me⟩ := cmark good z i e g r ok.1 ok.2.1 ok.2.2
        refine ih _ z' g' ?_ (b (some y))
        intro μ hm ht
        have hs := w μ hm (mono_table (sub.trans sub') ht)
        rw [rw_cake_envy_free_intervals] at hs
        exact hs.1 y xy yo (me μ ht)
      refine ih _ z (weaken g (by omega)) ?_ (b none)
      intro μ hm ht
      have hs := w μ hm (mono_table sub ht)
      rw [rw_cake_envy_free_intervals] at hs
      apply hs.2
      intro y xy yo vr
      apply ok
      haveI := (hm i).1
      have hi : u i ≤ 1 := (aligned g ((z.2.2 _ e).2 i) (z.2.2 _ z.2.1).1).mp
        ((good i).2.2.2.1 X).2
      have c : (μ i).real (Icc x 1) = max 0 (1-u i) := ht i _ e _ z.2.1
      rw [max_eq_right (sub_nonneg.mpr hi)] at c
      rw [← vr,← c]
      exact ⟨xy.trans yo,measureReal_nonneg,
        measureReal_mono (Icc_subset_Icc le_rfl yo)⟩

lemma init (good : Valid F) (w : has_bounded_envy_free_interval_protocol n 2) : Solved F := by
  classical
  obtain ⟨q,p,b,hp⟩ := w
  let S : Table A n := {(0,0,fun _ => 0),(1,1,fun _ => 1)}
  have a : Log F S [(0,0),(1,1)] := by
    refine ⟨by simp [S],by simp [S],?_⟩
    intro p hp'
    simp [S] at hp'
    rcases hp' with rfl|rfl
    · simp [(good _).2.1]
    simp [(good _).2.2.1]
  exact simulate good q p a (start _) (fun μ hm _ => hp μ hm) b

lemma unclamp (w : has_bounded_envy_free_interval_protocol n 2)
    (g : ∀ i, Monotone (F i) ∧ F i 0 = 0 ∧ F i 1 = 1)
    (marks : ∀ i (x : A), 0 ≤ x → x ≤ 1 → ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ F i y = x) :
    Solved F := by
  let G (i : Fin n) (x : A) := F i (max 0 (min 1 x))
  have same (i : Fin n) (x) (l : 0 ≤ x) (r : x ≤ 1) : G i x = F i x := by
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
    obtain ⟨y,l,r,f⟩ := marks i x h e
    exact ⟨y,l,r,(same i y l r).trans f⟩
  obtain ⟨m,t,o,z,u,inc,cnt,ef⟩ := init valid w
  have lo (j) (hj : j ≤ m) : 0 ≤ t j := by
    induction j with
    | zero => exact z.ge
    | succ j ih => exact (ih (by omega)).trans (inc j hj)
  have hi (j) (hj : j ≤ m) : t j ≤ 1 := by
    induction hj using Nat.decreasingInduction with
    | self => exact u.le
    | of_succ j h ih => exact (inc j h).trans ih
  refine ⟨m,t,o,z,u,inc,cnt,?_⟩
  intro i j
  have e (r : Fin m) : G i (t (r.val+1)) - G i (t r.val) =
      F i (t (r.val+1)) - F i (t r.val) := by
    rw [same i _ (lo _ r.isLt) (hi _ r.isLt),same i _ (lo _ r.isLt.le) (hi _ r.isLt.le)]
  simpa only [e] using ef i j
end
end CakeBack

theorem cake_two_intervals_ordered_field_criterion {n : ℕ} (hn : 0 < n) :
    has_bounded_envy_free_interval_protocol n 2 ↔
    ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (F : Fin n → K → K),
      (∀ i, Monotone (F i) ∧ F i 0 = 0 ∧ F i 1 = 1) →
      (∀ i (x : K), 0 ≤ x → x ≤ 1 → ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ F i y = x) →
      ∃ (m : ℕ) (t : ℕ → K) (o : Fin m → Fin n), t 0 = 0 ∧ t m = 1 ∧
        (∀ l < m, t l ≤ t (l+1)) ∧
        (∀ i, (Finset.univ.filter fun l => o l = i).card ≤ 2) ∧
        ∀ i j, (∑ l : Fin m, if o l = j then F i (t (l.val+1)) - F i (t l.val) else 0) ≤
          ∑ l : Fin m, if o l = i then F i (t (l.val+1)) - F i (t l.val) else 0 := by
  constructor
  · intro h K _ _ _ F g marks
    exact CakeBack.unclamp h g marks
  intro universal
  apply cake_countable_field_reduction hn
  intro K _ _ _ _ F
  exact universal K F
