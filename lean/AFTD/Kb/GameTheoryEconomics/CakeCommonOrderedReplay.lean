import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeBudgetGuarantee
import AFTD.Kb.GameTheoryEconomics.CakeTwoIntervalsOrderedFieldCriterion
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.CakePieceValue

/-!
# cake_common_ordered_replay

Topic: fair_division   Node: feebdba7ed34

Provenance: helper lemma. OP-4381, necessity in cake_common_query_curve. An intermediate step for finite interval outputs and feasible cuts, using the common-run cost question at https://hexagonmath.org/pdf/2612.03429v1, sections 1 and 10.

For a safe deterministic protocol with complete finite interval leaves, envy at most ε on all profiles and at most T queries whenever all measures agree, there is a log of t ≤ T nondegenerate intervals of cumulative ranks in [0,1], each starting at 0, 1 or a previous right endpoint. Every new right endpoint has its cut size feasible for every monotone unit row reproducing the earlier interval differences of its agent. There is a finite allocation with marks among the logged ranks and endpoints, with envy at most ε under every individual monotone unit row matching the full log of its agent.
-/

namespace CakeReplay
open MeasureTheory Set
noncomputable section
variable {n t T : ℕ} {ε : ℝ}

structure Ask (n : ℕ) where
  who : Fin n
  l : ℝ
  r : ℝ

abbrev Book (n t : ℕ) := Fin t → Ask n
abbrev Profile (n : ℕ) := Fin n → Measure ℝ

def known (L : Book n t) (a : ℕ) (x : ℝ) :=
  x = 0 ∨ x = 1 ∨ ∃ h : Fin t, h.val < a ∧ (L h).r = x

def row (F : ℝ → ℝ) := Monotone F ∧ F 0 = 0 ∧ F 1 = 1

def fits (L : Book n t) (a : ℕ) (i : Fin n) (F : ℝ → ℝ) :=
  ∀ h : Fin t, h.val < a → (L h).who = i →
    F (L h).r - F (L h).l = (L h).r - (L h).l

def legal (L : Book n t) :=
  ∀ h : Fin t, 0 ≤ (L h).l ∧ (L h).l < (L h).r ∧ (L h).r ≤ 1 ∧
    known L h.val (L h).l ∧
    (¬known L h.val (L h).r → ∀ F, row F → fits L h.val (L h).who F →
      F (L h).l ≤ 1 - ((L h).r - (L h).l))

def extend (L : Book n t) (a : Ask n) : Book n (t+1) := Fin.snoc L a

variable {L : Book n t} {a : Ask n}

@[simp] lemma extend_old (L : Book n t) (a : Ask n) (h : Fin t) :
    extend L a h.castSucc = L h := Fin.snoc_castSucc .. 

@[simp] lemma extend_new (L : Book n t) (a : Ask n) :
    extend L a (Fin.last t) = a := Fin.snoc_last ..

lemma known_up {r s : ℕ} {x : ℝ} (hx : known L r x) (hrs : r ≤ s) :
    known (extend L a) s x := by
  rcases hx with h|h|⟨j,hj,h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨j.castSucc,lt_of_lt_of_le hj hrs, by simpa⟩)

lemma fits_down {r s : ℕ} {i : Fin n} {F : ℝ → ℝ}
    (hf : fits (extend L a) s i F) (hrs : r ≤ s) : fits L r i F := by
  intro j hj he
  simpa using hf j.castSucc (lt_of_lt_of_le hj hrs) (by simpa)

lemma legal_up (hl : legal L) (ha : 0 ≤ a.l ∧ a.l < a.r ∧ a.r ≤ 1 ∧ known L t a.l ∧
    (¬known L t a.r → ∀ F, row F → fits L t a.who F → F a.l ≤ 1 - (a.r - a.l))) :
    legal (extend L a) := by
  intro h
  refine Fin.lastCases ?_ (fun j => ?_) h
  · simp only [extend_new, Fin.val_last]
    exact ⟨ha.1, ha.2.1, ha.2.2.1, known_up ha.2.2.2.1 le_rfl,
      fun hn F hF h => ha.2.2.2.2 (fun w => hn (known_up w le_rfl)) F hF (fits_down h le_rfl)⟩
  · simp only [extend_old, Fin.val_castSucc]
    obtain ⟨b,c,d,e,f⟩ := hl j
    exact ⟨b,c,d,known_up e le_rfl,
      fun hn F hF h => f (fun w => hn (known_up w le_rfl)) F hF (fits_down h le_rfl)⟩

structure Chart (L : Book n t) (f : ℝ → ℝ) : Prop where
  mono : Monotone f
  zero : f 0 = 0
  one : f 1 = 1
  bds : ∀ x, 0 ≤ f x ∧ f x ≤ 1
  seen : ∀ x, known L t (f x)

lemma place {f : ℝ → ℝ} (c : Chart L f) (s : Finset ℝ) (x r : ℝ)
    (hx : x ∈ s) (hs : 1 ∈ s) (hl : f x < r) (hr : r ≤ 1) :
    ∃ y : ℝ, x ≤ y ∧ y ≤ 1 ∧ ∃ g : ℝ → ℝ,
      Monotone g ∧ (∀ z ∈ s, g z = f z) ∧ g y = r ∧ ∀ z, g z = f z ∨ g z = r := by
  let A := s.filter fun z => f z < r
  let B := s.filter fun z => r ≤ f z
  have xa : x ∈ A := Finset.mem_filter.mpr ⟨hx,hl⟩
  have ob : (1:ℝ) ∈ B := Finset.mem_filter.mpr ⟨hs,by rwa [c.one]⟩
  let u := A.max' ⟨_,xa⟩
  let v := B.min' ⟨_,ob⟩
  have hu : f u < r := (Finset.mem_filter.mp (Finset.max'_mem A ⟨_,xa⟩)).2
  have hv : r ≤ f v := (Finset.mem_filter.mp (Finset.min'_mem B ⟨_,ob⟩)).2
  have huv : u < v := lt_of_not_ge fun h => hu.not_ge (hv.trans (c.mono h))
  obtain ⟨y,huy,hyv⟩ := exists_between huv
  let g : ℝ → ℝ := fun z => if z < y then min (f z) r else if y < z then max (f z) r else r
  refine ⟨y, (Finset.le_max' A x xa).trans huy.le, hyv.le.trans (Finset.min'_le B 1 ob),g,?_,?_,?_,?_⟩
  · intro a b hab
    dsimp [g]
    split_ifs <;> first | exact min_le_min (c.mono hab) le_rfl | exact max_le_max (c.mono hab) le_rfl | exact min_le_right _ _ | exact le_max_right _ _ | exact (min_le_right _ _).trans (le_max_right _ _) | exact le_rfl | linarith
  · intro z hz
    rcases lt_or_ge (f z) r with he|he
    · have e : z < y := lt_of_le_of_lt (Finset.le_max' A z (Finset.mem_filter.mpr ⟨hz,he⟩)) huy
      simp [g,e,min_eq_left he.le]
    · have e : y < z := hyv.trans_le (Finset.min'_le B z (Finset.mem_filter.mpr ⟨hz,he⟩))
      simp [g,e.not_gt,e,max_eq_left he]
  · simp [g]
  · intro z
    dsimp [g]
    split
    · exact min_choice _ _
    · split
      · exact max_choice _ _
      · exact Or.inr rfl

abbrev Rule (n : ℕ) := Profile n → ℕ → ℕ → Prop

def aligned (s : Finset ℝ) (f : ℝ → ℝ) (F : Fin n → ℝ → ℝ) (μ : Profile n) :=
  ∀ i, ∀ x ∈ s, ∀ y ∈ s, (μ i).real (Icc x y) = max 0 (F i (f y) - F i (f x))

def live (ε : ℝ) (L : Book n t) (s : Finset ℝ) (f : ℝ → ℝ)
    (p : RwCakeProtocol n) (P : Rule n) :=
  ∀ (F : Fin n → ℝ → ℝ), (∀ i, row (F i)) → (∀ i, fits L t i (F i)) →
    ∀ μ, is_cake_profile μ → aligned s f F μ → cake_budget_guarantee ε ⊤ true μ p (P μ)

def budget (T t : ℕ) (P : Rule n) :=
  ∀ μ, (∀ i j, μ i = μ j) → ∀ q b, P μ q b → q + t ≤ T

variable {s : Finset ℝ} {f : ℝ → ℝ} {P : Rule n} {p : RwCakeProtocol n}

lemma resample (c : Chart L f) (s : Finset ℝ) (hz : 0 ∈ s) (ho : 1 ∈ s)
    {R : ℝ → ℝ} (hr : row R) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧ μ (Icc 0 1) = 1 ∧
      ∀ x ∈ s, ∀ y ∈ s, μ.real (Icc x y) = max 0 (R (f y) - R (f x)) := by
  exact CakeBack.interpolate s id (R ∘ f) (fun _ _ _ _ h => hr.1 (c.mono h))
    ⟨0,hz,rfl,by simp [c.zero,hr.2.1]⟩ ⟨1,ho,rfl,by simp [c.one,hr.2.2]⟩
    (fun x _ => ⟨hr.2.1.symm.le.trans (hr.1 (c.bds x).1), (hr.1 (c.bds x).2).trans_eq hr.2.2⟩)

lemma common (c : Chart L f) (hz : 0 ∈ s) (ho : 1 ∈ s) (hp : live ε L s f p P) :
    ∃ μ, is_cake_profile μ ∧ (∀ i j, μ i = μ j) ∧ aligned s f (fun _ => id) μ ∧
      cake_budget_guarantee ε ⊤ true μ p (P μ) := by
  obtain ⟨ν,hn,hm,hk,h⟩ := resample c s hz ho (R:=id) ⟨monotone_id,rfl,rfl⟩
  let μ : Profile n := fun _ => ν
  have valid : is_cake_profile μ := fun _ => ⟨hn,hm,hk⟩
  have eq : aligned s f (fun _ => id) μ := fun _ => h
  exact ⟨μ,valid,fun _ _ => rfl,eq,hp _ (fun _ => ⟨monotone_id,rfl,rfl⟩)
    (fun _ _ _ _ => rfl) μ valid eq⟩

lemma deviation (c : Chart L f) (hz : 0 ∈ s) (ho : 1 ∈ s) (hp : live ε L s f p P)
    (i : Fin n) (R : ℝ → ℝ) (hr : row R) (hf : fits L t i R) :
    ∃ μ, is_cake_profile μ ∧
      (∀ x ∈ s, ∀ y ∈ s, (μ i).real (Icc x y) = max 0 (R (f y) - R (f x))) ∧
      cake_budget_guarantee ε ⊤ true μ p (P μ) := by
  let F : Fin n → ℝ → ℝ := fun j => if j = i then R else id
  have hr' : ∀ j, row (F j) := by
    intro j
    dsimp [F]
    split
    · exact hr
    · exact ⟨monotone_id,rfl,rfl⟩
  have hf' : ∀ j, fits L t j (F j) := by
    intro j
    by_cases e : j = i
    · subst j; simpa [F] using hf
    · simp only [F,if_neg e]
      exact fun _ _ _ => rfl
  choose μ hμ using fun j => resample c s hz ho (hr' j)
  have valid : is_cake_profile μ := fun j => ⟨(hμ j).1,(hμ j).2.1,(hμ j).2.2.1⟩
  exact ⟨μ,valid,by simpa [F] using (hμ i).2.2.2,hp F hr' hf' μ valid (fun j => (hμ j).2.2.2)⟩

lemma restrict {g : ℝ → ℝ} {u : Finset ℝ} {F : Fin n → ℝ → ℝ} {μ : Profile n}
    (h : aligned u g F μ) (hs : s ⊆ u) (he : ∀ x ∈ s, g x = f x) : aligned s f F μ := by
  intro i x hx y hy
  rw [h i x (hs hx) y (hs hy),he x hx,he y hy]

lemma grow {u : Finset ℝ} (hp : live ε L s f p P) (hs : s ⊆ u) : live ε L u f p P :=
  fun F hr hf μ hm h => hp F hr hf μ hm (restrict h hs (fun _ _ => rfl))

def finish (n T : ℕ) (ε : ℝ) :=
  ∃ t : ℕ, ∃ L : Book n t, t ≤ T ∧ legal L ∧
    ∃ (k : ℕ) (b : ℕ → ℝ) (o : Fin k → Fin n),
      b 0 = 0 ∧ b k = 1 ∧ (∀ l < k, b l ≤ b (l+1)) ∧
      (∀ l, known L t (b l)) ∧
      ∀ i j : Fin n, ∀ F, row F → fits L t i F →
        (∑ l : Fin k, if o l = j then F (b (l.val+1)) - F (b l.val) else 0) ≤
          (∑ l : Fin k, if o l = i then F (b (l.val+1)) - F (b l.val) else 0) + ε

lemma terminal (c : Chart L f) (hl : legal L) (hz : 0 ∈ s) (ho : 1 ∈ s)
    (hb : budget T t P) {k : ℕ} {b : ℕ → ℝ} {o : Fin k → Fin n}
    (hp : live ε L s f (.leaf k b o) P) : finish n T ε := by
  obtain ⟨μ,_,eq,_,hh⟩ := common c hz ho hp
  rw [cake_budget_guarantee] at hh
  obtain ⟨hP,hz',ho',hm,-⟩ := hh
  refine ⟨t,L,by simpa using hb μ eq 0 0 hP,hl,k,f ∘ b,o,
    by simp [hz',c.zero],by simp [ho',c.one],fun l h => c.mono (hm l h),
    fun l => c.seen _,?_⟩
  intro i j R hR hf
  let u := s ∪ (Finset.range (k+1)).image b
  have sub : s ⊆ u := Finset.subset_union_left
  have mem (l : ℕ) (h : l ≤ k) : b l ∈ u :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l,Finset.mem_range.mpr (by omega),rfl⟩)
  obtain ⟨ν,_,hval,hres⟩ := deviation c (sub hz) (sub ho) (grow hp sub) i R hR hf
  rw [cake_budget_guarantee] at hres
  have piece (a : Fin n) : cake_piece_value ν k b o i a =
      ∑ l : Fin k, if o l = a then R (f (b (l.val+1))) - R (f (b l.val)) else 0 := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hval _ (mem _ l.isLt.le) _ (mem _ l.isLt),
      max_eq_right (sub_nonneg.mpr (hR.1 (c.mono (hm _ l.isLt))))]
  simpa only [piece,Function.comp_apply] using hres.2.2.2.2.2 i j

def step (P : Rule n) (d : ℕ) : Rule n := fun μ q b => P μ (q+1) (b+d)

lemma budget.step' (hp : budget T t P) {k : ℕ} (d : ℕ) (hk : k ≤ t+1) : budget T k (step P d) := by
  intro μ hμ q b h
  have := hp μ hμ (q+1) (b+d) h
  omega

lemma new_eq {F : Fin n → ℝ → ℝ}
    (hf : ∀ i, fits (extend L a) (t+1) i (F i)) :
    F a.who a.r - F a.who a.l = a.r - a.l := by
  simpa using hf a.who (Fin.last t) (by simp) (by simp)

def cont (n T : ℕ) (ε : ℝ) (p : RwCakeProtocol n) :=
  ∀ {t : ℕ} {L : Book n t} {s : Finset ℝ} {f P}, Chart L f → legal L → 0 ∈ s → 1 ∈ s →
    budget T t P → live ε L s f p P → finish n T ε

lemma eval {i : Fin n} {x y : ℝ} {next : ℝ → RwCakeProtocol n}
    (ih : ∀ z, cont n T ε (next z)) (c : Chart L f) (hl : legal L) (hz : 0 ∈ s) (ho : 1 ∈ s)
    (hb : budget T t P) (hp : live ε L s f (.eval i x y next) P) : finish n T ε := by
  let u := insert x (insert y s)
  have sub : s ⊆ u := by intro z h; simp [u,h]
  have hx : x ∈ u := by simp [u]
  have hy : y ∈ u := by simp [u]
  have hi := grow hp sub
  rcases lt_or_ge (f x) (f y) with he|he
  · let a : Ask n := ⟨i,f x,f y⟩
    have ca : Chart (extend L a) f :=
      ⟨c.mono,c.zero,c.one,c.bds,fun z => known_up (c.seen z) (Nat.le_succ t)⟩
    have la : legal (extend L a) := legal_up hl
      ⟨(c.bds _).1,he,(c.bds _).2,c.seen x,fun h => (h (c.seen y)).elim⟩
    apply ih (f y - f x) ca la (sub hz) (sub ho) (hb.step' 0 le_rfl)
    intro F hr hf μ hm ha
    have val : (μ i).real (Icc x y) = f y - f x := by
      have eq : F i (f y) - F i (f x) = f y - f x := new_eq hf
      rw [ha _ _ hx _ hy,eq,max_eq_right (sub_nonneg.mpr he.le)]
    have e := hi F hr (fun j => fits_down (hf j) (Nat.le_succ t)) μ hm ha
    rw [cake_budget_guarantee,val] at e
    exact e
  · apply ih 0 c hl (sub hz) (sub ho) (hb.step' 0 (Nat.le_succ t))
    intro F hr hf μ hm ha
    have e := hi F hr hf μ hm ha
    rw [cake_budget_guarantee,ha _ _ hx _ hy,
      max_eq_left (sub_nonpos.mpr ((hr i).1 he))] at e
    exact e

lemma cut_bound {i : Fin n} {x a : ℝ} {next : Option ℝ → RwCakeProtocol n}
    (c : Chart L f) (hz : 0 ∈ s) (ho : 1 ∈ s) (hx : x ∈ s)
    (hp : live ε L s f (.cut i x a next) P) (R : ℝ → ℝ) (hr : row R) (hf : fits L t i R) :
    x ≤ 1 ∧ 0 ≤ a ∧ R (f x) ≤ 1 - a := by
  obtain ⟨μ,hm,hv,hu⟩ := deviation c hz ho hp i R hr hf
  rw [cake_budget_guarantee] at hu
  obtain ⟨_,y,hy,hy',he⟩ := hu.1 rfl
  haveI := (hm i).1
  have h : a ≤ (μ i).real (Icc x 1) :=
    he.symm.le.trans (measureReal_mono (Icc_subset_Icc le_rfl hy'))
  rw [hv x hx 1 ho,c.one,hr.2.2,max_eq_right (sub_nonneg.mpr
    (((hr.1 (c.bds x).2).trans_eq hr.2.2)))] at h
  exact ⟨hy.trans hy',he ▸ measureReal_nonneg,by linarith⟩

lemma cut {i : Fin n} {x a : ℝ} {next : Option ℝ → RwCakeProtocol n}
    (ih : ∀ z, cont n T ε (next z)) (c : Chart L f) (hl : legal L) (hz : 0 ∈ s) (ho : 1 ∈ s)
    (hb : budget T t P) (hp : live ε L s f (.cut i x a next) P) : finish n T ε := by
  let u := insert x s
  have sub : s ⊆ u := Finset.subset_insert _ _
  have hx : x ∈ u := Finset.mem_insert_self ..
  have hi := grow hp sub
  have bd := cut_bound c (sub hz) (sub ho) hx hi
  obtain ⟨hx',ha,h⟩ := bd id ⟨monotone_id,rfl,rfl⟩ (fun _ _ _ => rfl)
  change f x ≤ 1 - a at h
  rcases ha.eq_or_lt with he|he
  · apply ih (some x) c hl (sub hz) (sub ho) (hb.step' 1 (Nat.le_succ t))
    intro F hr hf μ hm hv
    have e := hi F hr hf μ hm hv
    rw [cake_budget_guarantee] at e
    exact e.2.1 x le_rfl hx' (by rw [hv i _ hx _ hx,sub_self,max_self,he])
  · let r := f x + a
    have hxr : f x < r := lt_add_of_pos_right _ he
    have hr : r ≤ 1 := by unfold r; linarith
    obtain ⟨y,hxy,hy,g,gm,ge,gy,gf⟩ := place c u x r hx (sub ho) hxr hr
    let A : Ask n := ⟨i,f x,r⟩
    have ca : Chart (extend L A) g := by
      refine ⟨gm,(ge _ (sub hz)).trans c.zero,(ge _ (sub ho)).trans c.one,?_,?_⟩
      · intro z
        rcases gf z with e|e
        · rw [e]; exact c.bds z
        · rw [e]; exact ⟨(c.bds x).1.trans hxr.le,hr⟩
      · intro z
        rcases gf z with e|e
        · rw [e]; exact known_up (c.seen z) (Nat.le_succ t)
        · rw [e]
          exact Or.inr (Or.inr ⟨Fin.last t,by simp,by simp [A]⟩)
    have la : legal (extend L A) := by
      refine legal_up hl ⟨(c.bds x).1,hxr,hr,c.seen x,?_⟩
      intro _ R hR hF
      change R (f x) ≤ 1 - (f x + a - f x)
      linarith only [(bd R hR hF).2.2]
    let w := insert y u
    have su : u ⊆ w := Finset.subset_insert _ _
    apply ih (some y) ca la (su (sub hz)) (su (sub ho)) (hb.step' 1 le_rfl)
    intro F hF hf μ hm hv
    have e := hi F hF (fun j => fits_down (hf j) (Nat.le_succ t)) μ hm (restrict hv su ge)
    rw [cake_budget_guarantee] at e
    apply e.2.1 y hxy hy
    have eq : F i r - F i (f x) = r - f x := new_eq hf
    rw [hv i _ (su hx) _ (Finset.mem_insert_self ..),gy,ge _ hx,eq,
      max_eq_right (sub_nonneg.mpr hxr.le)]
    unfold r
    ring

lemma travel (p : RwCakeProtocol n) : cont n T ε p := by
  induction p with
  | leaf k b o => exact fun c hl hz ho hb hp => terminal c hl hz ho hb hp
  | eval i x y next ih => exact fun c hl hz ho hb hp => eval ih c hl hz ho hb hp
  | cut i x a next ih => exact fun c hl hz ho hb hp => cut ih c hl hz ho hb hp

lemma start (p : RwCakeProtocol n) (hp : ∀ μ, is_cake_profile μ →
      cake_budget_guarantee ε ⊤ true μ p
        (fun q _ => (∀ i j, μ i = μ j) → q ≤ T)) : finish n T ε := by
  let L : Book n 0 := Fin.elim0
  let P : Rule n := fun μ q _ => (∀ i j, μ i = μ j) → q ≤ T
  let f : ℝ → ℝ := fun x => if x < 1 then 0 else 1
  have c : Chart L f := by
    refine ⟨?_,by simp [f],by simp [f],?_,?_⟩
    · intro x y e
      dsimp [f]
      split_ifs <;> linarith
    · intro x
      dsimp [f]
      split <;> simp
    · intro x
      dsimp [f]
      split
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  have h : budget T 0 P := fun μ hh q b hh' => hh' hh
  exact travel p (s:={0,1}) c (fun j => Fin.elim0 j) (by simp) (by simp) h
    (fun _ _ _ μ hm _ => hp μ hm)

end
end CakeReplay

theorem cake_common_ordered_replay {n T : ℕ} {ε : ℝ} (p : RwCakeProtocol n)
    (hp : ∀ μ, is_cake_profile μ → cake_budget_guarantee ε ⊤ true μ p
        (fun q _ => (∀ i j, μ i = μ j) → q ≤ T)) :
    ∃ (t : ℕ) (who : Fin t → Fin n) (a b : Fin t → ℝ),
      let known := fun (r : ℕ) (x : ℝ) => x = 0 ∨ x = 1 ∨ ∃ h : Fin t, h.val < r ∧ b h = x
      let fits := fun (r : ℕ) (i : Fin n) (F : ℝ → ℝ) =>
        ∀ h : Fin t, h.val < r → who h = i → F (b h) - F (a h) = b h - a h
      let row := fun F : ℝ → ℝ => Monotone F ∧ F 0 = 0 ∧ F 1 = 1
      t ≤ T ∧
      (∀ h, 0 ≤ a h ∧ a h < b h ∧ b h ≤ 1 ∧ known h.val (a h) ∧
        (¬known h.val (b h) → ∀ F, row F → fits h.val (who h) F →
          F (a h) ≤ 1 - (b h - a h))) ∧
      ∃ (k : ℕ) (x : ℕ → ℝ) (o : Fin k → Fin n),
        x 0 = 0 ∧ x k = 1 ∧ (∀ l < k, x l ≤ x (l+1)) ∧ (∀ l, known t (x l)) ∧
        ∀ i j : Fin n, ∀ F, row F → fits t i F →
          (∑ l : Fin k, if o l = j then F (x (l.val+1)) - F (x l.val) else 0) ≤
          (∑ l : Fin k, if o l = i then F (x (l.val+1)) - F (x l.val) else 0) + ε := by
  obtain ⟨t,L,h⟩ := CakeReplay.start p hp
  exact ⟨t,fun i => (L i).who,fun i => (L i).l,fun i => (L i).r,h⟩
