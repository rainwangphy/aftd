import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeStageGame
import AFTD.Kb.GameTheoryEconomics.CakeTableTerminal
import AFTD.Kb.GameTheoryEconomics.CakeQueryPool
import AFTD.Kb.GameTheoryEconomics.CakeTwoIntervalsOrderedFieldCriterion
import AFTD.Kb.GameTheoryEconomics.BoundedEnvyFreeTwoIntervalsThree
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.RwCakeEnvyFreeIntervals
import AFTD.Kb.GameTheoryEconomics.CakePieceValue
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cake_finite_query_game_criterion

Topic: fair_division   Node: 72b0f6ed0fc0

Provenance: original. Related work: OP-4191, IN-2663, session 6 of bounded_envy_free_two_intervals. Source goal at https://www.cs.toronto.edu/~nisarg/publication.html under Cake Cutting. Compare arXiv:2405.14068 for verification of fixed programs. The finite rational construction extends the back-and-forth argument of cake_two_intervals_ordered_field_criterion to synthesis at a fixed query budget.

For all natural n, c, T put D=(2+3T+nc+1)(n+1)+(1+2nc). For every r the set cake_query_pool D r is finite. A single protocol p of type RwCakeProtocol n satisfying rw_cake_queries_le T p and rw_cake_envy_free_intervals c μ p for all μ with is_cake_profile μ exists if and only if cake_stage_game c G T [0,1] (fun _ : Fin n → ℝ → ℝ => True) holds, with G(r) the image of cake_query_pool D r under the cast from rationals to reals.
-/

set_option maxHeartbeats 1600000
namespace CakeGrid
open Set CakeBack MeasureTheory TwoIntervals
noncomputable section
variable {n c D : ℕ}
abbrev Data (n : ℕ) := Fin n → ℝ → ℝ
abbrev Family (n : ℕ) := Data n → Prop
def raw : ℕ → Set ℝ := fun _ => univ
def data (μ : Profile n) : Data n := fun i x => (μ i).real (Icc 0 x)
def see (F : Data n) (i : Fin n) (x y : ℝ) := max 0 (F i y - F i x)

lemma bounded {μ : Profile n} (h : is_cake_profile μ) (i : Fin n) :
    IsProbabilityMeasure (μ i) ∧ NullSingletonClass (μ i) ∧ data μ i 0 = 0 ∧ data μ i 1 = 1 ∧
    Monotone (data μ i) ∧ ∀ x, 0 ≤ data μ i x ∧ data μ i x ≤ 1 := by
  obtain ⟨p,q,b⟩ := h i
  refine ⟨p,q,by simp [data,Measure.real],by simp [data,Measure.real,b],?_,?_⟩
  · exact fun _ _ e => measureReal_mono (Icc_subset_Icc le_rfl e)
  intro x
  exact ⟨measureReal_nonneg,(measureReal_mono (subset_univ _)).trans_eq (by simp)⟩

lemma real_val {μ : Profile n} (h : is_cake_profile μ) (i : Fin n) (x y : ℝ) :
    val μ i (x,y) = see (data μ) i x y := by
  obtain ⟨p,q,z,one,mono,bds⟩ := bounded h i
  unfold see
  by_cases e : x ≤ y
  case neg =>
    rw [max_eq_left (sub_nonpos.mpr (mono (le_of_not_ge e)))]
    simp [val,Icc_eq_empty_of_lt (lt_of_not_ge e)]
  rw [max_eq_right (sub_nonneg.mpr (mono e))]
  by_cases pos : 0 ≤ x
  · have a := splitval h i pos e
    change data μ i x + val μ i (x,y) = data μ i y at a
    linarith
  have a : data μ i x = 0 := by simp [data,Icc_eq_empty_of_lt (lt_of_not_ge pos)]
  rw [a,sub_zero]
  have zero : val μ i (x,0) = 0 := by
    have t := splitval h i (le_of_not_ge pos) zero_le_one
    change val μ i (x,0) + data μ i 1 = val μ i (x,1) at t
    have u : val μ i (x,1) ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq (by simp)
    linarith [show 0 ≤ val μ i (x,0) from measureReal_nonneg]
  rcases le_total 0 y with u|u
  · have t := splitval h i (le_of_not_ge pos) u
    rw [zero,zero_add] at t
    exact t.symm
  have r : val μ i (x,y) ≤ val μ i (x,0) := measureReal_mono (Icc_subset_Icc le_rfl u)
  exact le_antisymm (r.trans (zero.trans_le (bds y).1))
    ((mono u).trans (z.trans_le measureReal_nonneg))

lemma no_answer {μ : Profile n} (h : is_cake_profile μ) (i : Fin n) (x y : ℝ) :
    (∀ r, x ≤ r → r ≤ 1 → val μ i (x,r) ≠ y) ↔
    ¬(x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1-data μ i x) := by
  obtain ⟨p,q,_,one,_,bds⟩ := bounded h i
  have eq : val μ i (x,1) = 1-data μ i x := by
    rw [real_val h,see,one,max_eq_right (sub_nonneg.mpr (bds _).2)]
  constructor
  · rintro a ⟨t,k,v⟩
    obtain ⟨r,b,c,d⟩ := point (μ i) t k (v.trans_eq eq.symm)
    exact a r b c d
  intro a r b c d
  apply a
  rw [←d,←eq]
  exact ⟨b.trans c,measureReal_nonneg,measureReal_mono (Icc_subset_Icc le_rfl c)⟩

def Local (s : List ℝ) (P : Family n) :=
  ∀ F H, (∀ i, ∀ x ∈ s, F i x = H i x) → P F → P H

def WinAt (c d : ℕ) (P : Family n) :=
  ∃ p : RwCakeProtocol n, rw_cake_queries_le d p ∧
    ∀ μ, is_cake_profile μ → P (data μ) → rw_cake_envy_free_intervals c μ p

lemma terminal (s : List ℝ) (P : Family n) (hs : 0 ∈ s ∧ 1 ∈ s) (loc : Local s P) :
    cake_table_terminal c raw s P ↔
      ∃ k t o, ∀ μ, is_cake_profile μ → P (data μ) →
        rw_cake_envy_free_intervals c μ (.leaf k t o) := by
  classical
  constructor
  · rintro ⟨k,_,t,o,_,ok⟩
    refine ⟨k,t,o,?_⟩
    intro μ hm a
    have h := ok (data μ) (fun i => by
      obtain ⟨_,_,z,e,m,d⟩ := bounded hm i
      exact ⟨z,e,fun x _ => ⟨mem_univ _,d x⟩,fun _ _ _ _ b => m b⟩) a
    rw [rw_cake_envy_free_intervals]
    refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
    intro i j
    have eq (x y) : (μ i).real (Icc x y) = max 0 (data μ i y - data μ i x) := real_val hm i x y
    unfold cake_piece_value
    simp_rw [eq]
    exact h.2.2.2.2 i j
  rintro ⟨k,t,o,ok⟩
  by_cases h : ∃ μ, is_cake_profile μ ∧ P (data μ)
  case neg =>
    refine ⟨0,Nat.zero_le _,fun _ => 0,Fin.elim0,fun _ _ => mem_univ _,?_⟩
    intro L0 F valid a
    have get (i) := interpolate s.toFinset id (F i)
      (fun _ u _ v => (valid i).2.2.2 _ (by simp [L0,List.mem_toFinset.mp u]) _ (by simp [L0,List.mem_toFinset.mp v]))
      ⟨0,by simpa using hs.1,rfl,(valid i).1⟩ ⟨1,by simpa using hs.2,rfl,(valid i).2.1⟩
      (fun _ e => ((valid i).2.2.1 _ (by simp [L0,List.mem_toFinset.mp e])).2)
    choose μ b using get
    exact (h ⟨μ,fun i => ⟨(b i).1,(b i).2.1,(b i).2.2.1⟩,loc _ _ (fun i x hx => by
      have m := (b i).2.2.2 0 (by simpa using hs.1) x (by simpa using hx)
      simp only [id_eq,(valid i).1,sub_zero,max_eq_right ((valid i).2.2.1 x (by simp [L0,hx])).2.1] at m
      exact m.symm) a⟩).elim
  obtain ⟨μ,hm,e⟩ := h
  have b := ok μ hm e
  rw [rw_cake_envy_free_intervals] at b
  have kd : k ≤ n*c := by
    have u := Finset.sum_le_sum (s:=Finset.univ) fun i _ => b.2.2.2.1 i
    rw [Finset.sum_card_fiberwise_eq_card_filter] at u
    simpa using u
  refine ⟨k,kd,t,o,fun _ _ => mem_univ _,?_⟩
  let L := ((List.range (k+1)).map t) ++ s
  intro L0 F v a
  have get (i) := interpolate L.toFinset id (F i)
    (fun _ u _ w => (v i).2.2.2 _ (List.mem_toFinset.mp u) _ (List.mem_toFinset.mp w))
    ⟨0,by simp [L,hs.1],rfl,(v i).1⟩ ⟨1,by simp [L,hs.2],rfl,(v i).2.1⟩
    (fun _ e => ((v i).2.2.1 _ (List.mem_toFinset.mp e)).2)
  choose ν g using get
  have hn : is_cake_profile ν := fun i => ⟨(g i).1,(g i).2.1,(g i).2.2.1⟩
  have eq (i) (x) (hx : x ∈ L) : data ν i x = F i x := by
    have m := (g i).2.2.2 0 (by simp [L,hs.1]) x (by simpa using hx)
    simp only [id_eq,(v i).1,sub_zero,max_eq_right ((v i).2.2.1 x hx).2.1] at m
    exact m
  have q := ok ν hn (loc _ _ (fun i x hx => (eq i x (List.mem_append_right _ hx)).symm) a)
  rw [rw_cake_envy_free_intervals] at q
  refine ⟨q.1,q.2.1,q.2.2.1,q.2.2.2.1,?_⟩
  intro i j
  have mt (l) (d : l ≤ k) : t l ∈ L :=
    List.mem_append_left _ (List.mem_map.mpr ⟨l,List.mem_range.mpr (Nat.lt_succ_of_le d),rfl⟩)
  have paid (r) : cake_piece_value ν k t o i r =
      ∑ l : Fin k, if o l = r then max 0 (F i (t (l.val+1)) - F i (t l.val)) else 0 := by
    apply Finset.sum_congr rfl
    intro l _
    split
    · exact (g i).2.2.2 _ (List.mem_toFinset.mpr (mt _ l.isLt.le)) _
        (List.mem_toFinset.mpr (mt _ l.isLt))
    rfl
  rw [←paid,←paid]
  exact q.2.2.2.2 i j


lemma unrestricted (d : ℕ) (s : List ℝ) (P : Family n) (hs : 0 ∈ s ∧ 1 ∈ s) (loc : Local s P) :
    cake_stage_game c raw d s P ↔ WinAt c d P := by
  classical
  induction d generalizing s P with
  | zero =>
    change cake_table_terminal c raw s P ↔ _
    rw [terminal s P hs loc]
    constructor
    · rintro ⟨k,t,o,h⟩
      exact ⟨.leaf k t o,by simp [rw_cake_queries_le],h⟩
    rintro ⟨p,b,a⟩
    cases p with
    | leaf k t o => exact ⟨k,t,o,a⟩
    | eval | cut => simp [rw_cake_queries_le] at b
  | succ d ih =>
    have old (x y r : ℝ) : 0 ∈ r::y::x::s ∧ 1 ∈ r::y::x::s := by simp [hs.1,hs.2]
    have ev (i) (x y r : ℝ) := ih (r::y::x::s)
      (fun F => P F ∧ max 0 (F i y - F i x) = r) (old x y r) (by
        intro F H h u
        refine ⟨loc _ _ (fun j z hz => h j z (by simp [hz])) u.1,?_⟩
        rw [←h i y (by simp),←h i x (by simp)]
        exact u.2)
    have mk (i) (x y r : ℝ) := ih (r::y::x::s)
      (fun F => P F ∧ x ≤ r ∧ r ≤ 1 ∧ max 0 (F i r - F i x) = y) (old x y r) (by
        intro F H h u
        refine ⟨loc _ _ (fun j z hz => h j z (by simp [hz])) u.1,u.2.1,u.2.2.1,?_⟩
        rw [←h i r (by simp),←h i x (by simp)]
        exact u.2.2.2)
    have no (i) (x y : ℝ) := ih (y::x::s)
      (fun F => P F ∧ ¬(x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1-F i x)) (by simp [hs.1,hs.2]) (by
        intro F H h u
        refine ⟨loc _ _ (fun j z hz => h j z (by simp [hz])) u.1,?_⟩
        rw [←h i x (by simp)]
        exact u.2)
    rw [cake_stage_game]
    constructor
    · rintro (z|⟨i,x,_,y,_,e|⟨m,f⟩⟩)
      · obtain ⟨k,t,o,a⟩ := (terminal s P hs loc).mp z
        exact ⟨.leaf k t o,by simp [rw_cake_queries_le],a⟩
      · have u (r) := (ev i x y r).mp (e r (mem_univ _))
        unfold WinAt at u
        choose p b h using u
        refine ⟨.eval i x y p,b,?_⟩
        intro μ hm a
        rw [rw_cake_envy_free_intervals]
        exact h _ _ hm ⟨a,(real_val hm i x y).symm⟩
      have u (r) := (mk i x y r).mp (m r (mem_univ _))
      unfold WinAt at u
      choose p b h using u
      obtain ⟨q,g,t⟩ := (no i x y).mp f
      refine ⟨.cut i x y (fun z => z.elim q p),?_,?_⟩
      · rw [rw_cake_queries_le]
        rintro (_|r)
        · exact g
        exact b r
      intro μ hm a
      rw [rw_cake_envy_free_intervals]
      exact ⟨fun r l u j => h r _ hm ⟨a,l,u,(real_val hm i x r).symm.trans j⟩,
        fun j => t _ hm ⟨a,(no_answer hm i x y).mp j⟩⟩
    rintro ⟨p,b,a⟩
    cases p with
    | leaf k t o => exact Or.inl ((terminal s P hs loc).mpr ⟨k,t,o,a⟩)
    | eval i x y f =>
      rw [rw_cake_queries_le] at b
      refine Or.inr ⟨i,x,mem_univ _,y,mem_univ _,Or.inl (fun r _ => (ev i x y r).mpr ⟨f r,b r,?_⟩)⟩
      intro μ hm v
      have q := a _ hm v.1
      rw [rw_cake_envy_free_intervals] at q
      have h : (μ i).real (Icc x y) = r := (real_val hm i x y).trans v.2
      rwa [h] at q
    | cut i x y f =>
      rw [rw_cake_queries_le] at b
      refine Or.inr ⟨i,x,mem_univ _,y,mem_univ _,Or.inr ⟨fun r _ =>
        (mk i x y r).mpr ⟨f (some r),b _,?_⟩,(no i x y).mpr ⟨f none,b _,?_⟩⟩⟩
      · intro μ hm v
        have q := a _ hm v.1
        rw [rw_cake_envy_free_intervals] at q
        exact q.1 r v.2.1 v.2.2.1 ((real_val hm i x r).trans v.2.2.2)
      intro μ hm v
      have q := a _ hm v.1
      rw [rw_cake_envy_free_intervals] at q
      exact q.2 ((no_answer hm i x y).mpr v.2)


def spanQ (D : ℕ) (G : Set ℚ) : ℕ → Set ℚ :=
  Nat.rec {0} (fun _ H => image2 (· + ·) (image2 (· * ·) (coeff D) G) H)
def grid (D r : ℕ) : Set ℝ := (fun x : ℚ => (x:ℝ)) '' cake_query_pool D r
lemma pool_fin (D r : ℕ) : (cake_query_pool D r).Finite := by
  induction r with
  | zero => exact (finite_singleton (1:ℚ)).insert 0
  | succ r ih =>
    let G := cake_query_pool D r
    let H := spanQ D G (r+2)
    have fin : ∀ j, (spanQ D G j).Finite := by
      intro j
      induction j with
      | zero => exact finite_singleton _
      | succ _ h => exact Finite.image2 _ (Finite.image2 _ (coeff_fin _) ih) h
    have f : H.Finite := fin _
    exact (((ih.union f).union (f.image _)).union (f.image _)).union (Finite.image2 _ f f)

lemma pool_mono (D : ℕ) : Monotone (cake_query_pool D) := by
  apply monotone_nat_of_le_succ
  intro r q h
  exact Or.inl (Or.inl (Or.inl (Or.inl h)))

lemma poolZ (r : ℕ) : (0:ℚ) ∈ cake_query_pool D r :=
  pool_mono D (Nat.zero_le r) (show (0:ℚ) ∈ ({0,1} : Set ℚ) by simp)

abbrev Log2 := List (ℝ × ℝ)

lemma hit_form (r d : ℕ) (hd : d ≤ D) (l : Log2)
    (old : ∀ p ∈ l, p.2 ∈ grid D r) {u} (hu : u ∈ forms (coeff d) l) :
    ∃ q ∈ spanQ D (cake_query_pool D r) l.length, (q:ℝ) = u.2 := by
  induction l generalizing u with
  | nil =>
    simp [forms] at hu
    exact ⟨0,rfl,by simp [hu]⟩
  | cons p l ih =>
    obtain ⟨a,ha,x,hx,rfl⟩ := hu
    obtain ⟨b,hb,t⟩ := old p (by simp)
    obtain ⟨c,hc,e⟩ := ih (fun y hy => old y (by simp [hy])) hx
    exact ⟨a*b+c,⟨_,⟨a,coeff_mon hd ha,b,hb,rfl⟩,c,hc,rfl⟩,by simp [scale,t,e]⟩


lemma between_pool {r : ℕ} {S : Set (ℝ × ℝ)} (f : S.Finite)
    (old : ∀ p ∈ S, ∃ q ∈ spanQ D (cake_query_pool D r) (r+2), (q:ℝ) = p.2)
    (h : Agrees S) (x : ℝ) : ∃ y ∈ grid D (r+1), Close S (x,y) := by
  classical
  have ins (a : ℝ × ℝ) (ha : a ∈ S) : a.2 ∈ grid D (r+1) := by
    obtain ⟨q,e,u⟩ := old _ ha
    exact ⟨q,Or.inl (Or.inl (Or.inl (Or.inr e))),u⟩
  by_cases u : ∃ p ∈ S, p.1 = x
  · obtain ⟨p,hp,rfl⟩ := u
    exact ⟨p.2,ins p hp,fun q hq => ⟨h p hp q hq,h q hq p hp⟩⟩
  let L := {p ∈ S | p.1 < x}
  let R := {p ∈ S | x < p.1}
  have gap : ∃ y ∈ grid D (r+1), (∀ p ∈ L, p.2 < y) ∧ ∀ p ∈ R, y < p.2 := by
    by_cases l : L.Nonempty
    · obtain ⟨a,ha,e⟩ := (show L.Finite from f.sep _).toFinset.exists_max_image Prod.snd
        (by simpa using l)
      simp only [Finite.mem_toFinset] at ha e
      obtain ⟨q,hq,t⟩ := old a ha.1
      by_cases g : R.Nonempty
      · obtain ⟨b,hb,j⟩ := (show R.Finite from f.sep _).toFinset.exists_min_image Prod.snd
          (by simpa using g)
        simp only [Finite.mem_toFinset] at hb j
        obtain ⟨w,hw,d⟩ := old b hb.1
        have ab : a.2 < b.2 := lt_of_not_ge fun z => (ha.2.trans hb.2).not_ge ((h b hb.1 a ha.1).mpr z)
        exact ⟨(a.2+b.2)/2,⟨(q+w)/2,Or.inr ⟨q,hq,w,hw,rfl⟩,by simp [t,d]⟩,
          fun p hp => (e p hp).trans_lt (by linarith),fun p hp => lt_of_lt_of_le (by linarith) (j p hp)⟩
      exact ⟨a.2+1,⟨q+1,Or.inl (Or.inl (Or.inr ⟨q,hq,rfl⟩)),by simp [t]⟩,
        fun p hp => (e p hp).trans_lt (by linarith),fun p hp => (g ⟨p,hp⟩).elim⟩
    by_cases g : R.Nonempty
    · obtain ⟨b,hb,j⟩ := (show R.Finite from f.sep _).toFinset.exists_min_image Prod.snd
        (by simpa using g)
      simp only [Finite.mem_toFinset] at hb j
      obtain ⟨w,hw,d⟩ := old b hb.1
      exact ⟨b.2-1,⟨w-1,Or.inl (Or.inr ⟨w,hw,rfl⟩),by simp [d]⟩,
        fun p hp => (l ⟨p,hp⟩).elim,fun p hp => lt_of_lt_of_le (by linarith) (j p hp)⟩
    exact ⟨0,⟨0,poolZ _,by simp⟩,fun p hp => (l ⟨p,hp⟩).elim,fun p hp => (g ⟨p,hp⟩).elim⟩
  obtain ⟨y,hy,lo,hi⟩ := gap
  refine ⟨y,hy,?_⟩
  intro p hp
  rcases lt_or_gt_of_ne (show p.1 ≠ x from fun a => u ⟨p,hp,a⟩) with a|a
  · have b := lo _ ⟨hp,a⟩
    exact ⟨iff_of_false a.not_ge b.not_ge,iff_of_true a.le b.le⟩
  have b := hi _ ⟨hp,a⟩
  exact ⟨iff_of_true a.le b.le,iff_of_false a.not_ge b.not_ge⟩


def Full (D : ℕ) (G : ℕ → Set ℝ) : Prop :=
  Monotone G ∧ 0 ∈ G 0 ∧ 1 ∈ G 0 ∧
  ∀ (l : Log2) (d : ℕ), d < D → (∀ p ∈ l, p.2 ∈ G l.length) →
    Fits (d+1) l → ∀ x : ℝ, ∃ y ∈ G (l.length+1), Fits d ((x,y)::l)

lemma raw_full : Full D raw := by
  refine ⟨fun _ _ _ => Subset.rfl,mem_univ _,mem_univ _,?_⟩
  intro l d _ _ fit x
  obtain ⟨y,h⟩ := moreK fit x
  exact ⟨y,mem_univ _,h⟩

lemma grid_full : Full D (grid D) := by
  refine ⟨fun _ _ h => image_mono (pool_mono D h),⟨0,poolZ _,by simp⟩,
    ⟨1,show (1:ℚ) ∈ ({0,1} : Set ℚ) by simp,by simp⟩,?_⟩
  intro l d hd old h x
  have more (b : ℕ) : spanQ D (cake_query_pool D l.length) b ⊆
      spanQ D (cake_query_pool D l.length) (b+1) := by
    intro w hw
    exact ⟨0,⟨0,(mem_base D).1,0,poolZ _,by simp⟩,w,hw,by simp⟩
  have k (p) (hp : p ∈ forms (coeff (d+1)) l) : ∃ q ∈
      spanQ D (cake_query_pool D l.length) (l.length+2), (q:ℝ) = p.2 := by
    obtain ⟨q,e,u⟩ := hit_form _ _ hd l old hp
    exact ⟨q,more _ (more _ e),u⟩
  obtain ⟨y,e,u⟩ := between_pool (fin_forms (coeff_fin _) l) k h x
  exact ⟨y,e,push_agree h u⟩

lemma swap_form {l : Log2} {b : Set ℚ} {p} (e : p ∈ forms b l) :
    Prod.swap p ∈ forms b (l.map Prod.swap) := by
  induction l generalizing p with
  | nil => simp [forms] at e; simp [forms,e]
  | cons x l ih =>
    obtain ⟨a,h,y,m,rfl⟩ := e
    exact ⟨a,h,Prod.swap y,ih m,rfl⟩

lemma swap_fit {l : Log2} {d : ℕ} (h : Fits d l) : Fits d (l.map Prod.swap) := by
  intro p hp q hq
  have rev : (l.map Prod.swap).map Prod.swap = l := by
    simp [List.map_map,Function.comp_def]
  have a := swap_form hp
  have b := swap_form hq
  rw [rev] at a b
  exact (h _ a _ b).symm

variable {G H : ℕ → Set ℝ} {l m : Log2}

structure Track (D : ℕ) (G H : ℕ → Set ℝ) (l : Log2) : Prop where
  first : ∀ p ∈ l, p.1 ∈ G l.length
  second : ∀ p ∈ l, p.2 ∈ H l.length
  fit : Fits (D-l.length) l
  zero : (0,0) ∈ l
  one : (1,1) ∈ l

lemma Track.sw (h : Track D G H l) : Track D H G (l.map Prod.swap) := by
  constructor
  · intro p e
    obtain ⟨u,b,rfl⟩ := List.mem_map.mp e
    rw [List.length_map]
    exact h.second _ b
  · intro p e
    obtain ⟨u,b,rfl⟩ := List.mem_map.mp e
    rw [List.length_map]
    exact h.first _ b
  · rw [List.length_map]
    exact swap_fit h.fit
  · exact List.mem_map.mpr ⟨_,h.zero,rfl⟩
  exact List.mem_map.mpr ⟨_,h.one,rfl⟩

lemma Track.add (h : Track D G H l) (g : Full D G) (b : Full D H)
    (lt : l.length < D) {x} (hx : x ∈ G (l.length+1)) :
    ∃ y, Track D G H ((x,y)::l) := by
  let d := D-(l.length+1)
  obtain ⟨y,hy,k⟩ := b.2.2.2 l d (by unfold d; omega) h.second
    (by rw [show d+1 = D-l.length by unfold d; omega]; exact h.fit) x
  refine ⟨y,?_,?_,k,List.mem_cons_of_mem _ h.zero,List.mem_cons_of_mem _ h.one⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl|e
    · exact hx
    exact g.1 (Nat.le_succ _) (h.first p e)
  intro p hp
  rcases List.mem_cons.mp hp with rfl|e
  · exact hy
  exact b.1 (Nat.le_succ _) (h.second p e)

lemma Track.back (h : Track D G H l) (g : Full D G) (b : Full D H)
    (lt : l.length < D) {y} (hy : y ∈ H (l.length+1)) :
    ∃ x, Track D G H ((x,y)::l) := by
  obtain ⟨x,u⟩ := h.sw.add b g (by simpa using lt) (x:=y) (by simpa using hy)
  exact ⟨x,by simpa [List.map_map,Function.comp_def] using u.sw⟩

lemma insert_many {ι : Type} (I : Finset ι) (f : ι → ℝ)
    (h : Track D G H l) (g : Full D G) (b : Full D H)
    (cut : l.length + I.card ≤ D) (hf : ∀ i ∈ I, f i ∈ G (l.length+1)) :
    ∃ (m : Log2) (v : ι → ℝ), Track D G H m ∧ m.length = l.length + I.card ∧ l ⊆ m ∧
      (∀ i ∈ I, (f i,v i) ∈ m) ∧ ∀ p ∈ m, p ∈ l ∨ ∃ i ∈ I, p.1 = f i := by
  classical
  induction I using Finset.induction_on generalizing l with
  | empty => exact ⟨l,fun _ => 0,h,by simp,List.Subset.refl _,by simp,by simp⟩
  | @insert i I hi ih =>
    rw [Finset.card_insert_of_notMem hi] at cut ⊢
    obtain ⟨y,a⟩ := h.add g b (by omega) (hf i (by simp))
    obtain ⟨m,v,q,e,s,fv,orig⟩ := ih a (by simp only [List.length_cons]; omega) (fun j hj =>
      g.1 (Nat.le_succ _) (hf _ (Finset.mem_insert_of_mem hj)))
    refine ⟨m,Function.update v i y,q,by simp only [List.length_cons] at e; omega,
      fun _ hx => s (List.mem_cons_of_mem _ hx),?_,?_⟩
    case refine_2 =>
      intro p hp
      rcases orig _ hp with (e|⟨j,hj,b⟩)
      · rcases List.mem_cons.mp e with rfl|u
        · exact Or.inr ⟨i,by simp,rfl⟩
        exact Or.inl u
      exact Or.inr ⟨j,Finset.mem_insert_of_mem hj,b⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|t
    · rw [Function.update_self]
      exact s (by simp)
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    exact fv j t


abbrev lefts (l : Log2) := l.map Prod.fst
abbrev rights (l : Log2) := l.map Prod.snd

def cost (n c : ℕ) := 1+2*(n*c)

def Carries (c : ℕ) (l : Log2) (P Q : Family n) :=
  ∀ (w : Log2), l ⊆ w → Fits (cost n c) w →
    ∀ F J : Data n, (∀ i, ∀ p ∈ l, (F i p.1,J i p.2) ∈ w) → P F → Q J

lemma Track.forget (h : Track D G H l) : Track D raw H l :=
  ⟨fun _ _ => mem_univ _,h.second,h.fit,h.zero,h.one⟩

def finishSize (n c r : ℕ) := (r+n*c+1)*(n+1)+cost n c

lemma tiles (h : Track D G H l) (g : Full D G) (b : Full D H)
    (budget : finishSize n c l.length ≤ D)
    {k : ℕ} (bound : k ≤ n*c) (t : ℕ → ℝ)
    (ok : ∀ j ≤ k, t j ∈ H (l.length+n*c+1)) :
    ∃ (m : Log2) (u : ℕ → ℝ), Track D G H m ∧ l ⊆ m ∧
      m.length = l.length+n*c+1 ∧ (∀ j ≤ k, (u j,t j) ∈ m) := by
  let f (j) := if j ≤ k then t j else 0
  have a : (l.map Prod.swap).length + (Finset.range (n*c+1)).card ≤ D := by
    simp only [List.length_map,Finset.card_range]
    unfold finishSize at budget
    rw [Nat.mul_add,Nat.mul_one] at budget
    omega
  obtain ⟨w,u,r,size,sub,mem,org⟩ := insert_many _ f h.sw.forget raw_full g a
    (fun _ _ => mem_univ _)
  simp only [List.length_map,Finset.card_range] at size
  have msize : w.length = l.length+n*c+1 := by omega
  have s : Track D H G w := by
    refine ⟨?_,r.second,r.fit,r.zero,r.one⟩
    intro p hp
    rw [msize]
    rcases org p hp with e|⟨j,_,eq⟩
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp e
      exact b.1 (by omega : l.length ≤ _) (h.second _ hq)
    rw [eq]
    unfold f
    split
    · exact ok _ (by assumption)
    exact b.1 (Nat.zero_le _) b.2.1
  refine ⟨_,u,s.sw,?_,by simp [msize],?_⟩
  · intro p hp
    exact List.mem_map.mpr ⟨p.swap,sub (List.mem_map.mpr ⟨p,hp,rfl⟩),rfl⟩
  intro j hj
  have v := mem j (Finset.mem_range.mpr (by omega))
  simp only [f,if_pos hj] at v
  exact List.mem_map.mpr ⟨_,v,rfl⟩

lemma align_values (h : Track D G H m) (b : Full D H)
    (budget : m.length*(n+1)+cost n c ≤ D) (F : Data n) :
    ∃ (w : Log2) (J : Data n), m ⊆ w ∧ Fits (cost n c) w ∧
      (∀ i, ∀ p ∈ m, (F i p.1,J i p.2) ∈ w) ∧
      ∀ i, ∀ p ∈ m, J i p.2 ∈ H (m.length*(n+1)) := by
  classical
  let pick (y : ℝ) := if a : ∃ x, (x,y) ∈ m then a.choose else 0
  have right (p : ℝ × ℝ) (e : p ∈ m) : pick p.2 = p.1 := by
    have a : ∃ x, (x,p.2) ∈ m := ⟨p.1,e⟩
    unfold pick
    rw [dif_pos a]
    exact le_antisymm ((aligned h.fit a.choose_spec e).mpr le_rfl)
      ((aligned h.fit e a.choose_spec).mpr le_rfl)
  let I := (Finset.univ : Finset (Fin n)) ×ˢ (rights m).toFinset
  have ct : m.length + I.card ≤ m.length*(n+1) := by
    have q : (rights m).toFinset.card ≤ m.length := by
      simpa [rights] using List.toFinset_card_le (l:=rights m)
    unfold I
    rw [Finset.card_product,Finset.card_univ,Fintype.card_fin,Nat.mul_add,Nat.mul_one,
      Nat.mul_comm m.length n]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left n q) _).trans_eq (Nat.add_comm _ _)
  have a : m.length + I.card ≤ D := by omega
  obtain ⟨w,v,r,size,sub,mem,_⟩ := insert_many I (fun i => F i.1 (pick i.2)) h.forget
    raw_full b a (fun _ _ => mem_univ _)
  let J : Data n := fun i y => v (i,y)
  have e (i : Fin n) (p) (hp : p ∈ m) : (F i p.1,J i p.2) ∈ w := by
    have y := mem (i,p.2) (Finset.mem_product.mpr ⟨Finset.mem_univ _,
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩)⟩)
    simpa [J,right p hp] using y
  exact ⟨w,J,sub,weaken r.fit (by omega),e,
    fun i p hp => b.1 (by omega : w.length ≤ _) (r.second _ (e i p hp))⟩

lemma value_pair (f : Fits (cost n c) m) {p q : ℝ × ℝ} (hp : p ∈ m) (hq : q ∈ m) :
    (max 0 (q.1-p.1),max 0 (q.2-p.2)) ∈ forms (coeff 1) m := by
  rcases le_total p.1 q.1 with a|a
  · rw [max_eq_right (sub_nonneg.mpr a),
      max_eq_right (sub_nonneg.mpr ((aligned f hp hq).mp a))]
    exact difference (form_mem 0 hq) (form_mem 0 hp)
  rw [max_eq_left (sub_nonpos.mpr a),max_eq_left (sub_nonpos.mpr ((aligned f hq hp).mp a))]
  exact form_zero _ _

lemma value_eq (f : Fits (cost n c) m) {p q r : ℝ × ℝ} (hp : p ∈ m)
    (hq : q ∈ m) (hr : r ∈ m) (e : max 0 (q.1-p.1) = r.1) :
    max 0 (q.2-p.2) = r.2 := by
  have h := weaken f (show 1 ≤ cost n c by unfold cost; omega)
  have v := value_pair f hp hq
  exact le_antisymm ((h _ v _ (form_mem _ hr)).mp e.le) ((h _ (form_mem _ hr) _ v).mp e.ge)


lemma mirror_win (F J : Data n) (k : ℕ) (bd : k ≤ n*c) (t u : ℕ → ℝ) (o : Fin k → Fin n)
    (f : Fits (cost n c) m)
    (v : ∀ i, ∀ j ≤ k, (F i (u j),J i (t j)) ∈ m)
    (i a b : Fin n)
    (e : (∑ j : Fin k, if o j = a then see J i (t j.val) (t (j.val+1)) else 0) ≤
      ∑ j : Fin k, if o j = b then see J i (t j.val) (t (j.val+1)) else 0) :
    (∑ j : Fin k, if o j = a then see F i (u j.val) (u (j.val+1)) else 0) ≤
      ∑ j : Fin k, if o j = b then see F i (u j.val) (u (j.val+1)) else 0 := by
  let pay (r : Fin n) (j : Fin k) : ℝ × ℝ :=
    (if o j = r then see F i (u j.val) (u (j.val+1)) else 0,
      if o j = r then see J i (t j.val) (t (j.val+1)) else 0)
  have q (r) : (∑ j, pay r j) ∈ forms (coeff (1+2*k)) m := by
    have z (j : Fin k) : pay r j ∈ forms (coeff 1) m := by
      unfold pay
      split
      · exact value_pair f (v i _ j.isLt.le) (v i _ j.isLt)
      exact form_zero _ _
    simpa using within Finset.univ (pay r) z
  have rel := weaken f (show 1+2*k ≤ cost n c by unfold cost; omega)
  have rule := rel _ (q a) _ (q b)
  simp only [Prod.fst_sum,Prod.snd_sum,pay] at rule
  exact rule.mpr e


lemma terminal_shift {P Q : Family n} (h : Track D G H l) (g : Full D G) (b : Full D H)
    (budget : finishSize n c l.length ≤ D) (log : Carries c l P Q)
    (ok : cake_table_terminal c H (rights l) Q) : cake_table_terminal c G (lefts l) P := by
  obtain ⟨k,bd,t,o,allowed,goal⟩ := ok
  simp only [rights,List.length_map] at allowed
  obtain ⟨m,u,v,sub,size,pos⟩ := tiles h g b budget bd t allowed
  refine ⟨k,bd,u,o,?_,?_⟩
  · intro j hj
    rw [show (lefts l).length+n*c+1 = m.length by simp [lefts,size]]
    exact v.first _ (pos _ hj)
  intro A F valid a
  have cut : m.length*(n+1)+cost n c ≤ D := by rw [size]; exact budget
  obtain ⟨w,J,e,f,valJ,ran⟩ := align_values v b cut F
  let S := ((List.range (k+1)).map fun j => (u j,t j)) ++ l
  have small : S ⊆ m := by
    intro p hp
    rcases List.mem_append.mp hp with s|r
    · obtain ⟨j,d,rfl⟩ := List.mem_map.mp s
      exact pos j (Nat.le_of_lt_succ (List.mem_range.mp d))
    exact sub r
  let B := ((List.range (k+1)).map t) ++ rights l
  have both (p) (hp : p ∈ S) : p.1 ∈ A ∧ p.2 ∈ B := by
    rcases List.mem_append.mp hp with s|r
    · obtain ⟨j,d,rfl⟩ := List.mem_map.mp s
      exact ⟨List.mem_append_left _ (List.mem_map.mpr ⟨j,d,rfl⟩),
        List.mem_append_left _ (List.mem_map.mpr ⟨j,d,rfl⟩)⟩
    exact ⟨List.mem_append_right _ (List.mem_map.mpr ⟨_,r,rfl⟩),
      List.mem_append_right _ (List.mem_map.mpr ⟨_,r,rfl⟩)⟩
  have pick (y) (hy : y ∈ B) : ∃ x, (x,y) ∈ S := by
    rcases List.mem_append.mp hy with s|r
    · obtain ⟨j,d,rfl⟩ := List.mem_map.mp s
      exact ⟨u j,List.mem_append_left _ (List.mem_map.mpr ⟨j,d,rfl⟩)⟩
    obtain ⟨p,d,rfl⟩ := List.mem_map.mp r
    exact ⟨p.1,List.mem_append_right _ d⟩
  have z := e v.zero
  have one := e v.one
  have jq := log w (fun _ u => e (sub u)) f F J (fun i p hp => valJ i p (sub hp)) a
  have enough (i) : J i 0 = 0 ∧ J i 1 = 1 ∧
      (∀ y ∈ B, J i y ∈ H ((l.length+n*c+1)*(n+1)) ∧ 0 ≤ J i y ∧ J i y ≤ 1) ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≤ y → J i x ≤ J i y) := by
    have z' := valJ i _ v.zero
    have o' := valJ i _ v.one
    refine ⟨le_antisymm ((aligned f z' z).mp (valid i).1.le) ((aligned f z z').mp (valid i).1.ge),
      le_antisymm ((aligned f o' one).mp (valid i).2.1.le) ((aligned f one o').mp (valid i).2.1.ge),?_,?_⟩
    · intro y hy
      obtain ⟨x,hx⟩ := pick y hy
      have r := valJ i _ (small hx)
      have k := ((valid i).2.2.1 _ (both _ hx).1).2
      exact ⟨by rw [←size]; exact ran _ _ (small hx),
        (aligned f z r).mp k.1,(aligned f r one).mp k.2⟩
    intro x hx y hy a
    obtain ⟨u,r⟩ := pick x hx
    obtain ⟨t,s⟩ := pick y hy
    exact (aligned f (valJ i _ (small r)) (valJ i _ (small s))).mp
      ((valid i).2.2.2 _ (both _ r).1 _ (both _ s).1
        ((aligned f (e (small r)) (e (small s))).mpr a))
  simp only [rights,List.length_map] at goal
  obtain ⟨lo,hi,inc,count,pay⟩ := goal J enough jq
  have r (j) (d : j ≤ k) := e (pos j d)
  refine ⟨le_antisymm ((aligned f (r 0 (Nat.zero_le _)) z).mpr lo.le)
      ((aligned f z (r _ (Nat.zero_le _))).mpr lo.ge),
    le_antisymm ((aligned f (r _ le_rfl) one).mpr hi.le) ((aligned f one (r _ le_rfl)).mpr hi.ge),
    fun j d => (aligned f (r j d.le) (r _ d)).mpr (inc j d),count,?_⟩
  exact fun i j => mirror_win F J k bd t u o f (fun i j d => valJ i _ (pos j d)) i j i (pay i j)


def space (n c d r : ℕ) := finishSize n c (r+3*d)

lemma step_budget {d : ℕ} (a : space n c (d+1) l.length ≤ D) (z : ℝ × ℝ) (p q : ℝ × ℝ) :
    space n c d (z::q::p::l).length ≤ D ∧ space n c d (q::p::l).length ≤ D ∧
    l.length+3 ≤ D ∧ finishSize n c l.length ≤ D := by
  simp only [space,finishSize,List.length_cons] at a ⊢
  have ub : l.length + 3 ≤ D := by
    rw [Nat.mul_add,Nat.mul_one] at a
    omega
  exact ⟨le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _) a,
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _) a,ub,
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _) a⟩

lemma game_shift {d : ℕ} {P Q : Family n} (h : Track D G H l) (g : Full D G) (b : Full D H)
    (budget : space n c d l.length ≤ D) (log : Carries c l P Q)
    (ok : cake_stage_game c H d (rights l) Q) : cake_stage_game c G d (lefts l) P := by
  induction d generalizing P Q l with
  | zero =>
    have a : finishSize n c l.length ≤ D := by simpa [space] using budget
    exact terminal_shift h g b a log ok
  | succ d ih =>
    have cap := step_budget budget (0,0) (0,0) (0,0)
    rw [cake_stage_game] at ok ⊢
    rcases ok with endgame|⟨i,x,hx,y,hy,ans⟩
    · exact Or.inl (terminal_shift h g b cap.2.2.2 log endgame)
    have len := cap.2.2.1
    have hl : (rights l).length = l.length := List.length_map _
    rw [hl] at hx hy
    obtain ⟨X,r⟩ := h.back g b (by omega) hx
    obtain ⟨Y,s⟩ := r.back g b (by simp only [List.length_cons]; omega) hy
    refine Or.inr ⟨i,X,?_,Y,?_,?_⟩
    · simp only [lefts,List.length_map]
      exact r.first (X,x) (by simp)
    · simp only [lefts,List.length_map]
      exact s.first (Y,y) (by simp)
    have extend (R) (hr : R ∈ G ((lefts l).length+3)) :
        ∃ a, Track D G H ((R,a)::(Y,y)::(X,x)::l) :=
      s.add g b (by simp only [List.length_cons]; omega) (by simpa [lefts] using hr)
    rcases ans with ev|⟨mark,none⟩
    · left
      intro R hr
      obtain ⟨a,v⟩ := extend _ hr
      have aa : a ∈ H ((rights l).length+3) := by
        rw [hl]
        exact v.second (R,a) (by simp)
      apply ih v (step_budget budget (R,a) (X,x) (Y,y)).1
        (Q:=fun J => Q J ∧ max 0 (J i y-J i x) = a) _ (ev a aa)
      intro w sub f F J matchV e
      have old : l ⊆ (R,a)::(Y,y)::(X,x)::l := by intro p hp; simp [hp]
      exact ⟨log _ (fun _ u => sub (old u)) f F J (fun j p hp => matchV j p (old hp)) e.1,
        value_eq f (matchV i (X,x) (by simp)) (matchV i (Y,y) (by simp))
          (sub (show (R,a) ∈ _ by simp)) e.2⟩
    right
    constructor
    · intro R hr
      obtain ⟨a,v⟩ := extend _ hr
      have aa : a ∈ H ((rights l).length+3) := by
        rw [hl]
        exact v.second (R,a) (by simp)
      apply ih v (step_budget budget (R,a) (X,x) (Y,y)).1
        (Q:=fun J => Q J ∧ x ≤ a ∧ a ≤ 1 ∧ max 0 (J i a-J i x) = y) _ (mark a aa)
      intro w sub f F J mv e
      have old : l ⊆ (R,a)::(Y,y)::(X,x)::l := by intro p hp; simp [hp]
      have pa := sub (show (R,a) ∈ _ by simp)
      have px := sub (show (X,x) ∈ _ by simp)
      exact ⟨log _ (fun _ u => sub (old u)) f F J (fun j p hp => mv j p (old hp)) e.1,
        (aligned f px pa).mp e.2.1,(aligned f pa (sub v.one)).mp e.2.2.1,
        value_eq f (mv i (X,x) (by simp)) (mv i (R,a) (by simp))
          (sub (show (Y,y) ∈ _ by simp)) e.2.2.2⟩
    apply ih s (step_budget budget (0,0) (X,x) (Y,y)).2.1
      (Q:=fun J => Q J ∧ ¬(x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1-J i x)) _ none
    intro w sub f F J mv e
    have old : l ⊆ (Y,y)::(X,x)::l := by intro p hp; simp [hp]
    have px := sub (show (X,x) ∈ _ by simp)
    have py := sub (show (Y,y) ∈ _ by simp)
    refine ⟨log _ (fun _ u => sub (old u)) f F J (fun j p hp => mv j p (old hp)) e.1,?_⟩
    rintro ⟨k,m,hj⟩
    have weak := weaken f (show 1 ≤ cost n c by unfold cost; omega)
    have delta := difference (form_mem 0 (sub s.one)) (form_mem 0 (mv i (X,x) (by simp)))
    exact e.2 ⟨(aligned f px (sub s.one)).mpr k,(aligned f (sub s.zero) py).mpr m,
      (weak _ (form_mem _ py) _ delta).mpr hj⟩

lemma transfer (n c d : ℕ) (g : Full (space n c d 2) G) (b : Full (space n c d 2) H)
    (w : cake_stage_game c H d [0,1] (fun _ : Data n => True)) :
    cake_stage_game c G d [0,1] (fun _ : Data n => True) := by
  let L : Log2 := [(0,0),(1,1)]
  have h : Track (space n c d 2) G H L := by
    refine ⟨?_,?_,start _,by simp [L],by simp [L]⟩
    · intro p hp
      apply g.1 (Nat.zero_le _)
      simp only [L,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl
      · exact g.2.1
      exact g.2.2.1
    intro p hp
    apply b.1 (Nat.zero_le _)
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact b.2.1
    exact b.2.2.1
  exact game_shift h g b (d:=d) (c:=c) (P:=fun _ : Data n => True) (Q:=fun _ => True)
    le_rfl (fun _ _ _ _ _ _ _ => trivial) w

end
end CakeGrid

theorem cake_finite_query_game_criterion (n c T : ℕ) :
    let D := (2+3*T+n*c+1)*(n+1)+(1+2*(n*c))
    (∀ r, (cake_query_pool D r).Finite) ∧
    ((∃ p : RwCakeProtocol n, rw_cake_queries_le T p ∧
      ∀ μ, is_cake_profile μ → rw_cake_envy_free_intervals c μ p) ↔
    cake_stage_game c (fun r => (fun x : ℚ => (x:ℝ)) '' cake_query_pool D r)
      T [0,1] (fun _ : Fin n → ℝ → ℝ => True)) := by
  intro D
  refine ⟨CakeGrid.pool_fin D,?_⟩
  have e := CakeGrid.unrestricted (c:=c) T [0,1] (fun _ : CakeGrid.Data n => True)
    (by simp) (fun _ _ _ _ => trivial)
  constructor
  · rintro ⟨p,b,w⟩
    exact CakeGrid.transfer n c T CakeGrid.grid_full CakeGrid.raw_full
      (e.mpr ⟨p,b,fun μ hm _ => w μ hm⟩)
  intro w
  obtain ⟨p,b,a⟩ := e.mp (CakeGrid.transfer n c T CakeGrid.raw_full CakeGrid.grid_full w)
  exact ⟨p,b,fun μ hm => a μ hm trivial⟩
