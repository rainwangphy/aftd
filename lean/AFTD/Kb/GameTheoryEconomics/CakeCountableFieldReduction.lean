import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BoundedEnvyFreeTwoIntervalsThree
import AFTD.Kb.GameTheoryEconomics.HasBoundedEnvyFreeIntervalProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.RwCakeEnvyFreeIntervals
import AFTD.Kb.GameTheoryEconomics.CakePieceValue
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt
import AFTD.Kb.Tcs.CslibURMStateExt
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# cake_countable_field_reduction

Topic: fair_division   Node: 9a6cf068147d

Provenance: original. Related work: OP-4191 general route. Compare arXiv:2405.14068, which uses linear real arithmetic for verification of given protocols. This implication constructs a uniform bound from an allocation existence hypothesis.

Fix any positive natural number n. Assume the following for every countable linearly ordered field K. Given n nondecreasing functions F_i from K to K, with F_i(0)=0, F_i(1)=1 and every value in [0,1] attained at an argument in [0,1], there exist a natural number m, a sequence t from the naturals to K and a map o from Fin m to Fin n. We require t(0)=0, t(m)=1, t(l) ≤ t(l+1) for l<m and at most two indices per owner. For every i,j the sum of F_i(t(l+1)) minus F_i(t(l)) over intervals l owned by j is at most the same sum over those owned by i. Under this assumption there exists a single bounded deterministic query protocol on real nonatomic probability cakes for n agents, producing a complete envy-free allocation with at most two intervals per agent for all valid query answers.
-/

namespace CakeField
open TwoIntervals Filter
noncomputable section
variable {n : ℕ}
abbrev Seq := ℕ → ℝ
abbrev U : Filter ℕ := (hyperfilter ℕ).toFilter
def H (x : Seq) : Hyperreal := (x : Germ U ℝ)

lemma eqv {x y : Seq} : H x = H y ↔ ∀ᶠ k in U, x k = y k := Germ.coe_eq
lemma lev {x y : Seq} : H x ≤ H y ↔ ∀ᶠ k in U, x k ≤ y k := Germ.coe_le

inductive Op (n : ℕ) where
  | z | o | neg | inv | add | mul
  | read (i : Fin n)
  | find (i : Fin n)
  deriving Countable, Inhabited

def rel (a : Op n) (x y z : ℝ) (μ : Profile n) : Prop :=
  match a with
  | .z => z = 0
  | .o => z = 1
  | .neg => z = -x
  | .inv => z = x⁻¹
  | .add => z = x+y
  | .mul => z = x*y
  | .read i => val μ i (0,x) = z
  | .find i => 0 ≤ z ∧ z ≤ 1 ∧ val μ i (0,z) = max 0 (min 1 x)

lemma whole (μ : Profile n) (hm : is_cake_profile μ) (i : Fin n) :
    val μ i (0,1) = 1 := by
  simp [val,MeasureTheory.Measure.real,(hm i).2.2]

lemma hard_answer (hn : 0 < n) {P : Profile n → Prop} {T : ℕ} (bad : ¬ Win P (T+1))
    (a : Op n) (x y : ℝ) : ∃ z, ¬ Win (fun μ => P μ ∧ rel a x y z μ) T := by
  by_contra! h
  apply bad
  cases a with
  | read i => exact ask i (0,x) h
  | find i =>
    apply mark i (show (0:ℝ) ≤ 1 by norm_num) le_rfl (max 0 (min 1 x))
    · intro μ hm _
      rw [whole μ hm i]
      exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
    intro z hz hz'
    exact relax (h z) (fun _ _ he => ⟨he.1,hz,hz',he.2⟩)
  | z => exact ask ⟨0,hn⟩ (0,0) (fun _ => relax (h 0) (fun _ _ he => ⟨he.1,rfl⟩))
  | o => exact ask ⟨0,hn⟩ (0,0) (fun _ => relax (h 1) (fun _ _ he => ⟨he.1,rfl⟩))
  | neg => exact ask ⟨0,hn⟩ (0,0) (fun _ => relax (h (-x)) (fun _ _ he => ⟨he.1,rfl⟩))
  | inv => exact ask ⟨0,hn⟩ (0,0) (fun _ => relax (h x⁻¹) (fun _ _ he => ⟨he.1,rfl⟩))
  | add => exact ask ⟨0,hn⟩ (0,0) (fun _ => relax (h (x+y)) (fun _ _ he => ⟨he.1,rfl⟩))
  | mul => exact ask ⟨0,hn⟩ (0,0) (fun _ => relax (h (x*y)) (fun _ _ he => ⟨he.1,rfl⟩))

structure State (n d : ℕ) where
  v : ℕ → Seq
  p : ℕ → Profile n → Prop
  bad : ∀ k, d ≤ k → ¬ Win (p k) (k-d)

abbrev Task (n : ℕ) := Op n × ℕ × ℕ

def Goes {d : ℕ} (j : Task n) (s : State n d) (t : State n (d+1)) : Prop :=
  (∀ i < d, t.v i = s.v i) ∧ (∀ k μ, t.p k μ → s.p k μ) ∧
  ∀ k, d < k → ∀ μ, t.p k μ →
    rel j.1 (s.v j.2.1 k) (s.v j.2.2 k) (t.v d k) μ

lemma next_state (hn : 0 < n) {d : ℕ} (j : Task n) (s : State n d) :
    ∃ t, Goes j s t := by
  have h (k : ℕ) : ∃ z, d < k → ¬ Win (fun μ => s.p k μ ∧
      rel j.1 (s.v j.2.1 k) (s.v j.2.2 k) z μ) (k-(d+1)) := by
    by_cases l : d < k
    · have a := s.bad k l.le
      rw [show k-d = (k-(d+1))+1 by omega] at a
      obtain ⟨z,hz⟩ := hard_answer hn a j.1 (s.v j.2.1 k) (s.v j.2.2 k)
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun e => (l e).elim⟩
  choose z hz using h
  let t : State n (d+1) :=
    ⟨fun i => if i=d then z else s.v i,
     fun k μ => s.p k μ ∧ rel j.1 (s.v j.2.1 k) (s.v j.2.2 k) (z k) μ, hz⟩
  refine ⟨t,fun i hi => if_neg hi.ne,fun _ _ e => e.1,?_⟩
  intro k _ μ e
  simpa [t] using e.2

def Knows (D : ℕ → Profile n → Prop) (A : ℕ → Profile n → Prop) : Prop :=
  ∀ᶠ k in U, ∀ μ, is_cake_profile μ → D k μ → A k μ

lemma history (hn : 0 < n) (fail : ¬ has_bounded_envy_free_interval_protocol n 2) :
    ∃ (D : ℕ → Profile n → Prop) (v : ℕ → Seq),
    (∀ k, ¬ Win (D k) 0) ∧
    ∀ (a : Op n) (i j : ℕ), ∃ l, Knows D
      (fun k μ => rel a (v i k) (v j k) (v l k) μ) := by
  classical
  obtain ⟨f,hf⟩ := exists_surjective_nat (Task n)
  let cmd (d : ℕ) := f d.unpair.1
  let seed : State n 0 := ⟨fun _ _ => 0,fun _ _ => True,by
    intro k _ w
    obtain ⟨p,hp,wp⟩ := w
    exact fail ⟨_,p,hp,fun μ hm => wp μ hm trivial⟩⟩
  let s : (d : ℕ) → State n d := Nat.rec seed
    (fun d s => (next_state hn (cmd d) s).choose)
  have step (d) : Goes (cmd d) (s d) (s (d+1)) :=
    (next_state hn (cmd d) (s d)).choose_spec
  have incl (d k l : ℕ) (hd : d ≤ l) (μ : Profile n) : (s l).p k μ → (s d).p k μ := by
    induction l,hd using Nat.le_induction with
    | base => exact id
    | succ r _ ih => exact fun w => ih ((step r).2.1 k μ w)
  let v (i : ℕ) := (s (i+1)).v i
  have stable (i d : ℕ) (e : i+1 ≤ d) : (s d).v i = v i := by
    induction d,e using Nat.le_induction with
    | base => rfl
    | succ r h ih => exact ((step r).1 i h).trans ih
  refine ⟨fun k => (s k).p k,v,?_,?_⟩
  · intro k
    simpa using (s k).bad k le_rfl
  intro a i j
  obtain ⟨r,hr⟩ := hf (a,i,j)
  let d := Nat.pair r (i+j+1)
  have hd : i+j+1 ≤ d := Nat.right_le_pair _ _
  have e : cmd d = (a,i,j) := by simp [cmd,d,hr]
  refine ⟨d,?_⟩
  unfold Knows
  filter_upwards [(eventually_gt_atTop d).filter_mono Nat.hyperfilter_le_atTop] with k hk
  intro μ _ hp
  have u := (step d).2.2 k hk μ (incl (d+1) k k hk μ hp)
  rw [e] at u
  dsimp only at u
  rw [stable i d (by omega),stable j d (by omega)] at u
  exact u

variable {D : ℕ → Profile n → Prop}

lemma possible (bad : ∀ k, ¬ Win (D k) 0) (k : ℕ) :
    ∃ μ, is_cake_profile μ ∧ D k μ := by
  by_contra! h
  apply bad k
  exact ⟨.leaf 0 (fun _ => 0) Fin.elim0,by simp [rw_cake_queries_le],
    fun μ hm hp => (h μ hm hp).elim⟩

lemma pure (bad : ∀ k, ¬ Win (D k) 0) {p : ℕ → Prop}
    (h : Knows D (fun k _ => p k)) : ∀ᶠ k in U, p k := by
  unfold Knows at h
  filter_upwards [h] with k hk
  obtain ⟨μ,hm,hp⟩ := possible bad k
  exact hk μ hm hp

lemma make_field (v : ℕ → Seq) (bad : ∀ k, ¬ Win (D k) 0)
    (closed : ∀ (a : Op n) (i j : ℕ), ∃ l, Knows D
      (fun k μ => rel a (v i k) (v j k) (v l k) μ)) :
    ∃ K : Subfield Hyperreal, (K : Set Hyperreal) = Set.range (fun j => H (v j)) := by
  let S := Set.range (fun j => H (v j))
  have z : (0 : Hyperreal) ∈ S := by
    obtain ⟨l,h⟩ := closed .z 0 0
    exact ⟨l,eqv (x := v l) (y := 0) |>.mpr (pure bad h)⟩
  have o : (1 : Hyperreal) ∈ S := by
    obtain ⟨l,h⟩ := closed .o 0 0
    exact ⟨l,eqv (x := v l) (y := 1) |>.mpr (pure bad h)⟩
  have add : ∀ ⦃x y⦄, x ∈ S → y ∈ S → x+y ∈ S := by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    obtain ⟨l,h⟩ := closed .add i j
    exact ⟨l,eqv (x := v l) (y := v i+v j) |>.mpr (pure bad h)⟩
  have mul : ∀ ⦃x y⦄, x ∈ S → y ∈ S → x*y ∈ S := by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    obtain ⟨l,h⟩ := closed .mul i j
    exact ⟨l,eqv (x := v l) (y := v i*v j) |>.mpr (pure bad h)⟩
  have neg : ∀ ⦃x⦄, x ∈ S → -x ∈ S := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨l,h⟩ := closed .neg i 0
    exact ⟨l,eqv (x := v l) (y := -v i) |>.mpr (pure bad h)⟩
  have inv : ∀ ⦃x⦄, x ∈ S → x⁻¹ ∈ S := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨l,h⟩ := closed .inv i 0
    exact ⟨l,eqv (x := v l) (y := (v i)⁻¹) |>.mpr (pure bad h)⟩
  let k : Subfield Hyperreal := {
    carrier := S
    zero_mem' := z
    one_mem' := o
    add_mem' := @add
    mul_mem' := @mul
    neg_mem' := @neg
    inv_mem' := @inv
  }
  exact ⟨k,rfl⟩

def Captures (D : ℕ → Profile n → Prop) (K : Subfield Hyperreal) (F : Fin n → K → K) : Prop :=
  ∀ (i : Fin n) (x : K) (a b : Seq), H a = x.val → H b = (F i x).val →
    Knows D (fun k μ => val μ i (0,a k) = b k)

lemma make_cdf {K : Subfield Hyperreal} {v : ℕ → Seq}
    (eq : (K : Set Hyperreal) = Set.range (fun j => H (v j)))
    (closed : ∀ (a : Op n) (i j : ℕ), ∃ l, Knows D
      (fun k μ => rel a (v i k) (v j k) (v l k) μ)) :
    ∃ F : Fin n → K → K, Captures D K F := by
  have h (i : Fin n) (x : K) : ∃ y : K, ∀ a b, H a = x.val → H b = y.val →
      Knows D (fun k μ => val μ i (0,a k) = b k) := by
    have hx : x.val ∈ (K : Set Hyperreal) := x.property
    rw [eq] at hx
    obtain ⟨j,hj⟩ := hx
    obtain ⟨l,hl⟩ := closed (.read i) j 0
    have hy : H (v l) ∈ (K : Set Hyperreal) := by rw [eq]; exact ⟨l,rfl⟩
    refine ⟨⟨_,hy⟩,?_⟩
    intro a b ha hb
    unfold Knows at *
    filter_upwards [hl,eqv.mp (ha.trans hj.symm),eqv (x:=b) (y:=v l) |>.mp hb] with k hk e e'
    intro μ hm hp
    rw [e,e']
    exact hk μ hm hp
  choose F hF using h
  exact ⟨F,hF⟩

variable {K : Subfield Hyperreal} {F : Fin n → K → K}
lemma rep (x : K) : ∃ a : Seq, H a = x.val :=
  Quot.exists_rep (x.val : Germ U ℝ)
lemma good (bad : ∀ k, ¬ Win (D k) 0) (cap : Captures D K F) (i : Fin n) :
    Monotone (F i) ∧ F i 0 = 0 ∧ F i 1 = 1 := by
  refine ⟨?_,?_,?_⟩
  · intro x y h
    obtain ⟨a,ha⟩ := rep x
    obtain ⟨b,hb⟩ := rep y
    obtain ⟨c,hc⟩ := rep (F i x)
    obtain ⟨d,hd⟩ := rep (F i y)
    have e : H a ≤ H b := by rw [ha,hb]; exact h
    change (F i x).val ≤ (F i y).val
    rw [← hc,← hd,lev]
    apply pure bad
    have X := cap i x a c ha hc
    have Y := cap i y b d hb hd
    unfold Knows at *
    filter_upwards [lev.mp e,X,Y] with k hk Xk Yk
    intro μ hm hp
    rw [← Xk μ hm hp,← Yk μ hm hp]
    haveI := (hm i).1
    exact MeasureTheory.measureReal_mono (Set.Icc_subset_Icc le_rfl hk)
  · obtain ⟨b,hb⟩ := rep (F i 0)
    have X := cap i 0 0 b rfl hb
    apply Subtype.ext
    change (F i 0).val = H 0
    rw [← hb,eqv]
    apply pure bad
    unfold Knows at *
    filter_upwards [X] with k hk
    intro μ hm hp
    haveI := (hm i).2.1
    rw [← hk μ hm hp]
    simp [val,MeasureTheory.Measure.real]
  obtain ⟨b,hb⟩ := rep (F i 1)
  have X := cap i 1 1 b rfl hb
  apply Subtype.ext
  change (F i 1).val = H 1
  rw [← hb,eqv]
  apply pure bad
  unfold Knows at *
  filter_upwards [X] with k hk
  intro μ hm hp
  exact (hk μ hm hp).symm.trans (whole μ hm i)

lemma onto (bad : ∀ k, ¬ Win (D k) 0) (cap : Captures D K F) {v : ℕ → Seq}
    (eq : (K : Set Hyperreal) = Set.range (fun j => H (v j)))
    (closed : ∀ (a : Op n) (i j : ℕ), ∃ l, Knows D
      (fun k μ => rel a (v i k) (v j k) (v l k) μ)) (i : Fin n)
    (x : K) (x0 : 0 ≤ x) (x1 : x ≤ 1) : ∃ y : K, 0 ≤ y ∧ y ≤ 1 ∧ F i y = x := by
  have hx : x.val ∈ (K : Set Hyperreal) := x.property
  rw [eq] at hx
  obtain ⟨j,hj⟩ := hx
  obtain ⟨l,hl⟩ := closed (.find i) j 0
  have hy : H (v l) ∈ (K : Set Hyperreal) := by rw [eq]; exact ⟨l,rfl⟩
  let y : K := ⟨_,hy⟩
  obtain ⟨b,hb⟩ := rep (F i y)
  have X := cap i y (v l) b rfl hb
  change H (v j) = x.val at hj
  have A : H 0 ≤ H (v j) := by rw [hj]; exact x0
  have B : H (v j) ≤ H 1 := by rw [hj]; exact x1
  have Z : ∀ᶠ k in U, 0 ≤ v l k ∧ v l k ≤ 1 ∧ b k = v j k := by
    apply pure bad
    unfold Knows at *
    filter_upwards [hl,X,lev.mp A,lev.mp B] with k hk h e f
    intro μ hm hp
    obtain ⟨a,c,d⟩ := hk μ hm hp
    change 0 ≤ v j k at e
    change v j k ≤ 1 at f
    rw [min_eq_right f,max_eq_right e] at d
    exact ⟨a,c,(h μ hm hp).symm.trans d⟩
  refine ⟨y,lev (x:=0) (y:=v l) |>.mpr (Z.mono (fun _ h => h.1)),
    lev (x:=v l) (y:=1) |>.mpr (Z.mono (fun _ h => h.2.1)),?_⟩
  exact Subtype.ext (hb.symm.trans ((eqv.mpr (Z.mono (fun _ h => h.2.2))).trans hj))

def pay {m : ℕ} (o : Fin m → Fin n) (y : ℕ → Seq) (j : Fin n) (k : ℕ) : ℝ :=
  ∑ l : Fin m, if o l = j then y (l.val+1) k - y l.val k else 0

lemma pay_eq {m : ℕ} (o : Fin m → Fin n) (y : ℕ → Seq)
    (f : ℕ → K) (hf : ∀ l, H (y l) = (f l).val) (j : Fin n) :
    H (pay o y j) =
      ((∑ l : Fin m, if o l = j then f (l.val+1) - f l.val else 0 : K) : Hyperreal) := by
  let g : Seq →+* Hyperreal := Germ.coeRingHom U
  have e : pay o y j = ∑ l : Fin m, if o l = j then y (l.val+1)-y l.val else 0 := by
    ext k
    simp [pay,Finset.sum_apply,ite_apply]
  rw [e]
  change g _ = K.subtype _
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro l _
  split
  · rw [map_sub,map_sub]
    exact congrArg₂ (· - ·) (hf _) (hf _)
  simp

lemma transfer (bad : ∀ k, ¬ Win (D k) 0) (cap : Captures D K F)
    (m : ℕ) (t : ℕ → K) (o : Fin m → Fin n) (t0 : t 0 = 0) (t1 : t m = 1)
    (inc : ∀ l < m, t l ≤ t (l+1))
    (cnt : ∀ i, (Finset.univ.filter fun l => o l = i).card ≤ 2)
    (ef : ∀ i j, (∑ l : Fin m, if o l = j then F i (t (l.val+1)) - F i (t l.val) else 0) ≤
      ∑ l : Fin m, if o l = i then F i (t (l.val+1)) - F i (t l.val) else 0) : False := by
  choose x hx using fun l => rep (t l)
  choose y hy using fun i l => rep (F i (t l))
  have eq0 : H (x 0) = H 0 := (hx 0).trans (by rw [t0]; rfl)
  have eq1 : H (x m) = H 1 := (hx m).trans (by rw [t1]; rfl)
  have order : ∀ᶠ k in U, ∀ l : Fin m, x l.val k ≤ x (l.val+1) k := by
    rw [eventually_all]
    intro l
    apply lev.mp
    rw [hx,hx]
    exact inc _ l.isLt
  have agree : ∀ᶠ k in U, ∀ (i : Fin n) (l : Fin (m+1)), ∀ μ, is_cake_profile μ → D k μ →
      val μ i (0,x l.val k) = y i l.val k := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro l
    exact cap i _ _ _ (hx _) (hy i _)
  have compare : ∀ᶠ k in U, ∀ (i j : Fin n), pay o (y i) j k ≤ pay o (y i) i k := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    apply lev.mp
    rw [pay_eq o (y i) _ (hy i) j,pay_eq o (y i) _ (hy i) i]
    exact ef i j
  obtain ⟨k,h0,h1,hinc,ha,hc⟩ := ((eqv.mp eq0).and
    ((eqv.mp eq1).and (order.and (agree.and compare)))).exists
  let a (l : ℕ) := x l k
  have hi (l) (hl : l < m) : a l ≤ a (l+1) := hinc ⟨l,hl⟩
  have nonneg (l) (hl : l ≤ m) : 0 ≤ a l := by
    induction l with
    | zero => exact le_of_eq h0.symm
    | succ l ih => exact (ih (by omega)).trans (hi l hl)
  apply bad k
  refine ⟨.leaf m a o,by simp [rw_cake_queries_le],fun μ hm hp => ⟨h0,h1,hi,cnt,?_⟩⟩
  have e (i j) : cake_piece_value μ m a o i j = pay o (y i) j k := by
    unfold cake_piece_value pay
    apply Finset.sum_congr rfl
    intro l _
    split
    · have b := splitval hm i (nonneg l.val l.isLt.le) (hi _ l.isLt)
      have c : val μ i (0,a l.val) = y i l.val k := ha i ⟨l.val,by omega⟩ μ hm hp
      have d : val μ i (0,a (l.val+1)) = y i (l.val+1) k := ha i ⟨l.val+1,by omega⟩ μ hm hp
      rw [c,d] at b
      exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans b))
    rfl
  intro i j
  rw [e,e]
  exact hc i j

end
end CakeField

theorem cake_countable_field_reduction {n : ℕ} (hn : 0 < n)
    (h : ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Countable K]
      (F : Fin n → K → K),
      (∀ i, Monotone (F i) ∧ F i 0 = 0 ∧ F i 1 = 1) →
      (∀ i (x : K), 0 ≤ x → x ≤ 1 → ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ F i y = x) →
      ∃ (m : ℕ) (t : ℕ → K) (o : Fin m → Fin n), t 0 = 0 ∧ t m = 1 ∧
        (∀ l < m, t l ≤ t (l+1)) ∧
        (∀ i, (Finset.univ.filter fun l => o l = i).card ≤ 2) ∧
        ∀ i j, (∑ l : Fin m, if o l = j then F i (t (l.val+1)) - F i (t l.val) else 0) ≤
          ∑ l : Fin m, if o l = i then F i (t (l.val+1)) - F i (t l.val) else 0) :
    has_bounded_envy_free_interval_protocol n 2 := by
  classical
  by_contra fail
  obtain ⟨D,v,bad,cl⟩ := CakeField.history hn fail
  obtain ⟨K,eq⟩ := CakeField.make_field v bad cl
  haveI : Countable K := by
    have a : (K : Set Hyperreal).Countable := by rw [eq]; exact Set.countable_range _
    exact a.to_subtype
  obtain ⟨F,cap⟩ := CakeField.make_cdf eq cl
  obtain ⟨m,t,o,h0,h1,inc,cnt,ef⟩ := h K F (CakeField.good bad cap)
    (CakeField.onto bad cap eq cl)
  exact CakeField.transfer bad cap m t o h0 h1 inc cnt ef
