import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeFourNearUniformFieldAllocation
import AFTD.Kb.GameTheoryEconomics.CakeCountableFieldReduction
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.RwCakeEnvyFreeIntervals
import AFTD.Kb.GameTheoryEconomics.BoundedEnvyFreeTwoIntervalsThree
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt
import AFTD.Kb.Tcs.CslibURMStateExt
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# cake_four_near_equal_rivals_query_bound

Topic: fair_division   Node: f52d5e505d9d

Provenance: original. Related work: OP-4191, IN-2741, session 10 (December 26). The case of cake_four_one_pair_query_bound in which both rivals are close to the repeated valuation. See state/campaigns/bounded_envy_free_two_intervals/session10b.md.

There are a natural number T and one deterministic four-agent cake protocol p, using at most T queries on every path, with the following property. Let mu be any cake profile of four atomless probability measures on [0,1], with agents numbered from 0, such that agents 2 and 3 have the same measure and, for each agent i in {0,1} and every interval [x,y] inside [0,1], the value of [x,y] to agent i differs from its value to agent 2 by at most one thousandth of its value to agent 2. Then every legal run of p on mu ends in a complete envy-free division in which each agent receives at most two intervals. The bound T does not depend on mu.
-/

namespace CakeNearQuery
open TwoIntervals Filter CakeField
noncomputable section
variable {n : ℕ}

/-- the hard history of `CakeField.history`, inside a class `P` of profiles -/
lemma historyIn (hn : 0 < n) (P : Profile n → Prop) (fail : ∀ T, ¬ Win P T) :
    ∃ (D : ℕ → Profile n → Prop) (v : ℕ → Seq),
    (∀ k, ¬ Win (D k) 0) ∧ (∀ k μ, D k μ → P μ) ∧
    ∀ (a : Op n) (i j : ℕ), ∃ l, Knows D
      (fun k μ => rel a (v i k) (v j k) (v l k) μ) := by
  classical
  obtain ⟨f,hf⟩ := exists_surjective_nat (Task n)
  let cmd (d : ℕ) := f d.unpair.1
  let seed : State n 0 := ⟨fun _ _ => 0,fun _ μ => P μ,fun k _ => fail _⟩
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
  refine ⟨fun k => (s k).p k,v,?_,fun k μ h => incl 0 k k (Nat.zero_le _) μ h,?_⟩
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

/-- agents 2 and 3 agree and the two rivals are within `1/1000` of them on every interval -/
def Tight (μ : Profile 4) : Prop := μ 2 = μ 3 ∧ ∀ i : Fin 4, i=0 ∨ i=1 → ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
  |(μ i).real (Set.Icc x y) - (μ 2).real (Set.Icc x y)| ≤ (μ 2).real (Set.Icc x y)/1000

variable {D : ℕ → Profile 4 → Prop} {K : Subfield Hyperreal} {F : Fin 4 → K → K}

lemma twins (bad : ∀ k, ¬ Win (D k) 0) (cap : Captures D K F) (cl : ∀ k μ, D k μ → Tight μ) : F 3 = F 2 := by
  funext x
  obtain ⟨a,ha⟩ := rep x
  obtain ⟨b,hb⟩ := rep (F 3 x)
  obtain ⟨c,hc⟩ := rep (F 2 x)
  apply Subtype.ext
  rw [←hb,←hc,eqv]
  apply pure bad
  have X := cap 3 x a b ha hb
  have Y := cap 2 x a c ha hc
  unfold Knows at *
  filter_upwards [X,Y] with k X Y
  intro μ hm hp
  rw [←X μ hm hp,←Y μ hm hp]
  unfold val
  rw [(cl k μ hp).1]

lemma tight (bad : ∀ k, ¬ Win (D k) 0) (cap : Captures D K F) (cl : ∀ k μ, D k μ → Tight μ)
    (i : Fin 4) (hi : i=0 ∨ i=1) (x y : K) (x0 : 0 ≤ x) (xy : x ≤ y) (y1 : y ≤ 1) :
    999/1000*(F 2 y - F 2 x) ≤ F i y - F i x ∧ F i y - F i x ≤ 1001/1000*(F 2 y - F 2 x) := by
  obtain ⟨a,ha⟩ := rep x
  obtain ⟨b,hb⟩ := rep y
  obtain ⟨p,hp⟩ := rep (F i x)
  obtain ⟨q,hq⟩ := rep (F i y)
  obtain ⟨r,hr⟩ := rep (F 2 x)
  obtain ⟨s,hs⟩ := rep (F 2 y)
  have ea : ∀ᶠ k in U, (0:Seq) k ≤ a k := lev.mp (by rw [ha]; exact x0)
  have eb : ∀ᶠ k in U, a k ≤ b k := lev.mp (by rw [ha,hb]; exact xy)
  have ec : ∀ᶠ k in U, b k ≤ (1:Seq) k := lev.mp (by rw [hb]; exact y1)
  have main : ∀ᶠ k in U, 999*(s k - r k) ≤ 1000*(q k - p k) ∧ 1000*(q k - p k) ≤ 1001*(s k - r k) := by
    apply pure bad
    have X := cap i x a p ha hp
    have Y := cap i y b q hb hq
    have Z := cap 2 x a r ha hr
    have W := cap 2 y b s hb hs
    unfold Knows at *
    filter_upwards [X,Y,Z,W,ea,eb,ec] with k X Y Z W ea eb ec
    intro μ hm hp'
    change (0:ℝ) ≤ a k at ea
    change b k ≤ (1:ℝ) at ec
    have h := abs_le.mp ((cl k μ hp').2 i hi (a k) (b k) ea eb ec)
    have u := splitval hm i ea eb
    have v := splitval hm 2 ea eb
    rw [←X μ hm hp',←Y μ hm hp',←Z μ hm hp',←W μ hm hp']
    simp only [val] at u v ⊢
    constructor <;> linarith [h.1,h.2]
  let g : Seq →+* Hyperreal := Germ.coeRingHom U
  have num (m : ℕ) : g (fun _ => (m:ℝ)) = (m : Hyperreal) := by
    have : (fun _ => (m:ℝ)) = ((m : ℕ) : Seq) := by funext k; simp
    rw [this,map_natCast]
  have l₁ : H (fun k => (999:ℕ)*(s k - r k)) ≤ H (fun k => (1000:ℕ)*(q k - p k)) :=
    lev.mpr (main.mono fun k h => by simpa using h.1)
  have l₂ : H (fun k => (1000:ℕ)*(q k - p k)) ≤ H (fun k => (1001:ℕ)*(s k - r k)) :=
    lev.mpr (main.mono fun k h => by simpa using h.2)
  have mulH (m : ℕ) (f h : Seq) : H (fun k => (m:ℝ)*(f k - h k)) = (m:Hyperreal)*(H f - H h) := by
    change g ((fun _ => (m:ℝ))*(f-h)) = _
    rw [map_mul,map_sub,num]; rfl
  rw [mulH,mulH,hs,hr,hq,hp] at l₁
  rw [mulH,mulH,hs,hr,hq,hp] at l₂
  have m₁ : ((999:ℕ):K)*(F 2 y - F 2 x) ≤ ((1000:ℕ):K)*(F i y - F i x) := by
    change (((999:ℕ):K)*(F 2 y - F 2 x) : K).val ≤ (((1000:ℕ):K)*(F i y - F i x) : K).val
    push_cast; push_cast at l₁; exact l₁
  have m₂ : ((1000:ℕ):K)*(F i y - F i x) ≤ ((1001:ℕ):K)*(F 2 y - F 2 x) := by
    change (((1000:ℕ):K)*(F i y - F i x) : K).val ≤ (((1001:ℕ):K)*(F 2 y - F 2 x) : K).val
    push_cast; push_cast at l₂; exact l₂
  push_cast at m₁ m₂
  constructor <;> linarith

/-- pass to the coordinate of the pair and extend the rivals by the identity -/
lemma straighten {L : Type} [Field L] [LinearOrder L] [IsStrictOrderedRing L] (G : Fin 4 → L → L)
    (basic : ∀ i, Monotone (G i) ∧ G i 0 = 0 ∧ G i 1 = 1)
    (onto : ∀ i (x : L), 0 ≤ x → x ≤ 1 → ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ G i y = x)
    (same : G 3 = G 2)
    (close : ∀ i, i=0 ∨ i=1 → ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 →
      999/1000*(G 2 y - G 2 x) ≤ G i y - G i x ∧ G i y - G i x ≤ 1001/1000*(G 2 y - G 2 x)) :
    ∃ (m : ℕ) (t : ℕ → L) (o : Fin m → Fin 4), t 0 = 0 ∧ t m = 1 ∧
        (∀ l < m, t l ≤ t (l+1)) ∧
        (∀ i, (Finset.univ.filter fun l => o l = i).card ≤ 2) ∧
        ∀ i j, (∑ l : Fin m, if o l = j then G i (t (l.val+1)) - G i (t l.val) else 0) ≤
          ∑ l : Fin m, if o l = i then G i (t (l.val+1)) - G i (t l.val) else 0 := by
  classical
  have sec : ∀ x : L, ∃ y, (0 ≤ x → x ≤ 1 → 0 ≤ y ∧ y ≤ 1 ∧ G 2 y = x) ∧ (x=0 → y=0) ∧ (x=1 → y=1) := by
    intro x
    by_cases x0 : x = 0
    · exact ⟨0,fun _ _ => ⟨le_rfl,zero_le_one,by rw [x0]; exact (basic 2).2.1⟩,fun _ => rfl,
        fun h => absurd (x0.symm.trans h) zero_ne_one⟩
    by_cases x1 : x = 1
    · exact ⟨1,fun _ _ => ⟨zero_le_one,le_rfl,by rw [x1]; exact (basic 2).2.2⟩,fun h => absurd h x0,fun _ => rfl⟩
    by_cases h : 0 ≤ x ∧ x ≤ 1
    · obtain ⟨y,hy⟩ := onto 2 x h.1 h.2
      exact ⟨y,fun _ _ => hy,fun h => absurd h x0,fun h => absurd h x1⟩
    exact ⟨0,fun a b => absurd ⟨a,b⟩ h,fun h => absurd h x0,fun h => absurd h x1⟩
  choose s hs s0 s1 using sec
  have smono : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → s x ≤ s y := by
    intro x y x0 xy y1
    by_contra h
    have a := (basic 2).1 (not_le.mp h).le
    rw [(hs x x0 (xy.trans y1)).2.2,(hs y (x0.trans xy) y1).2.2] at a
    exact h (by rw [le_antisymm xy a])
  have flat (i : Fin 4) (hi : i=0 ∨ i=1) (x y : L) (x0 : 0 ≤ x) (xy : x ≤ y) (y1 : y ≤ 1) :
      999/1000*(y-x) ≤ G i (s y) - G i (s x) ∧ G i (s y) - G i (s x) ≤ 1001/1000*(y-x) := by
    have a := hs x x0 (xy.trans y1)
    have b := hs y (x0.trans xy) y1
    have c := close i hi (s x) (s y) a.1 (smono x y x0 xy y1) b.2.1
    rwa [a.2.2,b.2.2] at c
  let g (i : Fin 4) (x : L) : L := if 0 ≤ x ∧ x ≤ 1 then G i (s x) else x
  have g0 (i) : G i (s 0) = 0 := by rw [s0 0 rfl]; exact (basic i).2.1
  have g1 (i) : G i (s 1) = 1 := by rw [s1 1 rfl]; exact (basic i).2.2
  have rng (i : Fin 4) (x : L) (x0 : 0 ≤ x) (x1 : x ≤ 1) : 0 ≤ G i (s x) ∧ G i (s x) ≤ 1 := by
    have a := hs x x0 x1
    constructor
    · rw [←(basic i).2.1]; exact (basic i).1 a.1
    rw [←(basic i).2.2]; exact (basic i).1 a.2.1
  have strict (i : Fin 4) (hi : i=0 ∨ i=1) : StrictMono (g i) := by
    intro x y xy
    simp only [g]
    split_ifs with a b b
    · have := (flat i hi x y a.1 xy.le b.2).1; linarith
    · have r := rng i x a.1 a.2
      have : 1 < y := by by_contra h; exact b ⟨a.1.trans xy.le,not_lt.mp h⟩
      linarith [r.2]
    · have r := rng i y b.1 b.2
      have : x < 0 := by by_contra h; exact a ⟨not_lt.mp h,xy.le.trans b.2⟩
      linarith [r.1]
    · exact xy
  have surj (i : Fin 4) (hi : i=0 ∨ i=1) : Function.Surjective (g i) := by
    intro x
    by_cases h : 0 ≤ x ∧ x ≤ 1
    · obtain ⟨y,y0,y1,e⟩ := onto i x h.1 h.2
      have z0 : 0 ≤ G 2 y := by rw [←(basic 2).2.1]; exact (basic 2).1 y0
      have z1 : G 2 y ≤ 1 := by rw [←(basic 2).2.2]; exact (basic 2).1 y1
      have a := hs _ z0 z1
      refine ⟨G 2 y,?_⟩
      simp only [g]; rw [if_pos ⟨z0,z1⟩]
      rcases le_total y (s (G 2 y)) with l|l
      · have c := close i hi y (s (G 2 y)) y0 l a.2.1
        rw [a.2.2,sub_self,mul_zero,mul_zero] at c
        rw [←e]; linarith [c.1,c.2]
      have c := close i hi (s (G 2 y)) y a.1 l y1
      rw [a.2.2,sub_self,mul_zero,mul_zero] at c
      rw [←e]; linarith [c.1,c.2]
    exact ⟨x,by simp only [g]; rw [if_neg h]⟩
  let B : L ≃o L := StrictMono.orderIsoOfSurjective (g 0) (strict 0 (.inl rfl)) (surj 0 (.inl rfl))
  let C : L ≃o L := StrictMono.orderIsoOfSurjective (g 1) (strict 1 (.inr rfl)) (surj 1 (.inr rfl))
  have hB (x : L) : B x = g 0 x := rfl
  have hC (x : L) : C x = g 1 x := rfl
  have fl (i : Fin 4) (hi : i=0 ∨ i=1) (x y : L) (x0 : 0 ≤ x) (xy : x ≤ y) (y1 : y ≤ 1) :
      999/1000*(y-x) ≤ g i y - g i x ∧ g i y - g i x ≤ 1001/1000*(y-x) := by
    simp only [g]; rw [if_pos (⟨x0.trans xy,y1⟩ : 0 ≤ y ∧ y ≤ 1),if_pos (⟨x0,xy.trans y1⟩ : 0 ≤ x ∧ x ≤ 1)]; exact flat i hi x y x0 xy y1
  obtain ⟨m,t,o,t0,t1,inc,cnt,ef⟩ := cake_four_near_uniform_field_allocation L B C (by
    rintro E (rfl|rfl) x y x0 xy y1
    · exact fl 0 (.inl rfl) x y x0 xy y1
    · exact fl 1 (.inr rfl) x y x0 xy y1)
  have tr : ∀ l, l ≤ m → 0 ≤ t l ∧ t l ≤ 1 := by
    have lo : ∀ l, l ≤ m → 0 ≤ t l := by
      intro l; induction l with
      | zero => intro _; rw [t0]
      | succ l ih => exact fun h => (ih (by omega)).trans (inc l (by omega))
    have hi : ∀ d l, l + d = m → t l ≤ 1 := by
      intro d; induction d with
      | zero => intro l h; rw [show l = m by omega,t1]
      | succ d ih => exact fun l h => (inc l (by omega)).trans (ih (l+1) (by omega))
    exact fun l h => ⟨lo l h,hi (m-l) l (by omega)⟩
  refine ⟨m,fun l => s (t l),o,s0 _ t0,s1 _ t1,fun l hl => ?_,cnt,fun i j => ?_⟩
  · exact smono _ _ (tr l hl.le).1 (inc l hl) (tr (l+1) hl).2
  have row : ∀ l, l ≤ m → G i (s (t l)) = (![⇑B,⇑C,id,id] : Fin 4 → L → L) i (t l) := by
    intro l hl
    have r := tr l hl
    fin_cases i
    · change _ = B (t l); rw [hB]; simp only [g]; rw [if_pos r]; rfl
    · change _ = C (t l); rw [hC]; simp only [g]; rw [if_pos r]; rfl
    · exact (hs _ r.1 r.2).2.2
    · change G 3 _ = _; rw [same]; exact (hs _ r.1 r.2).2.2
  have sum (j : Fin 4) : (∑ l : Fin m, if o l = j then G i (s (t (l.val+1))) - G i (s (t l.val)) else 0) =
      ∑ l : Fin m, if o l = j then (![⇑B,⇑C,id,id] : Fin 4 → L → L) i (t (l.val+1)) -
        (![⇑B,⇑C,id,id] : Fin 4 → L → L) i (t l.val) else 0 := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [row _ l.isLt,row _ l.isLt.le]
  rw [sum,sum]
  exact ef i j

lemma bound : ∃ T, Win Tight T := by
  by_contra fail
  rw [not_exists] at fail
  obtain ⟨D,v,bad,cl,ops⟩ := historyIn (n:=4) (by decide) Tight fail
  obtain ⟨K,eq⟩ := make_field v bad ops
  obtain ⟨F,cap⟩ := make_cdf eq ops
  obtain ⟨m,t,o,h0,h1,inc,cnt,ef⟩ := straighten F (good bad cap)
    (onto bad cap eq ops) (twins bad cap cl) (tight bad cap cl)
  exact transfer bad cap m t o h0 h1 inc cnt ef
end
end CakeNearQuery

theorem cake_four_near_equal_rivals_query_bound :
    ∃ (T : ℕ) (p : RwCakeProtocol 4), rw_cake_queries_le T p ∧
      ∀ μ : Fin 4 → MeasureTheory.Measure ℝ, is_cake_profile μ → μ 2 = μ 3 →
        (∀ i, i = 0 ∨ i = 1 → ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
          |(μ i).real (Set.Icc x y) - (μ 2).real (Set.Icc x y)| ≤ (μ 2).real (Set.Icc x y)/1000) →
        rw_cake_envy_free_intervals 2 μ p := by
  obtain ⟨T,p,hp,h⟩ := CakeNearQuery.bound
  exact ⟨T,p,hp,fun μ hm e c => h μ hm ⟨e,c⟩⟩
