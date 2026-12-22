import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HasBoundedEnvyFreeIntervalProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.RwCakeEnvyFreeIntervals
import AFTD.Kb.GameTheoryEconomics.CakePieceValue
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.Tcs.Order
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# bounded_envy_free_two_intervals_three

Topic: fair_division   Node: 8ee9f03230df

Provenance: formalization of a published result. Source: Cake Cutting Algorithms, Section 13.3.3, https://www.cs.cmu.edu/~arielpro/15896s16/docs/paper10.pdf. Three-agent trimming protocol in the query model of OP-4191.

There exists a deterministic cake-cutting protocol for three agents with a uniform finite bound on all its query paths, producing a complete envy-free allocation with at most two intervals per agent for every nonatomic probability profile and every valid cut answer. In other words, has_bounded_envy_free_interval_protocol 3 2 holds.
-/

namespace TwoIntervals
open MeasureTheory
abbrev Profile (n : ℕ) := Fin n → Measure ℝ
abbrev Part := ℝ × ℝ
variable {n : ℕ}
noncomputable def val (μ : Profile n) (i : Fin n) (p : Part) : ℝ :=
  (μ i).real (Set.Icc p.1 p.2)
def Win (P : Profile n → Prop) (T : ℕ) : Prop :=
  ∃ p : RwCakeProtocol n, rw_cake_queries_le T p ∧
    ∀ μ, is_cake_profile μ → P μ → rw_cake_envy_free_intervals 2 μ p

variable {T : ℕ} {P : Profile n → Prop}

lemma relax {Q : Profile n → Prop} (w : Win Q T)
    (h : ∀ μ, is_cake_profile μ → P μ → Q μ) : Win P T := by
  obtain ⟨p,b,hp⟩ := w
  exact ⟨p,b,fun μ hm u => hp μ hm (h μ hm u)⟩

lemma ask (i : Fin n) (p : Part)
    (step : ∀ a, Win (fun μ => P μ ∧ val μ i p = a) T) : Win P (T+1) := by
  unfold Win at step
  choose f hf hg using step
  exact ⟨.eval i p.1 p.2 f,hf,fun μ hμ hp => hg _ μ hμ ⟨hp,rfl⟩⟩

lemma splitval {μ : Profile n} (hμ : is_cake_profile μ) (i : Fin n)
    {a x b : ℝ} (h : a ≤ x) (g : x ≤ b) :
    val μ i (a,x) + val μ i (x,b) = val μ i (a,b) := by
  obtain ⟨ha,hb,_⟩ := hμ i
  have e : (μ i).real (Set.Icc x b) = (μ i).real (Set.Ioc x b) := by
    simp only [Measure.real]
    rw [measure_congr (Ioc_ae_eq_Icc (μ := μ i))]
  dsimp only [val]
  rw [e, ← measureReal_union (by rw [Set.disjoint_left]; intro z hz hz'; exact not_lt.mpr hz.2 hz'.1)
    measurableSet_Ioc, Set.Icc_union_Ioc_eq_Icc h g]

lemma point (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {l r a : ℝ} (lr : l ≤ r) (lo : 0 ≤ a) (hi : a ≤ ν.real (Set.Icc l r)) :
    ∃ x, l ≤ x ∧ x ≤ r ∧ ν.real (Set.Icc l x) = a := by
  have hc : Continuous fun y => ν.real (Set.Iic y) := by
    rw [continuous_iff_continuousAt]
    intro x
    have h1 : ∀ y, ν.real (Set.Iic y) = ProbabilityTheory.cdf ν y :=
      fun y => (ProbabilityTheory.cdf_eq_real ν y).symm
    simp_rw [h1]
    rw [(ProbabilityTheory.cdf ν).mono.continuousAt_iff_leftLim_eq_rightLim,
      (ProbabilityTheory.cdf ν).rightLim_eq]
    have h2 := (ProbabilityTheory.cdf ν).measure_singleton x
    rw [ProbabilityTheory.measure_cdf, measure_singleton] at h2
    have h3 := (ProbabilityTheory.cdf ν).mono.leftLim_le (le_refl x)
    have := ENNReal.ofReal_eq_zero.1 h2.symm
    linarith
  have key (x : ℝ) (hx : l ≤ x) :
      ν.real (Set.Iic x) = ν.real (Set.Iio l) + ν.real (Set.Icc l x) := by
    have e : Set.Iic x = Set.Iio l ∪ Set.Icc l x := by
      ext z
      simp only [Set.mem_Iic,Set.mem_union,Set.mem_Iio,Set.mem_Icc]
      exact ⟨fun u => (lt_or_ge z l).imp id (fun v => ⟨v,u⟩),
        fun u => u.elim (fun v => v.le.trans hx) And.right⟩
    rw [e,measureReal_union (by rw [Set.disjoint_left]; intro z hz hz'; exact not_lt.mpr hz'.1 hz)
      measurableSet_Icc]
  obtain ⟨y,hy,ey⟩ := intermediate_value_Icc lr hc.continuousOn
    (show ν.real (Set.Iio l) + a ∈ Set.Icc (ν.real (Set.Iic l)) (ν.real (Set.Iic r)) by
      rw [key l le_rfl,key r lr]
      simp [Measure.real]
      exact ⟨lo,hi⟩)
  dsimp only at ey
  rw [key y hy.1] at ey
  exact ⟨y,hy.1,hy.2,add_left_cancel ey⟩

lemma mark (i : Fin n) {l r : ℝ} (lr : l ≤ r) (r1 : r ≤ 1) (a : ℝ)
    (ha : ∀ μ, is_cake_profile μ → P μ → 0 ≤ a ∧ a ≤ val μ i (l,r))
    (step : ∀ x, l ≤ x → x ≤ r → Win (fun μ => P μ ∧ val μ i (l,x) = a) T) :
    Win P (T+1) := by
  classical
  have all : ∀ o : Option ℝ, ∃ p : RwCakeProtocol n, rw_cake_queries_le T p ∧
      ∀ μ, is_cake_profile μ → P μ →
      (match o with
       | none => ∀ y, l ≤ y → y ≤ 1 → val μ i (l,y) ≠ a
       | some y => l ≤ y ∧ y ≤ 1 ∧ val μ i (l,y) = a) →
      rw_cake_envy_free_intervals 2 μ p := by
    intro o
    cases o with
    | none =>
      obtain ⟨p,b,hp⟩ := step l le_rfl lr
      refine ⟨p,b,fun μ hμ h v => ?_⟩
      obtain ⟨hi,hj,_⟩ := hμ i
      obtain ⟨y,hy,hy',e⟩ := point (μ i) lr (ha μ hμ h).1 (ha μ hμ h).2
      exact (v y hy (hy'.trans r1) e).elim
    | some y =>
      let x := max l (min y r)
      obtain ⟨p,b,hp⟩ := step x (le_max_left _ _) (max_le lr (min_le_right _ _))
      refine ⟨p,b,fun μ hμ h v => hp μ hμ ⟨h,?_⟩⟩
      change l ≤ y ∧ y ≤ 1 ∧ val μ i (l,y) = a at v
      dsimp [x]
      rw [max_eq_right (le_min v.1 lr)]
      rcases le_total y r with e|e
      · rw [min_eq_left e,v.2.2]
      rw [min_eq_right e]
      have u := splitval hμ i lr e
      have w := ha μ hμ h
      have nn : 0 ≤ val μ i (r,y) := measureReal_nonneg
      linarith [v.2.2]
  choose f b h using all
  exact ⟨.cut i l a f,b,fun μ hμ hp =>
    ⟨fun y h1 h2 e => h (some y) μ hμ hp ⟨h1,h2,e⟩,h none μ hμ hp⟩⟩

def Tiles (l r : ℝ) (m : Multiset (Fin n × Part)) : Prop :=
  ∃ (k : ℕ) (t : ℕ → ℝ) (o : Fin k → Fin n), t 0 = l ∧ t k = r ∧
    (∀ i < k, t i ≤ t (i+1)) ∧
    ∀ (R : Type) [AddCommMonoid R] (f : Fin n × Part → R),
      (∑ i : Fin k, f (o i, t i, t (i.val+1))) = (m.map f).sum

lemma tileOne (p : Part) (i : Fin n) (hp : p.1 ≤ p.2) :
    Tiles p.1 p.2 { (i,p) } := by
  refine ⟨1,fun j => if j=0 then p.1 else p.2,fun _ => i,by simp,by simp,?_,?_⟩
  · intro j hj
    have : j=0 := by omega
    simpa [this] using hp
  · intro R _ f
    simp

lemma Tiles.join {x y z : ℝ} {m m' : Multiset (Fin n × Part)}
    (h : Tiles x y m) (g : Tiles y z m') : Tiles x z (m+m') := by
  obtain ⟨k,t,o,h0,h1,ht,hf⟩ := h
  obtain ⟨l,u,q,g0,g1,gu,gf⟩ := g
  let v (i : ℕ) := if i ≤ k then t i else u (i-k)
  have L (i) (e : i ≤ k) : v i = t i := if_pos e
  have U (i : ℕ) : v (k+i) = u i := by
    cases i with
    | zero => simp [v,h1,g0]
    | succ i => simp [v]
  refine ⟨k+l,v,Fin.addCases o q,(L _ (Nat.zero_le _)).trans h0,(U l).trans g1,?_,?_⟩
  · intro i hi
    by_cases e : i < k
    · rw [L _ e.le,L _ e]
      exact ht i e
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt e)
    rw [U, Nat.add_assoc, U]
    exact gu j (by omega)
  · intro R inst f
    rw [Fin.sum_univ_add, Multiset.map_add,Multiset.sum_add,←hf R f,←gf R f]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.addCases_left,Fin.val_castAdd,L _ i.isLt.le,L _ i.isLt]
    · apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.addCases_right,Fin.val_natAdd,Nat.add_assoc,U]

lemma finish {m : Multiset (Fin n × Part)} (tile : Tiles 0 1 m)
    (cnt : ∀ i, (m.map (fun p => if p.1 = i then 1 else 0 : Fin n × Part → ℕ)).sum ≤ 2)
    (ef : ∀ μ, is_cake_profile μ → P μ → ∀ i j,
       (m.map (fun p => if p.1 = j then val μ i p.2 else 0)).sum ≤
       (m.map (fun p => if p.1 = i then val μ i p.2 else 0)).sum) :
    Win P T := by
  obtain ⟨k,t,o,h0,h1,ht,hf⟩ := tile
  refine ⟨.leaf k t o,by simp [rw_cake_queries_le],fun μ hμ h => ⟨h0,h1,ht,?_,?_⟩⟩
  · intro i
    have w := cnt i
    rw [←hf] at w
    simpa using w
  · intro i j
    have w := ef μ hμ h i j
    rw [←hf,←hf] at w
    exact w


def line (p x y z : Part) : Prop :=
  p.1 = x.1 ∧ x.1 ≤ x.2 ∧ x.2 = y.1 ∧ y.1 ≤ y.2 ∧ y.2 = z.1 ∧ z.1 ≤ z.2 ∧ z.2 = p.2

lemma thirds (i : Fin n) (p : Part) (h : p.1 ≤ p.2) (b : p.2 ≤ 1)
    (step : ∀ x y z, line p x y z →
      Win (fun μ => P μ ∧ val μ i x = val μ i y ∧ val μ i y = val μ i z) T) :
    Win P (T+3) := by
  apply ask i p
  intro a
  refine mark i h b (a/3) ?_ ?_
  · intro μ _ u
    have : 0 ≤ val μ i p := measureReal_nonneg
    change P μ ∧ val μ i p = a at u
    rw [u.2] at this
    simp only [Prod.mk.eta,u.2]
    constructor <;> linarith
  intro x hx xh
  refine mark i xh b (a/3) ?_ ?_
  · intro μ hμ u
    have e := splitval hμ i hx xh
    have : 0 ≤ val μ i p := measureReal_nonneg
    simp only [Prod.mk.eta] at e
    obtain ⟨⟨_,q⟩,w⟩ := u
    constructor <;> linarith
  intro y hy yh
  refine relax (step (p.1,x) (x,y) (y,p.2) ⟨rfl,hx,rfl,hy,rfl,yh,rfl⟩) ?_
  rintro μ hμ ⟨⟨⟨u,q⟩,w⟩,v⟩
  have e := splitval hμ i hx xh
  have f := splitval hμ i hy yh
  simp only [Prod.mk.eta] at e
  exact ⟨u,w.trans v.symm,by linarith⟩

lemma compareTwo (i : Fin n) (x y : Part)
    (left : Win (fun μ => P μ ∧ val μ i y ≤ val μ i x) T)
    (right : Win (fun μ => P μ ∧ val μ i x ≤ val μ i y) T) : Win P (T+2) := by
  apply ask i x
  intro a
  apply ask i y
  intro b
  rcases le_total b a with e|e
  · apply relax left
    rintro μ _ ⟨⟨u,rfl⟩,rfl⟩
    exact ⟨u,e⟩
  apply relax right
  rintro μ _ ⟨⟨u,rfl⟩,rfl⟩
  exact ⟨u,e⟩


structure Fits (p x y z : Part) : Prop where
  fx : x.1 ≤ x.2 ∧ x.2 ≤ p.2
  fy : y.1 ≤ y.2 ∧ y.2 ≤ p.2
  fz : z.1 ≤ z.2 ∧ z.2 ≤ p.2
  build : ∀ {n : ℕ} {A B C : Multiset (Fin n × Part)},
    Tiles x.1 x.2 A → Tiles y.1 y.2 B → Tiles z.1 z.2 C → Tiles p.1 p.2 (A+B+C)
  total : ∀ {n : ℕ} (μ : Profile n), is_cake_profile μ → ∀ i,
    val μ i x + val μ i y + val μ i z = val μ i p

variable {p x y z : Part}

lemma line.fits (w : line p x y z) : Fits p x y z := by
  rcases p with ⟨a,b⟩
  rcases x with ⟨a',c⟩
  rcases y with ⟨c',d⟩
  rcases z with ⟨d',b'⟩
  simp only [line] at w
  obtain ⟨rfl,h,rfl,g,rfl,f,rfl⟩ := w
  refine ⟨⟨h,g.trans f⟩,⟨g,f⟩,⟨f,le_rfl⟩,?_,?_⟩
  · intro n A B C X Y Z
    exact (X.join Y).join Z
  · intro n μ hμ i
    rw [splitval hμ i h g,splitval hμ i (h.trans g) f]

lemma Fits.front (w : Fits p x y z) : Fits p y x z := by
  refine ⟨w.fy,w.fx,w.fz,?_,?_⟩
  · intro n A B C X Y Z
    rw [add_comm A B]
    exact w.build Y X Z
  · intro n μ hμ i
    rw [add_comm (val μ i y) _,w.total μ hμ]

lemma Fits.back (w : Fits p x y z) : Fits p x z y := by
  refine ⟨w.fx,w.fz,w.fy,?_,?_⟩
  · intro n A B C X Y Z
    rw [add_right_comm]
    exact w.build X Z Y
  · intro n μ hμ i
    rw [add_right_comm,w.total μ hμ]

def Eqv (μ : Profile n) (i : Fin n) (x y z : Part) : Prop :=
  val μ i x = val μ i y ∧ val μ i y = val μ i z

lemma Eqv.front {μ : Profile n} {i : Fin n} (h : Eqv μ i x y z) : Eqv μ i y x z :=
  ⟨h.1.symm,h.1.trans h.2⟩

lemma Eqv.back {μ : Profile n} {i : Fin n} (h : Eqv μ i x y z) : Eqv μ i x z y :=
  ⟨h.1.trans h.2,h.2.symm⟩

lemma orderThree (i j : Fin n) (w : Fits p x y z)
    (step : ∀ a b c, Fits p a b c →
      Win (fun μ => P μ ∧ Eqv μ i a b c ∧ val μ j b ≤ val μ j a ∧ val μ j c ≤ val μ j b) T) :
    Win (fun μ => P μ ∧ Eqv μ i x y z) (T+3) := by
  apply ask j x
  intro a
  apply ask j y
  intro b
  apply ask j z
  intro c
  rcases le_total b a with ba|ab
  · rcases le_total c b with cb|bc
    · apply relax (step _ _ _ w)
      rintro μ _ ⟨⟨⟨⟨u,h⟩,rfl⟩,rfl⟩,rfl⟩
      exact ⟨u,h,ba,cb⟩
    rcases le_total c a with ca|ac
    · apply relax (step _ _ _ w.back)
      rintro μ _ ⟨⟨⟨⟨u,h⟩,rfl⟩,rfl⟩,rfl⟩
      exact ⟨u,h.back,ca,bc⟩
    apply relax (step _ _ _ w.back.front)
    rintro μ _ ⟨⟨⟨⟨u,h⟩,rfl⟩,rfl⟩,rfl⟩
    exact ⟨u,h.back.front,ac,ba⟩
  rcases le_total c a with ca|ac
  · apply relax (step _ _ _ w.front)
    rintro μ _ ⟨⟨⟨⟨u,h⟩,rfl⟩,rfl⟩,rfl⟩
    exact ⟨u,h.front,ab,ca⟩
  rcases le_total c b with cb|bc
  · apply relax (step _ _ _ w.front.back)
    rintro μ _ ⟨⟨⟨⟨u,h⟩,rfl⟩,rfl⟩,rfl⟩
    exact ⟨u,h.front.back,cb,ac⟩
  apply relax (step _ _ _ w.front.back.front)
  rintro μ _ ⟨⟨⟨⟨u,h⟩,rfl⟩,rfl⟩,rfl⟩
  exact ⟨u,h.front.back.front,bc,ab⟩

def Core (μ : Profile 3) (g u : Fin 3) (a b c r : Part) : Prop :=
  (val μ g b ≤ val μ g a ∧ val μ g c ≤ val μ g a) ∧
  (val μ u a ≤ val μ u b ∧ val μ u c ≤ val μ u b) ∧
  val μ 0 a + val μ 0 r ≤ val μ 0 c ∧ val μ 0 b ≤ val μ 0 c

def Bonus (μ : Profile 3) (g u : Fin 3) (a b c : Part) : Prop :=
  (val μ g b ≤ val μ g a ∧ val μ g c ≤ val μ g a) ∧
  Eqv μ u a b c ∧ val μ 0 b ≤ val μ 0 c

abbrev six (g u : Fin 3) (h y z a b c : Part) : Multiset (Fin 3 × Part) :=
  ({(g,h)} + ({(g,a)} + {(u,b)} + {(0,c)})) + {(u,y)} + {(0,z)}

set_option maxHeartbeats 1600000 in
lemma award {g u : Fin 3} (roles : g = 1 ∧ u = 2 ∨ g = 2 ∧ u = 1)
    {h y z a b c r : Part} (tile : Tiles 0 1 (six g u h y z a b c))
    (fit : Fits r a b c) :
    Win (fun μ => Core μ g u h y z r ∧ Bonus μ g u a b c) 0 := by
  apply finish tile
  · intro i
    rcases roles with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases i <;> simp (config := { decide := true }) [six]
  rintro μ hμ ⟨⟨⟨ga,gb⟩,⟨ua,ub⟩,ca,cb⟩,⟨⟨gc,gd⟩,⟨uc,ud⟩,cc⟩⟩ i j
  have extra : val μ 0 a ≤ val μ 0 r := by
    have f : 0 ≤ val μ 0 b := measureReal_nonneg
    have e : 0 ≤ val μ 0 c := measureReal_nonneg
    linarith [fit.total μ hμ 0]
  have cp : 0 ≤ val μ 0 c := measureReal_nonneg
  rcases roles with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) [six] <;> linarith

lemma afterChoice {g u : Fin 3} (roles : g = 1 ∧ u = 2 ∨ g = 2 ∧ u = 1)
    (w : Fits (0,1) x y z) {t : ℝ} (lo : x.1 ≤ t) (hi : t ≤ x.2) :
    Win (fun μ => Core μ g u (x.1,t) y z (t,x.2)) 8 := by
  let r : Part := (t,x.2)
  have endgame (a b c : Part) (f : Fits r a b c) :
      Win (fun μ => Core μ g u (x.1,t) y z r ∧ Bonus μ g u a b c) 0 := by
    have tail := f.build (tileOne a g f.fx.1) (tileOne b u f.fy.1) (tileOne c 0 f.fz.1)
    have main := w.build ((tileOne (x.1,t) g lo).join tail)
      (tileOne y u w.fy.1) (tileOne z 0 w.fz.1)
    exact award roles main f
  refine thirds u r hi w.fx.2 ?_
  intro d e k hd
  refine orderThree u g hd.fits ?_
  intro a b c f
  apply compareTwo 0 b c
  · apply relax (endgame a c b f.back)
    rintro μ _ ⟨⟨core,eq,ab,bc⟩,cb⟩
    exact ⟨core,⟨bc.trans ab,ab⟩,eq.back,cb⟩
  apply relax (endgame a b c f)
  rintro μ _ ⟨⟨core,eq,ab,bc⟩,cb⟩
  exact ⟨core,⟨ab,bc.trans ab⟩,eq,cb⟩

lemma afterTrim (w : Fits (0,1) x y z) {t : ℝ} (lo : x.1 ≤ t) (hi : t ≤ x.2) :
    Win (fun μ : Profile 3 => Eqv μ 0 x y z ∧ val μ 1 (x.1,t) = val μ 1 y ∧
        val μ 1 z ≤ val μ 1 y) 12 := by
  have cutter (μ : Profile 3) (hμ : is_cake_profile μ) (h : Eqv μ 0 x y z) :
      val μ 0 (x.1,t) + val μ 0 (t,x.2) = val μ 0 y ∧ val μ 0 y = val μ 0 z :=
    ⟨(splitval hμ 0 lo hi).trans h.1,h.2⟩
  apply compareTwo 2 y z
  · apply compareTwo 2 (x.1,t) y
    · apply relax (afterChoice (g:=2) (u:=1) (.inr ⟨rfl,rfl⟩) w lo hi)
      rintro μ hμ ⟨⟨⟨q,e,f⟩,v⟩,a⟩
      obtain ⟨d,b⟩ := cutter μ hμ q
      exact ⟨⟨a,v.trans a⟩,⟨e.le,f⟩,(d.trans b).le,b.le⟩
    apply relax (afterChoice (g:=1) (u:=2) (.inl ⟨rfl,rfl⟩) w lo hi)
    rintro μ hμ ⟨⟨⟨q,e,f⟩,v⟩,a⟩
    obtain ⟨d,b⟩ := cutter μ hμ q
    exact ⟨⟨e.ge,f.trans e.ge⟩,⟨a,v⟩,(d.trans b).le,b.le⟩
  apply compareTwo 2 (x.1,t) z
  · apply relax (afterChoice (g:=2) (u:=1) (.inr ⟨rfl,rfl⟩) w lo hi)
    rintro μ hμ ⟨⟨⟨q,e,f⟩,v⟩,a⟩
    obtain ⟨d,b⟩ := cutter μ hμ q
    exact ⟨⟨v.trans a,a⟩,⟨e.le,f⟩,(d.trans b).le,b.le⟩
  apply relax (afterChoice (g:=1) (u:=2) (.inl ⟨rfl,rfl⟩) w.back lo hi)
  rintro μ hμ ⟨⟨⟨q,e,f⟩,v⟩,a⟩
  obtain ⟨d,b⟩ := cutter μ hμ q
  exact ⟨⟨f.trans e.ge,e.ge⟩,⟨a,v⟩,d.le,b.ge⟩

lemma three : Win (fun _ : Profile 3 => True) 20 := by
  refine thirds 0 (0,1) zero_le_one le_rfl ?_
  intro a b c h
  refine orderThree 0 1 h.fits ?_
  intro x y z w
  apply ask 1 y
  intro v
  refine mark 1 w.fx.1 w.fx.2 v ?_ ?_
  · rintro μ _ ⟨⟨_,_,q,_⟩,rfl⟩
    exact ⟨measureReal_nonneg,q⟩
  intro t lo hi
  apply relax (afterTrim w lo hi)
  rintro μ _ ⟨⟨⟨_,q,_,f⟩,rfl⟩,e⟩
  exact ⟨q,e,f⟩
end TwoIntervals

theorem bounded_envy_free_two_intervals_three : has_bounded_envy_free_interval_protocol 3 2 := by
  obtain ⟨p,h,b⟩ := TwoIntervals.three
  exact ⟨20,p,h,fun μ hμ => b μ hμ trivial⟩
