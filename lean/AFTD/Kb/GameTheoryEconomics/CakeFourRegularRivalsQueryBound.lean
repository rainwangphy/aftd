import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeFourRegularFieldAllocation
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
# cake_four_regular_rivals_query_bound

Topic: fair_division   Node: 68f3dd80d1b0

Provenance: original. Related work: OP-4191, IN-2741, session 10 (December 26). A case of cake_four_one_pair_query_bound. See state/campaigns/bounded_envy_free_two_intervals/session10b.md.

For all natural numbers M and m with m>0 there are a natural number T and one deterministic four-agent cake protocol p, using at most T queries on every path, with the following property. Let mu be any cake profile of four atomless probability measures on [0,1], agents numbered from 0, such that agents 2 and 3 have the same measure, denoted nu. Assume for each agent i in {0,1}:
(1) for all 0<=x<=y<=1, nu[x,y] <= M mu_i[x,y] and mu_i[x,y] <= M nu[x,y];
(2) for all a,b,x,y,u,v with 0<=a, b<=1, m nu[a,b] <= 1, a<=x<=y<=b and a<=u<=v<=b, 1000 M^2 mu_i[x,y] nu[u,v] <= (1000 M^2+1) mu_i[u,v] nu[x,y].
Then every legal run of p on mu ends in a complete envy-free division in which each agent receives at most two intervals. The bound T depends only on M and m.
-/

namespace CakeSmoothQuery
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

/-- agents 2 and 3 agree; the rivals have density ratio at most `M` to them, and it varies by a
factor at most `1+1/(1000M²)` inside every interval worth at most `1/m` to the pair -/
def Class (M m : ℕ) (μ : Profile 4) : Prop := μ 2 = μ 3 ∧ (∀ i : Fin 4, i=0 ∨ i=1 → ∀ x y : ℝ,
    0 ≤ x → x ≤ y → y ≤ 1 →
    (μ 2).real (Set.Icc x y) ≤ M*(μ i).real (Set.Icc x y) ∧
    (μ i).real (Set.Icc x y) ≤ M*(μ 2).real (Set.Icc x y)) ∧
  ∀ i : Fin 4, i=0 ∨ i=1 → ∀ a b x y u v : ℝ, 0 ≤ a → b ≤ 1 → m*(μ 2).real (Set.Icc a b) ≤ 1 →
    a ≤ x → x ≤ y → y ≤ b → a ≤ u → u ≤ v → v ≤ b →
    1000*(M:ℝ)^2*((μ i).real (Set.Icc x y)*(μ 2).real (Set.Icc u v)) ≤
      (1000*(M:ℝ)^2+1)*((μ i).real (Set.Icc u v)*(μ 2).real (Set.Icc x y))

variable {D : ℕ → Profile 4 → Prop} {K : Subfield Hyperreal} {F : Fin 4 → K → K} {M m : ℕ}

lemma twins (bad : ∀ k, ¬ Win (D k) 0) (cap : Captures D K F) (cl : ∀ k μ, D k μ → Class M m μ) : F 3 = F 2 := by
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

/-- a finite list of observed values: the length and the two prices of one interval -/
lemma row (cap : Captures D K F) (i : Fin 4) {x y : K} {a b p q : Seq}
    (ha : H a = x.val) (hb : H b = y.val) (hp : H p = (F i x).val) (hq : H q = (F i y).val)
    (x0 : 0 ≤ x) (xy : x ≤ y) (y1 : y ≤ 1) :
    Knows D (fun k μ => (0 ≤ a k ∧ a k ≤ b k ∧ b k ≤ 1) ∧ (μ i).real (Set.Icc (a k) (b k)) = q k - p k) := by
  have ea : ∀ᶠ k in U, (0:Seq) k ≤ a k := lev.mp (by rw [ha]; exact x0)
  have eb : ∀ᶠ k in U, a k ≤ b k := lev.mp (by rw [ha,hb]; exact xy)
  have ec : ∀ᶠ k in U, b k ≤ (1:Seq) k := lev.mp (by rw [hb]; exact y1)
  have X := cap i x a p ha hp
  have Y := cap i y b q hb hq
  unfold Knows at *
  filter_upwards [X,Y,ea,eb,ec] with k X Y ea eb ec
  intro μ hm hp'
  change (0:ℝ) ≤ a k at ea
  change b k ≤ (1:ℝ) at ec
  refine ⟨⟨ea,eb,ec⟩,?_⟩
  have u := splitval hm i ea eb
  rw [←X μ hm hp',←Y μ hm hp']
  simp only [val] at u ⊢
  linarith

def g : Seq →+* Hyperreal := Germ.coeRingHom U
lemma g_eq (f : Seq) : g f = H f := rfl
lemma num (m : ℕ) : g ((m : ℕ) : Seq) = (m : Hyperreal) := map_natCast _ _

lemma rough (bad : ∀ k, ¬ Win (D k) 0) (cap : Captures D K F) (cl : ∀ k μ, D k μ → Class M m μ)
    (i : Fin 4) (hi : i=0 ∨ i=1) (x y : K) (x0 : 0 ≤ x) (xy : x ≤ y) (y1 : y ≤ 1) :
    F 2 y - F 2 x ≤ M*(F i y - F i x) ∧ F i y - F i x ≤ M*(F 2 y - F 2 x) := by
  obtain ⟨a,ha⟩ := rep x
  obtain ⟨b,hb⟩ := rep y
  obtain ⟨p,hp⟩ := rep (F i x)
  obtain ⟨q,hq⟩ := rep (F i y)
  obtain ⟨r,hr⟩ := rep (F 2 x)
  obtain ⟨s,hs⟩ := rep (F 2 y)
  have main : ∀ᶠ k in U, s k - r k ≤ M*(q k - p k) ∧ q k - p k ≤ M*(s k - r k) := by
    apply pure bad
    have X := row cap i ha hb hp hq x0 xy y1
    have Y := row cap 2 ha hb hr hs x0 xy y1
    unfold Knows at *
    filter_upwards [X,Y] with k X Y
    intro μ hm hp'
    have h := (cl k μ hp').2.1 i hi (a k) (b k) (X μ hm hp').1.1 (X μ hm hp').1.2.1 (X μ hm hp').1.2.2
    rwa [(X μ hm hp').2,(Y μ hm hp').2] at h
  have l₁ : H (s-r) ≤ H (((M:ℕ):Seq)*(q-p)) := lev.mpr (main.mono fun k h => h.1)
  have l₂ : H (q-p) ≤ H (((M:ℕ):Seq)*(s-r)) := lev.mpr (main.mono fun k h => h.2)
  simp only [←g_eq,map_mul,map_sub,num] at l₁ l₂
  simp only [g_eq,hp,hq,hr,hs] at l₁ l₂
  exact ⟨l₁,l₂⟩

lemma close (bad : ∀ k, ¬ Win (D k) 0) (cap : Captures D K F) (cl : ∀ k μ, D k μ → Class M m μ)
    (i : Fin 4) (hi : i=0 ∨ i=1) (a b x y u v : K) (a0 : 0 ≤ a) (b1 : b ≤ 1)
    (sm : m*(F 2 b - F 2 a) ≤ 1)
    (ax : a ≤ x) (xy : x ≤ y) (yb : y ≤ b) (au : a ≤ u) (uv : u ≤ v) (vb : v ≤ b) :
    1000*(M:K)^2*((F i y - F i x)*(F 2 v - F 2 u)) ≤
      (1000*(M:K)^2+1)*((F i v - F i u)*(F 2 y - F 2 x)) := by
  obtain ⟨a',ha⟩ := rep a
  obtain ⟨b',hb⟩ := rep b
  obtain ⟨x',hx⟩ := rep x
  obtain ⟨y',hy⟩ := rep y
  obtain ⟨u',hu⟩ := rep u
  obtain ⟨v',hv⟩ := rep v
  obtain ⟨ga,hga⟩ := rep (F 2 a)
  obtain ⟨gb,hgb⟩ := rep (F 2 b)
  obtain ⟨gx,hgx⟩ := rep (F 2 x)
  obtain ⟨gy,hgy⟩ := rep (F 2 y)
  obtain ⟨gu,hgu⟩ := rep (F 2 u)
  obtain ⟨gv,hgv⟩ := rep (F 2 v)
  obtain ⟨fx,hfx⟩ := rep (F i x)
  obtain ⟨fy,hfy⟩ := rep (F i y)
  obtain ⟨fu,hfu⟩ := rep (F i u)
  obtain ⟨fv,hfv⟩ := rep (F i v)
  have x0 := a0.trans ax
  have u0 := a0.trans au
  have y1 := yb.trans b1
  have v1 := vb.trans b1
  have ab := (ax.trans xy).trans yb
  have small : ∀ᶠ k in U, (((m:ℕ):Seq)*(gb-ga)) k ≤ (1:Seq) k := by
    apply lev.mp
    simp only [←g_eq,map_mul,map_sub,num,map_one]
    simp only [g_eq,hga,hgb]
    exact sm
  have e₁ : ∀ᶠ k in U, a' k ≤ x' k := lev.mp (by rw [ha,hx]; exact ax)
  have e₂ : ∀ᶠ k in U, y' k ≤ b' k := lev.mp (by rw [hb,hy]; exact yb)
  have e₃ : ∀ᶠ k in U, a' k ≤ u' k := lev.mp (by rw [ha,hu]; exact au)
  have e₄ : ∀ᶠ k in U, v' k ≤ b' k := lev.mp (by rw [hb,hv]; exact vb)
  have main : ∀ᶠ k in U, 1000*(M:ℝ)^2*((fy k - fx k)*(gv k - gu k)) ≤
      (1000*(M:ℝ)^2+1)*((fv k - fu k)*(gy k - gx k)) := by
    apply pure bad
    have A := row cap 2 ha hb hga hgb a0 ab b1
    have X := row cap 2 hx hy hgx hgy x0 xy y1
    have V := row cap 2 hu hv hgu hgv u0 uv v1
    have X' := row cap i hx hy hfx hfy x0 xy y1
    have V' := row cap i hu hv hfu hfv u0 uv v1
    unfold Knows at *
    filter_upwards [A,X,V,X',V',small,e₁,e₂,e₃,e₄] with k A X V X' V' sm e₁ e₂ e₃ e₄
    intro μ hm hp
    have A := A μ hm hp
    have X := X μ hm hp
    have V := V μ hm hp
    have X' := X' μ hm hp
    have V' := V' μ hm hp
    have h := (cl k μ hp).2.2 i hi (a' k) (b' k) (x' k) (y' k) (u' k) (v' k) A.1.1 A.1.2.2
      (by rw [A.2]; exact sm) e₁ X.1.2.1 e₂ e₃ V.1.2.1 e₄
    rwa [X.2,V.2,X'.2,V'.2] at h
  have l : H (((1000:ℕ):Seq)*((M:ℕ):Seq)^2*((fy-fx)*(gv-gu))) ≤
      H ((((1000:ℕ):Seq)*((M:ℕ):Seq)^2+1)*((fv-fu)*(gy-gx))) := lev.mpr main
  simp only [←g_eq,map_mul,map_sub,map_add,map_pow,num,map_one] at l
  simp only [g_eq,hgx,hgy,hgu,hgv,hfx,hfy,hfu,hfv] at l
  have l' : ((1000:ℕ):K)*(M:K)^2*((F i y - F i x)*(F 2 v - F 2 u)) ≤
      (((1000:ℕ):K)*(M:K)^2+1)*((F i v - F i u)*(F 2 y - F 2 x)) := l
  simpa using l'

/-- pass to the coordinate of the pair and extend the rivals by the identity -/
lemma straighten {L : Type} [Field L] [LinearOrder L] [IsStrictOrderedRing L] (G : Fin 4 → L → L)
    (basic : ∀ i, Monotone (G i) ∧ G i 0 = 0 ∧ G i 1 = 1)
    (onto : ∀ i (x : L), 0 ≤ x → x ≤ 1 → ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ G i y = x)
    (same : G 3 = G 2)
    {M m : ℕ} (hm : 0 < m)
    (close : ∀ i, i=0 ∨ i=1 → ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 →
      G 2 y - G 2 x ≤ M*(G i y - G i x) ∧ G i y - G i x ≤ M*(G 2 y - G 2 x))
    (even : ∀ i, i=0 ∨ i=1 → ∀ a b x y u v, 0 ≤ a → b ≤ 1 → m*(G 2 b - G 2 a) ≤ 1 →
      a ≤ x → x ≤ y → y ≤ b → a ≤ u → u ≤ v → v ≤ b →
      1000*(M:L)^2*((G i y - G i x)*(G 2 v - G 2 u)) ≤ (1000*(M:L)^2+1)*((G i v - G i u)*(G 2 y - G 2 x))) :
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
      y-x ≤ M*(G i (s y) - G i (s x)) ∧ G i (s y) - G i (s x) ≤ M*(y-x) := by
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
    · have := (flat i hi x y a.1 xy.le b.2).1
      by_contra h
      have := mul_nonneg (Nat.cast_nonneg (α := L) M) (sub_nonneg.mpr (not_lt.mp h))
      linarith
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
        rw [a.2.2,sub_self,mul_zero] at c
        rw [←e]; linarith [c.2,(basic i).1 l]
      have c := close i hi (s (G 2 y)) y a.1 l y1
      rw [a.2.2,sub_self,mul_zero] at c
      rw [←e]; linarith [c.2,(basic i).1 l]
    exact ⟨x,by simp only [g]; rw [if_neg h]⟩
  let B : L ≃o L := StrictMono.orderIsoOfSurjective (g 0) (strict 0 (.inl rfl)) (surj 0 (.inl rfl))
  let C : L ≃o L := StrictMono.orderIsoOfSurjective (g 1) (strict 1 (.inr rfl)) (surj 1 (.inr rfl))
  have hB (x : L) : B x = g 0 x := rfl
  have hC (x : L) : C x = g 1 x := rfl
  have gi (i : Fin 4) {x : L} (x0 : 0 ≤ x) (x1 : x ≤ 1) : g i x = G i (s x) := if_pos ⟨x0,x1⟩
  have fl (i : Fin 4) (hi : i=0 ∨ i=1) (x y : L) (x0 : 0 ≤ x) (xy : x ≤ y) (y1 : y ≤ 1) :
      y-x ≤ M*(g i y - g i x) ∧ g i y - g i x ≤ M*(y-x) := by
    rw [gi i (x0.trans xy) y1,gi i x0 (xy.trans y1)]; exact flat i hi x y x0 xy y1
  have m0 : (0:L) < m := by exact_mod_cast hm
  have ev (i : Fin 4) (hi : i=0 ∨ i=1) (a x y u v : L) (a0 : 0 ≤ a) (ax : a ≤ x) (xy : x ≤ y)
      (yb : y ≤ a+1/m) (y1 : y ≤ 1) (au : a ≤ u) (uv : u ≤ v) (vb : v ≤ a+1/m) (v1 : v ≤ 1) :
      1000*(M:L)^2*((g i y - g i x)*(v-u)) ≤ (1000*(M:L)^2+1)*((g i v - g i u)*(y-x)) := by
    have x0 := a0.trans ax
    have u0 := a0.trans au
    have p : 0 ≤ 1/(m:L) := by positivity
    obtain ⟨b,hb⟩ : ∃ b, b = min (a+1/m) 1 := ⟨_,rfl⟩
    have b1 : b ≤ 1 := by rw [hb]; exact min_le_right _ _
    have ba : b ≤ a+1/m := by rw [hb]; exact min_le_left _ _
    have yb' : y ≤ b := by rw [hb]; exact le_min yb y1
    have vb' : v ≤ b := by rw [hb]; exact le_min vb v1
    have ab : a ≤ b := (ax.trans xy).trans yb'
    have sm : (m:L)*(b-a) ≤ 1 := by
      calc (m:L)*(b-a) ≤ m*(1/m) := mul_le_mul_of_nonneg_left (by linarith) m0.le
        _ = 1 := by field_simp
    have A := hs a a0 (ab.trans b1)
    have Bb := hs b (a0.trans ab) b1
    have X := hs x x0 (xy.trans y1)
    have Y := hs y (x0.trans xy) y1
    have U' := hs u u0 (uv.trans v1)
    have V := hs v (u0.trans uv) v1
    have h := even i hi (s a) (s b) (s x) (s y) (s u) (s v) A.1 Bb.2.1
      (by rw [A.2.2,Bb.2.2]; exact sm)
      (smono _ _ a0 ax (xy.trans y1)) (smono _ _ x0 xy y1) (smono _ _ (x0.trans xy) yb' b1)
      (smono _ _ a0 au (uv.trans v1)) (smono _ _ u0 uv v1) (smono _ _ (u0.trans uv) vb' b1)
    rw [X.2.2,Y.2.2,U'.2.2,V.2.2] at h
    rwa [gi i (x0.trans xy) y1,gi i x0 (xy.trans y1),gi i (u0.trans uv) v1,gi i u0 (uv.trans v1)]
  have fx (i : Fin 4) : g i 0 = 0 ∧ g i 1 = 1 :=
    ⟨(gi i le_rfl zero_le_one).trans (g0 i),(gi i zero_le_one le_rfl).trans (g1 i)⟩
  obtain ⟨m,t,o,t0,t1,inc,cnt,ef⟩ := cake_four_regular_field_allocation L B C M m hm
    (by rintro E (rfl|rfl); exacts [fx 0,fx 1])
    (by rintro E (rfl|rfl) x y; exacts [fl 0 (.inl rfl) x y,fl 1 (.inr rfl) x y])
    (by rintro E (rfl|rfl) a x y u v; exacts [ev 0 (.inl rfl) a x y u v,ev 1 (.inr rfl) a x y u v])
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

lemma bound (M : ℕ) {m : ℕ} (hm : 0 < m) : ∃ T, Win (Class M m) T := by
  by_contra fail
  rw [not_exists] at fail
  obtain ⟨D,v,bad,cl,ops⟩ := historyIn (n:=4) (by decide) (Class M m) fail
  obtain ⟨K,eq⟩ := make_field v bad ops
  obtain ⟨F,cap⟩ := make_cdf eq ops
  obtain ⟨m,t,o,h0,h1,inc,cnt,ef⟩ := straighten F (good bad cap)
    (onto bad cap eq ops) (twins bad cap cl) hm (rough bad cap cl) (close bad cap cl)
  exact transfer bad cap m t o h0 h1 inc cnt ef
end
end CakeSmoothQuery

theorem cake_four_regular_rivals_query_bound (M m : ℕ) (hm : 0 < m) :
    ∃ (T : ℕ) (p : RwCakeProtocol 4), rw_cake_queries_le T p ∧
      ∀ μ : Fin 4 → MeasureTheory.Measure ℝ, is_cake_profile μ → μ 2 = μ 3 →
        (∀ i, i = 0 ∨ i = 1 → ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
          (μ 2).real (Set.Icc x y) ≤ M * (μ i).real (Set.Icc x y) ∧
          (μ i).real (Set.Icc x y) ≤ M * (μ 2).real (Set.Icc x y)) →
        (∀ i, i = 0 ∨ i = 1 → ∀ a b x y u v : ℝ, 0 ≤ a → b ≤ 1 →
          m * (μ 2).real (Set.Icc a b) ≤ 1 →
          a ≤ x → x ≤ y → y ≤ b → a ≤ u → u ≤ v → v ≤ b →
          1000 * (M:ℝ)^2 * ((μ i).real (Set.Icc x y) * (μ 2).real (Set.Icc u v)) ≤
            (1000 * (M:ℝ)^2 + 1) * ((μ i).real (Set.Icc u v) * (μ 2).real (Set.Icc x y))) →
        rw_cake_envy_free_intervals 2 μ p := by
  obtain ⟨T,p,hp,h⟩ := CakeSmoothQuery.bound M hm
  exact ⟨T,p,hp,fun μ hm e r c => h μ hm ⟨e,r,c⟩⟩
