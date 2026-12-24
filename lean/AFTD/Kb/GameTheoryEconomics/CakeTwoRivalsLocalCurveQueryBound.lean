import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsOneGapQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsInteriorQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsFavoriteGapQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsInitialGapQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeTwoStockMarginQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsQueryBound
import AFTD.Kb.GameTheoryEconomics.BoundedEnvyFreeTwoIntervalsThree
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.RwCakeEnvyFreeIntervals
import AFTD.Kb.GameTheoryEconomics.CakePieceValue
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.M

/-!
# cake_two_rivals_local_curve_query_bound

Topic: fair_division   Node: 95dbeb60adbc

Provenance: original. Related work: OP-4191, session 8, IN-2708. Public goal at https://www.cs.toronto.edu/~nisarg/publication.html. Compare polynomial valuations at https://www.sciencedirect.com/science/article/pii/S0020019014001422, the piecewise linear bounded protocol at https://www.cs.umd.edu/~gasarch/TOPICS/cake/envyfreebounded.pdf and secretive division at https://arxiv.org/abs/1811.10859. Uses cake_two_rivals_one_gap_query_bound. Experiment 77170 tests the local linear case on the contested slot.

Let n,m,d be positive natural numbers, a any index in Fin (n+2) and G a set of real functions on the real line. Suppose for any f,g in G and positive real w that agreement at jw/d for j=1,...,d implies agreement at every real point in [0,w]. Write r=2(n+2)m and u=6(n+2)r. Let L=max(0+(n+2)+(n+2)+(n+1)+2r, n+10+4(4u+1)+6((4u)(2n))). There exists a deterministic protocol with at most max(L,4(n+2)+m((n+1)+(n+1)+1+n+1+d+(d−1)+1)+(m−1))+3(n+2) queries on every path. On every legal run it gives a complete envy-free division into at most two intervals per agent for every cake profile μ of n+2 atomless probability measures on the unit interval under the following hypotheses. Every index j.succ.succ with j in Fin n has measure μ a. There is a finite set E of fewer than m reals such that for every closed subinterval [l,r] of [0,1] whose interior misses E, some continuous g in G satisfies g(0)=0 and μ 0([l,x])=g(μ a([l,x])) for all x in [l,r]. The exceptional points are unknown to the protocol. There is no additional condition on row 1.
-/

namespace CakeProbe
open TwoIntervals CakeOrbit CakeRivals CakeInitial
open Finset hiding val box
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 3000
variable {n k m d : ℕ} {P : M n → Prop} {a b c : A n}
  {μ : M n} {p : Row (n+2)} {l r u v : ℝ} {q : Row (n+1)}
def winEq (n : ℕ) (g : ℝ → ℝ) (h : ℝ) (j : Fin (n+1)) :=
  g h + (g ((j.val+1:ℕ)*(h/(n+1:ℕ))) - g ((j.val:ℝ)*(h/(n+1:ℕ))))

lemma balance (n : ℕ) (g : ℝ → ℝ) (cont : Continuous g) (z : g 0=0)
    {w D : ℝ} (nw : 0 ≤ w) (nd : 0 < D) (hiD : D ≤ g w) :
    ∃ h, 0 ≤ h ∧ h ≤ w ∧ (∀ j, winEq n g h j ≤ D) ∧ ∃ j, winEq n g h j = D := by
  let T : Finset (Fin (n+1)) := univ
  have ne : T.Nonempty := ⟨0,mem_univ _⟩
  let f (j : Fin (n+1)) (s : ℝ) := winEq n g s j
  let F (s) := T.sup' ne (fun j => f j s)
  have fc : Continuous F := by
    apply Continuous.finset_sup'_apply (f:=f) ne
    intro j _
    unfold f winEq
    fun_prop
  have lo : F 0 ≤ D := by
    apply Finset.sup'_le
    intro j _
    simpa [f,winEq,z] using nd.le
  have top : D ≤ F w := by
    by_contra! low
    have drop (i : ℕ) (hi : i ≤ n+1) : g ((i:ℝ)*(w/(n+1:ℕ))) ≤ 0 := by
      induction i with
      | zero => simp [z]
      | succ i ih =>
        have E := (Finset.le_sup' (fun j => f j w) (show (⟨i,hi⟩:Fin (n+1)) ∈ T from mem_univ _)).trans_lt low
        change g w + (g ((i+1:ℕ)*(w/(n+1:ℕ))) - g ((i:ℝ)*(w/(n+1:ℕ)))) < D at E
        linarith only [hiD,E,ih (by omega)]
    have q := drop (n+1) le_rfl
    rw [mul_div_cancel₀ _ (by positivity : (0:ℝ)<(n+1:ℕ)).ne'] at q
    linarith only [q,hiD,nd]
  obtain ⟨h,hg,fh⟩ := intermediate_value_Icc nw fc.continuousOn (show D ∈ Set.Icc (F 0) (F w) from ⟨lo,top⟩)
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' ne (fun j => f j h)
  refine ⟨h,hg.1,hg.2,fun i => ?_,j,Eq.trans hj.symm fh⟩
  exact (Finset.le_sup' (fun j => f j h) (show i ∈ T from mem_univ _)).trans_eq fh

def Readable (G : Set (ℝ → ℝ)) (d : ℕ) :=
  ∀ (f : ℝ → ℝ), f ∈ G → ∀ g ∈ G, ∀ w : ℝ, 0 < w →
    (∀ j : Fin d, f ((j.val+1:ℕ)*(w/d)) = g ((j.val+1:ℕ)*(w/d))) →
      ∀ s, 0 ≤ s → s ≤ w → f s = g s
def Match (G : Set (ℝ → ℝ)) (μ : M n) (a b : A n) (L R : ℝ) :=
  ∃ g ∈ G, Continuous g ∧ g 0 = 0 ∧
    ∀ x, L ≤ x → x ≤ R → TwoIntervals.val μ b (L,x) = g (TwoIntervals.val μ a (L,x))

lemma preGrid {t : ℕ → ℝ} {w : ℝ} (e : Line (l,r) d t)
    (h : is_cake_profile μ) (a : A n) (eq : ∀ j : Fin d, TwoIntervals.val μ a (cell t j) = w)
    (i : ℕ) (hi : i ≤ d) : TwoIntervals.val μ a (l,t i) = i*w := by
  have z : t 0=l := e.1
  induction i with
  | zero =>
    rw [z,Nat.cast_zero,zero_mul]
    exact CakeOrbit.zero h a (l,l)
  | succ i ih =>
    have le : l ≤ t i := z.symm.trans_le (e.bounds (Nat.zero_le _) (by omega))
    rw [←splitval h a le (e.2.2 _ hi),ih (by omega)]
    have y : TwoIntervals.val μ a (t i,t (i+1)) = w := eq ⟨i,hi⟩
    rw [y,Nat.cast_add_one,add_mul,one_mul]

lemma testCell (a b : A n) (G : Set (ℝ → ℝ)) (hd : 0 < d) (learn : Readable G d)
    (lr : l ≤ r) (r1 : r ≤ 1) {D : ℝ} (nd : 0 < D)
    (big : ∀ μ, is_cake_profile μ → P μ → D ≤ TwoIntervals.val μ b (l,r))
    (fallback : Win (fun μ => P μ ∧ ¬ Match G μ a b l r) k)
    (step : ∀ v, l ≤ v → v ≤ r → ∀ t, Line (l,v) (n+1) t →
      Win (fun μ => P μ ∧
        (∀ i j : Fin (n+1), TwoIntervals.val μ a (cell t i) = TwoIntervals.val μ a (cell t j)) ∧
        (∀ j : Fin (n+1), TwoIntervals.val μ b (l,v)+TwoIntervals.val μ b (cell t j) ≤ D) ∧
        ∃ j : Fin (n+1), TwoIntervals.val μ b (l,v)+TwoIntervals.val μ b (cell t j) = D) k) :
    Win P (k+(n+1)+1+n+1+d+(d-1)+1) := by
  apply ask a (l,r)
  intro w
  by_cases wp : 0 < w
  · apply gridAux d hd a (l,r) lr r1 (w/d) (by positivity)
    · intro μ h g
      rw [g.2,mul_div_cancel₀ _ (by positivity : (0:ℝ)<d).ne']
    intro s e
    rw [show k+(n+1)+1+n+1+d=k+(n+1)+1+n+1+(univ : Finset (Fin d)).card by simp]
    apply collect _ (fun _ => b) (fun j : Fin d => (l,s (j.val+1)))
    intro Y
    let Q (μ : M n) := ((P μ ∧ TwoIntervals.val μ a (l,r)=w) ∧
        ∀ j : Fin d, TwoIntervals.val μ a (cell s j) = w/d) ∧
        ∀ j : Fin d, j ∈ univ → TwoIntervals.val μ b (l,s (j.val+1)) = Y j
    change Win Q _
    by_cases possible : ∃ μ, is_cake_profile μ ∧ Q μ ∧ Match G μ a b l r
    · obtain ⟨μ',h',q',g,hg,gc,gz,match'⟩ := possible
      have sim (μ) (h : is_cake_profile μ) (p : Q μ) (matchg : Match G μ a b l r) :
          ∀ x, l ≤ x → x ≤ r → TwoIntervals.val μ b (l,x) = g (TwoIntervals.val μ a (l,x)) := by
        obtain ⟨f,hf,_,_,matchf⟩ := matchg
        have eq (j : Fin d) : f ((j.val+1:ℕ)*(w/d)) = g ((j.val+1:ℕ)*(w/d)) := by
          have ll : l ≤ s (j.val+1) := e.1.symm.trans_le (e.bounds (Nat.zero_le _) j.isLt)
          have rr : s (j.val+1) ≤ r := (e.bounds j.isLt le_rfl).trans_eq e.2.1
          rw [←preGrid e h a p.1.2 _ j.isLt,←matchf _ ll rr,preGrid e h a p.1.2 _ j.isLt,
            ←preGrid e h' a q'.1.2 _ j.isLt,←match' _ ll rr,p.2 _ (mem_univ _),q'.2 _ (mem_univ _)]
        intro x lx xr
        rw [matchf _ lx xr,learn f hf g hg w wp eq _ (nn μ a _)
          ((inside h a (u:=(l,r)) (p:=(l,x)) le_rfl xr).trans_eq p.1.1.2)]
      have hi : D ≤ g w := by
        have e := big μ' h' q'.1.1.1
        rwa [match' _ lr le_rfl,q'.1.1.2] at e
      obtain ⟨x,x0,xw,ok,j₀,jok⟩ := balance n g gc gz wp.le nd hi
      apply mark a lr r1 x
      · intro μ h p; rw [p.1.1.2]; exact ⟨x0,xw⟩
      intro v lv vr
      apply gridAux (n+1) (by omega) a (l,v) lv (vr.trans r1) (x/(n+1:ℕ)) (by positivity)
      · intro μ h g; rw [g.2,mul_div_cancel₀ _ (by positivity : (0:ℝ)<(n+1:ℕ)).ne']
      intro t et
      apply ask b (l,v)
      intro z
      rw [show k+(n+1)=k+(univ : Finset (Fin (n+1))).card by simp]
      apply collect _ (fun _ => b) (cell t : Row (n+1))
      intro W
      by_cases yes : (∀ j, z+W j ≤ D) ∧ ∃ j, z+W j = D
      · apply relax (step v lv vr t et)
        rintro μ h ⟨⟨⟨⟨p,_⟩,ties⟩,zz⟩,ww⟩
        refine ⟨p.1.1.1,fun i j => (ties i).trans (ties j).symm,?_,?_⟩
        · intro j; rw [zz,ww j (mem_univ _)]; exact yes.1 j
        obtain ⟨j,jj⟩ := yes.2
        exact ⟨j,by rw [zz,ww j (mem_univ _)]; exact jj⟩
      apply relax fallback
      rintro μ h ⟨⟨⟨⟨p,vx⟩,ties⟩,zz⟩,ww⟩
      refine ⟨p.1.1.1,fun mat => yes ?_⟩
      have sm := sim μ h p mat
      have vz : z = g x := by rw [←zz,sm v lv vr,vx]
      have pr (i) (hi : i≤n+1) : TwoIntervals.val μ b (l,t i) = g (i*(x/(n+1:ℕ))) := by
        have l' : l ≤ t i := et.1.symm.trans_le (et.bounds (Nat.zero_le _) hi)
        have r' : t i ≤ v := (et.bounds hi le_rfl).trans_eq et.2.1
        rw [sm _ l' (r'.trans vr),preGrid et h a ties _ hi]
      have all (j : Fin (n+1)) : z+W j=winEq n g x j := by
        have l' : l ≤ t j := et.1.symm.trans_le (et.bounds (Nat.zero_le _) j.isLt.le)
        have s' := splitval h b l' (et.2.2 j j.isLt)
        unfold winEq
        rw [vz,←pr _ j.isLt,←pr _ j.isLt.le,←ww j (mem_univ _)]
        unfold cell
        linarith only [s']
      exact ⟨fun j => (all j).trans_le (ok j),j₀,(all j₀).trans jok⟩
    apply longer (show k ≤ k+(n+1)+1+n+1 by omega)
    apply relax fallback
    exact fun μ h p => ⟨p.1.1.1,fun m => possible ⟨μ,h,p,m⟩⟩
  apply longer (show k ≤ k+(n+1)+1+n+1+d+(d-1) by omega)
  apply relax fallback
  rintro μ h ⟨g,e⟩
  refine ⟨g,?_⟩
  rintro ⟨f,hf,fc,fz,eq⟩
  have z := nn μ a (l,r)
  have ne := big μ h g
  have zero : TwoIntervals.val μ a (l,r) = 0 := by linarith
  rw [eq _ lr le_rfl,zero,fz] at ne
  exact (lt_irrefl 0) (lt_of_lt_of_le (by assumption : 0 < D) ne)

lemma award (a : A n) (bc : b≠c) (base : Legal (0,1) p)
    (lu : (p 0).1 ≤ u) (uv : u ≤ v) (vr : v ≤ (p 0).2)
    (good : Legal (u,v) q)
    (data : ∀ μ, is_cake_profile μ → P μ →
      (∀ i, ordinary b c i → μ i = μ a) ∧
      (∀ i j, TwoIntervals.val μ a (p i) = TwoIntervals.val μ a (p j)) ∧
      (∀ i j, TwoIntervals.val μ a (q i) = TwoIntervals.val μ a (q j)) ∧
      (∀ j, TwoIntervals.val μ b (p j.succ) + TwoIntervals.val μ b (q j) ≤ TwoIntervals.val μ b (p 0) - TwoIntervals.val μ b (u,v)) ∧
      ∃ j, TwoIntervals.val μ b (p j.succ) + TwoIntervals.val μ b (q j) = TwoIntervals.val μ b (p 0) - TwoIntervals.val μ b (u,v)) :
    Win P (4*(n+2)) := by
  let f := CakeHole.mains p u
  let g := CakeHole.gifts p v q
  rw [show 4*(n+2) = 0+(n+2)+(n+2)+(n+2)+(n+2) by omega]
  apply rowAsk b f
  intro B
  apply rowAsk b g
  intro B'
  apply rowAsk c f
  intro C
  apply rowAsk c g
  intro C'
  obtain ⟨x,_,best⟩ := univ.exists_max_image (fun i => C i+C' i) ⟨0,mem_univ _⟩
  by_cases poss : ∃ y : Fin (n+1), B y.succ+B' y.succ = B 0+B' 0
  · obtain ⟨y,hy⟩ := poss
    let z : A n := if x=0 then y.succ else 0
    have neq : x≠z := by
      unfold z
      split
      · rename_i hx; rw [hx]; exact (Fin.succ_ne_zero y).symm
      assumption
    obtain ⟨π,cx,bz⟩ := pairPerm bc.symm neq
    apply closeTwo f g (CakeHole.lay base lu vr good) π
    rintro μ h ⟨⟨⟨⟨r,rB⟩,rB'⟩,rC⟩,rC'⟩ i j
    obtain ⟨same,tie,gifts,le,_⟩ := data μ h r
    by_cases ic : i=c
    · subst i
      simp only [score,cx,rC,rC']
      exact best _ (mem_univ _)
    by_cases ib : i=b
    · subst i
      have hit : score μ f g b z = score μ f g b 0 := by
        simp only [score,rB,rB',z]
        split
        · exact hy
        rfl
      rw [bz,hit]
      cases j using Fin.cases with
      | zero => exact le_rfl
      | succ j =>
        unfold f g
        rw [CakeHole.gain,CakeHole.diff h b lu uv vr]
        exact le j
    have pi : π i ≠ 0 := by
      by_cases hx : x=0
      · rw [←hx,←cx]; exact π.injective.ne ic
      have zz : π b = 0 := bz.trans (if_neg hx)
      rw [←zz]; exact π.injective.ne ib
    obtain ⟨y',hy'⟩ := Fin.exists_succ_eq_of_ne_zero pi
    unfold f g
    rw [←hy',CakeHole.gain]
    have ia : ∀ p, TwoIntervals.val μ i p = TwoIntervals.val μ a p := by
      intro p; unfold TwoIntervals.val; rw [same i ⟨ib,ic⟩]
    cases j using Fin.cases with
    | zero =>
      rw [CakeHole.diff h i lu uv vr,ia,ia,ia,ia,tie 0 y'.succ]
      exact (sub_le_self _ (nn μ a _)).trans (le_add_of_nonneg_right (nn μ a _))
    | succ j =>
      rw [CakeHole.gain,ia,ia,ia,ia,tie j.succ y'.succ,gifts j y']
  apply empty _ a
  rintro μ h ⟨⟨⟨⟨r,rB⟩,rB'⟩,_⟩,_⟩
  obtain ⟨j,hj⟩ := (data μ h r).2.2.2.2
  apply poss
  refine ⟨j,?_⟩
  rw [←rB,←rB',←rB,←rB']
  change score μ (CakeHole.mains p u) (CakeHole.gifts p v q) b j.succ =
    score μ (CakeHole.mains p u) (CakeHole.gifts p v q) b 0
  rw [CakeHole.gain,CakeHole.diff h b lu uv vr,hj]

def tryCost (n d : ℕ) := (n+1)+(n+1)+1+n+1+d+(d-1)+1
lemma one (a : A n) (bc : b≠c) (base : Legal (0,1) p)
    (G : Set (ℝ → ℝ)) (hd : 0 < d) (learn : Readable G d)
    (lu : (p 0).1 ≤ l) (lr : l ≤ r) (rp : r ≤ (p 0).2) {D : ℝ} (nd : 0 < D)
    (info : ∀ μ, is_cake_profile μ → P μ →
      (∀ i, ordinary b c i → μ i = μ a) ∧
      (∀ i j, TwoIntervals.val μ a (p i) = TwoIntervals.val μ a (p j)) ∧
      D ≤ TwoIntervals.val μ b (l,r) ∧ D=TwoIntervals.val μ b (p 0)-TwoIntervals.val μ b (p 1) ∧
      ∀ j, j≠0 → TwoIntervals.val μ b (p j) ≤ TwoIntervals.val μ b (p 1))
    (bd : 4*(n+2) ≤ k)
    (fallback : Win (fun μ => P μ ∧ ¬ Match G μ a b l r) k) :
    Win P (k+tryCost n d) := by
  rw [show k+tryCost n d=k+(n+1)+(n+1)+1+n+1+d+(d-1)+1 by unfold tryCost; omega]
  apply testCell a b G hd learn lr (rp.trans (base.2 0).2.2) nd
    (fun μ h g => (info μ h g).2.2.1) (longer (Nat.le_add_right _ _) fallback)
  intro v lv vr t e

  rw [show k+(n+1)=k+(univ : Finset (Fin (n+1))).card by simp]
  apply collect _ (fun _ => b) (cell t : Row (n+1))
  intro W
  obtain ⟨y,_,hy⟩ := univ.exists_max_image W ⟨0,mem_univ _⟩
  let σ := Equiv.swap 0 y
  apply longer bd
  apply award a bc base lu lv (vr.trans rp) (e.legal.perm σ)
  rintro μ h ⟨⟨g,eq,le,j,hj⟩,w⟩
  obtain ⟨same,tie,_,valD,top⟩ := info μ h g
  refine ⟨same,tie,fun i k => eq _ _,?_,0,?_⟩
  · intro i
    simp only [Function.comp_apply]
    linarith only [top _ (Fin.succ_ne_zero i),valD,le (σ i)]
  have wy : TwoIntervals.val μ b (cell t j) ≤ TwoIntervals.val μ b (cell t y) := by
    rw [w j (mem_univ _),w y (mem_univ _)]
    exact hy _ (mem_univ _)
  change TwoIntervals.val μ b (p 1) + TwoIntervals.val μ b (cell t (σ 0)) = _
  rw [show σ 0=y from Equiv.swap_apply_left _ _]
  linarith only [wy,valD,hj,le y]

lemma sweep (a : A n) (bc : b≠c) (base : Legal (0,1) p)
    (G : Set (ℝ → ℝ)) (hd : 0 < d) (learn : Readable G d)
    (s : ℕ → ℝ) (e : Line (p 0) m s) {D : ℝ} (nd : 0 < D)
    (S : Finset (Fin m))
    (info : ∀ μ, is_cake_profile μ → P μ →
      (∀ i, ordinary b c i → μ i = μ a) ∧
      (∀ i j, TwoIntervals.val μ a (p i) = TwoIntervals.val μ a (p j)) ∧
      (∀ j : Fin m, D ≤ TwoIntervals.val μ b (cell s j)) ∧ D=TwoIntervals.val μ b (p 0)-TwoIntervals.val μ b (p 1) ∧
      ∀ j, j≠0 → TwoIntervals.val μ b (p j) ≤ TwoIntervals.val μ b (p 1))
    (hit : ∀ μ, is_cake_profile μ → P μ →
      ∃ j ∈ S, Match G μ a b (s j.val) (s (j.val+1))) :
    Win P (4*(n+2)+S.card*tryCost n d) := by
  induction S using Finset.induction_on generalizing P with
  | empty =>
    apply empty _ a
    intro μ h g
    obtain ⟨j,hj,_⟩ := hit μ h g
    exact notMem_empty _ hj
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi,Nat.succ_mul S.card (tryCost n d),←Nat.add_assoc (4*(n+2)) (S.card*tryCost n d)]
    have le := e.legal.2 i
    apply one a bc base G hd learn (l:=s i.val) (r:=s (i.val+1)) le.1 le.2.1 le.2.2 nd _
      (Nat.le_add_right _ _)
    · apply ih (fun μ h g => info μ h g.1)
      rintro μ h ⟨g,no⟩
      obtain ⟨j,hj,M⟩ := hit μ h g
      rcases mem_insert.mp hj with rfl|js
      · exact (no M).elim
      exact ⟨j,js,M⟩
    intro μ h g
    obtain ⟨f,t,big,eq,top⟩ := info μ h g
    exact ⟨f,t,big i,eq,top⟩

def Piece (G : Set (ℝ → ℝ)) (μ : M n) (a : A n) (m : ℕ) :=
  ∃ E : Finset ℝ, E.card < m ∧
    ∀ l r, 0 ≤ l → l ≤ r → r ≤ 1 → (∀ x ∈ E, x ≤ l ∨ r ≤ x) →
      Match G μ a 0 l r

lemma clean (G : Set (ℝ → ℝ)) {L R : ℝ} {t : ℕ → ℝ} (e : Line (L,R) m t)
    (lo : 0 ≤ L) (hi : R ≤ 1) (piece : Piece G μ a m) :
    ∃ j : Fin m, Match G μ a 0 (t j.val) (t (j.val+1)) := by
  obtain ⟨E,card,ok⟩ := piece
  by_contra! bad
  have pick (j : Fin m) : ∃ x ∈ E, t j.val < x ∧ x < t (j.val+1) := by
    by_contra! no
    have l := e.legal.2 j
    apply bad j
    apply ok _ _ (lo.trans l.1) l.2.1 (l.2.2.trans hi)
    intro x hx
    exact or_iff_not_imp_left.mpr (fun z => no x hx (lt_of_not_ge z))
  choose x mem b using pick
  have order : StrictMono x := by
    intro i j ij
    have le : t (i.val+1) ≤ t j.val := e.bounds ij j.isLt.le
    exact (b i).2.trans_le (le.trans (b j).1.le)
  let y : Fin m → E := fun j => ⟨x j,mem j⟩
  have inj : Function.Injective y := fun i j h => order.injective (congrArg Subtype.val h)
  have w := Fintype.card_le_of_injective y inj
  simp at w
  omega

def budget (n d m : ℕ) :=
  max (CakeHole.cap n (2*((n+2)*m))) (4*(n+2)+m*tryCost n d+(m-1))

lemma run (hn : 0 < n) (hm : 0 < m) (G : Set (ℝ → ℝ)) (hd : 0 < d) (learn : Readable G d)
    (a : A n) {t : ℕ → ℝ} (e : Line (0,1) (n+2) t) (B C : A n → ℝ) :
    Win (fun μ => Table μ a (cell t) B C ∧ Piece G μ a m) (budget n d m) := by
  let p : Row (n+2) := cell t
  let r := 2*((n+2)*m)
  have hr : 0 < r := by unfold r; positivity
  by_cases possible : ∃ μ, is_cake_profile μ ∧ Table μ a p B C
  · obtain ⟨μ,h,_,V,W⟩ := possible
    have whole (i : A n) : TwoIntervals.val μ i (0,1)=1 := by
      simp only [TwoIntervals.val,MeasureTheory.Measure.real,(h i).2.2,ENNReal.toReal_one]
    have mass (i : A n) : ∑ j : A n, TwoIntervals.val μ i (p j) = 1 := (CakeHole.total e h i).trans (whole _)
    have ub (i j : A n) : TwoIntervals.val μ i (p j) ≤ 1 :=
      (e.legal.le h i j).trans_eq (whole i)
    have bmass : ∑ i, B i = 1 := by rw [←funext V]; exact mass 0
    by_cases easy : CakeHole.One B C r
    · apply longer (le_max_left _ _)
      unfold CakeHole.cap
      rcases CakeHole.splitGap hr B C easy bmass
          (by rw [←funext W]; exact mass 1) (by intro j; rw [←V]; exact ub _ _)
          (by intro j; rw [←W]; exact ub _ _) with sep|ratio
      · apply longer (le_max_right _ _)
        exact CakeSwitch.matrix (A₀:=a) hn (by unfold CakeHole.parameter; positivity)
          e.legal B C sep (fun _ _ g => g.1)
      apply longer (le_max_left _ _)
      exact CakeHole.dispatch a e.legal B C ratio (fun _ _ g => g.1)
    unfold CakeHole.One at easy
    push Not at easy
    obtain ⟨H,T,⟨j,jh,lt⟩,_⟩ := easy
    obtain ⟨S,sh,top⟩ := topExcept B H j jh
    obtain ⟨π,h0,h1⟩ := pairPerm (show (0:A n) ≠ 1 from Fin.zero_ne_one) sh.symm
    have upper : 1 ≤ ((n:ℝ)+2)*B H := by
      have a : ∑ i, B i ≤ ∑ _i : A n, B H := by
        apply Finset.sum_le_sum
        intro j _
        by_cases q : j=H
        · rw [q]
        exact (T j q).1.le
      simpa [bmass,A] using a
    have mp : 0 < (m:ℝ) := by exact_mod_cast hm
    have np : 0 < (n:ℝ)+2 := by positivity
    have bp : 0 < B H := lt_of_not_ge (fun no => by
      linarith only [upper,mul_nonpos_of_nonneg_of_nonpos np.le no])
    have w : B H - B S ≤ B H/m := by
      have eq : 2*(1/(r:ℝ)) = 1/(((n:ℝ)+2)*m) := by
        unfold r
        push_cast
        field_simp
      rw [eq] at lt
      have f : B H - B S ≤ 1/(((n:ℝ)+2)*m) := by linarith only [lt,top j jh]
      have z := (le_div_iff₀ (by positivity : (0:ℝ)<((n:ℝ)+2)*m)).mp f
      rw [le_div_iff₀ mp]
      apply le_of_mul_le_mul_left _ np
      linarith only [z,upper]
    have R := e.legal.2 H
    apply longer (le_max_right _ _)
    apply gridAux m hm 0 (p H) R.2.1 R.2.2 (B H/m) (by positivity)
    · rintro ν _ ⟨⟨_,v,_⟩,_⟩
      rw [mul_div_cancel₀ _ mp.ne']
      exact v H
    intro s es
    rw [show 4*(n+2)+m*tryCost n d=4*(n+2)+(univ : Finset (Fin m)).card*tryCost n d by simp]
    have line : Line ((p ∘ π) 0) m s := by simpa only [Function.comp_apply,h0] using es
    apply sweep a (show (0:A n) ≠ 1 from Fin.zero_ne_one) (e.legal.perm π) G hd learn s line
      (sub_pos.mpr (T S sh).1) univ
    · rintro ν _ ⟨⟨⟨E,f,_⟩,_⟩,eq⟩
      refine ⟨?_,fun _ _ => E.equal _ _,fun i => w.trans_eq (eq i).symm,?_,?_⟩
      · intro i hi
        obtain ⟨j,rfl⟩ := orig hi
        exact E.same j
      · simp only [Function.comp_apply,h0,h1,f]
      intro i ii
      have ne : π i ≠ H := by rw [←h0]; exact π.injective.ne ii
      simp only [Function.comp_apply,h1,f]
      exact top _ ne
    rintro ν _ ⟨⟨_,piece⟩,_⟩
    obtain ⟨i,mat⟩ := clean G (L:=(p H).1) (R:=(p H).2) es R.1 R.2.2 piece
    exact ⟨i,mem_univ _,mat⟩
  exact empty (fun ν h g => possible ⟨ν,h,g.1⟩) a

lemma start (hn : 0 < n) (hm : 0 < m) (G : Set (ℝ → ℝ)) (hd : 0 < d) (learn : Readable G d)
    (a : A n) :
    Win (fun μ => (∀ j : Fin n, μ j.succ.succ=μ a) ∧ Piece G μ a m)
      (budget n d m+(n+2)+(n+2)+(n+2)) := by
  apply grid (by omega) a (0,1) zero_le_one le_rfl
  intro t e
  apply rowAsk 0 (cell t)
  intro B
  apply rowAsk 1 (cell t)
  intro C
  apply relax (run hn hm G hd learn a e B C)
  rintro μ _ ⟨⟨⟨⟨same,pc⟩,eq⟩,V⟩,W⟩
  exact ⟨⟨⟨same,eq⟩,V,W⟩,pc⟩
end
end CakeProbe

theorem cake_two_rivals_local_curve_query_bound {n m d : ℕ} (hn : 0 < n) (hm : 0 < m) (hd : 0 < d)
    (a : Fin (n+2)) (G : Set (ℝ → ℝ))
    (learn : ∀ f ∈ G, ∀ g ∈ G, ∀ w : ℝ, 0 < w →
      (∀ j : Fin d, f ((j.val+1:ℕ)*(w/d)) = g ((j.val+1:ℕ)*(w/d))) →
        ∀ s, 0 ≤ s → s ≤ w → f s = g s) :
    let r := 2*((n+2)*m)
    let u := 6*((n+2)*r)
    let L := max (0+(n+2)+(n+2)+(n+1)+2*r) (n+10 + 4*(4*u+1) + 6*((4*u)*(2*n)))
    ∃ p : RwCakeProtocol (n+2),
      rw_cake_queries_le (max L (4*(n+2)+m*((n+1)+(n+1)+1+n+1+d+(d-1)+1)+(m-1)) +
        (n+2)+(n+2)+(n+2)) p ∧
      ∀ μ : Fin (n+2) → MeasureTheory.Measure ℝ, is_cake_profile μ →
        ((∀ j : Fin n, μ j.succ.succ = μ a) ∧
          ∃ E : Finset ℝ, E.card < m ∧
            ∀ l r, 0 ≤ l → l ≤ r → r ≤ 1 → (∀ x ∈ E, x ≤ l ∨ r ≤ x) →
              ∃ g ∈ G, Continuous g ∧ g 0 = 0 ∧
                ∀ x, l ≤ x → x ≤ r →
                  (μ 0).real (Set.Icc l x) = g ((μ a).real (Set.Icc l x))) →
          rw_cake_envy_free_intervals 2 μ p := by
  exact CakeProbe.start hn hm G hd learn a
