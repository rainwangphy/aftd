import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsInitialGapQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeTwoStockMarginQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsQueryBound
import AFTD.Kb.GameTheoryEconomics.BoundedEnvyFreeTwoIntervalsThree
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.RwCakeEnvyFreeIntervals
import AFTD.Kb.GameTheoryEconomics.CakePieceValue
import AFTD.Kb.Tcs.M

/-!
# cake_two_rivals_interior_query_bound

Topic: fair_division   Node: 0d9f926817b9

Provenance: original. Related work: OP-4191, session 8, IN-2708. The public goal is at https://www.cs.toronto.edu/~nisarg/publication.html. The trimming protocol in https://arxiv.org/abs/2611.30002 allows repeated division of the residue. Uses cake_two_rivals_query_bound and cake_two_stock_margin_query_bound for bounded queries, partitions and interval counts. See experiment 77144 and cake_interior_rivals.

For all natural n,k (implicit) and every such index a, there is a deterministic protocol using at most 6n+11+2k queries on every path which gives a complete envy-free allocation with at most two intervals per recipient on every legal run for every profile satisfying the following assumptions.
On n+2 agents take a fixed reference index a. A cake profile μ consists of atomless probability measures on the unit interval. For every such profile assume that for every j in Fin n the measure of j.succ.succ equals that of a, and impose the following additional hypothesis. Consider every sequence t of real marks indexed by the natural numbers with t(0)=0, t(n+2)=1 and t(l) ≤ t(l+1) for l<n+2. For i,j in Fin (n+2) put V(i,j) equal to the real measure under μ i of the closed interval from t(j.val) to t(j.val+1), with natural-number addition at the upper endpoint. If V(a,j) is constant over j, then for every H in Fin (n+2) such that V(i,j) < V(i,H) for both i=0,1 and every j different from H, require the following.
In at least one of the orders (b,c)=(0,1) or (1,0) there exists a natural m with 0 < m ≤ 2^k, some S distinct from H satisfies m(V(b,H)−V(b,S)) ≤ V(b,H), and every j distinct from H satisfies 2V(c,H) ≤ m(V(c,H)−V(c,j)). The order and m may depend on t and H.
-/

namespace CakeHole
open TwoIntervals CakeRivals CakeOrbit
open Finset hiding box val
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 2800
open scoped Classical
variable {n m d k : ℕ} {P : M n → Prop} {a b c : A n}
  {μ : M n} {p : Row (n+2)} {l r u v : ℝ}

lemma hunt (b c : A n) (k m : ℕ) (hm : 0 < m) (mk : m ≤ 2^k)
    (l r : ℝ) (lr : l ≤ r) (r1 : r ≤ 1) (x y : ℝ)
    (total : ∀ μ, is_cake_profile μ → P μ →
      TwoIntervals.val μ b (l,r) = m*x ∧ TwoIntervals.val μ c (l,r) ≤ m*y)
    (step : ∀ u v, l ≤ u → u ≤ v → v ≤ r →
      Win (fun μ => P μ ∧ TwoIntervals.val μ b (u,v)=x ∧ TwoIntervals.val μ c (u,v) ≤ y) d) :
    Win P (d+2*k) := by
  induction k generalizing P l r m with
  | zero =>
    have e : m=1 := by simp at mk; omega
    subst m
    apply relax (step l r le_rfl lr le_rfl)
    exact fun μ h g => ⟨g,by simpa using total μ h g⟩
  | succ k ih =>
    by_cases one : m=1
    · subst m
      apply longer (Nat.le_add_right _ _)
      apply relax (step l r le_rfl lr le_rfl)
      exact fun μ h g => ⟨g,by simpa using total μ h g⟩
    let f := m/2
    let j := m-f
    have sum : f+j=m := by unfold j f; omega
    have F : 0<f := by unfold f; omega
    have J : 0<j := by omega
    rw [pow_succ] at mk
    have fk : f ≤ 2^k := by unfold f; omega
    have jk : j ≤ 2^k := by unfold j f; omega
    have add (z : ℝ) : (m:ℝ)*z = f*z+j*z := by rw [←sum,Nat.cast_add,add_mul]
    rw [show d+2*(k+1)=d+2*k+1+1 by omega]
    apply mark b lr r1 (f*x)
    · intro μ h g
      have nnm := nn μ b (l,r)
      rw [(total _ h g).1] at nnm ⊢
      have pos : 0 < (m:ℝ) := by exact_mod_cast hm
      have xp := nonneg_of_mul_nonneg_right nnm pos
      rw [add]
      exact ⟨by positivity,le_add_of_nonneg_right (by positivity)⟩
    intro w lw wr
    apply ask c (l,w)
    intro z
    by_cases left : z ≤ f*y
    · apply ih f F fk l w lw (wr.trans r1)
      · rintro μ _ ⟨⟨_,e⟩,h⟩
        exact ⟨e,h.trans_le left⟩
      intro u v lu uv vw
      apply relax (step u v lu uv (vw.trans wr))
      exact fun _ _ g => ⟨g.1.1.1,g.2⟩
    apply ih j J jk w r wr r1
    · rintro μ h ⟨⟨g,e⟩,hz⟩
      obtain ⟨bi,ci⟩ := total μ h g
      rw [add] at bi ci
      constructor
      · linarith only [e,bi,splitval h b lw wr]
      linarith only [ci,hz,left,splitval h c lw wr]
    intro u v wu uv vr
    apply relax (step u v (lw.trans wu) uv vr)
    exact fun _ _ g => ⟨g.1.1.1,g.2⟩

def mains (p : Row (n+2)) (u : ℝ) : Row (n+2) :=
  Fin.cases ((p 0).1,u) (fun j => p j.succ)
def gifts (p : Row (n+2)) (v : ℝ) (q : Row (n+1)) : Row (n+2) :=
  Fin.cases (v,(p 0).2) q

lemma lay (base : Legal (0,1) p) (lu : (p 0).1 ≤ u) (vr : v ≤ (p 0).2)
    {q : Row (n+1)} (good : Legal (u,v) q) (o : A n → A n) :
    Tiles 0 1 (CakeRivals.box (mains p u) o + CakeRivals.box (gifts p v q) o) := by
  let f : A n → Bag (n+2) :=
    Fin.cases (({(o 0,((p 0).1,u))} : Bag (n+2)) +
      (∑ j : Fin (n+1), ({(o j.succ,q j)} : Bag (n+2))) + {(o 0,(v,(p 0).2))})
      (fun j => {(o j.succ,p j.succ)})
  have tile (i : A n) : Tiles (p i).1 (p i).2 (f i) := by
    cases i using Fin.cases with
    | zero =>
      have mid : Tiles u v (∑ j : Fin (n+1), ({(o j.succ,q j)} : Bag (n+2))) :=
        good.1 _ (fun j => tileOne _ _ (good.2 j).2.1)
      exact ((tileOne ((p 0).1,u) (o 0) lu).join mid).join (tileOne (v,(p 0).2) (o 0) vr)
    | succ j => exact tileOne _ _ (base.2 j.succ).2.1
  have t := base.1 f tile
  have e : CakeRivals.box (mains p u) o + CakeRivals.box (gifts p v q) o = ∑ i, f i := by
    unfold CakeRivals.box
    conv_lhs => lhs; rw [Fin.sum_univ_succ]
    conv_lhs => rhs; rw [Fin.sum_univ_succ]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [mains,gifts,f,Fin.cases_zero,Fin.cases_succ]
    ac_rfl
  rw [e]
  exact t

lemma diff (h : is_cake_profile μ) (i : A n)
    (lu : (p 0).1 ≤ u) (uv : u ≤ v) (vr : v ≤ (p 0).2) (q : Row (n+1)) :
    score μ (mains p u) (gifts p v q) i 0 = TwoIntervals.val μ i (p 0) - TwoIntervals.val μ i (u,v) := by
  change TwoIntervals.val μ i ((p 0).1,u) + TwoIntervals.val μ i (v,(p 0).2) = _
  have e := tot h i (p 0) (lu.trans uv) vr
  unfold pre at e
  linarith only [e,splitval h i lu uv]

lemma gain {q : Row (n+1)} (i : A n) (j : Fin (n+1)) :
    score μ (mains p u) (gifts p v q) i j.succ =
    TwoIntervals.val μ i (p j.succ) + TwoIntervals.val μ i (q j) := rfl

lemma cutOut (a : A n) (bc : b≠c) (base : Legal (0,1) p)
    (lu : (p 0).1 ≤ u) (uv : u ≤ v) (vr : v ≤ (p 0).2)
    (data : ∀ μ, is_cake_profile μ → P μ →
      (∀ i, ordinary b c i → μ i = μ a) ∧
      (∀ i j, TwoIntervals.val μ a (p i) = TwoIntervals.val μ a (p j)) ∧
      TwoIntervals.val μ b (p 0) - TwoIntervals.val μ b (u,v) ≤ TwoIntervals.val μ b (p 1) ∧
      ∀ j, j≠0 → TwoIntervals.val μ c (p j) + 2 * TwoIntervals.val μ c (u,v) ≤ TwoIntervals.val μ c (p 0)) :
    Win P (0+(n+2)+(n+2)+(n+1)) := by
  have valid : v ≤ 1 := vr.trans (base.2 0).2.2
  -- Use the smaller grid with its own size.
  rw [show 0+(n+2)+(n+2)+(n+1)=0+(n+2)+(n+2)+(n+1-1)+1 by omega]
  apply ask a (u,v)
  intro w
  by_cases non : 0 ≤ w
  · apply gridAux (n+1) (by omega) a (u,v) uv valid (w/(n+1:ℕ)) (by positivity)
    · intro μ _ g
      rw [g.2,mul_div_cancel₀ _ (by positivity : (0:ℝ)<(n+1:ℕ)).ne']
    intro t e
    let q : Row (n+1) := cell t
    apply rowAsk b (mains p u)
    intro B
    apply rowAsk b (gifts p v q)
    intro C
    obtain ⟨y,_,hy⟩ := univ.exists_max_image (fun j : Fin (n+1) => B j.succ+C j.succ)
      ⟨0,mem_univ _⟩
    obtain ⟨π,px,py⟩ := pairPerm bc (Fin.succ_ne_zero y)
    apply closeTwo _ _ (lay base lu vr e.legal) π
    rintro μ h ⟨⟨⟨⟨g,_⟩,eq⟩,f⟩,z⟩ i j
    obtain ⟨same,tie,bb,cc⟩ := data μ h g
    by_cases ib : i=b
    · subst i
      rw [px]
      have best (l : Fin (n+1)) : score μ (mains p u) (gifts p v q) b l.succ ≤
          score μ (mains p u) (gifts p v q) b y.succ := by
        simp only [score,f,z]
        exact hy l (mem_univ _)
      cases j using Fin.cases with
      | zero =>
        apply le_trans _ (best 0)
        rw [diff h b lu uv vr,gain]
        exact bb.trans (le_add_of_nonneg_right (nn μ b _))
      | succ j => exact best j
    by_cases ic : i=c
    · subst i
      rw [py]
      cases j using Fin.cases with
      | zero => exact le_rfl
      | succ j =>
        rw [diff h c lu uv vr,gain]
        linarith only [cc _ (Fin.succ_ne_zero j),inside h c (u:=(u,v)) (p:=q j) (e.legal.2 j).1 (e.legal.2 j).2.2]
    have pi : π i ≠ 0 := by rw [←py]; exact π.injective.ne ic
    obtain ⟨y',hy'⟩ := Fin.exists_succ_eq_of_ne_zero pi
    rw [←hy',gain]
    have ia : ∀ p, TwoIntervals.val μ i p = TwoIntervals.val μ a p := by
      intro p; unfold TwoIntervals.val; rw [same i ⟨ib,ic⟩]
    cases j using Fin.cases with
    | zero =>
      rw [diff h i lu uv vr,ia,ia,ia,ia,tie 0 y'.succ]
      exact (sub_le_self _ (nn μ a _)).trans (le_add_of_nonneg_right (nn μ a _))
    | succ j =>
      rw [gain,ia,ia,ia,ia,tie j.succ y'.succ]
      exact le_of_eq (congrArg (_ + ·) ((eq j).trans (eq y').symm))
  exact empty (fun μ _ g => non (g.2 ▸ nn μ a (u,v))) a

def gapTest (B C : A n → ℝ) (H : A n) (k : ℕ) :=
  ∃ m : ℕ, 0 < m ∧ m ≤ 2^k ∧
    (∃ S, S≠H ∧ (m:ℝ)*(B H-B S) ≤ B H) ∧
    ∀ j, j≠H → 2*C H ≤ (m:ℝ)*(C H-C j)

def charge (n k : ℕ) := 0+(n+2)+(n+2)+(n+1)+2*k

lemma separate (a : A n) (bc : b≠c) (base : Legal (0,1) p)
    (B C : A n → ℝ) (H : A n) (test : gapTest B C H k)
    (info : ∀ μ, is_cake_profile μ → P μ →
      (∀ i, ordinary b c i → μ i = μ a) ∧ (∀ i j, TwoIntervals.val μ a (p i) = TwoIntervals.val μ a (p j)) ∧
      (∀ j, TwoIntervals.val μ b (p j)=B j) ∧ ∀ j, TwoIntervals.val μ c (p j)=C j) :
    Win P (charge n k) := by
  obtain ⟨m,hm,mk,⟨S,sh,bs⟩,cj⟩ := test
  obtain ⟨π,h,s⟩ := pairPerm (show (0:A n) ≠ 1 from Fin.zero_ne_one) sh.symm
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have eq (x : ℝ) : (m:ℝ)*(x/m) = x := mul_div_cancel₀ x mp.ne'
  apply hunt b c k m hm mk (p H).1 (p H).2 (base.2 H).2.1 (base.2 H).2.2 (B H/m) (C H/m)
  · intro μ g r
    obtain ⟨_,_,f,z⟩ := info μ g r
    rw [eq,eq,f,z]
    exact ⟨rfl,le_rfl⟩
  intro u v lu uv vr
  apply cutOut a bc (base.perm π) (by simpa [h] using lu) uv (by simpa [h] using vr)
  rintro μ g ⟨r,eb,ec⟩
  obtain ⟨same,tie,f,z⟩ := info μ g r
  refine ⟨same,fun _ _ => tie _ _,?_,?_⟩
  · simp only [Function.comp_apply,h,s,f,eb]
    apply sub_le_comm.mp
    rw [le_div_iff₀ mp,mul_comm]
    exact bs
  intro j ne
  simp only [Function.comp_apply,h,z]
  have w := cj (π j) (by rw [← h]; exact π.injective.ne ne)
  have valC : 2*(C H/m) ≤ C H - C (π j) := by
    rw [←mul_div_assoc,div_le_iff₀ mp,mul_comm (C H-C (π j))]
    exact w
  linarith only [valC,ec]

def Common (B C : A n → ℝ) (H : A n) :=
  ∀ j, j≠H → B j < B H ∧ C j < C H

def Either (B C : A n → ℝ) (k : ℕ) :=
  ∀ H, Common B C H → gapTest B C H k ∨ gapTest C B H k

open CakeInitial
lemma dispatch (a : A n) (base : Legal (0,1) p) (B C : A n → ℝ)
    (ok : Either B C k)
    (info : ∀ μ, is_cake_profile μ → P μ → Table μ a p B C) :
    Win P (charge n k) := by
  have bc : (0:A n) ≠ 1 := Fin.zero_ne_one
  by_cases direct : ∃ x y, x≠y ∧ (∀ j, B j ≤ B x) ∧ (∀ j, C j ≤ C y)
  · obtain ⟨x,y,ne,hx,hy⟩ := direct
    obtain ⟨π,l,r⟩ := pairPerm bc ne
    have legal := base.perm π
    apply closeOne _ (legal.1.tiles (fun j => (legal.2 j).2.1))
    intro μ h g i j
    obtain ⟨E,V,W⟩ := info μ h g
    by_cases ib : i=0
    · subst i
      simp only [Function.comp_apply,l,V]
      exact hx _
    by_cases ic : i=1
    · subst i
      simp only [Function.comp_apply,r,W]
      exact hy _
    obtain ⟨l,rfl⟩ := orig (show ordinary 0 1 i from ⟨ib,ic⟩)
    unfold TwoIntervals.val
    rw [E.same l]
    exact (E.equal _ _).le
  obtain ⟨H,_,h⟩ := univ.exists_max_image B ⟨0,mem_univ _⟩
  obtain ⟨J,_,j⟩ := univ.exists_max_image C ⟨0,mem_univ _⟩
  have same : H=J := by
    by_contra ne
    exact direct ⟨H,J,ne,fun _ => h _ (mem_univ _),fun _ => j _ (mem_univ _)⟩
  subst J
  have top : Common B C H := by
    intro i ne
    constructor
    · by_contra! le
      exact direct ⟨i,H,ne,fun k => (h k (mem_univ _)).trans le,fun _ => j _ (mem_univ _)⟩
    by_contra! le
    exact direct ⟨H,i,ne.symm,fun _ => h _ (mem_univ _),fun k => (j k (mem_univ _)).trans le⟩
  rcases ok H top with left|right
  · apply separate a bc base B C H left
    intro μ e g
    obtain ⟨E,V,W⟩ := info μ e g
    refine ⟨?_,E.equal,V,W⟩
    intro i hi
    obtain ⟨l,rfl⟩ := orig hi
    exact E.same l
  apply separate a bc.symm base C B H right
  intro μ e g
  obtain ⟨E,V,W⟩ := info μ e g
  refine ⟨?_,E.equal,W,V⟩
  intro i hi
  obtain ⟨l,rfl⟩ := orig (show ordinary 0 1 i from ⟨hi.2,hi.1⟩)
  exact E.same l

def Promise (a : A n) (T : (A n → ℝ) → (A n → ℝ) → Prop) (μ : M n) :=
  (∀ j : Fin n, μ j.succ.succ = μ a) ∧
  ∀ t : ℕ → ℝ, Line (0,1) (n+2) t → (∀ i j : A n, TwoIntervals.val μ a (cell t i) = TwoIntervals.val μ a (cell t j)) →
    T (fun j : A n => TwoIntervals.val μ 0 (cell t j)) (fun j : A n => TwoIntervals.val μ 1 (cell t j))

lemma start (a : A n) (T : (A n → ℝ) → (A n → ℝ) → Prop)
    (work : ∀ (s : ℕ → ℝ), Line (0,1) (n+2) s → ∀ B C, T B C →
      Win (fun μ => Table μ a (cell s) B C) d) :
    Win (Promise a T) (d+(n+2)+(n+2)+(n+2)) := by
  apply grid (by omega) a (0,1) zero_le_one le_rfl
  intro t e
  apply rowAsk 0 (cell t)
  intro B
  apply rowAsk 1 (cell t)
  intro C
  by_cases ok : T B C
  · apply relax (work t e B C ok)
    rintro μ _ ⟨⟨⟨p,eq⟩,V⟩,W⟩
    exact ⟨⟨p.1,eq⟩,V,W⟩
  apply empty _ a
  rintro μ _ ⟨⟨⟨p,eq⟩,V⟩,W⟩
  apply ok
  rw [←funext V,←funext W]
  exact p.2 t e eq

lemma build (n k : ℕ) (a : A n) :
    Win (Promise a (fun B C => Either B C k)) (charge n k+(n+2)+(n+2)+(n+2)) :=
  start _ _ fun _ e B C ok => dispatch a e.legal B C ok (fun _ _ g => g)
end
end CakeHole

theorem cake_two_rivals_interior_query_bound {n k : ℕ} (a : Fin (n+2)) :
    ∃ p : RwCakeProtocol (n+2), rw_cake_queries_le (6*n+11+2*k) p ∧
      ∀ μ : Fin (n+2) → MeasureTheory.Measure ℝ, is_cake_profile μ →
        ((∀ j : Fin n, μ j.succ.succ = μ a) ∧
          ∀ t : ℕ → ℝ, t 0=0 ∧ t (n+2)=1 ∧ (∀ l<n+2, t l ≤ t (l+1)) →
            let V (i j : Fin (n+2)) := (μ i).real (Set.Icc (t j.val) (t (j.val+1)))
            (∀ i j, V a i = V a j) →
              ∀ H, (∀ j, j≠H → V 0 j < V 0 H ∧ V 1 j < V 1 H) →
                let test (b c : Fin (n+2)) :=
                  ∃ m : ℕ, 0 < m ∧ m ≤ 2^k ∧
                    (∃ S, S≠H ∧ (m:ℝ)*(V b H - V b S) ≤ V b H) ∧
                    ∀ j, j≠H → 2*V c H ≤ (m:ℝ)*(V c H - V c j)
                test 0 1 ∨ test 1 0) →
        rw_cake_envy_free_intervals 2 μ p := by
  rw [show 6*n+11+2*k=CakeHole.charge n k+(n+2)+(n+2)+(n+2) by unfold CakeHole.charge; omega]
  exact CakeHole.build n k a
