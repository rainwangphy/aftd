import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BoundedEnvyFreeTwoIntervalsThree
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.RwCakeEnvyFreeIntervals
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# cake_two_rivals_query_bound

Topic: fair_division   Node: b6ea1f7cfe4f

Provenance: original. Related work: OP-4191, session 7, IN-2682. The two-interval goal at https://www.cs.toronto.edu/~nisarg/publication.html and the four-agent core at https://www.cs.cmu.edu/~cpsomas/envy_free.pdf motivate completing one trim without further fragmentation. Related bounded protocols include https://arxiv.org/abs/2611.30002. Uses the query and tiling lemmas in bounded_envy_free_two_intervals_three. Experiments 76415, 76417, 76418, 76422 and 76444.

For each natural n, each choice of indices a,b,c in Fin n with b different from c, and each finite subset D of Fin n, there exists a deterministic protocol p on n agents with query bound n times the cardinality of D plus 6n plus 14. For every cake profile μ satisfying both conditions below, every legal run of p yields a complete envy-free division with at most two intervals per agent.
First, every agent outside D and distinct from both b and c has the same measure as a.
Second, consider any sequence t of real marks indexed by the natural numbers with t(0)=0, t(n)=1 and t(k) ≤ t(k+1) for k<n. Let V(i,j) be the real measure by agent i of the closed interval from t(j) to t(j+1). Whenever V(a,j) is constant over the n indices j, some permutation r of the n indices satisfies one of the following alternatives, writing W(i,j)=V(i,r(j)).
In the first alternative, for every i in D or equal to b or c, W(i,j) ≤ W(i,i) for every j.
In the second alternative both requirements hold. For each i equal to b or c we have W(i,b) ≤ W(i,c), and for every j distinct from b and c we have 4 W(i,j)+W(i,c) ≤ 5 W(i,b). For each i in D distinct from b and c we have W(i,c) ≤ W(i,i), and for every j distinct from i and c we have W(i,j)+W(i,c) ≤ W(i,i).
-/

namespace CakeRivals
open TwoIntervals Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
open scoped Classical
variable {n m d : ℕ} {a b c : Fin n} {P : Profile n → Prop} {μ : Profile n}
abbrev Row (n : ℕ) := Fin n → Part
abbrev Bag (n : ℕ) := Multiset (Fin n × Part)

def box (p : Row n) (o : Fin n → Fin n) : Bag n :=
  ∑ i, ({(o i,p i)} : Bag n)

def FitsRow (u : Part) (p : Row m) : Prop :=
  ∀ ⦃n : ℕ⦄ (f : Fin m → Bag n),
  (∀ i, Tiles (p i).1 (p i).2 (f i)) → Tiles u.1 u.2 (∑ i, f i)

def cell (t : ℕ → ℝ) (i : Fin m) : Part := (t i, t (i.val+1))
def Line (u : Part) (m : ℕ) (t : ℕ → ℝ) : Prop :=
  t 0 = u.1 ∧ t m = u.2 ∧ ∀ i < m, t i ≤ t (i+1)

lemma lineTiles (m : ℕ) (t : ℕ → ℝ) : FitsRow (t 0,t m) (cell (m:=m) t) := by
  induction m generalizing t with
  | zero =>
    intro n f _
    refine ⟨0,fun _ => t 0,Fin.elim0,rfl,rfl,fun i hi => (Nat.not_lt_zero i hi).elim,?_⟩
    intro R _ g
    simp
  | succ m ih =>
    intro n f h
    rw [Fin.sum_univ_succ]
    have H : Tiles (t 1) (t (m+1)) (∑ i : Fin m, f i.succ) :=
      ih (fun i => t (i+1)) (fun i => f i.succ) (fun i => h i.succ)
    exact (h 0).join H

lemma Line.fits {t : ℕ → ℝ} {u : Part} (e : Line u m t) :
    FitsRow u (cell (m:=m) t) := by
  have h := lineTiles m t
  rwa [e.1,e.2.1,Prod.mk.eta] at h

lemma Line.bounds {t : ℕ → ℝ} {u : Part} (e : Line u m t) {i j : ℕ}
    (w : i ≤ j) (z : j ≤ m) : t i ≤ t j := by
  induction j,w using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (e.2.2 _ z)

lemma FitsRow.perm {u : Part} {p : Row m} (e : FitsRow u p) (r : Equiv.Perm (Fin m)) :
    FitsRow u (p ∘ r) := by
  intro n f h
  rw [←Equiv.sum_comp r.symm f]
  apply e
  intro i
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h (r.symm i)

lemma FitsRow.tiles {u : Part} {p : Row n} (e : FitsRow u p)
    (ok : ∀ i, (p i).1 ≤ (p i).2) (o : Fin n → Fin n) :
    Tiles u.1 u.2 (box p o) :=
  e _ (fun i => tileOne _ _ (ok i))

lemma pairPerm (bc : b ≠ c) {x y : Fin n} (xy : x ≠ y) :
    ∃ r : Equiv.Perm (Fin n), r b = x ∧ r c = y := by
  let f := Equiv.swap b x
  have e : f b = x := Equiv.swap_apply_left _ _
  have g : x ≠ f c := by rw [←e]; exact f.injective.ne bc
  exact ⟨f.trans (Equiv.swap (f c) y),by simp [e,Equiv.swap_apply_of_ne_of_ne g xy],
    by simp⟩

lemma nn (μ : Profile n) (i : Fin n) (p : Part) : 0 ≤ val μ i p := measureReal_nonneg

lemma inside (hμ : is_cake_profile μ) (i : Fin n) {u p : Part}
    (l : u.1 ≤ p.1) (r : p.2 ≤ u.2) : val μ i p ≤ val μ i u := by
  obtain ⟨_,_,_⟩ := hμ i
  exact measureReal_mono (Set.Icc_subset_Icc l r)

lemma longer {k : ℕ} (h : d ≤ k) (w : Win P d) : Win P k := by
  obtain ⟨p,hp,e⟩ := w
  refine ⟨p,?_,e⟩
  clear e
  induction p generalizing d k with
  | leaf => simp [rw_cake_queries_le]
  | eval i x y next ih =>
    cases d with
    | zero => exact False.elim hp
    | succ d =>
      cases k with
      | zero => omega
      | succ k => exact fun v => ih v (by omega : d ≤ k) (hp v)
  | cut i x y next ih =>
    cases d with
    | zero => exact False.elim hp
    | succ d =>
      cases k with
      | zero => omega
      | succ k => exact fun v => ih v (by omega : d ≤ k) (hp v)

lemma empty (h : ∀ μ, is_cake_profile μ → P μ → False) (a : Fin n) : Win P d :=
  ⟨.leaf 0 (fun _ => 0) (fun _ => a),by simp [rw_cake_queries_le],fun μ hm p => (h μ hm p).elim⟩

lemma collect {ι : Type} (s : Finset ι) (row : ι → Fin n) (parts : ι → Part)
    (step : ∀ v : ι → ℝ, Win (fun μ => P μ ∧ ∀ i ∈ s, val μ (row i) (parts i) = v i) d) :
    Win P (d+s.card) := by
  induction s using Finset.induction_on generalizing P with
  | empty =>
    rw [Finset.card_empty,Nat.add_zero]
    exact relax (step fun _ => 0) (fun _ _ u => ⟨u,by simp⟩)
  | @insert x s hx ih =>
    rw [Finset.card_insert_of_notMem hx,←Nat.add_assoc]
    apply ask (row x) (parts x)
    intro w
    apply ih
    intro v
    apply relax (step (Function.update v x w))
    rintro μ _ ⟨⟨p,e⟩,h⟩
    refine ⟨p,?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · simpa using e
    have ne : i ≠ x := by rintro rfl; contradiction
    rw [Function.update_of_ne ne]
    exact h _ hi

lemma rowAsk (i : Fin n) (p : Row n)
    (step : ∀ v : Fin n → ℝ, Win (fun μ => P μ ∧ ∀ j, val μ i (p j) = v j) d) :
    Win P (d+n) := by
  have e : (univ : Finset (Fin n)).card = n := by simp
  rw [show d+n=d+(univ : Finset (Fin n)).card by rw [e]]
  apply collect _ (fun _ => i) p
  intro v
  apply relax (step v)
  exact fun _ _ u => ⟨u.1,fun j => u.2 _ (mem_univ j)⟩

lemma gridAux (m : ℕ) (hm : 0 < m) (a : Fin n) (u : Part) (lr : u.1 ≤ u.2)
    (r1 : u.2 ≤ 1) (w : ℝ) (hw : 0 ≤ w)
    (total : ∀ μ, is_cake_profile μ → P μ → val μ a u = m*w)
    (step : ∀ t, Line u m t →
      Win (fun μ => P μ ∧ ∀ j : Fin m, val μ a (cell t j) = w) d) :
    Win P (d+(m-1)) := by
  induction m generalizing u P with
  | zero => omega
  | succ m ih =>
    by_cases zm : m=0
    · subst m
      let t := fun j : ℕ => if j=0 then u.1 else u.2
      have e : Line u 1 t := by
        refine ⟨rfl,rfl,?_⟩
        intro j hj
        have : j=0 := by omega
        subst j; exact lr
      apply relax (step t e)
      intro μ h p
      refine ⟨p,?_⟩
      intro j
      have : j = 0 := by omega
      subst j
      change val μ a (u.1,u.2)=w
      simpa using total _ h p
    have hm' : 0 < m := by omega
    rw [show d+(m+1-1)=d+(m-1)+1 by omega]
    apply mark a lr r1 w
    · intro μ h p
      have u' := total _ h p
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at u'
      rw [Prod.mk.eta,u']
      exact ⟨hw,le_add_of_nonneg_left (by positivity)⟩
    intro x lx xr
    apply ih hm' (x,u.2) xr r1
    · rintro μ h ⟨p,e⟩
      have tot := total μ h p
      have hp := splitval h a lx xr
      simp only [Prod.mk.eta] at hp
      push_cast at tot
      linarith
    intro v ev
    let t : ℕ → ℝ := fun j => Nat.casesOn j u.1 v
    have h0 : v 0 = x := ev.1
    have g : Line u (m+1) t := by
      refine ⟨rfl,ev.2.1,?_⟩
      rintro (_|j) hj
      · change u.1 ≤ v 0
        rwa [h0]
      exact ev.2.2 j (by omega)
    apply relax (step t g)
    rintro μ _ ⟨⟨p,e⟩,ok⟩
    refine ⟨p,?_⟩
    intro j
    cases j using Fin.cases with
    | zero =>
      change val μ a (u.1,v 0) = w
      rwa [h0]
    | succ j => exact ok j

lemma grid (hn : 0 < n) (a : Fin n) (u : Part) (lr : u.1 ≤ u.2) (r1 : u.2 ≤ 1)
    (step : ∀ t, Line u n t →
      Win (fun μ => P μ ∧ ∀ i j : Fin n, val μ a (cell t i) = val μ a (cell t j)) d) :
    Win P (d+n) := by
  rw [show d+n=d+(n-1)+1 by omega]
  apply ask a u
  intro v
  by_cases h : 0 ≤ v
  · refine gridAux n hn a u lr r1 (v/n) (by positivity) ?_ ?_
    · intro μ _ p
      rw [p.2,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    intro t e
    apply relax (step t e)
    exact fun _ _ p => ⟨p.1.1,fun i j => (p.2 i).trans (p.2 j).symm⟩
  exact empty (fun μ _ p => h (p.2 ▸ nn μ a u)) a

lemma half (i : Fin n) {l r : ℝ} (lr : l ≤ r) (r1 : r ≤ 1)
    (step : ∀ x, l ≤ x → x ≤ r →
      Win (fun μ => P μ ∧ val μ i (l,x) = val μ i (x,r)) d) : Win P (d+2) := by
  apply ask i (l,r)
  intro v
  apply mark i lr r1 (v/2)
  · intro μ _ p
    have e := nn μ i (l,r)
    rw [p.2] at e ⊢
    constructor <;> linarith
  intro x lx xr
  apply relax (step x lx xr)
  rintro μ h ⟨⟨p,e⟩,f⟩
  exact ⟨p,by linarith [splitval h i lx xr]⟩

def Legal (u : Part) (q : Row n) :=
  FitsRow u q ∧ ∀ i, u.1 ≤ (q i).1 ∧ (q i).1 ≤ (q i).2 ∧ (q i).2 ≤ u.2

lemma Line.legal {u : Part} {t : ℕ → ℝ} (e : Line u n t) :
    Legal u (cell t : Row n) := by
  refine ⟨e.fits,?_⟩
  intro i
  change u.1 ≤ t i ∧ _ ∧ t (i.val+1) ≤ u.2
  rw [←e.1,←e.2.1]
  exact ⟨e.bounds (Nat.zero_le _) i.isLt.le,e.2.2 i i.isLt,e.bounds le_rfl i.isLt |>.trans
    (e.bounds i.isLt le_rfl)⟩

lemma Legal.perm {u : Part} {p : Row n} (e : Legal u p) (r : Equiv.Perm (Fin n)) :
    Legal u (p ∘ r) := ⟨e.1.perm r, fun i => e.2 (r i)⟩

lemma Legal.le {u : Part} {p : Row n} (e : Legal u p) (h : is_cake_profile μ) (i j : Fin n) :
    val μ i (p j) ≤ val μ i u := inside h _ (e.2 _).1 (e.2 _).2.2

def ordinary (b c : Fin n) (i : Fin n) := i ≠ b ∧ i ≠ c

def lead (μ : Profile n) (b c i : Fin n) (u : Part) (q : Row n) :=
  ∀ j, ordinary b c j →
    4 * val μ i (q j) ≤ 2 * (val μ i (q b) + val μ i (q c)) + val μ i u

def Prize (μ : Profile n) (a b c : Fin n) (u : Part) (q : Row n) :=
  (∀ i, ordinary b c i → ∀ j, j ≠ c → val μ a (q j) ≤ val μ a (q i)) ∧
  ((val μ b (q b) = val μ b (q c) ∧ lead μ b c b u q ∧ lead μ b c c u q) ∨
   ((∀ j, val μ b (q j) ≤ val μ b (q b)) ∧ (∀ j, val μ c (q j) ≤ val μ c (q c))))

lemma topOutside {t : ℕ → ℝ} {u : Part} (h : is_cake_profile μ) (e : Line u n t)
    (i x j : Fin n) (ne : j ≠ x) (hx : val μ i (cell t j) ≤ val μ i (cell t x)) :
    2 * val μ i (cell t j) ≤ val μ i u := by
  have pair (k l : Fin n) (kl : k < l) :
      val μ i (cell t k) + val μ i (cell t l) ≤ val μ i u := by
    have le : t (k.val+1) ≤ t l := e.bounds kl l.isLt.le
    have up : t (l.val+1) ≤ u.2 := (e.bounds l.isLt le_rfl).trans_eq e.2.1
    have lo : u.1 ≤ t k := e.1.symm.trans_le (e.bounds (Nat.zero_le _) k.isLt.le)
    calc
      _ ≤ val μ i (u.1,t (k.val+1)) + val μ i (t (k.val+1),u.2) :=
        add_le_add (inside h _ (p:=cell t k) lo le_rfl) (inside h _ (p:=cell t l) le up)
      _ = _ := splitval h i (lo.trans (e.2.2 _ k.isLt))
          (le.trans ((e.2.2 _ l.isLt).trans up))
  rcases lt_or_gt_of_ne ne with hj|hj
  · linarith [pair j x hj]
  linarith [pair x j hj]

lemma nextCell (bc : b ≠ c) (x : Fin n) :
    ∃ k : ℕ, ∃ h : k+1 < n, x = (⟨k,by omega⟩ : Fin n) ∨ x = ⟨k+1,h⟩ := by
  have hn : 2 ≤ n := by
    by_contra he
    apply bc
    ext
    omega
  by_cases e : x.val+1 < n
  · exact ⟨x.val,e,Or.inl rfl⟩
  exact ⟨x.val-1,by omega,Or.inr (Fin.ext (by simp; omega))⟩

lemma changeCut {u : Part} {t : ℕ → ℝ} (e : Line u n t)
    (k : ℕ) (hk : k+1 < n) {x : ℝ} (lx : t k ≤ x) (xr : x ≤ t (k+2)) :
    Line u n (Function.update t (k+1) x) := by
  refine ⟨by rw [Function.update_of_ne (by omega : 0≠k+1),e.1],
    by rw [Function.update_of_ne (by omega : n≠k+1),e.2.1],?_⟩
  intro j h
  by_cases f : j=k
  · subst j
    rw [Function.update_self,Function.update_of_ne (by omega : k≠k+1)]
    exact lx
  by_cases g : j=k+1
  · subst j
    rw [Function.update_self,Function.update_of_ne (by omega : k+1+1≠k+1)]
    exact xr
  rw [Function.update_of_ne g, Function.update_of_ne (by omega : j+1≠k+1)]
  exact e.2.2 j h

lemma grouped {u : Part} {t s : ℕ → ℝ} {k : ℕ} (hk : k+1 < n)
    (e : Line u n t) (f : Line u n s) (h : is_cake_profile μ) (i : Fin n)
    (eq : ∀ j ≠ k+1, s j = t j) :
    val μ i (cell s (⟨k,by omega⟩ : Fin n)) + val μ i (cell s (⟨k+1,hk⟩ : Fin n)) =
    val μ i (cell t (⟨k,by omega⟩ : Fin n)) + val μ i (cell t (⟨k+1,hk⟩ : Fin n)) := by
  have merge (v : ℕ → ℝ) (g : Line u n v) :
      val μ i (cell v (⟨k,by omega⟩ : Fin n)) + val μ i (cell v (⟨k+1,hk⟩ : Fin n)) =
      val μ i (v k,v (k+2)) := splitval h i (g.2.2 k (by omega)) (g.2.2 _ hk)
  rw [merge s f,merge t e,eq k (by omega),eq (k+2) (by omega)]

lemma reaward {t s : ℕ → ℝ} {u : Part} (e : Line u n t) (f : Line u n s)
    {x : Fin n} {k : ℕ} (hk : k+1 < n)
    (occ : x = (⟨k,by omega⟩ : Fin n) ∨ x = ⟨k+1,hk⟩)
    (eq : ∀ j ≠ k+1, s j = t j)
    (r : Equiv.Perm (Fin n))
    (ord : (r b = ⟨k,by omega⟩ ∧ r c = ⟨k+1,hk⟩) ∨
           (r c = ⟨k,by omega⟩ ∧ r b = ⟨k+1,hk⟩))
    (h : is_cake_profile μ)
    (equal : ∀ i j : Fin n, val μ a (cell t i) = val μ a (cell t j))
    (best : ∀ i, i=b ∨ i=c → ∀ j : Fin n, val μ i (cell t j) ≤ val μ i (cell t x))
    (short : val μ a (cell s (r b)) ≤ val μ a (cell s (r c)))
    (tie : val μ b (cell s (r b)) = val μ b (cell s (r c))) :
    Prize μ a b c u (cell s ∘ r) := by
  let l : Fin n := ⟨k,by omega⟩
  let v : Fin n := ⟨k+1,hk⟩
  have keep (j) (hj : ordinary b c j) : r j ≠ l ∧ r j ≠ v := by
    have J := r.injective.ne hj.1
    have K := r.injective.ne hj.2
    rcases ord with ⟨m,w⟩|⟨m,w⟩
    · exact ⟨fun t => J (t.trans m.symm),fun t => K (t.trans w.symm)⟩
    · exact ⟨fun t => K (t.trans m.symm),fun t => J (t.trans w.symm)⟩
  have stay (j) (hj : ordinary b c j) : cell s (r j) = cell t (r j) := by
    have p := (keep j hj).1
    have q := (keep j hj).2
    have lp : (r j).val ≠ k := fun z => p (Fin.ext z)
    have rp : (r j).val ≠ k+1 := fun z => q (Fin.ext z)
    unfold cell
    rw [eq _ rp,eq _ (by omega : (r j).val+1 ≠ k+1)]
  have comb (i) : val μ i (cell s (r b)) + val μ i (cell s (r c)) =
      val μ i (cell t l) + val μ i (cell t v) := by
    rcases ord with ⟨m,w⟩|⟨m,w⟩
    · rw [m,w]; exact grouped hk e f h i eq
    rw [m,w,add_comm]; exact grouped hk e f h i eq
  constructor
  · intro i hi j hj
    simp only [Function.comp_apply,stay i hi]
    by_cases jb : j=b
    · subst j
      linarith only [comb a,short,equal l (r i),equal v (r i)]
    rw [stay j ⟨jb,hj⟩,equal (r j) (r i)]
  refine Or.inl ⟨tie,?_⟩
  suffices all : ∀ i, i=b ∨ i=c → lead μ b c i u (cell s ∘ r) from
    ⟨all b (.inl rfl),all c (.inr rfl)⟩
  intro i hi j hj
  simp only [Function.comp_apply, stay j hj]
  have ne : r j ≠ x := by
    rcases occ with rfl|rfl
    · exact (keep j hj).1
    exact (keep j hj).2
  have top := best i hi (r j)
  have bound := topOutside h e i x (r j) ne top
  rw [comb i]
  rcases occ with rfl|rfl
  · change val μ i (cell t (r j)) ≤ val μ i (cell t l) at top
    linarith only [bound,top,nn μ i (cell t v)]
  change val μ i (cell t (r j)) ≤ val μ i (cell t v) at top
  linarith only [bound,top,nn μ i (cell t l)]

lemma prizes (a : Fin n) (bc : b ≠ c) (u : Part) (lr : u.1 ≤ u.2) (r1 : u.2 ≤ 1)
    (step : ∀ q, Legal u q → Win (fun μ => P μ ∧ Prize μ a b c u q) d) :
    Win P (d+4+n+n+n) := by
  apply grid (Nat.zero_lt_of_lt a.isLt) a u lr r1
  intro t e
  apply rowAsk b (cell t)
  intro v
  apply rowAsk c (cell t)
  intro w
  obtain ⟨x,_,hx⟩ := univ.exists_max_image v ⟨a,mem_univ a⟩
  obtain ⟨y,_,hy⟩ := univ.exists_max_image w ⟨a,mem_univ a⟩
  by_cases xy : x=y
  case neg =>
    obtain ⟨r,hb,hc⟩ := pairPerm bc xy
    apply longer (by omega : d ≤ d+4)
    apply relax (step _ (e.legal.perm r))
    rintro μ _ ⟨⟨⟨p,q⟩,V⟩,W⟩
    refine ⟨p,(fun _ _ _ _ => (q _ _).le),Or.inr ⟨?_,?_⟩⟩
    · intro j
      simp only [Function.comp_apply,hb,V]
      exact hx _ (mem_univ _)
    intro j
    simp only [Function.comp_apply,hc,W]
    exact hy _ (mem_univ _)
  subst y
  obtain ⟨k,hk,occ⟩ := nextCell bc x
  let l : Fin n := ⟨k,by omega⟩
  let z : Fin n := ⟨k+1,hk⟩
  have ne : l ≠ z := by simp [l,z]
  have hi : t (k+2) ≤ 1 := ((e.bounds hk le_rfl).trans_eq e.2.1).trans r1
  refine half b (e.bounds (by omega : k ≤ k+2) hk) hi ?_
  intro m lk kr
  let s := Function.update t (k+1) m
  have f : Line u n s := changeCut e k hk lk kr
  have eq : ∀ j ≠ k+1, s j = t j := fun _ h => by simp [s,h]
  have L : cell s l = (t k,m) := by simp [cell,s,l]
  have R : cell s z = (m,t (k+2)) := by simp [cell,s,z]
  apply compareTwo a (cell s l) (cell s z)
  · obtain ⟨r,rb,rc⟩ := pairPerm bc ne.symm
    apply relax (step _ (f.legal.perm r))
    rintro μ h ⟨⟨⟨⟨⟨p,q⟩,V⟩,W⟩,tie⟩,short⟩
    refine ⟨p,reaward e f hk occ eq r (.inr ⟨rc,rb⟩) h q ?_ ?_ ?_⟩
    · rintro i (rfl|rfl) j
      · rw [V,V]; exact hx _ (mem_univ _)
      rw [W,W]; exact hy _ (mem_univ _)
    · rwa [rb,rc]
    rw [rb,rc,R,L]; exact tie.symm
  obtain ⟨r,rb,rc⟩ := pairPerm bc ne
  apply relax (step _ (f.legal.perm r))
  rintro μ h ⟨⟨⟨⟨⟨p,q⟩,V⟩,W⟩,tie⟩,short⟩
  refine ⟨p,reaward e f hk occ eq r (.inl ⟨rb,rc⟩) h q ?_ ?_ ?_⟩
  · rintro i (rfl|rfl) j
    · rw [V,V]; exact hx _ (mem_univ _)
    rw [W,W]; exact hy _ (mem_univ _)
  · rwa [rb,rc]
  rw [rb,rc,L,R]; exact tie

lemma sumBox (p : Row n) (r : Equiv.Perm (Fin n)) (j : Fin n) {R : Type}
    [AddCommMonoid R] (g : Part → R) :
    ((box p r.symm).map (fun z => if z.1=j then g z.2 else 0)).sum = g (p (r j)) := by
  let L : Bag n →+ R :=
    { toFun := fun M => (M.map fun z => if z.1=j then g z.2 else 0).sum
      map_add' := by intros; simp
      map_zero' := by simp }
  change L (∑ i, ({(r.symm i,p i)} : Bag n)) = _
  rw [map_sum]
  have step (i) : L ({(r.symm i,p i)} : Bag n) = if r.symm i = j then g (p i) else 0 := by
    change (Multiset.map (fun z : Fin n × Part => if z.1=j then g z.2 else 0) ({(r.symm i,p i)} : Bag n)).sum = _
    simp
  simp [step,Equiv.symm_apply_eq]

def score (μ : Profile n) (p q : Row n) (i j : Fin n) :=
  val μ i (p j) + val μ i (q j)

lemma closeTwo (p q : Row n) (tiles : ∀ o, Tiles 0 1 (box p o + box q o))
    (r : Equiv.Perm (Fin n))
    (ef : ∀ μ, is_cake_profile μ → P μ → ∀ i j, score μ p q i j ≤ score μ p q i (r i)) :
    Win P d := by
  apply finish (tiles r.symm)
  · intro i
    rw [Multiset.map_add,Multiset.sum_add,sumBox p r i (fun _ => 1 : Part → ℕ),
      sumBox q r i (fun _ => 1 : Part → ℕ)]
  intro μ h e i j
  simp only [Multiset.map_add,Multiset.sum_add,sumBox p r j (val μ i),sumBox q r j (val μ i),
    sumBox p r i (val μ i),sumBox q r i (val μ i)]
  exact ef _ h e i (r j)

lemma closeOne (p : Row n) (tiles : ∀ o, Tiles 0 1 (box p o))
    (ef : ∀ μ, is_cake_profile μ → P μ → ∀ i j, val μ i (p j) ≤ val μ i (p i)) :
    Win P d := by
  let r := Equiv.refl (Fin n)
  apply finish (tiles r.symm)
  · intro i
    rw [sumBox p r i (fun _ => 1 : Part → ℕ)]
    decide
  intro μ h e i j
  rw [sumBox p r j (val μ i),sumBox p r i (val μ i)]
  exact ef _ h e i j

structure Good (μ : Profile n) (p q : Row n) (b c : Fin n) : Prop where
  safe : ∀ i, ordinary b c i → ∀ j, score μ p q i j ≤ score μ p q i i
  rival : (score μ p q b b = score μ p q b c ∧
      (∀ j, ordinary b c j → score μ p q b j ≤ score μ p q b b) ∧
      (∀ j, ordinary b c j → 2 * score μ p q c j ≤ score μ p q c b + score μ p q c c)) ∨
    ((∀ j, score μ p q b j ≤ score μ p q b b) ∧
     (∀ j, score μ p q c j ≤ score μ p q c c))

lemma extra (i : Fin n) (p q : Row n) (u v : Fin n)
    (step : ∀ x y, Win (fun μ => P μ ∧ score μ p q i u=x ∧ score μ p q i v=y) d) :
    Win P (d+4) := by
  apply ask i (p u)
  intro f
  apply ask i (q u)
  intro g
  apply ask i (p v)
  intro k
  apply ask i (q v)
  intro l
  apply relax (step (f+g) (k+l))
  rintro μ _ ⟨⟨⟨⟨s,rfl⟩,rfl⟩,rfl⟩,rfl⟩
  exact ⟨s,rfl,rfl⟩

lemma select (p q : Row n) (bc : b ≠ c)
    (tiles : ∀ o, Tiles 0 1 (box p o + box q o))
    (good : ∀ μ, is_cake_profile μ → P μ → Good μ p q b c) : Win P (d+8) := by
  apply extra b p q b c
  intro y z
  apply extra c p q b c
  intro u v
  by_cases choose : y=z ∧ v<u
  · apply closeTwo p q tiles (Equiv.swap b c)
    rintro μ h ⟨⟨s,hy,hz⟩,hu,hv⟩ i j
    obtain ⟨safe,gg⟩ := good μ h s
    have win : score μ p q c c < score μ p q c b := by rw [hu,hv]; exact choose.2
    rcases gg with ⟨eq,B,C⟩|⟨_,C⟩
    · by_cases ib : i=b
      · subst i; rw [Equiv.swap_apply_left]
        rcases eq_or_ne j b with rfl|jb
        · exact eq.le
        rcases eq_or_ne j c with rfl|jc
        · exact le_rfl
        exact (B j ⟨jb,jc⟩).trans_eq eq
      by_cases ic : i=c
      · subst i; rw [Equiv.swap_apply_right]
        rcases eq_or_ne j b with rfl|jb
        · exact le_rfl
        rcases eq_or_ne j c with rfl|jc
        · exact win.le
        linarith only [C j ⟨jb,jc⟩,win]
      rw [Equiv.swap_apply_of_ne_of_ne ib ic]
      exact safe i ⟨ib,ic⟩ j
    exact (win.not_ge (C b)).elim
  apply closeTwo p q tiles (Equiv.refl _)
  rintro μ h ⟨⟨s,hy,hz⟩,hu,hv⟩ i j
  obtain ⟨safe,gg⟩ := good μ h s
  change score μ p q i j ≤ score μ p q i i
  by_cases ib : i=b
  · subst i
    rcases gg with ⟨eq,B,_⟩|⟨B,_⟩
    · rcases eq_or_ne j b with rfl|jb
      · exact le_rfl
      rcases eq_or_ne j c with rfl|jc
      · exact eq.ge
      exact B j ⟨jb,jc⟩
    exact B j
  by_cases ic : i=c
  · subst i
    rcases gg with ⟨eq,_,C⟩|⟨_,C⟩
    · have win : score μ p q c b ≤ score μ p q c c := by
        by_contra! bad
        exact choose ⟨hy.symm.trans (eq.trans hz),hv.symm.trans_lt (bad.trans_eq hu)⟩
      rcases eq_or_ne j b with rfl|jb
      · exact win
      rcases eq_or_ne j c with rfl|jc
      · exact le_rfl
      linarith only [C j ⟨jb,jc⟩,win]
    exact C j
  exact safe i ⟨ib,ic⟩ j

structure CoreData (μ : Profile n) (a b c : Fin n) (p : Row n) (u : Part) : Prop where
  tie : val μ b (p b) = val μ b (p c)
  top : val μ c (p b) ≤ val μ c (p c)
  cost : ∀ i, i=b ∨ i=c → ∀ j, ordinary b c j →
    4 * val μ i (p j) + val μ i u ≤ 4 * val μ i (p b)
  rest : ∀ i, ordinary b c i →
    val μ i (p c) + val μ i u ≤ val μ i (p i) ∧
    ((μ i = μ a ∧ ∀ j, j ≠ c → val μ i (p j) ≤ val μ i (p i)) ∨
     ∀ j, j ≠ i → j ≠ c → val μ i (p j) + val μ i u ≤ val μ i (p i))

lemma happy {p q : Row n} {u : Part} (h : is_cake_profile μ) (main : CoreData μ a b c p u)
    (leg : Legal u q) (bon : Prize μ a b c u q) : Good μ p q b c := by
  constructor
  · intro i hi j
    unfold score
    obtain ⟨ic,other⟩ := main.rest _ hi
    by_cases jc : j=c
    · subst j
      linarith only [ic,leg.le h i c,nn μ i (q i)]
    rcases other with ⟨copy,w⟩|w
    · have B := bon.1 i hi j jc
      unfold TwoIntervals.val at B
      rw [←copy] at B
      exact add_le_add (w j jc) B
    rcases eq_or_ne j i with rfl|ji
    · exact le_rfl
    linarith only [w j ji jc,leg.le h i j,nn μ i (q i)]
  rcases bon.2 with ⟨eq,B,C⟩|⟨B,C⟩
  · refine Or.inl ⟨by unfold score; rw [main.tie,eq],?_,?_⟩
    · intro j hj
      unfold score
      linarith only [B j hj,eq,main.cost b (.inl rfl) j hj]
    intro j hj
    unfold score
    linarith only [C j hj,main.top,main.cost c (.inr rfl) j hj]
  refine Or.inr ⟨fun j => add_le_add ?_ (B j),fun j => add_le_add ?_ (C j)⟩
  · rcases eq_or_ne j b with rfl|jb
    · exact le_rfl
    rcases eq_or_ne j c with rfl|jc
    · exact main.tie.ge
    linarith only [main.cost b (.inl rfl) j ⟨jb,jc⟩, nn μ b u]
  rcases eq_or_ne j b with rfl|jb
  · exact main.top
  rcases eq_or_ne j c with rfl|jc
  · exact le_rfl
  linarith only [main.cost c (.inr rfl) j ⟨jb,jc⟩,main.top,nn μ c u]

def shorten (p : Row n) (c : Fin n) (y : ℝ) := Function.update p c ((p c).1,y)
def tail (p : Row n) (c : Fin n) (y : ℝ) := (y,(p c).2)

lemma pack {p q : Row n} (base : Legal (0,1) p) {y : ℝ} (l : (p c).1 ≤ y)
    (_r : y ≤ (p c).2) (gap : Legal (tail p c y) q) (o : Fin n → Fin n) :
    Tiles 0 1 (box (shorten p c y) o + box q o) := by
  let f (i : Fin n) := ({(o i,shorten p c y i)} : Bag n) +
    if i=c then box q o else 0
  have E : ∑ i, f i = box (shorten p c y) o + box q o := by
    simp only [f,Finset.sum_add_distrib]
    simp [box]
  rw [←E]
  apply base.1
  intro i
  by_cases ic : i=c
  · subst i
    simp only [f,shorten,Function.update_self]
    exact (tileOne ((p c).1,y) (o c) l).join (gap.1.tiles (fun j => (gap.2 j).2.1) o)
  simp only [f,shorten,Function.update_of_ne ic,if_neg ic,add_zero]
  exact tileOne _ _ (base.2 i).2.1

def reserve (μ : Profile n) (a b c : Fin n) (p : Row n) :=
  ∀ i, ordinary b c i → val μ i (p c) ≤ val μ i (p i) ∧
    ((μ i = μ a ∧ ∀ j, j ≠ c → val μ i (p j) ≤ val μ i (p i)) ∨
     ∀ j, j ≠ i → j ≠ c → val μ i (p j) + val μ i (p c) ≤ val μ i (p i))

def splitOK (μ : Profile n) (b c : Fin n) (p : Row n) :=
  ∀ i, i=b ∨ i=c → val μ i (p b) ≤ val μ i (p c) ∧
    ∀ j, ordinary b c j → 4 * val μ i (p j) + val μ i (p c) ≤ 5 * val μ i (p b)

lemma assemble {p : Row n} (bc : b ≠ c) {y : ℝ} (l : (p c).1 ≤ y)
    (r : y ≤ (p c).2) (h : is_cake_profile μ)
    (ok : splitOK μ b c p) (safe : reserve μ a b c p)
    (tie : val μ b ((p c).1,y) = val μ b (p b))
    (top : val μ c (p b) ≤ val μ c ((p c).1,y)) :
    CoreData μ a b c (shorten p c y) (tail p c y) := by
  have sum (i) : val μ i ((p c).1,y) + val μ i (tail p c y) = val μ i (p c) :=
    splitval h i l r
  refine ⟨?_,?_,?_,?_⟩
  · simp only [shorten,Function.update_of_ne bc,Function.update_self,tie]
  · simpa only [shorten,Function.update_of_ne bc,Function.update_self] using top
  · intro i hi j hj
    rw [show shorten p c y j=p j from Function.update_of_ne hj.2 _ _,
        show shorten p c y b=p b from Function.update_of_ne bc _ _]
    have H := (ok _ hi).2 j hj
    have hiSum := sum i
    rcases hi with rfl|rfl
    · linarith only [H,hiSum,tie]
    linarith only [H,hiSum,top]
  intro i hi
  obtain ⟨cap,rest⟩ := safe _ hi
  simp only [shorten,Function.update_self,Function.update_of_ne hi.2]
  refine ⟨(sum i).trans_le cap,?_⟩
  rcases rest with ⟨copy,ord⟩|ord
  · refine .inl ⟨copy,?_⟩
    intro j jc
    rw [Function.update_of_ne jc]
    exact ord _ jc
  right
  intro j ji jc
  rw [Function.update_of_ne jc]
  linarith only [sum i,ord j ji jc,nn μ i ((p c).1,y)]

lemma ready {p : Row n} (base : Legal (0,1) p) (a : Fin n) (bc : b ≠ c) {y : ℝ}
    (l : (p c).1 ≤ y) (r : y ≤ (p c).2)
    (main : ∀ μ, is_cake_profile μ → P μ → CoreData μ a b c (shorten p c y) (tail p c y)) :
    Win P (8+4+n+n+n) := by
  apply prizes (d:=8) a bc (tail p c y) r (base.2 c).2.2
  intro q g
  apply select (d:=0) _ _ bc (pack base l r g)
  exact fun μ h e => happy h (main _ h e.1) g e.2

lemma reverseRoles {p : Row n} (_bc : b ≠ c) (ok : splitOK μ b c p)
    (safe : reserve μ a b c p) :
    splitOK μ c b (p ∘ Equiv.swap b c) ∧ reserve μ a c b (p ∘ Equiv.swap b c) := by
  have change (i : Fin n) (hi : ordinary c b i) : Equiv.swap b c i = i :=
    Equiv.swap_apply_of_ne_of_ne hi.2 hi.1
  constructor
  · intro i hi
    simp only [Function.comp_apply,Equiv.swap_apply_right,Equiv.swap_apply_left]
    have eq := ok _ hi.symm
    refine ⟨eq.1,?_⟩
    intro j hj
    rw [change _ hj]
    exact eq.2 _ ⟨hj.2,hj.1⟩
  intro i hi
  simp only [Function.comp_apply,Equiv.swap_apply_left,change _ hi]
  have s := safe i ⟨hi.2,hi.1⟩
  refine ⟨s.1,?_⟩
  rcases s.2 with ⟨copy,h⟩|h
  · refine Or.inl ⟨copy,?_⟩
    intro j jb
    exact h _ (by simpa using (show Equiv.swap b c j ≠ Equiv.swap b c b from
      (Equiv.swap b c).injective.ne jb))
  right
  intro j ji jb
  exact h _ (fun f => ji ((Equiv.swap b c).injective (f.trans (change i hi).symm)))
    (by simpa using (show Equiv.swap b c j ≠ Equiv.swap b c b from
      (Equiv.swap b c).injective.ne jb))

lemma trim (a : Fin n) (bc : b ≠ c) (p : Row n) (base : Legal (0,1) p)
    (v w : ℝ)
    (pre : ∀ μ, is_cake_profile μ → P μ → splitOK μ b c p ∧ reserve μ a b c p ∧
      val μ b (p b) = v ∧ val μ c (p b) = w) :
    Win P (8+4+n+n+n+2) := by
  have l := (base.2 c).2.1
  have r : (p c).2 ≤ 1 := (base.2 c).2.2
  apply mark b l r v
  · intro μ h z
    have ve := pre _ h z
    rw [←ve.2.2.1]
    exact ⟨nn μ _ _,(ve.1 _ (.inl rfl)).1⟩
  intro x lx xr
  apply mark c l r w
  · rintro μ h ⟨z,_⟩
    have ve := pre _ h z
    rw [←ve.2.2.2]
    exact ⟨nn μ _ _,(ve.1 _ (.inr rfl)).1⟩
  intro y ly yr
  rcases le_total y x with yx|xy
  · apply ready base a bc lx xr
    rintro μ h ⟨⟨z,X⟩,Y⟩
    obtain ⟨ok,safe,vb,wc⟩ := pre _ h z
    apply assemble bc lx xr h ok safe (X.trans vb.symm)
    rw [wc,←Y]
    exact inside h _ (p:=((p c).1,y)) le_rfl yx
  let t := p ∘ Equiv.swap b c
  have tb : t b = p c := by simp [t]
  have tc : t c = p b := by simp [t]
  apply ready (base.perm (Equiv.swap b c)) a bc.symm
    (show (t b).1 ≤ y by rwa [tb]) (show y ≤ (t b).2 by rwa [tb])
  rintro μ h ⟨⟨z,X⟩,Y⟩
  obtain ⟨ok,safe,vb,wc⟩ := pre _ h z
  obtain ⟨ok',safe'⟩ := reverseRoles bc ok safe
  apply assemble bc.symm (show (t b).1 ≤ y by rwa [tb]) (show y ≤ (t b).2 by rwa [tb]) h ok' safe'
  · rw [tb,tc,Y,wc]
  · rw [tb,tc,vb,←X]
    exact inside h _ (p:=((p c).1,x)) le_rfl xy

def FitsTable (b c : Fin n) (D : Finset (Fin n)) (V : Fin n → Fin n → ℝ)
    (r : Equiv.Perm (Fin n)) :=
    ((∀ i, i=b ∨ i=c ∨ i ∈ D → ∀ j, V i (r j) ≤ V i (r i)) ∨
     ((∀ i, i=b ∨ i=c → V i (r b) ≤ V i (r c) ∧
        ∀ j, j ≠ b → j ≠ c → 4*V i (r j) + V i (r c) ≤ 5*V i (r b)) ∧
      (∀ i ∈ D, i ≠ b → i ≠ c → V i (r c) ≤ V i (r i) ∧
        ∀ j, j ≠ i → j ≠ c → V i (r j) + V i (r c) ≤ V i (r i))))

def Promise (a b c : Fin n) (D : Finset (Fin n)) (μ : Profile n) :=
  (∀ i, i ≠ b → i ≠ c → i ∉ D → μ i = μ a) ∧
  ∀ t : ℕ → ℝ, Line (0,1) n t →
    (∀ i j : Fin n, val μ a (cell t i) = val μ a (cell t j)) →
    ∃ r, FitsTable b c D (fun i j => val μ i (cell t j)) r

lemma sameTable (D : Finset (Fin n)) (V W : Fin n → Fin n → ℝ)
    (eq : ∀ i, i=b ∨ i=c ∨ i ∈ D → ∀ j, V i j = W i j) (r : Equiv.Perm (Fin n))
    (ok : FitsTable b c D V r) : FitsTable b c D W r := by
  rcases ok with one|⟨two,three⟩
  · left
    intro i hi j
    rw [←eq i hi,←eq i hi]
    exact one i hi j
  right
  constructor
  · intro i hi
    have e := eq i (hi.imp_right Or.inl)
    simp only [←e]
    exact two i hi
  intro i hi ib ic
  have e := eq i (.inr (.inr hi))
  simp only [←e]
  exact three i hi ib ic

lemma start (a : Fin n) (bc : b ≠ c) (D : Finset (Fin n)) :
    Win (Promise a b c D) (n * D.card + 6*n + 14) := by
  let I := insert b (insert c D)
  let S := I ×ˢ (univ : Finset (Fin n))
  have inc (i) (h : i=b ∨ i=c ∨ i ∈ D) (j : Fin n) : (i,j) ∈ S := by simpa [S,I] using h
  have im : I.card ≤ D.card+2 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _))
  have len : S.card ≤ (D.card+2)*n := by
    simp only [S,card_product,card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ im
  have bd : 8+4+n+n+n+2+S.card+n ≤ n*D.card+6*n+14 := by
    rw [add_mul,Nat.mul_comm D.card n] at len
    omega
  apply longer bd
  apply grid (Nat.zero_lt_of_lt a.isLt) a (0,1) zero_le_one le_rfl
  intro t e
  apply collect S Prod.fst (fun z => cell t z.2)
  intro v
  let V (i j) := v (i,j)
  have E (μ : Profile n)
      (eq : ∀ z ∈ S, val μ z.1 (cell t z.2) = v z) :
      ∀ i, i=b ∨ i=c ∨ i ∈ D → ∀ j, val μ i (cell t j) = V i j :=
    fun i hi j => eq (i,j) (inc i hi j)
  by_cases havePlan : ∃ r, FitsTable b c D V r
  case neg =>
    apply empty _ a
    rintro μ _ ⟨⟨h,eq⟩,ev⟩
    obtain ⟨r,w⟩ := h.2 _ e eq
    exact havePlan ⟨r,sameTable _ _ _ (E μ ev) r w⟩
  obtain ⟨r,H⟩ := havePlan
  let p := (cell t : Row n) ∘ r
  have base : Legal (0,1) p := e.legal.perm r
  rcases H with one|⟨two,three⟩
  · apply closeOne p (base.1.tiles (fun j => (base.2 j).2.1))
    rintro μ _ ⟨⟨h,eq⟩,ev⟩ i j
    by_cases hi : i=b ∨ i=c ∨ i ∈ D
    · change val μ i (cell t (r j)) ≤ val μ i (cell t (r i))
      rw [E μ ev i hi,E μ ev i hi]
      exact one i hi j
    push Not at hi
    have copy := h.1 i hi.1 hi.2.1 hi.2.2
    unfold TwoIntervals.val
    rw [copy]
    exact (eq _ _).le
  apply trim a bc p base (V b (r b)) (V c (r b))
  rintro μ _ ⟨⟨h,eq⟩,ev⟩
  have get (i) (hi : i=b ∨ i=c ∨ i ∈ D) (j) : val μ i (p j) = V i (r j) :=
    E μ ev i hi _
  refine ⟨?_,?_,get b (.inl rfl) b,get c (.inr (.inl rfl)) b⟩
  · intro i hi
    have f := get i (hi.imp_right Or.inl)
    simp only [f]
    exact ⟨(two i hi).1,fun j hj => (two i hi).2 j hj.1 hj.2⟩
  intro i hi
  by_cases hd : i ∈ D
  · have f := get i (.inr (.inr hd))
    simp only [f]
    exact ⟨(three i hd hi.1 hi.2).1,.inr (three i hd hi.1 hi.2).2⟩
  have copy := h.1 i hi.1 hi.2 hd
  refine ⟨?_,.inl ⟨copy,?_⟩⟩
  · unfold TwoIntervals.val
    rw [copy]
    exact (eq _ _).le
  intro j _
  unfold TwoIntervals.val
  rw [copy]
  exact (eq _ _).le
end
end CakeRivals

theorem cake_two_rivals_query_bound {n : ℕ} (a b c : Fin n) (bc : b ≠ c)
    (D : Finset (Fin n)) :
    ∃ p : RwCakeProtocol n, rw_cake_queries_le (n * D.card + 6*n + 14) p ∧
      ∀ μ : Fin n → MeasureTheory.Measure ℝ, is_cake_profile μ →
      ((∀ i, i ≠ b → i ≠ c → i ∉ D → μ i = μ a) ∧
       ∀ t : ℕ → ℝ, t 0 = 0 ∧ t n = 1 ∧ (∀ k < n, t k ≤ t (k+1)) →
        let V (i j : Fin n) := (μ i).real (Set.Icc (t j.val) (t (j.val+1)))
        (∀ i j, V a i = V a j) → ∃ r : Equiv.Perm (Fin n),
          (∀ i, i=b ∨ i=c ∨ i ∈ D → ∀ j, V i (r j) ≤ V i (r i)) ∨
          ((∀ i, i=b ∨ i=c → V i (r b) ≤ V i (r c) ∧
            ∀ j, j ≠ b → j ≠ c → 4*V i (r j) + V i (r c) ≤ 5*V i (r b)) ∧
           (∀ i ∈ D, i ≠ b → i ≠ c → V i (r c) ≤ V i (r i) ∧
            ∀ j, j ≠ i → j ≠ c → V i (r j) + V i (r c) ≤ V i (r i)))) →
      rw_cake_envy_free_intervals 2 μ p := by
  exact CakeRivals.start a bc D
