import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeFourAffineLineQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsInitialGapQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeTwoStockMarginQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeCountableFieldReduction
import AFTD.Kb.GameTheoryEconomics.CakeCountableOrderAutomorphismCriterion
import AFTD.Kb.GameTheoryEconomics.CakeTwoIntervalsOrderedFieldCriterion
import AFTD.Kb.GameTheoryEconomics.BoundedEnvyFreeTwoIntervalsThree
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.RwCakeEnvyFreeIntervals
import AFTD.Kb.GameTheoryEconomics.CakePieceValue
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt

/-!
# cake_two_rivals_infinitesimal_criterion

Topic: fair_division   Node: 4d6d40bd72ab

Provenance: original. Related work: OP-4191, session 7, IN-2682. Combines the sign transfer of cake_two_intervals_ordered_field_criterion, with repeated observations synchronized, the history in cake_four_affine_line_query_bound and the two-rival initial-score construction. Experiments 76560, 76583, 76604 and 76626. See https://rainwangphy.github.io/aftd-platform/blog/2026-12-23-op-4191/ and https://arxiv.org/abs/2405.14068.

For every positive natural n (implicit, with hypothesis 0 < n), the following two assertions are equivalent.
First, there exist a natural number T and a deterministic cake protocol p for n+2 agents, using at most T queries on every path, such that for every cake profile μ of n+2 atomless probability measures on the unit interval, if μ(j.succ.succ)=μ(k.succ.succ) for every j,k in Fin n, then p gives a complete envy-free allocation of at most two intervals per agent on every legal run.
Second, take any countable linearly ordered field K and family E indexed by Fin (n+2) of order automorphisms of K. Suppose E(j.succ.succ) is the identity for all j in Fin n and each E_i fixes 0 and 1. Define V(i,j) for i,j in Fin (n+2) by E_i((j.val+1)/(n+2)) − E_i(j.val/(n+2)), using natural-number addition before casting to K, with division in K. Assume there exists an index H in Fin (n+2) satisfying all three conditions below, where indices i,S,j are in Fin (n+2) and a rival index i means i=0 or i=1.
(1) For every rival i and every j distinct from H, V(i,j) < V(i,H).
(2) There exists S distinct from H such that for every rival i and every j distinct from both H and S, 2V(i,j) < V(i,H)+V(i,S).
(3) For every S distinct from H and every positive natural m there exist a rival i and an index j distinct from both H and S with m times (V(i,H)+V(i,S)−2V(i,j)) strictly less than 3 in K.
Then there are a natural number k, a sequence t from the natural numbers into K and an owner map o from Fin k to Fin (n+2). They satisfy t(0)=0 and t(k)=1, t(l) ≤ t(l+1) for l<k, and each owner has at most two indices. For every i,j in Fin (n+2) the sum over l in Fin k with o(l)=j of E_i(t(l.val+1))−E_i(t(l.val)) is at most the corresponding sum with o(l)=i.
-/

namespace CakeThin
open CakeBack TwoIntervals Set MeasureTheory
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2600
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {N n d : ℕ} {F : Fin N → K → K} {l : List (K × ℝ)} {s : Table K N}
  {r : Fin N → Fin N}

def Same {α : Type} (r : Fin N → Fin N) (f : Fin N → α) := ∀ i, f (r i) = f i

lemma dup (h : Fits d l) (a : Log F s l) (eq : Same r F) {μ : TwoIntervals.Profile N}
    (g : Matches s μ) : Matches s (μ ∘ r) := by
  have e (i : Fin N) (p) (hp : p ∈ s) : p.2.2 (r i) = p.2.2 i := by
    have u := (a.2.2 _ hp).2 (r i)
    rw [eq i] at u
    have v := (a.2.2 _ hp).2 i
    exact le_antisymm ((aligned h u v).mp le_rfl) ((aligned h v u).mp le_rfl)
  intro i p hp q hq
  change val μ (r i) _ = _
  rw [g _ _ hp _ hq,e i p hp,e i q hq]

def runsWith (r : Fin N → Fin N) (s : Table K N) (p : RwCakeProtocol N) :=
  ∀ μ, is_cake_profile μ → Matches s μ → Same r μ → rw_cake_envy_free_intervals 2 μ p

def cost (N : ℕ) : ℕ → ℕ
  | 0 => reserve N + (2*N+1)*(N+1)
  | j+1 => cost N j + (N+1) + 1 + (N+1)

lemma atLeaf (good : Valid F) (eq : Same r F) (idp : ∀ i, r (r i) = r i)
    (a : Log F s l) (h : Fits (cost N 0) l)
    (k : ℕ) (t : ℕ → ℝ) (o : Fin k → Fin N) (w : runsWith r s (.leaf k t o)) :
    Solved F := by
  have take {μ} (hm : is_cake_profile μ) (he : Matches s μ) :
      rw_cake_envy_free_intervals 2 (μ ∘ r) (.leaf k t o) :=
    w _ (fun i => hm (r i)) (dup h a eq he) (fun i => congrArg μ (idp i))
  obtain ⟨μ,hm,he⟩ := realize good h a
  have cert := take hm he
  rw [rw_cake_envy_free_intervals] at cert
  have kmax : k ≤ 2*N := by
    have b := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => cert.2.2.2.1 i)
    rw [Finset.sum_card_fiberwise_eq_card_filter] at b
    simpa [Nat.mul_comm] using b
  have budget : reserve N + (k+1)*(N+1) ≤ cost N 0 :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ kmax)) _
  obtain ⟨m,S,x,u,h',a',sub,mem⟩ := positions (k+1) t a (weaken h budget)
  apply CakeBack.leaf good a' h' k t o
  intro ν hn g
  have win := take hn (mono_table sub g)
  have f := dup h' a' eq g
  rw [rw_cake_envy_free_intervals] at win ⊢
  refine ⟨win.1,win.2.1,win.2.2.1,win.2.2.2.1,?_⟩
  have pay (i j) : cake_piece_value ν k t o i j = cake_piece_value (ν ∘ r) k t o i j := by
    unfold cake_piece_value
    apply Finset.sum_congr rfl
    intro b _
    split
    · exact (g i _ (mem b.val (by omega)) _ (mem (b.val+1) (by omega))).trans
        (f i _ (mem b.val (by omega)) _ (mem (b.val+1) (by omega))).symm
    rfl
  intro i j
  rw [pay,pay]
  exact win.2.2.2.2 i j

lemma play (good : Valid F) (eq : Same r F) (idp : ∀ i, r (r i) = r i) (q : ℕ) (p : RwCakeProtocol N)
    (a : Log F s l) (h : Fits (cost N q) l)
    (w : runsWith r s p) (b : rw_cake_queries_le q p) : Solved F := by
  induction q generalizing s l p with
  | zero =>
    cases p with
    | leaf k t o => exact atLeaf good eq idp a h k t o w
    | eval | cut => simp [rw_cake_queries_le] at b
  | succ q ih =>
    rw [cost] at h
    cases p with
    | leaf k t o =>
      have m (j) : cost N 0 ≤ cost N j := by
        induction j with
        | zero => exact le_rfl
        | succ j e => rw [show cost N (j+1) = cost N j + (N+1) + 1 + (N+1) from rfl]; omega
      exact atLeaf good eq idp a (weaken h (by have := m q; omega)) k t o w
    | eval i x y next =>
      rw [rw_cake_queries_le] at b
      obtain ⟨X,l',S,u,g,z,sub,e,_⟩ := observeR a h x
      obtain ⟨Y,m,T,v,g',z',sub',e',_⟩ :=
        observeR z (weaken g (Nat.le_succ _)) y
      refine ih _ z' g' ?_ (b (max 0 (v i-u i)))
      intro μ hm ht dup0
      have hs := w μ hm (mono_table (sub.trans sub') ht) dup0
      have r : (μ i).real (Icc x y) = max 0 (v i-u i) := ht i _ (sub' e) _ e'
      rw [rw_cake_envy_free_intervals,r] at hs
      exact hs
    | cut i x r next =>
      rw [rw_cake_queries_le] at b
      obtain ⟨X,l',S,u,g,z,sub,e,_⟩ := observeR a h x
      by_cases ok : x ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1-u i
      · obtain ⟨y,m,T,g',z',sub',xy,yo,me⟩ := cmark good z i e g r ok.1 ok.2.1 ok.2.2
        refine ih _ z' g' ?_ (b (some y))
        intro μ hm ht dup0
        have hs := w μ hm (mono_table (sub.trans sub') ht) dup0
        rw [rw_cake_envy_free_intervals] at hs
        exact hs.1 y xy yo (me μ ht)
      refine ih _ z (weaken g (by omega)) ?_ (b none)
      intro μ hm ht dup0
      have hs := w μ hm (mono_table sub ht) dup0
      rw [rw_cake_envy_free_intervals] at hs
      apply hs.2
      intro y xy yo vr
      apply ok
      have := (hm i).1
      have hi : u i ≤ 1 := (aligned g ((z.2.2 _ e).2 i) (z.2.2 _ z.2.1).1).mp
        ((good i).2.2.2.1 X).2
      have c : (μ i).real (Icc x 1) = max 0 (1-u i) := ht i _ e _ z.2.1
      rw [max_eq_right (sub_nonneg.mpr hi)] at c
      rw [← vr,← c]
      exact ⟨xy.trans yo,measureReal_nonneg,
        measureReal_mono (Icc_subset_Icc le_rfl yo)⟩

lemma viewK (k : ℕ) (t : ℕ → K) (a : Log F s l) (h : Fits (d+k*(N+1)) l) :
    ∃ (m : List (K × ℝ)) (S : Table K N) (x : ℕ → ℝ) (u : ℕ → Fin N → ℝ),
      Fits d m ∧ Log F S m ∧ s ⊆ S ∧ ∀ j < k, (t j,x j,u j) ∈ S := by
  induction k generalizing s l with
  | zero => exact ⟨l,s,fun _ => 0,fun _ _ => 0,by simpa using h,a,Finset.Subset.refl _,by simp⟩
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc] at h
    obtain ⟨b,m,S,v,g,z,sub,mem,_⟩ := observeK a h (t k)
    obtain ⟨m',S',x,u,g',z',sub',mem'⟩ := ih z g
    refine ⟨m',S',Function.update x k b,Function.update u k v,g',z',sub.trans sub',?_⟩
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with e|e
    · rw [Function.update_of_ne e.ne,Function.update_of_ne e.ne]
      exact mem' j e
    subst j
    rw [Function.update_self,Function.update_self]
    exact sub' mem

open CakeOrbit
def rival (i : A n) := i=0 ∨ i=1
def Lead (v : A n → A n → K) (H : A n) :=
  ∀ i, rival i → ∀ j, j≠H → v i j < v i H
def Gain (v : A n → A n → K) (H S : A n) :=
  ∀ i, rival i → ∀ j, j≠H → j≠S → 2*v i j < v i H+v i S
def Narrow (v : A n → A n → K) :=
  ∃ H, Lead v H ∧ (∃ S, S≠H ∧ Gain v H S) ∧
    ∀ S, S≠H → ∀ m : ℕ, 0 < m →
      ∃ i, rival i ∧ ∃ j, j≠H ∧ j≠S ∧ (m:K)*(v i H+v i S - 2*v i j) < 3

structure Reflect (v : A n → A n → K) (w : A n → A n → ℝ) (m : ℕ) : Prop where
  ord : ∀ i j k, v i j ≤ v i k ↔ w i j ≤ w i k
  gain : ∀ i H S j, 2*v i j < v i H+v i S ↔ 2*w i j < w i H+w i S
  big : ∀ i H S j, 3 ≤ (m:K)*(v i H+v i S - 2*v i j) →
                    3 ≤ (m:ℝ)*(w i H+w i S - 2*w i j)

lemma times {z : K × ℝ} (hz : z ∈ forms (coeff d) l) (m : ℕ) :
    ((m:K)*z.1,(m:ℝ)*z.2) ∈ forms (coeff (d+2*m)) l := by
  induction m with
  | zero => rw [Nat.cast_zero,Nat.cast_zero,zero_mul,zero_mul,Nat.mul_zero,Nat.add_zero]; exact form_zero d l
  | succ m ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    convert CakeBack.plus ih (forms_mono (coeff_mon (Nat.le_add_right _ _)) l hz) using 1
    ext <;> simp [add_mul]

lemma reflect {v : A n → A n → K} {w : A n → A n → ℝ} {m : ℕ}
    (h : Fits (4+2*m) l) (one : ((1:K),(1:ℝ)) ∈ l)
    (z : ∀ i j, (v i j,w i j) ∈ forms (coeff 1) l) : Reflect v w m := by
  have h1 : Fits 1 l := weaken h (by omega)
  have h3 : Fits 3 l := weaken h (by omega)
  have add (i j k) := CakeBack.plus (z i j) (z i k)
  refine ⟨fun i j k => h1 _ (z i j) _ (z i k),?_,?_⟩
  · intro i H S j
    rw [two_mul,two_mul,lt_iff_not_ge,lt_iff_not_ge]
    exact not_congr (h3 _ (add i H S) _ (add i j j))
  intro i H S j
  have a := times (difference (add i H S) (add i j j)) m
  have b := CakeBack.plus (form_mem 0 one) (form_mem 0 one)
  have c := CakeBack.plus b (form_mem 2 one)
  have cmp := h _ (forms_mono (coeff_mon (Nat.le_add_right 4 (2*m))) _ c) _ a
  change 1 + 1 + 1 ≤ (m:K) * (v i H+v i S - (v i j+v i j)) ↔
    1 + 1 + 1 ≤ (m:ℝ) * (w i H+w i S - (w i j+w i j)) at cmp
  rw [two_mul,two_mul]
  norm_num at cmp
  exact cmp.mp

open CakeRivals

def refMap (a : A n) (i : A n) := if ordinary 0 1 i then a else i
lemma stable (a : A n) (i : A n) : refMap a (refMap a i) = refMap a i := by
  by_cases h : ordinary (0:A n) 1 i <;> simp [refMap,h]
lemma refEq {α : Type} {f : A n → α} {a : A n} :
    Same (refMap a) f ↔ ∀ j : Fin n, f j.succ.succ = f a := by
  constructor
  · intro h j
    simpa [refMap,std j] using (h j.succ.succ).symm
  intro h i
  unfold refMap
  split
  · rename_i hi
    obtain ⟨k,rfl⟩ := orig hi
    exact (h k).symm
  rfl

def marks (N : ℕ) (j : ℕ) : K := (j:K)/(N:K)
def scores (F : Fin N → K → K) (i j : Fin N) :=
  F i (marks N (j.val+1)) - F i (marks N j.val)

lemma mesh (h : 0<N) :
    marks (K:=K) N 0 = 0 ∧ marks (K:=K) N N = 1 ∧
    ∀ j : ℕ, marks (K:=K) N j ≤ marks N (j+1) := by
  have p : (0:K)<N := by exact_mod_cast h
  refine ⟨by simp [marks],div_self p.ne',?_⟩
  intro j
  apply div_le_div_of_nonneg_right _ p.le
  exact_mod_cast Nat.le_succ j

lemma shadow (F : A n → K → K) (a : A n) (good : Valid F)
    (copies : ∀ j : Fin n, F j.succ.succ = F a)
    (equal : ∀ i j, scores F a i = scores F a j) (bad : ¬ Solved F) (m q : ℕ) :
    ∃ (x : ℕ → ℝ) (w : A n → A n → ℝ), Line (0,1) (n+2) x ∧
      Reflect (scores F) w m ∧
      ¬ Win (fun μ => CakeInitial.Table μ a (cell x) (w 0) (w 1)) q := by
  let s₀ : Table K (n+2) := {(0,0,fun _ => 0),(1,1,fun _ => 1)}
  have a₀ : Log F s₀ [(0,0),(1,1)] := by
    refine ⟨by simp [s₀],by simp [s₀],?_⟩
    intro p hp'
    simp [s₀] at hp'
    rcases hp' with rfl|rfl
    · simp [(good _).2.1]
    simp [(good _).2.2.1]
  let t := marks (K:=K) (n+2)
  obtain ⟨z,o,inc⟩ := mesh (K:=K) (show 0<n+2 by omega)
  obtain ⟨l,s,x,u,h,g,_,mem⟩ := viewK (d:=4+2*m+cost (n+2) q) (n+2+1) t a₀ (start _)
  have z' : ((0:K),(0:ℝ)) ∈ l := (g.2.2 _ g.1).1
  have o' : ((1:K),(1:ℝ)) ∈ l := (g.2.2 _ g.2.1).1
  have pt (j) (hj : j≤n+2) : (t j,x j) ∈ l := (g.2.2 _ (mem j (by omega))).1
  have fv (i j) (hj : j≤n+2) : (F i (t j),u j i) ∈ l := (g.2.2 _ (mem j (by omega))).2 i
  have line : Line (0,1) (n+2) x := by
    refine ⟨le_antisymm ((aligned h (pt 0 (by omega)) z').mp z.le)
      ((aligned h z' (pt 0 (by omega))).mp z.ge),
      le_antisymm ((aligned h (pt _ le_rfl) o').mp o.le)
      ((aligned h o' (pt _ le_rfl)).mp o.ge),?_⟩
    intro j hj
    exact (aligned h (pt j hj.le) (pt (j+1) hj)).mp (inc j)
  let w (i j : A n) := u (j.val+1) i - u j.val i
  have comp : Reflect (scores F) w m := by
    apply reflect (weaken h (Nat.le_add_right _ _)) o'
    intro i j
    exact difference (form_mem 0 (fv i _ j.isLt)) (form_mem 0 (fv i _ j.isLt.le))
  refine ⟨x,w,line,comp,?_⟩
  rintro ⟨p,b,hp⟩
  apply bad
  apply play good (refEq.mpr copies) (stable a) q p g (weaken h (Nat.le_add_left _ _)) _ b
  intro μ hm ht hc
  have link (i j : A n) : val μ i (cell x j) = w i j := by
    have pos := (aligned h (fv i _ j.isLt.le) (fv i _ j.isLt)).mp ((good i).1 (inc j.val))
    exact (ht i _ (mem j.val (by omega)) _ (mem (j.val+1) (by omega))).trans
      (max_eq_right (sub_nonneg.mpr pos))
  apply hp μ hm
  refine ⟨⟨refEq.mp hc,?_⟩,link 0,link 1⟩
  intro i j
  rw [link,link]
  exact le_antisymm ((comp.ord a i j).mp (equal _ _).le) ((comp.ord a j i).mp (equal _ _).le)

lemma positive {A₀ : A n} {p₀ : CakeRivals.Row (n+2)} (base : Legal (0,1) p₀)
    (w : A n → A n → ℝ)
    (fail : ¬ Win (fun μ => CakeInitial.Table μ A₀ p₀ (w 0) (w 1)) (0+(n+2)+(n+2)+(n+2)+2)) :
    ∃ H, Lead w H ∧ ∃ S, S≠H ∧ Gain w H S := by
  let B := w 0
  let C := w 1
  have table (μ) (_ : is_cake_profile μ) (e : CakeInitial.Table μ A₀ p₀ B C) := e
  have bc : (0:A n) ≠ 1 := Fin.zero_ne_one
  by_cases direct : ∃ x y, x≠y ∧ (∀ j, B j ≤ B x) ∧ (∀ j, C j ≤ C y)
  · exfalso
    apply fail
    obtain ⟨x,y,ne,hx,hy⟩ := direct
    obtain ⟨π,l,r⟩ := pairPerm bc ne
    have legal := base.perm π
    apply closeOne _ (legal.1.tiles (fun j => (legal.2 j).2.1))
    intro μ h g i j
    obtain ⟨E,V,W⟩ := table μ h g
    by_cases ib : i=0
    · subst i
      simp only [Function.comp_apply,l,V]
      exact hx _
    by_cases ic : i=1
    · subst i
      simp only [Function.comp_apply,r,W]
      exact hy _
    obtain ⟨k,rfl⟩ := orig (show ordinary 0 1 i from ⟨ib,ic⟩)
    unfold TwoIntervals.val
    rw [E.same k]
    exact (E.equal _ _).le
  obtain ⟨H,_,h⟩ := Finset.univ.exists_max_image B ⟨0,Finset.mem_univ _⟩
  obtain ⟨J,_,j⟩ := Finset.univ.exists_max_image C ⟨0,Finset.mem_univ _⟩
  have same : H=J := by
    by_contra ne
    exact direct ⟨H,J,ne,fun _ => h _ (Finset.mem_univ _),fun _ => j _ (Finset.mem_univ _)⟩
  subst J
  have topB (i) (ne : i≠H) : B i < B H := by
    by_contra! le
    exact direct ⟨i,H,ne,fun k => (h k (Finset.mem_univ _)).trans le,fun _ => j _ (Finset.mem_univ _)⟩
  have topC (i) (ne : i≠H) : C i < C H := by
    by_contra! le
    exact direct ⟨H,i,ne.symm,fun _ => h _ (Finset.mem_univ _),fun k => (j k (Finset.mem_univ _)).trans le⟩
  obtain ⟨z,hz⟩ : ∃ z, z≠H := by
    by_cases e : (0:A n)=H
    · exact ⟨1,by rw [←e]; exact bc.symm⟩
    exact ⟨0,e⟩
  obtain ⟨U,u,bu⟩ := CakeInitial.topExcept B H z hz
  obtain ⟨V,v,cv⟩ := CakeInitial.topExcept C H z hz
  refine ⟨H,?_,?_⟩
  · rintro i (rfl|rfl)
    · exact topB
    exact topC
  by_cases first : 2*C V < C H + C U
  · refine ⟨U,u,?_⟩
    rintro i (rfl|rfl) k kh _ <;> dsimp only [B,C] at * <;> linarith only [first,topB U u,bu k kh,cv k kh]
  by_cases second : 2*B U < B H + B V
  · refine ⟨V,v,?_⟩
    rintro i (rfl|rfl) k kh _ <;> dsimp only [B,C] at * <;> linarith only [second,topC V v,bu k kh,cv k kh]
  exfalso
  apply fail
  apply CakeInitial.cutBoth A₀ bc base H U V u v (B U) (C V)
  intro μ h g
  obtain ⟨E,R,W⟩ := table μ h g
  have copies (i) (hi : ordinary 0 1 i) : μ i=μ A₀ := by
    obtain ⟨k,rfl⟩ := orig hi
    exact E.same k
  refine ⟨copies,E.equal,R _,W _,?_⟩
  simp only [R,W]
  exact ⟨(topB _ u).le,(topC _ v).le,bu,cv,le_of_not_gt first,le_of_not_gt second⟩

lemma obstruction (hn : 0<n) (F : A n → K → K) (a : A n) (good : Valid F)
    (copies : ∀ j : Fin n, F j.succ.succ = F a)
    (equal : ∀ i j, scores F a i = scores F a j) (bad : ¬ Solved F) :
    Narrow (scores F) := by
  obtain ⟨x,w,l,e,f⟩ := shadow F a good copies equal bad 1 (0+(n+2)+(n+2)+(n+2)+2)
  obtain ⟨H,top,S,sh,ga⟩ := positive l.legal w f
  have first : Lead (scores F) H := by
    intro i hi j hj
    exact lt_of_not_ge fun le => (top i hi j hj).not_ge ((e.ord i H j).mp le)
  refine ⟨H,first,⟨S,sh,fun i hi j hj js => (e.gain i H S j).mpr (ga i hi j hj js)⟩,?_⟩
  intro T th m hm
  by_contra! no
  obtain ⟨y,v,ll,ee,ff⟩ := shadow F a good copies equal bad m (limit n m)
  apply ff
  obtain ⟨π,h,t⟩ := pairPerm (show (0:A n) ≠ 1 from Fin.zero_ne_one) th.symm
  have help (i) (hi : rival i) (j) (hj : ordinary 0 1 j) :
      2*v i (π j) + 3*(1/(m:ℝ)) ≤ v i H + v i T := by
    have jh : π j ≠ H := by rw [←h]; exact π.injective.ne hj.1
    have jt : π j ≠ T := by rw [←t]; exact π.injective.ne hj.2
    have p : (0:ℝ) < m := by exact_mod_cast hm
    have g := ee.big i H T _ (no i hi _ jh jt)
    rw [mul_comm] at g
    have d := (div_le_iff₀ p).mpr g
    rw [← mul_div_assoc,mul_one]
    linarith only [d]
  apply solve hn hm a (ll.legal.perm π) ((v 0 H - v 0 T)/2)
  intro μ _ G
  obtain ⟨u,V,W⟩ := G
  refine ⟨⟨u.same,fun _ _ => u.equal _ _⟩,?_,?_,?_⟩
  · intro i hi j hj
    have g := help i hi j hj
    rcases hi with rfl|rfl
    · simpa only [Function.comp_apply,V,h,t] using g
    simpa only [Function.comp_apply,W,h,t] using g
  · exact div_nonneg (sub_nonneg.mpr ((ee.ord _ _ _).mp
      (first 0 (.inl rfl) T th).le)) (by norm_num)
  simp only [Function.comp_apply,V,h,t]
  ring

def Family (n : ℕ) (α : Type) (v : A n → α) :=
  ∀ j k : Fin n, v j.succ.succ = v k.succ.succ

def Test (n : ℕ) :=
  ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Countable K]
    (E : A n → K ≃o K), (∀ j : Fin n, E j.succ.succ = OrderIso.refl K) →
    (∀ i, E i 0 = 0 ∧ E i 1 = 1) →
    Narrow (scores (fun i => ⇑(E i))) → Solved (fun i => ⇑(E i))

def Uniform (n : ℕ) :=
  ∃ d, Win (fun μ : M n => Family n _ μ) d

lemma strict (hn : 0<n) [Countable K] (E : A n → K ≃o K)
    (copies : ∀ j : Fin n, E j.succ.succ = OrderIso.refl K)
    (fix : ∀ i, E i 0 = 0 ∧ E i 1 = 1) (alt : Uniform n ∨ Test n) :
    Solved (fun i => ⇑(E i)) := by
  let a := (⟨0,hn⟩ : Fin n).succ.succ
  let F (i : A n) := ⇑(E i)
  let G (i : A n) (x : K) := F i (max 0 (min 1 x))
  have g (i) : Monotone (F i) ∧ F i 0 = 0 ∧ F i 1 = 1 := ⟨(E i).monotone,fix i⟩
  have onto (i) (x : K) (l : 0≤x) (r : x≤1) : ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ F i y = x := by
    obtain ⟨y,e⟩ := (E i).surjective x
    exact ⟨y,(E i).le_iff_le.mp (by rw [(fix i).1,e]; exact l),
      (E i).le_iff_le.mp (by rw [(fix i).2,e]; exact r),e⟩
  have same (i : A n) (x) (l : 0 ≤ x) (r : x ≤ 1) : G i x = F i x := by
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
    obtain ⟨y,l,r,f⟩ := onto i x h e
    exact ⟨y,l,r,(same i y l r).trans f⟩
  have sameG (j : Fin n) : G j.succ.succ = G a := by
    funext x
    simp only [G,F,a,copies]
  have bound (j : ℕ) (hj : j≤n+2) : 0 ≤ marks (K:=K) (n+2) j ∧ marks (K:=K) (n+2) j ≤ 1 := by
    have p : 0 < ((n+2:ℕ):K) := by positivity
    exact ⟨div_nonneg (Nat.cast_nonneg j) p.le,(div_le_one p).mpr (by exact_mod_cast hj)⟩
  have sc : scores G = scores F := by
    funext i j
    unfold scores
    rw [same i _ (bound _ j.isLt).1 (bound _ j.isLt).2,
      same i _ (bound _ j.isLt.le).1 (bound _ j.isLt.le).2]
  have equal (i j) : scores G a i = scores G a j := by
    rw [sc]
    simp only [scores,a,F,copies,OrderIso.refl_apply,marks,Nat.cast_add_one]
    ring
  by_cases yes : Solved G
  · obtain ⟨m,t,o,z,u,inc,cnt,ef⟩ := yes
    have lo (j) (hj : j ≤ m) : 0 ≤ t j := by
      induction j with
      | zero => exact z.ge
      | succ j ih => exact (ih (by omega)).trans (inc j hj)
    have hi (j) (hj : j ≤ m) : t j ≤ 1 := by
      induction hj using Nat.decreasingInduction with
      | self => exact u.le
      | of_succ j h ih => exact (inc j h).trans ih
    change Solved F
    refine ⟨m,t,o,z,u,inc,cnt,?_⟩
    intro i j
    have e (r : Fin m) : G i (t (r.val+1)) - G i (t r.val) =
        F i (t (r.val+1)) - F i (t r.val) := by
      rw [same i _ (lo _ r.isLt) (hi _ r.isLt),same i _ (lo _ r.isLt.le) (hi _ r.isLt.le)]
    simpa only [e] using ef i j
  rcases alt with ⟨d,w⟩ | test
  · obtain ⟨x,v,_,_,bad⟩ := shadow G a valid sameG equal yes 1 d
    exfalso
    apply bad
    apply relax w
    intro μ _ t i j
    exact (t.1.same i).trans (t.1.same j).symm
  have condition := obstruction hn G a valid sameG equal yes
  rw [sc] at condition
  exact test K E copies fix condition

open CakeStrict
lemma descendCopies (hn : 0<n) [Countable K] (F : A n → K → K)
    (g : ∀ i, Regular (F i)) (copies : Family n _ F) (test : Test n) : Solved F := by
  let c := (⟨0,hn⟩ : Fin n).succ.succ
  let r := refMap c
  have eq : Same r F := refEq.mpr (fun j => copies j ⟨0,hn⟩)
  choose E₀ l b₀ proj using fun i => lift_map _ (g i)
  let E (i) := E₀ (r i)
  have a (i) : E i 0 = 0 := l (r i)
  have b (i) : E i 1 = 1 := b₀ (r i)
  have p (i) (x : L K) (lo : 0≤x) (hi : x≤1) : st (E i x) = F i (st x) :=
    (proj _ x lo hi).trans (congrFun (eq i) _)
  let D (i) := (E c).symm.trans (E i)
  have z0 : (E c).symm 0 = 0 := (E c).symm_apply_eq.mpr (a c).symm
  have u0 : (E c).symm 1 = 1 := (E c).symm_apply_eq.mpr (b c).symm
  have f (i) : D i 0 = 0 ∧ D i 1 = 1 := by
    change E i ((E c).symm 0) = 0 ∧ E i ((E c).symm 1) = 1
    rw [z0,u0,a,b]
    exact ⟨rfl,rfl⟩
  have dupD (j : Fin n) : D j.succ.succ = OrderIso.refl (L K) := by
    have atC : E j.succ.succ = E c := by
      simp only [E,r,c,refMap,if_pos (std j),if_pos (std (⟨0,hn⟩:Fin n))]
    ext
    simp [D,atC]
  have sol : Solved (fun i => ⇑(E i)) := by
    obtain ⟨m,t,o,x,y,inc,cnt,ef⟩ := strict hn D dupD f (Or.inr test)
    exact ⟨m,fun j => (E c).symm (t j),o,by simp only [x,z0],by simp only [y,u0],
      fun j hj => (E c).symm.monotone (inc j hj),cnt,ef⟩
  obtain ⟨m,t,o,z,u,inc,cnt,ef⟩ := sol
  have lo (j) (hj : j ≤ m) : 0 ≤ t j := by
    induction j with
    | zero => exact z.ge
    | succ j ih => exact (ih (by omega)).trans (inc j hj)
  have hi (j) (hj : j ≤ m) : t j ≤ 1 := by
    induction hj using Nat.decreasingInduction with
    | self => exact u.le
    | of_succ j h ih => exact (inc j h).trans ih
  refine ⟨m,fun j => st (t j),o,by simp [z],by simp [u,s1],?_,cnt,?_⟩
  · exact fun l h => smono (lo _ h.le) (inc l h) (hi _ h)
  intro i j
  let pay (q : A n) := ∑ l : Fin m,
    if o l = q then E i (t (l.val+1)) - E i (t l.val) else 0
  have clean (j) (h : j ≤ m) : bare (E i (t j)) :=
    finite _ ((a i).symm.trans_le ((E i).monotone (lo j h)))
      (((E i).monotone (hi j h)).trans_eq (b i))
  have valid (q) : bare (pay q) := by
    intro k hk
    unfold pay
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro l _
    split
    · rw [map_sub,clean _ l.isLt k hk,clean _ l.isLt.le k hk,sub_zero]
    rw [map_zero]
  have pay_eq (q) : st (pay q) = ∑ l : Fin m,
      if o l=q then F i (st (t (l.val+1))) - F i (st (t l.val)) else 0 := by
    unfold pay
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro l _
    split
    · rw [map_sub,p i _ (lo _ l.isLt) (hi _ l.isLt),
        p i _ (lo _ l.isLt.le) (hi _ l.isLt.le)]
    rw [map_zero]
  rw [← pay_eq j,← pay_eq i]
  exact project (valid j) (valid i) (ef i j)

open CakeField Filter
lemma equivalence (hn : 0<n) : Uniform n ↔ Test n := by
  constructor
  · intro w K _ _ _ _ E copies fix _
    exact strict hn E copies fix (Or.inl w)
  intro test
  unfold Uniform
  by_contra! fail
  obtain ⟨D,v,bad,sub,cl⟩ := CakeLine.historyFor (n:=n+2) (by omega) _ fail
  obtain ⟨S,eq⟩ := make_field v bad cl
  have : Countable S := by
    have a : (S : Set Hyperreal).Countable := by rw [eq]; exact Set.countable_range _
    exact a.to_subtype
  obtain ⟨F,cap⟩ := make_cdf eq cl
  have g := CakeField.good bad cap
  have sur := onto bad cap eq cl
  have reg (i) : Regular (F i) := ⟨(g i).1,(g i).2.1,(g i).2.2,sur i⟩
  have same : Family n _ F := by
    intro j k
    funext x
    obtain ⟨a,ha⟩ := rep x
    obtain ⟨b,hb⟩ := rep (F j.succ.succ x)
    obtain ⟨c,hc⟩ := rep (F k.succ.succ x)
    apply Subtype.ext
    rw [← hb,← hc,eqv]
    have i := cap _ _ _ _ ha hb
    have l := cap _ _ _ _ ha hc
    unfold Knows at i l
    filter_upwards [i,l] with d y z
    obtain ⟨μ,hm,hp⟩ := possible bad d
    rw [←y μ hm hp,←z μ hm hp]
    unfold val
    rw [sub d μ hp j k]
  obtain ⟨m,t,o,z,u,inc,cnt,ef⟩ := descendCopies hn F reg same test
  exact transfer bad cap m t o z u inc cnt ef
end
end CakeThin

theorem cake_two_rivals_infinitesimal_criterion {n : ℕ} (hn : 0 < n) :
    (∃ (T : ℕ) (p : RwCakeProtocol (n+2)), rw_cake_queries_le T p ∧
      ∀ μ : Fin (n+2) → MeasureTheory.Measure ℝ, is_cake_profile μ →
        (∀ j k : Fin n, μ j.succ.succ = μ k.succ.succ) →
        rw_cake_envy_free_intervals 2 μ p) ↔
    ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Countable K]
      (E : Fin (n+2) → K ≃o K), (∀ j : Fin n, E j.succ.succ = OrderIso.refl K) →
      (∀ i, E i 0 = 0 ∧ E i 1 = 1) →
      (let V (i j : Fin (n+2)) :=
          E i (((j.val+1 : ℕ) : K)/((n+2 : ℕ) : K)) - E i ((j.val : K)/((n+2 : ℕ) : K))
       ∃ H, (∀ i, i=0 ∨ i=1 → ∀ j, j≠H → V i j < V i H) ∧
         (∃ S, S≠H ∧ ∀ i, i=0 ∨ i=1 → ∀ j, j≠H → j≠S → 2*V i j < V i H + V i S) ∧
         ∀ S, S≠H → ∀ m : ℕ, 0 < m →
           ∃ i, (i=0 ∨ i=1) ∧ ∃ j, j≠H ∧ j≠S ∧ (m:K)*(V i H + V i S - 2*V i j) < 3) →
      ∃ (k : ℕ) (t : ℕ → K) (o : Fin k → Fin (n+2)), t 0 = 0 ∧ t k = 1 ∧
        (∀ l < k, t l ≤ t (l+1)) ∧
        (∀ i, (Finset.univ.filter fun l => o l = i).card ≤ 2) ∧
        ∀ i j, (∑ l : Fin k, if o l = j then E i (t (l.val+1)) - E i (t l.val) else 0) ≤
          ∑ l : Fin k, if o l = i then E i (t (l.val+1)) - E i (t l.val) else 0 := by
  exact CakeThin.equivalence hn
