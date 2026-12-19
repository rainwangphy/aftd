import AFTD.Prelude
import AFTD.Kb.Tcs.BooleanEdgeCost
import AFTD.Kb.Tcs.IsExternalBisection
import AFTD.Kb.Tcs.ExternalProfileGraph
import AFTD.Kb.Physics.BipartiteFrustration
import AFTD.Kb.Tcs.Op2378PetersenGraph
import AFTD.Kb.Tcs.IsBridgelessGraph
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Weight

/-!
# external_bisection_three_ladders

Topic: graphs   Node: 70f15e79ecfb

Provenance: original. Related work: OP-4039, proposed here following the qualitative existence theorem of arXiv:2612.24444, Theorem 1.12. The three-ladder construction refutes the proposed quantitative bound while admitting external bisections.

For every natural number k, there exists a simple graph G on Fin (12k + 16) with a decidable adjacency relation, satisfying external_profile_graph G 3, with bipartite frustration exactly 3, admitting an external bisection, and such that every external bisection of G has at least 2k + 1 monochromatic edges. Eligibility means connected, bridgeless, cubic, not isomorphic to the exceptional order-ten graph, and of frustration at most 3. Frustration is the minimum monochromatic edge count over Boolean labelings. An external bisection has equal class sizes and each vertex has at most one same-color neighbor.
-/

set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

namespace ThreeLadders
open SimpleGraph

abbrev Site (m : ℕ) := Option (Fin 3 × Option (Fin (m+2) × Bool))
variable {m : ℕ}

abbrev hub : Site m := none
abbrev tip (i : Fin 3) : Site m := some (i, none)
abbrev rail (i : Fin 3) (j : Fin (m+2)) (b : Bool) : Site m := some (i, some (j,b))
abbrev top (m : ℕ) : Fin (m+2) := Fin.last (m+1)
abbrev low (m : ℕ) : Fin (m+2) := (0 : Fin (m+1)).succ

def link : Site m → Site m → Prop
  | none, some (_, none) => True
  | some (_, none), none => True
  | some (i, none), some (k, some (l,_)) => i = k ∧ l.val = m+1
  | some (i, some (j,_)), some (k, none) => i = k ∧ j.val = m+1
  | some (i, some (j,b)), some (k, some (l,c)) =>
    (i = k ∧ b = c ∧ (j.val+1 = l.val ∨ l.val+1 = j.val)) ∨
    (i = k ∧ j = l ∧ 0 < j.val ∧ b ≠ c) ∨
    (i ≠ k ∧ j.val = 0 ∧ l.val = 0 ∧ b ≠ c)
  | _, _ => False

def frame (m : ℕ) : SimpleGraph (Site m) where
  Adj := link
  symm := by
    constructor
    rintro (_|⟨i,_|⟨j,b⟩⟩) (_|⟨k,_|⟨l,c⟩⟩) <;> simp [link] <;> grind
  loopless := by
    constructor
    rintro (_|⟨i,_|⟨j,b⟩⟩) <;> simp [link]

lemma spoke (i : Fin 3) : (frame m).Adj hub (tip i) := trivial
lemma cap (i : Fin 3) (b : Bool) : (frame m).Adj (tip i) (rail i (top m) b) := ⟨rfl,rfl⟩
lemma step (i : Fin 3) (j l : Fin (m+2)) (b : Bool) (h : j.val+1=l.val) :
    (frame m).Adj (rail i j b) (rail i l b) := Or.inl ⟨rfl,rfl,.inl h⟩
lemma rung (i : Fin 3) (j : Fin (m+2)) (h : 0 < j.val) :
    (frame m).Adj (rail i j false) (rail i j true) := .inr (.inl ⟨rfl,rfl,h,by decide⟩)
lemma endLink (i k : Fin 3) (h : i ≠ k) (b : Bool) :
    (frame m).Adj (rail i 0 b) (rail k 0 (!b)) := .inr (.inr ⟨h,rfl,rfl,by cases b <;> decide⟩)

lemma degreeThree {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (x a b c : W) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (h : ∀ y, G.Adj x y ↔ y = a ∨ y = b ∨ y = c) : G.degree x = 3 := by
  classical
  have e : G.neighborFinset x = {a,b,c} := by ext y; simp [h]
  rw [← card_neighborFinset_eq_degree, e]
  simp [ab,ac,bc]

lemma cubic [DecidableRel (frame m).Adj] (x : Site m) : (frame m).degree x = 3 := by
  rcases x with _|⟨i,_|⟨j,b⟩⟩
  · apply degreeThree _ _ (tip 0) (tip 1) (tip 2) (by simp [tip]) (by simp [tip]) (by simp [tip])
    rintro (_|⟨k,_|⟨l,c⟩⟩) <;> simp [frame,link,tip]
    omega
  · apply degreeThree _ _ hub (rail i (top m) false) (rail i (top m) true)
      (by simp [hub,rail]) (by simp [hub,rail]) (by simp [rail])
    rintro (_|⟨k,_|⟨l,c⟩⟩) <;> simp [frame,link,hub,rail,top,Fin.ext_iff]
    cases c <;> simp <;> omega
  · have hb : b ≠ !b := by cases b <;> decide
    by_cases hz : j.val = 0
    · obtain ⟨a,d,ha,hd,had,hall⟩ : ∃ a d : Fin 3, i ≠ a ∧ i ≠ d ∧ a ≠ d ∧
          ∀ u : Fin 3, i ≠ u ↔ u = a ∨ u = d := by fin_cases i <;> decide
      apply degreeThree _ _ (rail i (low m) b) (rail a 0 (!b)) (rail d 0 (!b))
        (by simp [rail,ha]) (by simp [rail,hd]) (by simp [rail,had])
      rintro (_|⟨k,_|⟨l,c⟩⟩) <;> simp only [frame,link,rail,low,Option.some.injEq,Prod.mk.injEq,Fin.val_succ,Fin.val_zero] <;> try grind
      specialize hall k
      have hlow : (Fin.succ (0 : Fin (m+1))).val = 1 := rfl
      cases b <;> cases c <;> simp only [Bool.not_false,Bool.not_true] <;> grind only
    let p : Fin (m+2) := ⟨j.val-1, by omega⟩
    by_cases ht : j.val = m+1
    · apply degreeThree _ _ (rail i p b) (rail i j (!b)) (tip i)
        (by simp [rail,hb]) (by simp [rail,tip]) (by simp [rail,tip])
      rintro (_|⟨k,_|⟨l,c⟩⟩) <;> simp only [frame,link,tip,rail,p,Option.some.injEq,Prod.mk.injEq] <;> try grind
      cases b <;> cases c <;> simp only [Bool.not_false,Bool.not_true] <;> grind
    let n : Fin (m+2) := ⟨j.val+1, by omega⟩
    apply degreeThree _ _ (rail i p b) (rail i j (!b)) (rail i n b)
      (by simp [rail,hb]) (by simp [rail,p,n]) (by simp [rail,Ne.symm hb])
    rintro (_|⟨k,_|⟨l,c⟩⟩) <;> simp only [frame,link,rail,p,n,Option.some.injEq,Prod.mk.injEq] <;> try grind
    cases b <;> cases c <;> simp only [Bool.not_false,Bool.not_true] <;> grind

end ThreeLadders

namespace ThreeLadders
open SimpleGraph
variable {m : ℕ}

lemma constantCut (p : Site m → Prop) (a b : Site m)
    (single : ∀ x y, (frame m).Adj x y →
      p x = p y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) :
    ∀ x, p x = p hub := by
  have extend (i : Fin 3) (j : Fin (m+2)) (hj : 0 < j.val)
      (u v : Site m) (eu : p u = p (tip i)) (ev : p v = p (tip i))
      (uf : (frame m).Adj u (rail i j false)) (vt : (frame m).Adj v (rail i j true))
      (nu : u ≠ rail i j true) (nv : v ≠ rail i j false) :
      ∀ c, p (rail i j c) = p (tip i) := by
    have h1 := single _ _ uf
    have h2 := single _ _ vt
    have h3 := single _ _ (rung i j hj)
    have ne : rail i j false ≠ rail i j true := by simp [rail]
    have n1 := uf.ne
    have n2 := vt.ne
    intro c
    cases c <;> grind only
  have arm (i : Fin 3) (j : Fin (m+2)) (hj : 0 < j.val) :
      ∀ c, p (rail i j c) = p (tip i) := by
    induction h : m+1-j.val using Nat.strong_induction_on generalizing j with
    | h d ih =>
      by_cases ht : j.val = m+1
      · have e : j = top m := Fin.ext ht
        subst j
        exact extend i _ hj (tip i) (tip i) rfl rfl (cap _ _) (cap _ _)
          (by simp [tip,rail]) (by simp [tip,rail])
      let l : Fin (m+2) := ⟨j.val+1,by omega⟩
      have el : l.val = j.val+1 := rfl
      have hh := ih (m+1-l.val) (by omega) l (by omega) rfl
      exact extend i _ hj _ _ (hh false) (hh true)
        (step i j l _ rfl).symm (step i j l _ rfl).symm
        (by simp [rail]) (by simp [rail])
  have pair (i k : Fin 3) : p (tip i) = p (tip k) := by
    by_cases e : i = k
    · rw [e]
    have ai := arm i (low m) (by simp [low])
    have ak := arm k (low m) (by simp [low])
    have q1 := single _ _ (step i 0 (low m) false rfl)
    have q2 := single _ _ (step i 0 (low m) true rfl)
    have q3 := single _ _ (step k 0 (low m) false rfl)
    have q4 := single _ _ (step k 0 (low m) true rfl)
    have q5 := single _ _ (endLink (m:=m) i k e false)
    have q6 := single _ _ (endLink (m:=m) i k e true)
    have h1 := ai false
    have h2 := ai true
    have h3 := ak false
    have h4 := ak true
    simp only [Bool.not_false, Bool.not_true, rail] at q1 q2 q3 q4 q5 q6 h1 h2 h3 h4
    grind only
  have eqt (i : Fin 3) : p (tip i) = p hub := by
    have q1 := single _ _ (spoke (m:=m) 0)
    have q2 := single _ _ (spoke (m:=m) 1)
    have ne : tip (m:=m) 0 ≠ tip 1 := by simp [tip]
    have t1 := pair i 0
    have t2 := pair i 1
    grind only
  rintro (_|⟨i,_|⟨j,c⟩⟩)
  · rfl
  · exact eqt i
  change p (rail i j c) = p hub
  by_cases hj : j.val = 0
  · have ez : j = 0 := Fin.ext hj
    subst j
    obtain ⟨k,e⟩ : ∃ k : Fin 3, i ≠ k := by fin_cases i <;> decide
    have ai := (arm i (low m) (by simp [low]) c).trans (eqt i)
    have ak := (arm k (low m) (by simp [low]) (!c)).trans (eqt k)
    have q1 := single _ _ (step i 0 (low m) c rfl)
    have q2 := single _ _ (step k 0 (low m) (!c) rfl)
    have q3 := single _ _ (endLink (m:=m) i k e c)
    have pos : low m ≠ 0 := by simp [low]
    simp only [rail] at q1 q2 q3 ai ak ⊢
    grind only
  exact (arm i j (by omega) c).trans (eqt i)

lemma survive {W : Type} {G : SimpleGraph W} (e : frame m ≃g G) (a b x y : W) :
    (G.deleteEdges {s(a,b)}).Reachable x y := by
  let D := G.deleteEdges {s(a,b)}
  let p : Site m → Prop := fun z => D.Reachable x (e z)
  have single (u v) (h : (frame m).Adj u v) :
      p u = p v ∨ (u = e.symm a ∧ v = e.symm b) ∨ (u = e.symm b ∧ v = e.symm a) := by
    by_cases he : s(e u,e v) = s(a,b)
    · right
      rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
    left
    have adj : D.Adj (e u) (e v) :=
      deleteEdges_adj.mpr ⟨e.map_adj_iff.mpr h,he⟩
    exact propext ⟨fun q => q.trans adj.reachable, fun q => q.trans adj.symm.reachable⟩
  have eq := constantCut p _ _ single
  have h := (eq (e.symm y)).trans (eq (e.symm x)).symm
  simpa [p,D] using h

end ThreeLadders

namespace ThreeLadders
open SimpleGraph
variable {m : ℕ}

def weight (b : Bool) : ℕ := if b then 1 else 0

def localOK (x y a b c d : Bool) : Prop :=
  (x = c → x ≠ d) ∧ (y = a → y ≠ b) ∧
  (x = y → (x ≠ c ∧ x ≠ d) ∨ (y ≠ a ∧ y ≠ b))

instance (x y a b c d : Bool) : Decidable (localOK x y a b c d) := by
  unfold localOK
  infer_instance

lemma six : ∀ x y a b c d : Bool,
    localOK x y a b c d → localOK a c x b y d → localOK b d x a y c →
    (weight y + weight x) + (weight c + weight a) + (weight d + weight b) = 3 := by
  decide

def stable (p : Site m → Bool) : Prop :=
  ∀ x y z, (frame m).Adj x y → (frame m).Adj x z → p x = p y → p x = p z → y = z

def splitAt (p : Site m → Bool) (i : Fin 3) (j : Fin (m+2)) : Prop :=
  p (rail i j false) ≠ p (rail i j true)

lemma terminal (p : Site m → Bool) (hp : stable p)
    (i u v : Fin 3) (iu : i ≠ u) (iv : i ≠ v) (uv : u ≠ v)
    (hs : splitAt p i (low m)) :
    localOK (p (rail i 0 false)) (p (rail i 0 true))
      (p (rail u 0 false)) (p (rail v 0 false)) (p (rail u 0 true)) (p (rail v 0 true)) := by
  have two (b : Bool) : p (rail i 0 b) = p (rail u 0 (!b)) →
      p (rail i 0 b) ≠ p (rail v 0 (!b)) := by
    intro e f
    have h := hp _ _ _ (endLink i u iu b) (endLink i v iv b) e f
    simp [rail,uv] at h
  have capOk (b : Bool) (e : p (rail i 0 b) = p (rail i (low m) b)) :
      p (rail i 0 b) ≠ p (rail u 0 (!b)) ∧ p (rail i 0 b) ≠ p (rail v 0 (!b)) := by
    have h (w : Fin 3) (hw : i ≠ w) : p (rail i 0 b) ≠ p (rail w 0 (!b)) := by
      intro f
      have r := hp _ _ _ (step i 0 (low m) b rfl) (endLink i w hw b) e f
      simp [rail,hw] at r
    exact ⟨h u iu,h v iv⟩
  refine ⟨two false,two true,fun eq => ?_⟩
  by_cases h : p (rail i 0 false) = p (rail i (low m) false)
  · exact Or.inl (capOk false h)
  right
  apply capOk true
  rw [← eq,Bool.eq_not_of_ne h, Bool.eq_not_of_ne hs, Bool.not_not]

lemma noSplit (p : Site m → Bool) (hp : stable p)
    (bal : 2 * (∑ x, weight (p x)) = 6*m+16)
    (hs : ∀ i (j : Fin (m+2)), 0 < j.val → splitAt p i j) : False := by
  have tipCol (i : Fin 3) : p (tip i) ≠ p hub := by
    intro he
    have h (b : Bool) : p (tip i) ≠ p (rail i (top m) b) := by
      intro hb
      have e := hp _ _ _ (spoke i).symm (cap i b) he hb
      simp [hub,rail] at e
    have ne := hs i (top m) (by simp [top])
    unfold splitAt at ne
    exact ne ((Bool.eq_not_of_ne (Ne.symm (h false))).trans (Bool.eq_not_of_ne (Ne.symm (h true))).symm)
  have endOk (i) := hs i (low m) (by simp [low])
  have hex := six _ _ _ _ _ _
    (terminal p hp 0 1 2 (by decide) (by decide) (by decide) (endOk 0))
    (terminal p hp 1 0 2 (by decide) (by decide) (by decide) (endOk 1))
    (terminal p hp 2 0 1 (by decide) (by decide) (by decide) (endOk 2))
  have unit (i : Fin 3) (j : Fin (m+1)) :
      weight (p (rail i j.succ true)) + weight (p (rail i j.succ false)) = 1 := by
    have e := Bool.eq_not_of_ne (hs i j.succ (by simp))
    rw [e]
    cases p (rail i j.succ true) <;> rfl
  have branch (i : Fin 3) :
      (∑ x : Option (Fin (m+2) × Bool), weight (p (some (i,x)))) =
      weight (!p hub) + ((weight (p (rail i 0 true)) + weight (p (rail i 0 false))) + (m+1)) := by
    rw [Fintype.sum_option,Fintype.sum_prod_type,Fin.sum_univ_succ]
    simp only [Fintype.sum_bool]
    change weight (p (tip i)) + ((weight (p (rail i 0 true)) + weight (p (rail i 0 false))) +
      (∑ j : Fin (m+1), (weight (p (rail i j.succ true)) + weight (p (rail i j.succ false))))) = _
    simp [Bool.eq_not_of_ne (tipCol i),unit]
  rw [Fintype.sum_option,Fintype.sum_prod_type,Fin.sum_univ_three,branch,branch,branch] at bal
  change 2 * (weight (p hub) + _) = _ at bal
  cases e : p hub <;> simp [e,weight] at bal hex <;> omega

lemma propagate (p : Site m → Bool) (hp : stable p) (i : Fin 3)
    (j l : Fin (m+2)) (hj : 0 < j.val)
    (h : ∀ b, (frame m).Adj (rail i j b) (rail i l b)) :
    ¬ splitAt p i j → ¬ splitAt p i l := by
  unfold splitAt
  simp only [not_not]
  intro he
  have nf : p (rail i j false) ≠ p (rail i l false) := by
    intro h1
    have e := hp _ _ _ (rung i j hj) (h false) he h1
    simp [rail] at e
  have nt : p (rail i j true) ≠ p (rail i l true) := by
    intro h1
    have e := hp _ _ _ (rung i j hj).symm (h true) he.symm h1
    simp [rail] at e
  rw [Bool.eq_not_of_ne (Ne.symm nf),Bool.eq_not_of_ne (Ne.symm nt),he]

lemma forced (p : Site m → Bool) (hp : stable p)
    (bal : 2 * (∑ x, weight (p x)) = 6*m+16) :
    ∃ i : Fin 3, ∀ j : Fin (m+1), p (rail i j.succ false) = p (rail i j.succ true) := by
  by_contra! bad
  apply noSplit p hp bal
  intro i j hj
  obtain ⟨k,hk⟩ := bad i
  have all (u : Fin (m+1)) : splitAt p i u.succ ↔ splitAt p i (low m) := by
    induction u using Fin.induction with
    | zero => rfl
    | succ u ih =>
      apply Iff.trans _ ih
      have e : u.castSucc.succ.val + 1 = u.succ.succ.val := rfl
      exact ⟨fun h => Classical.byContradiction fun hn =>
          propagate p hp i _ _ (by simp) (fun b => step i _ _ b e) hn h,
        fun h => Classical.byContradiction fun hn =>
          propagate p hp i _ _ (by simp) (fun b => (step i _ _ b e).symm) hn h⟩
  cases j using Fin.cases with
  | zero => simp at hj
  | succ u => exact (all u).mpr ((all k).mp hk)

end ThreeLadders

namespace ThreeLadders
open SimpleGraph
variable {m : ℕ} {W : Type} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    [DecidableRel G.Adj]

lemma weighted (e : frame m ≃g G) (p : W → Bool) :
    (Finset.univ.filter fun x => p x = true).card = ∑ x, weight (p (e x)) := by
  rw [Finset.card_filter]
  exact (Fintype.sum_equiv e.toEquiv _ _ (fun _ => rfl)).symm

lemma chargeBound (e : frame m ≃g G) (p : W → Bool) {k : ℕ}
    (a b : Fin k → Site m) (adj : ∀ i, (frame m).Adj (a i) (b i))
    (same : ∀ i, p (e (a i)) = p (e (b i)))
    (apart : ∀ i j, (a i = a j ∨ a i = b j) → i = j) :
    k ≤ boolean_edge_cost G p := by
  rw [← Fintype.card_fin k,← Finset.card_univ]
  apply Finset.card_le_card_of_injOn (fun i : Fin k => s(e (a i),e (b i)))
  · intro i _
    apply Finset.mem_filter.mpr
    refine ⟨mem_edgeFinset.mpr (G.mem_edgeSet.mpr (e.map_adj_iff.mpr (adj i))),?_⟩
    simp [Sym2.lift_mk,same]
  · intro i _ j _ eq
    rcases Sym2.eq_iff.mp eq with h|h
    · exact apart i j (Or.inl (e.injective h.1))
    · exact apart i j (Or.inr (e.injective h.1))

lemma high (e : frame m ≃g G) (size : Fintype.card W = 6*m+16)
    (p : W → Bool) (hp : is_external_bisection G p) :
    m+1 ≤ boolean_edge_cost G p := by
  have stable' : stable (fun x => p (e x)) := by
    intro x y z xy xz h k
    exact e.injective (hp.2 _ _ _ (e.map_adj_iff.mpr xy) (e.map_adj_iff.mpr xz) h k)
  have bal := hp.1
  rw [weighted e,size] at bal
  obtain ⟨i,hi⟩ := forced _ stable' bal
  apply chargeBound e p (fun j => rail i j.succ false) (fun j => rail i j.succ true)
    (fun j => rung _ _ (by simp)) hi
  intro j l
  simp [rail]

def part : Site m → Fin 3
  | none => 0
  | some (i,_) => i

lemma triangles (e : frame m ≃g G) (p : W → Bool) :
    3 ≤ boolean_edge_cost G p := by
  have h (i : Fin 3) : ∃ a b : Site m, (frame m).Adj a b ∧ p (e a) = p (e b) ∧
      part a = i ∧ part b = i := by
    by_cases u : p (e (tip i)) = p (e (rail i (top m) false))
    · exact ⟨_,_,cap _ _,u,rfl,rfl⟩
    by_cases v : p (e (tip i)) = p (e (rail i (top m) true))
    · exact ⟨_,_,cap _ _,v,rfl,rfl⟩
    exact ⟨_,_,rung i (top m) (by simp [top]),
      (Bool.eq_not_of_ne (Ne.symm u)).trans (Bool.eq_not_of_ne (Ne.symm v)).symm,rfl,rfl⟩
  choose a b adj same left right using h
  apply chargeBound e p a b adj same
  intro i j d
  rcases d with eq|eq
  · exact (left i).symm.trans ((congrArg part eq).trans (left j))
  · exact (left i).symm.trans ((congrArg part eq).trans (right j))

def alt (j : ℕ) (b : Bool) : Bool := if j % 2 = 0 then b else !b

lemma alt_ne {j l : ℕ} (b : Bool) (h : j+1=l ∨ l+1=j) : alt j b ≠ alt l b := by
  unfold alt
  split <;> split <;> first | omega | (cases b <;> decide)

def light : Site m → Bool
  | none => true
  | some (_,none) => false
  | some (_,some (j,b)) => alt j.val b

def miss (m : ℕ) (i : Fin 3) := rail i (top m) (alt (m+1) false)

lemma missed (x y : Site m) (h : (frame m).Adj x y) (c : light x = light y) :
    ∃ i, (x = tip i ∧ y = miss m i) ∨ (x = miss m i ∧ y = tip i) := by
  change link x y at h
  rcases x with _|⟨i,_|⟨j,b⟩⟩ <;> rcases y with _|⟨k,_|⟨l,d⟩⟩ <;>
    simp only [link] at h <;> simp only [light] at c <;> try contradiction
  · refine ⟨i,.inl ⟨rfl,?_⟩⟩
    have e : l = top m := Fin.ext h.2
    have eq : d = alt (m+1) false := by
      rw [h.2] at c
      unfold alt at *
      split at c <;> cases d <;> simp_all
    rw [← h.1,e,eq]
    rfl
  · refine ⟨i,.inr ⟨?_,?_⟩⟩
    · have e : j = top m := Fin.ext h.2
      have eq : b = alt (m+1) false := by
        rw [h.2] at c
        unfold alt at *
        split at c <;> cases b <;> simp_all
      rw [e,eq]
      rfl
    · rw [← h.1]
  rcases h with ⟨_,rfl,h⟩|⟨_,rfl,_,h⟩|⟨_,hj,hl,h⟩
  · exact (alt_ne b h c).elim
  · unfold alt at c
    split at c <;> simp_all
  · rw [hj,hl] at c
    exact (h c).elim

lemma cheap (e : frame m ≃g G) : bipartite_frustration G = 3 := by
  let p := fun x : W => light (e.symm x)
  have upper : boolean_edge_cost G p ≤ 3 := by
    let T := Finset.univ.image fun i : Fin 3 => s(e (tip i), e (miss m i))
    have ht : T.card ≤ 3 := Finset.card_image_le.trans (by simp)
    refine le_trans (Finset.card_le_card ?_) ht
    intro z hz
    induction z using Sym2.ind with
    | _ u v =>
      obtain ⟨x,rfl⟩ := e.surjective u
      obtain ⟨y,rfl⟩ := e.surjective v
      obtain ⟨h,c⟩ := Finset.mem_filter.mp hz
      have ha := e.map_adj_iff.mp (G.mem_edgeSet.mp (mem_edgeFinset.mp h))
      have eq : light x = light y := by simpa [Sym2.lift_mk,p] using c
      obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := missed _ _ ha eq
      · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Sym2.eq_swap⟩
  unfold bipartite_frustration
  exact le_antisymm (Finset.inf'_le_of_le _ (Finset.mem_univ p) upper)
    (Finset.le_inf' _ _ fun q _ => triangles e q)

end ThreeLadders

namespace ThreeLadders
open SimpleGraph
variable {m : ℕ}

def sign (i : Fin 3) : Bool := decide (i ≠ 0)
def altCut : Site m → Bool
  | none => false
  | some (i,none) => sign i
  | some (i,some (j,_)) => alt j.val (sign i)

def swapEnd (i : Fin 3) : Fin 3 := if i = 1 then 2 else 1

def mate : Site m → Site m
  | none => tip 0
  | some (_,none) => hub
  | some (i,some (j,b)) => rail (if j.val = 0 then swapEnd i else i) j (!b)

lemma sameMate (hm : m%2 = 0) (x y : Site m)
    (h : (frame m).Adj x y) (c : altCut x = altCut y) : y = mate x := by
  change link x y at h
  rcases x with _|⟨i,_|⟨j,b⟩⟩ <;> rcases y with _|⟨k,_|⟨l,d⟩⟩ <;>
    simp only [link] at h <;> simp only [altCut] at c <;> try contradiction
  · simp [sign] at c
    subst k
    rfl
  · rfl
  · rw [← h.1,h.2,alt,if_neg (by omega)] at c
    cases e : sign i <;> simp [e] at c
  · rw [← h.1,h.2,alt,if_neg (by omega)] at c
    cases e : sign i <;> simp [e] at c
  rcases h with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h,u⟩|⟨u,hj,hl,bd⟩
  · exact (alt_ne _ h c).elim
  · simp [mate,rail,ne_of_gt h,Bool.eq_not_of_ne (Ne.symm u)]
  · have e : k = swapEnd i := by
      rw [hj,hl] at c
      change sign i = sign k at c
      revert u c
      exact (show ∀ i k, i ≠ k → sign i = sign k → k = swapEnd i by decide) i k
    have jl : l = j := Fin.ext (hl.trans hj.symm)
    simp [mate,rail,hj,e,jl,Bool.eq_not_of_ne (Ne.symm bd)]

lemma altCount (k : ℕ) (b : Bool) :
    (∑ j : Fin (2*k), (weight (alt j.val b) + weight (alt j.val b))) = 2*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    have he : (2*k+1)%2 ≠ 0 := by omega
    cases b <;> simp [alt,weight,he] <;> omega

lemma exactCount (k : ℕ) : 2 * (∑ x : Site (2*k), weight (altCut x)) = 6*(2*k)+16 := by
  have lane (i : Fin 3) :
      (∑ j : Fin (2*k+2), ∑ b : Bool, weight (altCut (some (i,some (j,b))))) = 2*k+2 := by
    simp only [Fintype.sum_bool,altCut]
    exact altCount (k+1) (sign i)
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [Fintype.sum_option,Fintype.sum_prod_type,lane,Fin.sum_univ_three]
  change 2 * (0 + (0 + (2*k+2) + (1 + (2*k+2)) + (1 + (2*k+2)))) = _
  omega

lemma witness {W : Type} [Fintype W] {G : SimpleGraph W}
    (k : ℕ) (e : frame (2*k) ≃g G) (size : Fintype.card W = 6*(2*k)+16) :
    ∃ p, is_external_bisection G p := by
  classical
  refine ⟨fun x => altCut (e.symm x),?_,?_⟩
  · rw [weighted e,size]
    simpa using exactCount k
  · intro u v w huv huw cuv cuw
    apply e.symm.injective
    have hm : (2*k)%2 = 0 := by omega
    exact (sameMate hm _ _ (e.symm.map_adj_iff.mpr huv) cuv).trans
      (sameMate hm _ _ (e.symm.map_adj_iff.mpr huw) cuw).symm

end ThreeLadders

theorem external_bisection_three_ladders (k : ℕ) :
    ∃ (G : SimpleGraph (Fin (12*k+16))) (D : DecidableRel G.Adj),
      @external_profile_graph _ G D 3 ∧ @bipartite_frustration _ _ _ G D = 3 ∧
      (∃ p, is_external_bisection G p) ∧
      ∀ p, is_external_bisection G p → 2*k+1 ≤ @boolean_edge_cost _ _ _ G D p := by
  classical
  have size : Fintype.card (ThreeLadders.Site (2*k)) = 12*k+16 := by
    simp [ThreeLadders.Site]
    omega
  let t := Fintype.equivFinOfCardEq size
  let G := (ThreeLadders.frame (2*k)).comap t.symm
  let e : ThreeLadders.frame (2*k) ≃g G := (SimpleGraph.Iso.comap t.symm _).symm
  have card : Fintype.card (Fin (12*k+16)) = 6*(2*k)+16 := by simp; omega
  have low := ThreeLadders.cheap e
  refine ⟨G, inferInstance, ?_,low, ThreeLadders.witness k e card,
    ThreeLadders.high e card⟩
  refine ⟨?_,?_,?_,?_,low.le⟩
  · refine ⟨fun a b => ?_⟩
    exact (ThreeLadders.survive e a b a b).mono (SimpleGraph.deleteEdges_le _)
  · intro z _
    induction z using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.isBridge_iff,not_not]
      exact ThreeLadders.survive e a b a b
  · intro v
    obtain ⟨x,rfl⟩ := e.surjective v
    rw [e.degree_eq]
    exact ThreeLadders.cubic _
  · rintro ⟨f⟩
    have h := Fintype.card_congr f.toEquiv
    simp at h
