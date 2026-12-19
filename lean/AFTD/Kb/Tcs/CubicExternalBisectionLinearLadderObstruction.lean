import AFTD.Prelude
import AFTD.Kb.Tcs.BooleanEdgeCost
import AFTD.Kb.Tcs.ExternalProfileGraph
import AFTD.Kb.Tcs.IsExternalBisection
import AFTD.Kb.Physics.BipartiteFrustration
import AFTD.Kb.Tcs.IsBridgelessGraph
import AFTD.Kb.Tcs.Op2378PetersenGraph
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.V

/-!
# cubic_external_bisection_linear_ladder_obstruction

Topic: graphs   Node: cadc7a9b8a1f

Provenance: helper lemma. OP-4039, proposed here. Theorem 1.12 of arXiv:2612.24444 classifies existence. The proof of Theorem 10.1 there uses sign propagation through pairs of vertices in a rooted shore. Here three long ladders end at two common vertices, giving a bridgeless graph and a quantitative penalty for balance.

For every odd natural number h there is a simple graph H on 6 + 6(h+1) numbered vertices with decidable adjacency satisfying external_profile_graph H 3. Its bipartite frustration is exactly three, it has an external bisection, and every external bisection has at least h+1 monochromatic edges.
-/

open Finset
set_option maxHeartbeats 1800000
namespace LongRungs
variable {h n : ℕ}

abbrev V (h : ℕ) := Fin 4 ⊕ (Bool ⊕ (Fin 3 × Fin (h+1) × Bool))
abbrev hub : V h := Sum.inl 0
abbrev root (i : Fin 3) : V h := Sum.inl i.succ
def pole (b : Bool) : V h := .inr (.inl b)
def rung (i : Fin 3) (j : Fin (h+1)) (b : Bool) : V h := .inr (.inr (i,j,b))

def before (i : Fin 3) (j : Fin (h+1)) (b : Bool) : V h :=
  if hj : 0 < j.val then rung i ⟨j.val-1,by omega⟩ b else root i

def after (i : Fin 3) (j : Fin (h+1)) (b : Bool) : V h :=
  if hj : j.val < h then rung i ⟨j.val+1,by omega⟩ b else pole b

lemma before_succ (i : Fin 3) (j : Fin h) (b : Bool) :
    before i j.succ b = rung i j.castSucc b := by simp [before,Fin.castSucc]; rfl
lemma after_cast (i : Fin 3) (j : Fin h) (b : Bool) :
    after i j.castSucc b = rung i j.succ b := by simp [after,j.isLt,Fin.succ]
lemma before_zero (i : Fin 3) (b : Bool) :
    before i (0 : Fin (h+1)) b = root i := by simp [before]
lemma after_last (i : Fin 3) (b : Bool) :
    after i (Fin.last h) b = pole b := by simp [after]

def nbr : V h → Finset (V h)
  | .inl x => Fin.cases {root 0,root 1,root 2}
      (fun i => {hub,rung i 0 false,rung i 0 true}) x
  | .inr (.inl b) => {rung 0 (Fin.last h) b,rung 1 (Fin.last h) b,rung 2 (Fin.last h) b}
  | .inr (.inr (i,j,b)) => {rung i j (!b),before i j b,after i j b}

lemma nbr_hub : nbr (hub : V h) = {root 0,root 1,root 2} := rfl
lemma nbr_root (i : Fin 3) : nbr (root i : V h) =
    {hub,rung i 0 false,rung i 0 true} := by simp only [root,nbr,Fin.cases_succ]
lemma nbr_pole (b : Bool) : nbr (pole b : V h) =
    {rung 0 (Fin.last h) b,rung 1 (Fin.last h) b,rung 2 (Fin.last h) b} := rfl
lemma nbr_rung (i : Fin 3) (j : Fin (h+1)) (b : Bool) :
    nbr (rung i j b) = {rung i j (!b),before i j b,after i j b} := rfl

lemma link (i : Fin 3) (j : Fin h) (b : Bool) :
    rung i j.succ b ∈ nbr (rung i j.castSucc b) := by simp [nbr_rung,after_cast]

lemma prior (i : Fin 3) (j : Fin h) (b : Bool) :
    rung i j.castSucc b ∈ nbr (rung i j.succ b) := by simp [nbr_rung,before_succ]

lemma first (i : Fin 3) (b : Bool) :
    rung i 0 b ∈ nbr (root i : V h) := by rw [nbr_root]; cases b <;> simp
lemma final_link (i : Fin 3) (b : Bool) :
    rung i (Fin.last h) b ∈ nbr (pole b) := by
  rw [nbr_pole]; fin_cases i <;> simp
lemma cross (i : Fin 3) (j : Fin (h+1)) (b : Bool) :
    rung i j (!b) ∈ nbr (rung i j b) := by rw [nbr_rung]; exact mem_insert_self _ _
lemma central (i : Fin 3) : root i ∈ nbr (hub : V h) := by
  rw [nbr_hub]; fin_cases i <;> simp [root]

lemma symm {x y : V h} (hxy : y ∈ nbr x) : x ∈ nbr y := by
  rcases x with x|b|⟨i,j,b⟩
  · cases x using Fin.cases with
    | zero =>
      change y ∈ nbr (hub : V h) at hxy
      rw [nbr_hub] at hxy
      simp only [mem_insert,mem_singleton] at hxy
      rcases hxy with rfl|rfl|rfl <;> rw [nbr_root] <;> exact mem_insert_self _ _
    | succ i =>
      change y ∈ nbr (root i : V h) at hxy
      rw [nbr_root] at hxy
      simp only [mem_insert,mem_singleton] at hxy
      rcases hxy with rfl|rfl|rfl
      · exact central i
      all_goals rw [nbr_rung,before_zero]; exact mem_insert_of_mem (mem_insert_self _ _)
  · change y ∈ nbr (pole b : V h) at hxy
    rw [nbr_pole] at hxy
    simp only [mem_insert,mem_singleton] at hxy
    rcases hxy with rfl|rfl|rfl <;> rw [nbr_rung,after_last] <;>
      exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  · change y ∈ nbr (rung i j b) at hxy
    rw [nbr_rung] at hxy
    simp only [mem_insert,mem_singleton] at hxy
    rcases hxy with rfl|rfl|rfl
    · rw [nbr_rung,Bool.not_not]; exact mem_insert_self _ _
    · cases j using Fin.cases with
      | zero => rw [before_zero]; exact first i b
      | succ z => rw [before_succ]; exact link i z b
    · cases j using Fin.lastCases with
      | last => rw [after_last]; exact final_link i b
      | cast z => rw [after_cast]; exact prior i z b

lemma no_self (v : V h) : v ∉ nbr v := by
  rcases v with x|b|⟨i,j,b⟩
  · cases x using Fin.cases <;> simp [nbr,root,hub,rung]
  · simp [nbr,pole,rung]
  · simp only [nbr,mem_insert,mem_singleton]
    unfold before after
    split_ifs <;> simp [rung,root,pole,Fin.ext_iff] <;> omega

lemma triple (v : V h) : (nbr v).card = 3 := by
  rcases v with x|b|⟨i,j,b⟩
  · cases x using Fin.cases <;> simp [nbr,root,hub,rung]
  · simp [nbr,pole,rung]
  · change (nbr (rung i j b)).card = 3
    rw [nbr_rung]
    refine card_eq_three.mpr ⟨_,_,_,?_,?_,?_,rfl⟩
    all_goals simp only [before,after]; split_ifs <;> simp [rung,root,pole,Fin.ext_iff] <;> omega

def graph : SimpleGraph (V h) where
  Adj v w := w ∈ nbr v
  symm := ⟨fun _ _ a => symm a⟩
  loopless := ⟨no_self⟩

variable (e : V h ≃ Fin n)
abbrev G := graph.comap e.symm
lemma rel (u v : V h) : (G e).Adj (e u) (e v) ↔ v ∈ nbr u := by
  rw [G,SimpleGraph.comap_adj,e.symm_apply_apply,e.symm_apply_apply]; rfl

lemma deg [DecidableRel (G e).Adj] (v : Fin n) : (G e).degree v = 3 := by
  obtain ⟨w,rfl⟩ := e.surjective v
  have hh : (G e).neighborFinset (e w) = (nbr w).map e.toEmbedding := by
    ext y
    obtain ⟨u,rfl⟩ := e.surjective y
    rw [SimpleGraph.mem_neighborFinset,rel]
    simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hh,card_map,triple]


section Separation
variable (R : V h → Prop)
    (one : ∀ a b c d, b ∈ nbr a → d ∈ nbr c → R a ≠ R b → R c ≠ R d →
      (a=c ∧ b=d) ∨ (a=d ∧ b=c))
include one

lemma fork {a b c : V h} (ac : c ∈ nbr a) (bc : c ∈ nbr b) (ab : a ≠ b) (he : R a = R b) :
    R c = R a := by
  by_contra ne
  rcases one a c b c ac bc (Ne.symm ne) (fun g => ne (g.symm.trans he.symm)) with f|f
  · exact ab f.1
  · exact ab (f.1.trans f.2)

lemma rung_eq (i : Fin 3) (j : Fin (h+1)) (b : Bool) :
    R (rung i j b) = R (root i) := by
  induction j using Fin.induction generalizing b with
  | zero =>
    have eq : R (rung i 0 false) = R (rung i 0 true) := by
      by_contra ne
      have he (b : Bool) : R (root i) = R (rung i 0 b) := by
        by_contra bad
        have t := one _ _ _ _ (cross i 0 false) (first i b) ne bad
        simp [root,rung] at t
      exact ne ((he false).symm.trans (he true))
    have f := fork R one (symm (first i false)) (symm (first i true))
      (by simp [rung]) eq
    cases b
    · exact f.symm
    · exact (f.trans eq).symm
  | succ j ih =>
    have eq : R (rung i j.succ false) = R (rung i j.succ true) := by
      by_contra ne
      have he (b : Bool) : R (rung i j.castSucc b) = R (rung i j.succ b) := by
        by_contra bad
        have t := one _ _ _ _ (cross i j.succ false) (link i j b) ne bad
        simp [rung,Fin.ext_iff] at t
      exact ne (((he false).symm.trans (ih false)).trans ((ih true).symm.trans (he true)))
    have f : R (rung i j.succ false) = R (root i) := by
      by_contra bad
      have t := one _ _ _ _ (link i j false) (link i j true)
        (fun he => bad (he.symm.trans (ih false))) (fun he => bad (eq.trans (he.symm.trans (ih true))))
      simp [rung] at t
    cases b
    · exact f
    · exact eq.symm.trans f

lemma pole_eq (i : Fin 3) (b : Bool) : R (pole b) = R (root i) := by
  by_contra ne
  have bad (j : Fin 3) (he : R (root j) = R (root i)) :
      R (pole b) ≠ R (rung j (Fin.last h) b) :=
    fun eq => ne (eq.trans ((rung_eq R one j (Fin.last h) b).trans he))
  have good (j : Fin 3) (hj : j ≠ i) : R (pole b) = R (root j) := by
    by_contra f
    have t := one _ _ _ _ (final_link i b) (final_link j b) (bad i rfl)
      (fun e => f (e.trans (rung_eq R one j (Fin.last h) b)))
    simp [rung,pole,hj.symm] at t
  have j : ∃ j : Fin 3, j ≠ i := by fin_cases i <;> decide
  obtain ⟨j,hj⟩ := j
  have a : R hub = R (root i) := by
    by_contra g
    have t := one _ _ _ _ (final_link i b) (central i) (bad i rfl) g
    simp [hub,root,pole,rung] at t
  have t := one _ _ _ _ (final_link i b) (central j) (bad i rfl)
    (fun e => ne ((good j hj).trans (e.symm.trans a)))
  simp [hub,root,pole,rung] at t

lemma root_eq (i : Fin 3) : R (root i) = R hub := by
  obtain ⟨j,hj⟩ : ∃ j : Fin 3, j ≠ i := by fin_cases i <;> decide
  have eq := (pole_eq R one i false).symm.trans (pole_eq R one j false)
  exact (fork R one (symm (central i)) (symm (central j))
    (fun he => hj (Fin.succ_injective _ (Sum.inl.inj he.symm))) eq).symm

lemma constant (v : V h) : R v = R hub := by
  rcases v with x|b|⟨i,j,b⟩
  · cases x using Fin.cases
    · rfl
    · exact root_eq R one _
  · exact (pole_eq R one 0 b).trans (root_eq R one 0)
  · exact (rung_eq R one i j b).trans (root_eq R one i)
end Separation

lemma survives (H : SimpleGraph (Fin n)) (z : Sym2 (Fin n))
    (surv : ∀ u v, v ∈ nbr u → s(e u,e v) ≠ z → H.Adj (e u) (e v)) : H.Preconnected := by
  intro u v
  let R := fun a => H.Reachable u (e a)
  have force (a b : V h) (hv : b ∈ nbr a) (hr : R a ≠ R b) :
      s(e a,e b) = z := by
    by_contra ne
    have t := (surv a b hv ne).reachable
    exact hr (propext ⟨fun f => f.trans t, fun f => f.trans t.symm⟩)
  have eq (x : V h) : R x = R hub := by
    apply constant R _ x
    intro a b c d ha hb h₁ h₂
    have t := Sym2.eq_iff.mp ((force _ _ ha h₁).trans (force _ _ hb h₂).symm)
    simpa using t
  have heq : H.Reachable u u = H.Reachable u v := by
    simpa [R] using (eq (e.symm u)).trans (eq (e.symm v)).symm
  exact heq.mp SimpleGraph.Reachable.rfl

lemma connectivity : (G e).Connected ∧ is_bridgeless_graph (G e) := by
  let x := e hub
  letI : Nonempty (Fin n) := ⟨x⟩
  constructor
  · exact ⟨survives e _ s(x,x) (fun u v h _ => (rel e u v).mpr h)⟩
  · intro z _
    induction z using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.isBridge_iff,not_not]
      exact survives e _ s(u,v) (fun a b h ne =>
        SimpleGraph.deleteEdges_adj.mpr ⟨(rel e a b).mpr h,ne⟩) u v


def checker : V h → Bool
  | .inl x => decide (x = 0)
  | .inr (.inl b) => !((decide (h%2 = 0)) != b)
  | .inr (.inr (_,j,b)) => (decide (j.val%2 = 0)) != b

lemma alt (i : Fin 3) (j : Fin h) (b : Bool) :
    checker (rung i j.castSucc b) ≠ checker (rung i j.succ b) := by
  cases b <;> simp [checker,rung] <;> omega

def special := univ.image fun i : Fin 3 => s(e (root i),e (rung i 0 true))

lemma mono (x y : V h) (hy : y ∈ nbr x) (hx : checker x = checker y) :
    s(e x,e y) ∈ special e := by
  rcases x with x|b|⟨i,j,b⟩
  · cases x using Fin.cases with
    | zero =>
      change y ∈ nbr (hub : V h) at hy
      rw [nbr_hub] at hy
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl|rfl <;> simp [root,checker] at hx
    | succ i =>
      change y ∈ nbr (root i) at hy
      rw [nbr_root] at hy
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl|rfl
      · simp [checker,hub] at hx
      · simp [checker,rung] at hx
      · exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  · change y ∈ nbr (pole b : V h) at hy
    rw [nbr_pole] at hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl <;> simp [checker,rung] at hx
  · change y ∈ nbr (rung i j b) at hy
    change checker (rung i j b) = checker y at hx
    change s(e (rung i j b),e y) ∈ special e
    rw [nbr_rung] at hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · cases b <;> simp [rung,checker] at hx
    · cases j using Fin.cases with
      | zero =>
        rw [before_zero] at hx ⊢
        cases b
        · simp [rung,root,checker] at hx
        · exact mem_image.mpr ⟨i,mem_univ _,Sym2.eq_swap⟩
      | succ z => rw [before_succ] at hx; exact (alt i z b hx.symm).elim
    · cases j using Fin.lastCases with
      | last => rw [after_last] at hx; simp [rung,pole,checker] at hx
      | cast z => rw [after_cast] at hx; exact (alt i z b hx).elim

lemma budget [DecidableRel (G e).Adj] : bipartite_frustration (G e) ≤ 3 := by
  let f := checker ∘ e.symm
  unfold bipartite_frustration
  refine le_trans (Finset.inf'_le _ (mem_univ f)) (le_trans (card_le_card (t:=special e) ?_) ?_)
  · intro z hz
    induction z using Sym2.ind with
    | _ x y =>
      obtain ⟨i,rfl⟩ := e.surjective x
      obtain ⟨j,rfl⟩ := e.surjective y
      obtain ⟨a,b⟩ := mem_filter.mp hz
      change (f (e i) == f (e j)) = true at b
      simp only [f,Function.comp_apply,Equiv.symm_apply_apply,beq_iff_eq] at b
      exact mono e _ _ ((rel e _ _).mp (SimpleGraph.mem_edgeFinset.mp a)) b
  · unfold special
    exact card_image_le.trans (by simp)



def stable (g : V h → Bool) : Prop :=
  ∀ x y z, y ∈ nbr x → z ∈ nbr x → g x = g y → g x = g z → y = z

variable (g : V h → Bool) (hs : stable g)
lemma two_values {a b c : Bool} (f : a ≠ b) (l : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all
include hs

lemma propagate {a b c d : V h} (ab : b ∈ nbr a) (ac : c ∈ nbr a) (bd : d ∈ nbr b)
    (bc : b ≠ c) (ad : a ≠ d) (eq : g a = g b) : g c = g d := by
  have f : g a ≠ g c := fun t => bc (hs a b c ab ac eq t)
  have l : g b ≠ g d := fun t => ad (hs b a d (symm ab) bd eq.symm t)
  rw [← eq] at l
  exact two_values f l

lemma all_rungs (i : Fin 3) (j t : Fin (h+1))
    (hj : g (rung i j false) = g (rung i j true)) :
    g (rung i t false) = g (rung i t true) := by
  let P := fun a => g (rung i a false) = g (rung i a true)
  have step (a : Fin h) : P a.castSucc ↔ P a.succ := by
    constructor
    · exact propagate g hs (cross i a.castSucc false) (link i a false) (link i a true)
        (by simp [rung]) (by simp [rung])
    · exact propagate g hs (cross i a.succ false) (prior i a false) (prior i a true)
        (by simp [rung]) (by simp [rung])
  have go (a : Fin (h+1)) : P 0 ↔ P a := by
    induction a using Fin.induction with
    | zero => rfl
    | succ x ih => exact ih.trans (step x)
  exact (go t).mp ((go j).mpr hj)


lemma root_diff (i : Fin 3) (q : g (rung i 0 false) ≠ g (rung i 0 true)) :
    g (root i) ≠ g hub := by
  intro he
  have h₁ (b : Bool) : g (root i) ≠ g (rung i 0 b) := by
    intro e'
    have bad := hs _ _ _ (symm (central i)) (first i b) he e'
    cases bad
  exact q (two_values (h₁ false) (h₁ true))

lemma pole_diff (q : ∀ i, g (rung i (Fin.last h) false) ≠ g (rung i (Fin.last h) true)) :
    g (pole false) ≠ g (pole true) := by
  classical
  intro eq
  let a (b : Bool) := univ.filter fun i => g (pole b) = g (rung i (Fin.last h) b)
  have small (b) : (a b).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have e := hs _ _ _ (final_link i b) (final_link j b)
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
    simpa [rung] using e
  have sub : univ ⊆ a false ∪ a true := by
    intro i _
    by_cases e : g (pole false) = g (rung i (Fin.last h) false)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩)
    have t := two_values (Ne.symm e) (q i)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,eq.symm.trans t⟩)
  have z := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (small false) (small true)))
  simp at z

def val (b : Bool) : ℕ := if b then 1 else 0

omit hs in
lemma countPair {a b : Bool} (ne : a ≠ b) : val a + val b = 1 := by
  cases a <;> cases b <;> first | contradiction | rfl

lemma no_split (hb : 2 * (∑ v : V h, val (g v)) = Fintype.card (V h))
    (split : ∀ i j, g (rung i j false) ≠ g (rung i j true)) : False := by
  have layer (i : Fin 3) (j : Fin (h+1)) :
      (∑ b : Bool, val (g (rung i j b))) = 1 := by
    rw [Fintype.sum_bool,add_comm]; exact countPair (split i j)
  have p : (∑ b : Bool, val (g (pole b))) = 1 := by
    rw [Fintype.sum_bool,add_comm]; exact countPair (pole_diff g hs (fun i => split i _))
  have r (i : Fin 3) : val (g (root i)) + val (g hub) = 1 :=
    countPair (root_diff g hs i (split i _))
  have tot := sum_congr (s₁:=univ) rfl (fun i _ => r i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at tot
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_succ] at hb
  change 2 * (val (g hub) + (∑ i, val (g (root i))) + ((∑ b, val (g (pole b))) +
    ∑ i, ∑ z : Fin (h+1) × Bool, val (g (rung i z.1 z.2)))) = _ at hb
  simp only [p,Fintype.sum_prod_type,layer,sum_const,card_univ,smul_eq_mul,mul_one,
    V,Fintype.card_sum,Fintype.card_fin,Fintype.card_bool,Fintype.card_prod] at hb
  omega

omit hs
lemma cost [DecidableRel (G e).Adj] (f : Fin n → Bool) (hf : is_external_bisection (G e) f) :
    h+1 ≤ boolean_edge_cost (G e) f := by
  let a := f ∘ e
  have st : stable a := fun x y z ha hb he hg =>
    e.injective (hf.2 _ _ _ ((rel e _ _).mpr ha) ((rel e _ _).mpr hb) he hg)
  have bal : 2 * (∑ v : V h, val (a v)) = Fintype.card (V h) := by
    rw [show (∑ v, val (a v)) = ∑ i, val (f i) from e.sum_comp (fun i => val (f i)),
      Fintype.card_congr e]
    simpa only [val,card_filter] using hf.1
  have bad : ∃ i j, a (rung i j false) = a (rung i j true) := by
    by_contra! no
    exact no_split a st bal no
  obtain ⟨i,j,hj⟩ := bad
  rw [← Fintype.card_fin (h+1),← card_univ]
  apply card_le_card_of_injOn (fun t => s(e (rung i t false),e (rung i t true)))
  · intro t _
    refine mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ((rel e _ _).mpr (cross i t false)),?_⟩
    change (a (rung i t false) == a (rung i t true)) = true
    exact beq_iff_eq.mpr (all_rungs a st i j t hj)
  · intro x _ y _ he
    simpa [Sym2.eq_iff,rung] using he

end LongRungs



namespace LongRungs
variable {h n : ℕ}

def trial : V h → Bool
  | .inl x => decide (x = 0)
  | .inr (.inl _) => true
  | .inr (.inr (_,j,_)) => decide (j.val % 2 = 0)

lemma stable_two {x a b c : V h} (e : nbr x = {a,b,c}) (h₁ : trial x ≠ trial a)
    (h₂ : trial x ≠ trial b) :
    ∀ y z, y ∈ nbr x → z ∈ nbr x → trial x = trial y → trial x = trial z → y = z := by
  intro y z hy hz he hf
  rw [e] at hy hz
  simp only [mem_insert,mem_singleton] at hy hz
  grind

lemma alt_trial (i : Fin 3) (j : Fin h) (b : Bool) :
    trial (rung i j.castSucc b) ≠ trial (rung i j.succ b) := by
  simp [trial,rung]; omega

lemma trial_stable (hh : h%2=1) : stable (trial (h:=h)) := by
  intro v
  rcases v with x|b|⟨i,j,b⟩
  · cases x using Fin.cases with
    | zero =>
      apply stable_two nbr_hub <;> simp [trial,root,hub]
    | succ i =>
      apply stable_two (nbr_root i) <;> simp [trial,root,rung,hub]
  · apply stable_two (nbr_pole b) <;> simp [trial,pole,rung,hh]
  · apply stable_two (a:=before i j b) (b:=after i j b) (c:=rung i j (!b))
    · rw [show (Sum.inr (Sum.inr (i,j,b)) : V h) = rung i j b from rfl,nbr_rung]
      ext; simp only [mem_insert,mem_singleton]; tauto
    · cases j using Fin.cases with
      | zero => rw [before_zero]; simp [trial,root]
      | succ t => rw [before_succ]; exact (alt_trial i t b).symm
    · cases j using Fin.lastCases with
      | last => rw [after_last]; simp [trial,pole,hh]
      | cast t => rw [after_cast]; exact alt_trial i t b

lemma trial_balanced (hh : h%2=1) : 2 * (∑ v : V h, val (trial v)) = Fintype.card (V h) := by
  let u : Fin (h+1) → ℕ := fun j => val (decide (j.val%2 = 0))
  have sum : 2 * (∑ j, u j) = h+1 := by
    have step (j : Fin h) : u j.castSucc + u j.succ = 1 := by
      simp [u,val]; split_ifs <;> omega
    have t := sum_congr (s₁:=univ) rfl (fun j _ => step j)
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at t
    have a := Fin.sum_univ_castSucc u
    have b := Fin.sum_univ_succ u
    have hz : u 0 = 1 := rfl
    have last : u (Fin.last h) = 0 := by simp [u,val,hh]
    omega
  have arm (i : Fin 3) : (∑ z : Fin (h+1) × Bool, val (trial (rung i z.1 z.2))) = h+1 := by
    refine Eq.trans ?_ sum
    rw [Fintype.sum_prod_type,mul_sum]
    apply sum_congr rfl
    intro j _; rw [Fintype.sum_bool]; simp [trial,rung,u,two_mul]
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  have c : (∑ i : Fin 4, val (trial (Sum.inl i : V h))) = 1 := by
    rw [Fin.sum_univ_four]; rfl
  have p : (∑ b : Bool, val (trial (pole b : V h))) = 2 := by rw [Fintype.sum_bool]; rfl
  unfold rung at arm
  unfold pole at p
  rw [c,p]
  simp only [arm,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,V,Fintype.card_sum,
    Fintype.card_bool,Fintype.card_prod]
  omega

lemma witness (e : V h ≃ Fin n) (hh : h%2=1) : ∃ f, is_external_bisection (G e) f := by
  let f := trial ∘ e.symm
  refine ⟨f,?_,?_⟩
  · have t := trial_balanced hh
    rw [card_filter,← e.sum_comp (fun x => if f x = true then (1:ℕ) else 0),← Fintype.card_congr e]
    simpa [f,val] using t
  · intro x y z ha hb a b
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,rfl⟩ := e.surjective y
    obtain ⟨l,rfl⟩ := e.surjective z
    simp only [f,Function.comp_apply,Equiv.symm_apply_apply] at a b
    exact congrArg e (trial_stable hh _ _ _ ((rel e _ _).mp ha) ((rel e _ _).mp hb) a b)

end LongRungs

namespace LongRungs
variable {h n : ℕ}

def label : V h → Fin 3
  | .inl x => Fin.cases 0 id x
  | .inr (.inl _) => 0
  | .inr (.inr (i,_,_)) => i

lemma triangle (a : V h → Bool) (i : Fin 3) :
    ∃ x y : V h, label x = i ∧ label y = i ∧ y ∈ nbr x ∧ a x = a y := by
  let x : V h := root i
  let y : V h := rung i 0 false
  let z : V h := rung i 0 true
  have lab : label x = i := by simp [x,label,root]
  by_cases e : a x = a y
  · exact ⟨x,y,lab,rfl,first i false,e⟩
  by_cases f : a x = a z
  · exact ⟨x,z,lab,rfl,first i true,f⟩
  exact ⟨y,z,rfl,rfl,cross i 0 false,two_values e f⟩

lemma three (e : V h ≃ Fin n) [DecidableRel (G e).Adj] :
    bipartite_frustration (G e) = 3 := by
  refine le_antisymm (budget e) ?_
  unfold bipartite_frustration
  apply Finset.le_inf'
  intro f _
  choose x y hx hy adj eq using triangle (f ∘ e)
  have card : (univ : Finset (Fin 3)).card = 3 := by simp
  rw [← card]
  apply card_le_card_of_injOn (fun t => s(e (x t),e (y t)))
  · intro i _
    refine mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ((rel e _ _).mpr (adj i)),?_⟩
    change (f (e (x i)) == f (e (y i))) = true
    exact beq_iff_eq.mpr (eq i)
  · intro i _ j _ he
    rcases Sym2.eq_iff.mp he with f|f
    · exact (hx i).symm.trans ((congrArg label (e.injective f.1)).trans (hx j))
    · exact (hx i).symm.trans ((congrArg label (e.injective f.1)).trans (hy j))

end LongRungs

open LongRungs in
theorem cubic_external_bisection_linear_ladder_obstruction (h : ℕ) (hh : h%2=1) :
    ∃ (H : SimpleGraph (Fin (6 + 6*(h+1)))) (d : DecidableRel H.Adj),
      @external_profile_graph _ H d 3 ∧ @bipartite_frustration _ _ _ H d = 3 ∧
      (∃ f, is_external_bisection H f) ∧
      ∀ f, is_external_bisection H f → h+1 ≤ @boolean_edge_cost _ _ _ H d f := by
  classical
  have hv : Fintype.card (LongRungs.V h) = 6 + 6*(h+1) := by simp [LongRungs.V]; omega
  let e := Fintype.equivFinOfCardEq hv
  letI : DecidableRel (LongRungs.G e).Adj := Classical.decRel _
  obtain ⟨a,b⟩ := connectivity e
  refine ⟨LongRungs.G e,inferInstance,⟨a,b,LongRungs.deg e,?_,LongRungs.budget e⟩,LongRungs.three e,LongRungs.witness e hh,LongRungs.cost e⟩
  rintro ⟨iso⟩
  have hh := Fintype.card_congr iso.toEquiv
  simp only [Fintype.card_fin] at hh
  omega
