import AFTD.Prelude
import AFTD.Kb.Tcs.CyclicPermutationAvoidsStableSwitches
import AFTD.Kb.Tcs.BooleanEdgeCost
import AFTD.Kb.Tcs.ExternalProfileGraph
import AFTD.Kb.Tcs.IsExternalBisection
import AFTD.Kb.Physics.BipartiteFrustration
import AFTD.Kb.Tcs.IsBridgelessGraph
import AFTD.Kb.Tcs.Op2378PetersenGraph
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.V

/-!
# external_bisection_logarithmic_construction

Topic: graphs   Node: da7c019e7003

Provenance: helper lemma. Helper for the lower bound in OP-4039, proposed here after the existence theorem in arXiv:2612.24444, Theorem 1.12.

For positive integers k ≤ L and m ≥ k exp(1000000 L/k), a connected bridgeless simple cubic graph on 2m+2k numbered vertices, outside the exceptional isomorphism class and of bipartite frustration at most 3k, has more than L monochromatic edges in every external bisection.
-/

set_option maxHeartbeats 1800000
open Finset
namespace Belt
variable {m k : ℕ}

abbrev Extra (k : ℕ) := Fin k × Bool
abbrev Port (k : ℕ) := Extra k × Fin 3
abbrev Slot (m k : ℕ) := Fin m ⊕ Port k
abbrev V (m k : ℕ) := Fin m ⊕ (Fin m ⊕ Extra k)
abbrev A (x : Fin m) : V m k := Sum.inl x
abbrev B (x : Fin m) : V m k := Sum.inr (Sum.inl x)
abbrev E (e : Extra k) : V m k := Sum.inr (Sum.inr e)
abbrev back (x : Fin m) := (finRotate m).symm x

def forbid (u v : Slot m k) : Prop := match u,v with
  | .inl x,.inl y => y = x ∨ y = back x
  | .inr _,.inr _ => True
  | _,_ => False

def flip (d : Port k) : Port k := ((d.1.1,!d.1.2),d.2)
lemma flip_twice (d : Port k) : flip (flip d) = d := by simp [flip]
lemma flip_ne (d : Port k) : flip d ≠ d := by
  intro h
  simpa [flip] using congrArg (fun z : Port k => z.1.2) h

def src : Slot m k → V m k
  | .inl x => A x
  | .inr d => E d.1

variable (p : Equiv.Perm (Slot m k))

def dest : Slot m k → V m k
  | .inl x => B x
  | .inr d => src (p.symm (.inr (flip d)))

def nbr : V m k → Finset (V m k)
  | .inl x => {B x,B (back x),dest p (p (.inl x))}
  | .inr (.inl x) => {A x,A (finRotate m x),src (p.symm (.inl x))}
  | .inr (.inr e) =>
    {dest p (p (.inr (e,0))),dest p (p (.inr (e,1))),dest p (p (.inr (e,2)))}

lemma pair_src (s : Slot m k) : dest p (p s) ∈ nbr p (src s) := by
  rcases s with x|⟨e,i⟩
  · simp [src,nbr,A]
  · fin_cases i <;> simp [src,nbr,E]

lemma pair_dst (s : Slot m k) : src s ∈ nbr p (dest p (p s)) := by
  cases h : p s with
  | inl x => simp [dest,B,nbr,← h]
  | inr d =>
    have h' := pair_src p (p.symm (.inr (flip d)))
    rw [p.apply_symm_apply] at h'
    have e : dest p (.inr (flip d)) = src s := by rw [dest,flip_twice,← h,p.symm_apply_apply]
    rw [e] at h'
    exact h'

lemma symm {x y : V m k} (h : y ∈ nbr p x) : x ∈ nbr p y := by
  rcases x with x|x|e
  · simp only [nbr,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · simp [nbr,B,A]
    · simp only [nbr,B,A,back,Equiv.apply_symm_apply,mem_insert,mem_singleton, true_or,or_true]
    · exact pair_dst p (.inl x)
  · simp only [nbr,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · simp [nbr,A,B]
    · simp only [nbr,A,B,back,Equiv.symm_apply_apply,mem_insert,mem_singleton, true_or,or_true]
    · have h' := pair_src p (p.symm (.inl x))
      rw [p.apply_symm_apply] at h'
      exact h'
  · simp only [nbr,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact pair_dst p (.inr (e,0))
    · exact pair_dst p (.inr (e,1))
    · exact pair_dst p (.inr (e,2))

variable (ok : ∀ i, ¬ forbid i (p i))
include ok

lemma extra_target (d : Port k) : ∃ x, p (.inr d) = .inl x := by
  cases e : p (.inr d) with
  | inl x => exact ⟨x,rfl⟩
  | inr t => exact (ok (.inr d) (by rw [e]; trivial)).elim

lemma port_src (d : Port k) : ∃ x, p.symm (.inr d) = .inl x := by
  cases e : p.symm (.inr d) with
  | inl x => exact ⟨x,rfl⟩
  | inr t =>
    have f := (p.symm_apply_eq).mp e
    exact (ok (.inr t) (by rw [← f]; trivial)).elim

lemma extra_distinct {d e : Port k} (h : d ≠ e) :
    dest p (p (.inr d)) ≠ dest p (p (.inr e)) := by
  obtain ⟨x,hx⟩ := extra_target p ok d
  obtain ⟨y,hy⟩ := extra_target p ok e
  rw [hx,hy]
  intro eq
  have f : x = y := Sum.inl.inj (Sum.inr.inj eq)
  exact h (Sum.inr.inj (p.injective (hx.trans ((congrArg Sum.inl f).trans hy.symm))))

lemma not_loop (v : V m k) : v ∉ nbr p v := by
  rcases v with x|x|e
  · simp only [nbr,mem_insert,mem_singleton]
    cases h : p (.inl x) with
    | inl y => simp [dest,B]
    | inr d =>
      obtain ⟨y,hy⟩ := port_src p ok (flip d)
      have ne : x ≠ y := by
        intro he
        subst y
        exact flip_ne d (Sum.inr.inj (((p.symm_apply_eq).mp hy).trans h))
      simp [dest,hy,src,B,A,ne]
  · cases h : p.symm (.inl x) <;> simp [nbr,h,src,E,A]
  · obtain ⟨x,hx⟩ := extra_target p ok (e,0)
    obtain ⟨y,hy⟩ := extra_target p ok (e,1)
    obtain ⟨z,hz⟩ := extra_target p ok (e,2)
    simp [nbr,hx,hy,hz,dest,B]

omit ok in
lemma rot_ne (hm : 2 ≤ m) (x : Fin m) : finRotate m x ≠ x := by
  cases m with
  | zero => omega
  | succ n =>
    intro h
    have e := coe_finRotate x
    rw [h] at e
    split at e
    · subst x; simp at e; omega
    · omega

lemma triple (hm : 2 ≤ m) (v : V m k) : (nbr p v).card = 3 := by
  apply card_eq_three.mpr
  rcases v with x|x|e
  · have ne : x ≠ back x := fun h => rot_ne hm x ((finRotate m).eq_symm_apply.mp h)
    refine ⟨B x,B (back x),dest p (p (.inl x)),by exact fun h => ne (Sum.inl.inj (Sum.inr.inj h)),?_,?_,rfl⟩
    all_goals
      cases h : p (.inl x) with
      | inl y =>
        have h' := ok (.inl x)
        rw [h,forbid] at h'
        simp only [dest,B,ne_eq,Sum.inr.injEq,Sum.inl.injEq]
        grind
      | inr d =>
        obtain ⟨y,hy⟩ := port_src p ok (flip d)
        simp [dest,hy,src,B,A]
  · have ne := (rot_ne hm x).symm
    refine ⟨A x,A (finRotate m x),src (p.symm (.inl x)),by exact fun h => ne (Sum.inl.inj h),?_,?_,rfl⟩
    all_goals
      cases h : p.symm (.inl x) with
      | inl y =>
        have ho := ok (.inl y)
        rw [← (p.symm_apply_eq.mp h),forbid] at ho
        have hy : finRotate m x ≠ y := fun he => ho (.inr ((finRotate m).eq_symm_apply.mpr he))
        simp only [src,A,ne_eq,Sum.inl.injEq]
        first | exact hy | exact fun e => ho (.inl e)
      | inr d => simp [src,E,A]
  · exact ⟨_,_,_,extra_distinct p ok (d:=(e,0)) (e:=(e,1)) (by simp),
      extra_distinct p ok (by simp), extra_distinct p ok (by simp),rfl⟩

def graph (q : ∀ i, ¬ forbid i (p i)) : SimpleGraph (V m k) where
  Adj x y := y ∈ nbr p x
  symm := ⟨fun _ _ h => symm p h⟩
  loopless := ⟨not_loop p q⟩


omit ok
variable {n : ℕ} (e : V m k ≃ Fin n)
abbrev relabel (q : ∀ i, ¬ forbid i (p i)) := (graph p q).comap e.symm

lemma rel (u v : V m k) (q : ∀ i, ¬ forbid i (p i)) :
    (relabel p e q).Adj (e u) (e v) ↔ v ∈ nbr p u := by
  rw [relabel,SimpleGraph.comap_adj,e.symm_apply_apply,e.symm_apply_apply]; rfl

lemma deg (hm : 2 ≤ m) (q : ∀ i, ¬ forbid i (p i))
    [DecidableRel (relabel p e q).Adj] (v : Fin n) : (relabel p e q).degree v = 3 := by
  obtain ⟨w,rfl⟩ := e.surjective v
  have hh : (relabel p e q).neighborFinset (e w) = (nbr p w).map e.toEmbedding := by
    ext y
    obtain ⟨u,rfl⟩ := e.surjective y
    rw [SimpleGraph.mem_neighborFinset,rel]
    simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hh,card_map,triple p q hm]

lemma same_all (R : Fin m → Prop)
    (h : ∀ i, R i = R (back i)) (x y : Fin m) : R x = R y := by
  cases m with
  | zero => exact x.elim0
  | succ n =>
    have all (i : Fin (n+1)) : R i = R 0 := by
      induction i using Fin.induction with
      | zero => rfl
      | succ j ih =>
        have hj : back j.succ = j.castSucc :=
          (finRotate _).symm_apply_eq.mpr (finRotate_of_lt j.isLt).symm
        exact (h j.succ).trans ((congrArg R hj).trans ih)
    exact (all x).trans (all y).symm

lemma same_of_unique (R : Fin m → Prop)
    (h : ∀ i j, R i ≠ R (back i) → R j ≠ R (back j) → i = j)
    (i : Fin m) : R i = R (back i) := by
  classical
  by_contra bad
  let w : Fin m → ℕ := fun x => if R x then 1 else 0
  have tot : ∑ x, w x = ∑ x, w (back x) :=
    ((finRotate m).symm.sum_comp w).symm
  have eq : ∑ x ∈ univ.erase i, w x = ∑ x ∈ univ.erase i, w (back x) := by
    apply sum_congr rfl
    intro j hj
    have ne := (mem_erase.mp hj).1
    have good : R j = R (back j) := Classical.byContradiction fun he => ne (h j i he bad)
    simp [w,good]
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => w (back j)) (mem_univ i),eq] at tot
  have f := Nat.add_right_cancel tot
  unfold w at f
  split_ifs at f <;> simp_all

include ok in
lemma after (hm : 2 ≤ m) (H : SimpleGraph (Fin n)) (z : Sym2 (Fin n))
    (surv : ∀ u v, v ∈ nbr p u → s(e u,e v) ≠ z → H.Adj (e u) (e v)) :
    H.Preconnected := by
  classical
  intro u v
  let R := H.Reachable u
  have force (a b : V m k) (h : b ∈ nbr p a) (hr : R (e a) ≠ R (e b)) :
      s(e a,e b) = z := by
    by_contra ne
    have t := (surv a b h ne).reachable
    exact hr (propext ⟨fun f => f.trans t, fun f => f.trans t.symm⟩)
  have along (x : Fin m) (hx : R (e (B x)) ≠ R (e (B (back x)))) :
      ∃ y, s(e (A x),e (B y)) = z := by
    by_cases h : R (e (A x)) = R (e (B x))
    · exact ⟨back x,force _ _ (by simp [A,nbr]) (fun f => hx (h.symm.trans f))⟩
    · exact ⟨x,force _ _ (by simp [A,nbr]) h⟩
  have eqb (x y : Fin m) : R (e (B x)) = R (e (B y)) := by
    refine same_all (fun i => R (e (B i))) (same_of_unique _ ?_) x y
    intro i j hi hj
    obtain ⟨a,ha⟩ := along _ hi
    obtain ⟨b,hb⟩ := along _ hj
    rcases Sym2.eq_iff.mp (ha.trans hb.symm) with h|h
    · exact Sum.inl.inj (e.injective h.1)
    · cases e.injective h.1
  let x₀ : Fin m := ⟨0,by omega⟩
  have all (a : V m k) : R (e a) = R (e (B x₀)) := by
    have aux (x y : Fin m) (hx : B x ∈ nbr p a) (hy : B y ∈ nbr p a) (ne : x ≠ y) :
        R (e a) = R (e (B x₀)) := by
      by_contra hh
      have f := force a _ hx (fun he => hh (he.trans (eqb _ _)))
      have g := force a _ hy (fun he => hh (he.trans (eqb _ _)))
      rcases Sym2.eq_iff.mp (f.trans g.symm) with h|h
      · exact ne (Sum.inl.inj (Sum.inr.inj (e.injective h.2)))
      · exact ne (Sum.inl.inj (Sum.inr.inj (e.injective (h.2.trans h.1))))
    rcases a with x|x|d
    · exact aux x (back x) (by simp [nbr]) (by simp [nbr]) fun h =>
        rot_ne hm x ((finRotate m).eq_symm_apply.mp h)
    · exact eqb x x₀
    · obtain ⟨x,hx⟩ := extra_target p ok (d,0)
      obtain ⟨y,hy⟩ := extra_target p ok (d,1)
      apply aux x y (by simp [nbr,hx,dest]) (by simp [nbr,hy,dest])
      intro he
      subst y
      have f := p.injective (hx.trans hy.symm)
      simp at f
  have heq : R u = R v := by
    simpa using (all (e.symm u)).trans (all (e.symm v)).symm
  exact heq.mp SimpleGraph.Reachable.rfl

include ok in
lemma connectivity (hm : 2 ≤ m) :
    (relabel p e ok).Connected ∧ is_bridgeless_graph (relabel p e ok) := by
  let x := e (A ⟨0,by omega⟩)
  letI : Nonempty (Fin n) := ⟨x⟩
  constructor
  · exact ⟨after p ok e hm _ s(x,x) (fun u v h _ => (rel p e u v ok).mpr h)⟩
  · intro z _
    induction z using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.isBridge_iff,not_not]
      exact after p ok e hm _ s(u,v) (fun a b h ne =>
        SimpleGraph.deleteEdges_adj.mpr ⟨(rel p e a b ok).mpr h,ne⟩) u v

end Belt

open Finset
namespace Belt
variable {m k n : ℕ} (p : Equiv.Perm (Slot m k))
    (ok : ∀ i, ¬ forbid i (p i)) (e : V m k ≃ Fin n)

def base : V m k → Bool
  | .inl _ => true
  | .inr (.inl _) => false
  | .inr (.inr _) => true

def defect (d : Port k) : Sym2 (Fin n) :=
  s(e (src (p.symm (.inr d))),e (src (p.symm (.inr (flip d)))))

def marks := univ.image (fun t : Fin k × Fin 3 => defect p e ((t.1,false),t.2))

lemma mark (d : Port k) : defect p e d ∈ marks p e := by
  obtain ⟨⟨x,b⟩,i⟩ := d
  refine mem_image.mpr ⟨(x,i),mem_univ _,?_⟩
  cases b
  · rfl
  · exact Sym2.eq_swap

include ok in
lemma cover (x y : V m k) (h : y ∈ nbr p x) (hb : base x = base y) :
    s(e x,e y) ∈ marks p e := by
  rcases x with x|x|d
  · simp only [nbr,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · contradiction
    · contradiction
    cases h : p (.inl x) with
    | inl z => rw [h] at hb; contradiction
    | inr d =>
      have hd := mark p e d
      unfold defect at hd
      rw [p.symm_apply_eq.mpr h.symm] at hd
      exact hd
  · cases f : p.symm (.inl x) <;> simp [nbr,f,src,E,A] at h <;>
      rcases h with rfl|rfl|rfl <;> contradiction
  · obtain ⟨a,ha⟩ := extra_target p ok (d,0)
    obtain ⟨b,hb'⟩ := extra_target p ok (d,1)
    obtain ⟨c,hc⟩ := extra_target p ok (d,2)
    simp [nbr,ha,hb',hc,dest] at h
    rcases h with rfl|rfl|rfl <;> contradiction

lemma budget [DecidableRel (relabel p e ok).Adj] :
    bipartite_frustration (relabel p e ok) ≤ 3*k := by
  let f := base ∘ e.symm
  unfold bipartite_frustration
  refine le_trans (Finset.inf'_le _ (mem_univ f)) (le_trans (card_le_card (t:=marks p e) ?_) ?_)
  · intro z hz
    induction z using Sym2.ind with
    | _ x y =>
      obtain ⟨i,rfl⟩ := e.surjective x
      obtain ⟨j,rfl⟩ := e.surjective y
      obtain ⟨h,hb⟩ := mem_filter.mp hz
      change (f (e i) == f (e j)) = true at hb
      simp only [f,Function.comp_apply,Equiv.symm_apply_apply,beq_iff_eq] at hb
      exact cover p ok e _ _ ((rel p e _ _ ok).mp (SimpleGraph.mem_edgeFinset.mp h)) hb
  · unfold marks
    exact card_image_le.trans (by simp [mul_comm])

lemma charge [DecidableRel (relabel p e ok).Adj] (f : Fin n → Bool)
    (S : Finset (Fin m))
    (h : ∀ x ∈ S, ∃ y, B y ∈ nbr p (A x) ∧ f (e (A x)) = f (e (B y))) :
    S.card ≤ boolean_edge_cost (relabel p e ok) f := by
  classical
  let g := fun x : Fin m => if hx : x ∈ S then (h x hx).choose else x
  apply card_le_card_of_injOn (fun x => s(e (A x),e (B (g x))))
  · intro x hx
    change x ∈ S at hx
    have hf : B (g x) ∈ nbr p (A x) ∧ f (e (A x)) = f (e (B (g x))) := by
      simpa only [g,dif_pos hx] using (h x hx).choose_spec
    refine mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ((rel p e _ _ ok).mpr hf.1),?_⟩
    change (f (e (A x)) == f (e (B (g x)))) = true
    exact beq_iff_eq.mpr hf.2
  · intro x _ y _ he
    rcases Sym2.eq_iff.mp he with h|h
    · exact Sum.inl.inj (e.injective h.1)
    · cases e.injective h.1

lemma comp {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (f : Fin n → Bool)
    (hf : is_external_bisection G f) :
    is_external_bisection G (fun i => !(f i)) ∧
    boolean_edge_cost G (fun i => !(f i)) = boolean_edge_cost G f := by
  constructor
  · constructor
    · have h := card_filter_add_card_filter_not (s:=univ) (fun i => f i = true)
      have h' := hf.1
      simp only [card_univ,Bool.not_eq_true,Bool.not_eq_true'] at h h' ⊢
      omega
    · intro i j l a b e₁ e₂
      exact hf.2 _ _ _ a b (by simpa using e₁) (by simpa using e₂)
  · unfold boolean_edge_cost
    congr 1
    ext z
    induction z using Sym2.ind with
    | _ x y =>
      simp only [mem_filter]
      change (_ ∧ ((!f x) == (!f y)) = true) ↔ (_ ∧ (f x == f y) = true)
      simp
end Belt

set_option maxHeartbeats 2000000
open Finset ProfileAvoid
namespace Belt
variable {m k n : ℕ}

def interior (w : Fin m → Bool) :=
  univ.filter fun i => w i = true ∧ w (back i) = true

def border (w : Fin m → Bool) :=
  univ.filter fun i => w i ≠ w (back i)

def D (w : Fin m → Bool) : Finset (Slot m k) := (border w).disjSum univ
def I (w : Fin m → Bool) : Finset (Slot m k) := (interior w).disjSum ∅
def T (w : Fin m → Bool) : Finset (Slot m k) :=
  (univ.filter fun i => w i = true).disjSum univ

lemma cards (w : Fin m → Bool) :
    (interior w).card + runs w = sizeW w ∧ (border w).card = 2*runs w := by
  have h : (interior w).card + runs w = sizeW w := by
    simp only [interior,runs,sizeW,card_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold back
    cases w i <;> cases w ((finRotate m).symm i) <;> decide
  refine ⟨h,?_⟩
  have hh : (border w).card + 2*(interior w).card = sizeW w + sizeW w := by
    have same : (∑ i, if w (back i) then 1 else 0 : ℕ) = sizeW w := by
      rw [sizeW,card_filter]
      exact (finRotate m).symm.sum_comp (fun i => if w i then 1 else 0)
    conv_rhs => rhs; rw [← same]
    simp only [border,interior,sizeW,card_filter,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases w i <;> cases w (back i) <;> decide
  omega

lemma slot_cards (w : Fin m → Bool) :
    (D (k:=k) w).card ≤ 2*runs w + 6*k ∧ (I (k:=k) w).card + runs w = sizeW w ∧
    (T (k:=k) w).card = sizeW w + 6*k := by
  obtain ⟨h,g⟩ := cards w
  simp only [D,I,T,card_disjSum,card_empty,card_univ,Port,Extra,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin,sizeW] at *
  omega

lemma forbidden_counts (hk : 1 ≤ k) [DecidableRel (forbid (m:=m) (k:=k))] :
    (∀ a : Slot m k, (univ.filter (forbid a)).card ≤ 6*k) ∧
    (∀ c : Slot m k, (univ.filter fun b => forbid b c).card ≤ 6*k) := by
  have card : ((∅ : Finset (Fin m)).disjSum (univ : Finset (Port k))).card = 6*k := by
    simp [Port,Extra]; omega
  constructor
  · intro a
    rcases a with x|d
    · refine (card_le_card (t:={Sum.inl x,Sum.inl (back x)}) ?_).trans ?_
      · rintro (y|y) h <;> simpa [forbid] using (mem_filter.mp h).2
      · have := card_insert_le (Sum.inl x : Slot m k) {Sum.inl (back x)}
        rw [card_singleton] at this
        omega
    · refine le_trans (card_le_card ?_) card.le
      rintro (y|y) h <;> simpa [forbid] using (mem_filter.mp h).2
  · intro a
    rcases a with x|d
    · refine (card_le_card (t:={Sum.inl x,Sum.inl (finRotate m x)}) ?_).trans ?_
      · rintro (y|y) h
        · rcases (show x = y ∨ x = back y from (mem_filter.mp h).2) with hx|hx
          · exact mem_insert.mpr (Or.inl (congrArg Sum.inl hx.symm))
          · exact mem_insert.mpr (Or.inr (mem_singleton.mpr
              (congrArg Sum.inl ((finRotate m).eq_symm_apply.mp hx).symm)))
        · exact False.elim (mem_filter.mp h).2
      · have := card_insert_le (Sum.inl x : Slot m k) {Sum.inl (finRotate m x)}
        rw [card_singleton] at this
        omega
    · refine le_trans (card_le_card ?_) card.le
      rintro (y|y) h <;> simpa [forbid] using (mem_filter.mp h).2

variable (p : Equiv.Perm (Slot m k)) (ok : ∀ i, ¬ forbid i (p i)) (e : V m k ≃ Fin n)

lemma balance (f : Fin n → Bool) (hf : is_external_bisection (relabel p e ok) f) :
    (univ.filter fun x => f (e (A x)) = false).card +
    (univ.filter fun d => f (e (E d)) = false).card =
    sizeW (fun x => f (e (B x))) + k := by
  have card := Fintype.card_congr e
  simp only [V,Extra,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at card
  have h := hf.1
  rw [card_filter,← e.sum_comp (fun x => if f x = true then (1:ℕ) else 0),
    Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.card_fin] at h
  have h₁ (x : Fin m) : (if f (e (A x)) = true then 1 else 0 : ℕ) +
      (if f (e (A x)) = false then 1 else 0) = 1 := by cases f (e (A x)) <;> decide
  have h₂ (x : Extra k) : (if f (e (E x)) = true then 1 else 0 : ℕ) +
      (if f (e (E x)) = false then 1 else 0) = 1 := by cases f (e (E x)) <;> decide
  have h₃ := sum_congr (s₁:=univ) rfl (fun x _ => h₁ x)
  have h₄ := sum_congr (s₁:=univ) rfl (fun x _ => h₂ x)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,card_univ,Extra,
    Fintype.card_fin,Fintype.card_prod,Fintype.card_bool] at h₃ h₄
  simp only [sizeW,card_filter,A,B,E,Extra] at *
  linarith only [h,h₃,h₄,card]


variable (f : Fin n → Bool) (hf : is_external_bisection (relabel p e ok) f)
abbrev word (e : V m k ≃ Fin n) (f : Fin n → Bool) (i : Fin m) := f (e (B i))

include hf in
lemma unique {u v w : V m k} (a : v ∈ nbr p u) (b : w ∈ nbr p u)
    (c : f (e u) = f (e v)) (d : f (e u) = f (e w)) : v = w :=
  e.injective (hf.2 _ _ _ ((rel p e _ _ ok).mpr a) ((rel p e _ _ ok).mpr b) c d)

include hf in
lemma double (hm : 2 ≤ m) (x : Fin m) (c : Bool)
    (h : f (e (B x)) = c) (g : f (e (B (back x))) = c) : f (e (A x)) ≠ c := by
  intro bad
  have h' := unique p ok e f hf (u:=A x) (v:=B x) (w:=B (back x))
    (by simp [A,nbr]) (by simp [A,nbr]) (bad.trans h.symm) (bad.trans g.symm)
  exact rot_ne hm x ((finRotate m).eq_symm_apply.mp (Sum.inl.inj (Sum.inr.inj h')))

lemma miss {s : Slot m k} (h : p s ∉ T (word e f)) :
    ∃ y, p s = .inl y ∧ f (e (B y)) = false := by
  cases q : p s with
  | inl y =>
    refine ⟨y,rfl,?_⟩
    simpa [T,q,word] using h
  | inr d => simp [q,T] at h

include hf in
lemma forcedA (hm : 2 ≤ m) (x : Fin m) (hx : f (e (A x)) = false)
    (h : x ∉ interior (word e f)) :
    Sum.inl x ∈ (D (word e f)).filter fun i => p i ∈ T (word e f) := by
  have ne : f (e (B x)) ≠ f (e (B (back x))) := by
    intro eq
    cases h' : f (e (B x)) with
    | false => exact double p ok e f hf hm x false h' (eq.symm.trans h') hx
    | true => exact h (mem_filter.mpr ⟨mem_univ _,h',eq.symm.trans h'⟩)
  refine mem_filter.mpr ⟨inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,ne⟩),?_⟩
  by_contra bad
  obtain ⟨y,hy,hf'⟩ := miss p e f bad
  have h₁ : B y ∈ nbr p (A x) := by simp [A,nbr,hy,dest]
  have h₂ : ¬ (y = x ∨ y = back x) := by
    have b := ok (.inl x); rw [hy] at b; exact b
  have h₃ : f (e (B x)) = false ∨ f (e (B (back x))) = false := by
    cases h' : f (e (B x)) <;> cases g' : f (e (B (back x))) <;> simp_all only [ne_eq,not_true_eq_false,or_true,true_or]
  rcases h₃ with ha|ha
  · exact h₂ (.inl (Sum.inl.inj (Sum.inr.inj
      (unique p ok e f hf h₁ (v:=B y) (w:=B x) (by simp [nbr,A])
        (hx.trans hf'.symm) (hx.trans ha.symm)))))
  · exact h₂ (.inr (Sum.inl.inj (Sum.inr.inj
      (unique p ok e f hf h₁ (v:=B y) (w:=B (back x)) (by simp [nbr,A])
        (hx.trans hf'.symm) (hx.trans ha.symm)))))

include hf in
lemma forcedE (d : Extra k) (hd : f (e (E d)) = false) :
    ∃ i : Fin 3, p (.inr (d,i)) ∈ T (word e f) := by
  by_contra! no
  obtain ⟨x,hx,h1⟩ := miss p e f (no 0)
  obtain ⟨y,hy,h2⟩ := miss p e f (no 1)
  have eq := unique p ok e f hf (u:=E d) (v:=B x) (w:=B y)
    (by simp [E,nbr,hx,dest]) (by simp [E,nbr,hy,dest]) (hd.trans h1.symm) (hd.trans h2.symm)
  have he := Sum.inl.inj (Sum.inr.inj eq)
  subst y
  have he' := p.injective (hx.trans hy.symm)
  simp at he'

include hf in
lemma hits (hm : 2 ≤ m) :
    runs (word e f) + k ≤ ((D (word e f)).filter fun i => p i ∈ T (word e f)).card := by
  let X := univ.filter fun x => f (e (A x)) = false
  let Y := univ.filter fun d => f (e (E d)) = false
  let S := interior (word e f)
  let g := fun d : Extra k => if hd : f (e (E d)) = false then
      (forcedE p ok e f hf d hd).choose else (0 : Fin 3)
  let Z := Y.image fun d => (d,g d)
  have cz : Z.card = Y.card := card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
  have sub : (X \ S).disjSum Z ⊆ (D (word e f)).filter fun i => p i ∈ T (word e f) := by
    rintro (x|⟨d,i⟩) h
    · obtain ⟨hx,hs⟩ := mem_sdiff.mp (inl_mem_disjSum.mp h)
      exact forcedA p ok e f hf hm x (mem_filter.mp hx).2 hs
    · obtain ⟨d',hd',eq⟩ := mem_image.mp (inr_mem_disjSum.mp h)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      refine mem_filter.mpr ⟨inr_mem_disjSum.mpr (mem_univ _),?_⟩
      have hd := (mem_filter.mp hd').2
      unfold g
      rw [dif_pos hd]
      exact (forcedE p ok e f hf d' hd).choose_spec
  apply le_trans _ (card_le_card sub)
  rw [card_disjSum,cz]
  have bal : X.card + Y.card = sizeW (word e f) + k := balance p ok e f hf
  have h₁ : S.card + runs (word e f) = sizeW (word e f) := (cards _).1
  have h₂ := card_sdiff_add_card_inter X S
  have h₃ := card_le_card (inter_subset_right (s₁:=X) (s₂:=S))
  omega


variable [DecidableRel (relabel p e ok).Adj]

lemma runs_cost : runs (word e f) ≤ boolean_edge_cost (relabel p e ok) f := by
  apply charge p ok e f
  intro x hx
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hx).2
  cases h : f (e (A x)) with
  | true => exact ⟨x,by simp [nbr,A],h₁.symm⟩
  | false => exact ⟨back x,by simp [nbr,A],h₂.symm⟩

include hf in
lemma interior_cost (hm : 2 ≤ m) :
    (I (k:=k) (word e f)).card ≤
      ((I (word e f)).filter fun i => p i ∈ T (word e f)).card +
        boolean_edge_cost (relabel p e ok) f := by
  let S := (interior (word e f)).filter fun x => p (.inl x) ∉ T (word e f)
  have c : S.card ≤ boolean_edge_cost (relabel p e ok) f := by
    apply charge p ok e f
    intro x hx
    obtain ⟨hi,hp⟩ := mem_filter.mp hx
    obtain ⟨y,hy,hv⟩ := miss p e f hp
    obtain ⟨a,b⟩ := (mem_filter.mp hi).2
    have he := double p ok e f hf hm x true a b
    exact ⟨y,by simp [nbr,A,hy,dest],(Bool.not_eq_true _ |>.mp he).trans hv.symm⟩
  have eq : ((I (word e f)).filter fun i => p i ∉ T (word e f)) =
      S.disjSum (∅ : Finset (Port k)) := by
    ext i
    rcases i with i|i <;> simp [S,I]
  have h := card_filter_add_card_filter_not (s:=I (word e f)) (fun i => p i ∈ T (word e f))
  rw [eq,card_disjSum,card_empty] at h
  omega

lemma orientation :
    2*sizeW (word e f) ≤ m ∨ 2*sizeW (word e (fun x => !(f x))) ≤ m := by
  have h := card_filter_add_card_filter_not (s:=univ) (fun i => word e f i = true)
  simp only [sizeW,word,Bool.not_eq_true,Bool.not_eq_true',card_univ,Fintype.card_fin] at *
  omega

end Belt

open Belt ProfileAvoid in
theorem external_bisection_logarithmic_construction
    (m k L : ℕ) (hk : 1 ≤ k) (hl : k ≤ L)
    (hm : (k : ℝ) * Real.exp (1000000*((L : ℝ)/k)) ≤ m) :
    ∃ (G : SimpleGraph (Fin (2*m+2*k))) (d : DecidableRel G.Adj),
      @external_profile_graph _ G d (3*k) ∧
        ∀ f, is_external_bisection G f → L < @boolean_edge_cost _ _ _ G d f := by
  classical
  have mm := ProfileRates.scale hk hl hm
  have hm' : 2 ≤ m := by omega
  have hc : Fintype.card (Slot m k) = m+6*k := by
    simp [Slot,Extra,Port]; omega
  have hv : Fintype.card (V m k) = 2*m+2*k := by
    simp [Belt.V,Extra]; omega
  let e := Fintype.equivFinOfCardEq hv
  obtain ⟨row,col⟩ := forbidden_counts (m:=m) hk
  obtain ⟨p,ok,good⟩ := cyclic_permutation_avoids_stable_switches hk hl hm forbid
    row col hc D I T (fun w => (slot_cards w).1) (fun w => (slot_cards w).2.1)
    (fun w => (slot_cards w).2.2)
  let G := relabel p e ok
  let d : DecidableRel G.Adj := Classical.decRel _
  letI : DecidableRel (relabel p e ok).Adj := d
  refine ⟨G,d,?_,?_⟩
  · have g := connectivity p ok e hm'
    refine ⟨g.1,g.2,deg p e hm' ok,?_,budget p ok e⟩
    rintro ⟨iso⟩
    have hh := Fintype.card_congr iso.toEquiv
    simp only [Fintype.card_fin] at hh
    omega
  · have bound (f : Fin (2*m+2*k) → Bool) (hf : is_external_bisection G f)
        (h : 2*sizeW (word e f) ≤ m) : L < @boolean_edge_cost _ _ _ G d f := by
      by_contra! bad
      have key := good (word e f) h ((runs_cost p ok e f).trans bad) (hits p ok e f hf hm')
      exact (not_le_of_gt key) ((interior_cost p ok e f hf hm').trans (Nat.add_le_add_left bad _))
    intro f hf
    rcases orientation e f with h|h
    · exact bound f hf h
    · have cc := @Belt.comp _ G d f hf
      exact (bound _ cc.1 h).trans_eq cc.2
