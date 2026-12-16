import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440ExactTrackCharge
import AFTD.Kb.Tcs.Op3440DisjointLinkParity
import AFTD.Kb.Tcs.Op3440ExteriorTourBudget
import AFTD.Kb.Tcs.Op3440LinkSignatureExchange
import AFTD.Kb.Tcs.Op3440PinnedTourParity
import AFTD.Kb.Tcs.Op3440PinnedTourLayout
import AFTD.Kb.Tcs.Op3440EqualTourContacts
import AFTD.Kb.Tcs.Op3440MixedPermutationCost
import AFTD.Kb.Tcs.Op3440ExteriorSetCircumference
import AFTD.Kb.Tcs.Op3440MixedIntersectionGradedExterior
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.F

/-!
# op3440_common_track_model

Topic: graphs   Node: 9ee493f11897

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1 and Section 2. Clean links between tracks of complementary tours for op3440_detour_cummerbund_common_vertices.

Mark all common sites of a simple path and a cycle presented as a second simple path with a closing edge. With at least two such marks, their two successor orders on the marks give an incidence model as in op3440_disjoint_link_parity. The site sets are singletons, tracks have as private bodies the open cyclic intervals of the two walks, the pins are the two steps out of a chosen root, and the total charge is at least twice the length of the cycle.
-/

set_option maxHeartbeats 3000000
namespace OP3440.Cord
open SimpleGraph SimpleGraph.Walk Finset Rect Fans Fans.Strong Cover Net Shade
variable {W : Type*} [DecidableEq W] {G : SimpleGraph W} {u v w x y z : W}
    {P : G.Walk u v} {R : G.Walk x w} {C : G.Walk w w} {Y : Finset W} {j : W → W}
    {p c : ℕ}

lemma build (h : ∀ x ∈ Y, x ∈ P.support) (hY : 2 ≤ Y.card) : ∃ j, Rim P Y j := by
  obtain ⟨j,hj,hn,hi⟩ := Paired.next_map h hY
  exact ⟨j,h,card_pos.mp (by omega),fun x hx => (hj x hx).1,hi,hn,fun x hx => (hj x hx).2⟩

def perm (r : Rim P Y j) : ↥Y → ↥Y := fun x => ⟨j x,(r.into x x.property)⟩

lemma perm_ne (r : Rim P Y j) (x : ↥Y) : x ≠ perm r x :=
  fun h => r.ne _ x.property (congrArg Subtype.val h)

lemma perm_inj (r : Rim P Y j) : Function.Injective (perm r) := by
  intro x y h
  exact Subtype.ext (r.inj x.property y.property (congrArg Subtype.val h))

lemma propagate (r : Rim P Y j) {Z : Type*} (f : ↥Y → Z) (b : ↥Y)
    (h : ∀ x, x ≠ b → f x = f (perm r x)) (x : ↥Y) : f x = f b := by
  by_cases hb : x = b
  · rw [hb]
  rw [h x hb]
  by_cases he : perm r x = b
  · rw [he]
  exact propagate r f b h (perm r x)
termination_by span P x b
decreasing_by
  apply span_down (r.mem _ x.2) (r.mem _ (perm r x).2) (r.mem _ b.2)
  refine lt_of_le_of_ne (r.step _ x.2 _ b.2) ?_
  intro eq
  have := pos_lt _ (r.mem _ b.2)
  have := pos_lt _ (r.mem _ x.2)
  have := pos_lt _ (r.mem _ (r.into _ x.2))
  apply he
  apply Subtype.ext
  apply idx (r.mem _ (r.into _ x.2)) (r.mem _ b.2)
  change span P x (j x) = span P x b at eq
  unfold span at eq
  split_ifs at eq <;> omega

lemma strip_out (r : Rim P Y j) (hx : x ∈ Y) (hz : z ∈ strip P x (j x)) : z ∉ Y :=
  fun h => hz.2.not_ge (r.step x hx z h)

lemma contains (r : Rim P Y j) (hz : z ∈ P.support) (hn : z ∉ Y) :
    ∃ x ∈ Y, z ∈ strip P x (j x) := by
  obtain ⟨x,hx,hmin⟩ := exists_min_image Y (fun x => span P x z) r.pos
  refine ⟨x,hx,hz,?_⟩
  have h1 := hmin _ (r.into _ hx)
  have hx' := pos_lt _ (r.mem _ hx)
  have hy' := pos_lt _ (r.mem _ (r.into _ hx))
  have hz' := pos_lt _ hz
  have ne : pos P z ≠ pos P (j x) :=
    fun he => hn ((idx hz (r.mem _ (r.into _ hx)) he).symm ▸ r.into _ hx)
  have ne' : pos P x ≠ pos P (j x) :=
    fun he => r.ne x hx (idx (r.mem _ hx) (r.mem _ (r.into _ hx)) he)
  unfold span at *
  split_ifs at * <;> omega

lemma adjacent (r : Rim P Y j) (hx : x ∈ P.support) (hy : y ∈ P.support)
    (hx' : x ∉ Y) (hy' : y ∉ Y) (h : span P x y = 1) :
    ∃ a ∈ Y, x ∈ strip P a (j a) ∧ y ∈ strip P a (j a) := by
  obtain ⟨a,ha,ht⟩ := contains r hx hx'
  refine ⟨a,ha,ht,hy,?_⟩
  have h0 := ht.2
  have h1 := pos_lt _ hx
  have h2 := pos_lt _ hy
  have h3 := pos_lt _ (r.mem _ ha)
  have h4 := pos_lt _ (r.mem _ (r.into _ ha))
  have ne : pos P y ≠ pos P (j a) :=
    fun he => hy' ((idx hy (r.mem _ (r.into _ ha)) he).symm ▸ r.into _ ha)
  unfold span at h h0 ⊢
  split_ifs at * <;> omega

lemma edge (hp : P.IsPath) (h : s(x,y) ∈ P.edges) :
    x ∈ P.support ∧ y ∈ P.support ∧ (span P x y = 1 ∨ span P y x = 1) := by
  obtain ⟨i,hi,he⟩ := (P.mk_mem_edges_iff_exists).mp h
  have h1 : span P (P.getVert i) (P.getVert (i+1)) = 1 := by
    rw [span,pos_get hp,pos_get hp]
    split <;> omega
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨P.getVert_mem_support _,P.getVert_mem_support _,.inl h1⟩
  exact ⟨P.getVert_mem_support _,P.getVert_mem_support _,.inr h1⟩

lemma eq_edge (hp : P.IsPath) (hx : x ∈ P.support) (hy : y ∈ P.support)
    (h : span P x y = 1) : s(x,y) ∈ P.edges ∨ (x = v ∧ y = u) := by
  have := pos_lt _ hx
  have := pos_lt _ hy
  unfold span at h
  split at h
  · left
    apply (P.mk_mem_edges_iff_exists).mpr
    refine ⟨pos P x,by omega,?_⟩
    rw [show pos P x + 1 = pos P y by omega]
    exact congrArg₂ (fun a b => s(a,b)) (P.getVert_support_idxOf hx) (P.getVert_support_idxOf hy)
  right
  exact ⟨idx hx P.end_mem_support (by rw [pos_last hp]; omega),
    idx hy P.start_mem_support (by rw [pos_first]; omega)⟩

lemma nonempty (hp : P.IsPath) (r : Rim P Y j)
    (h : ∀ a ∈ Y, ∀ b ∈ Y, s(a,b) ∉ P.edges)
    (h0 : v ∈ Y → u ∉ Y) (hx : x ∈ Y) : (strip P x (j x)).Nonempty := by
  have ha := r.mem _ hx
  have hb := r.mem _ (r.into _ hx)
  have h1 := (span_pos ha hb).1
  have h2 : 1 < span P x (j x) := by
    apply lt_of_le_of_ne h1
    intro he
    rcases eq_edge hp ha hb he.symm with e|⟨e,f⟩
    · exact h _ hx _ (r.into _ hx) e
    exact h0 (e ▸ hx) (f ▸ r.into _ hx)
  have := pos_lt _ ha
  by_cases he : pos P x < P.length
  · refine ⟨P.getVert (pos P x + 1),P.getVert_mem_support _,lt_of_eq_of_lt ?_ h2⟩
    rw [span,pos_get hp]
    split <;> omega
  refine ⟨u,P.start_mem_support,lt_of_eq_of_lt ?_ h2⟩
  rw [span,pos_first]
  split <;> omega

end OP3440.Cord

namespace OP3440.Cord
open SimpleGraph SimpleGraph.Walk Finset Rect Fans Fans.Strong Cover Net Shade
variable {V : Type*} [DecidableEq V] [Fintype V] {s : Bool → V → V} {r : V}

structure Orders (s : Bool → V → V) : Prop where
  ne : ∀ d v, v ≠ s d v
  inj : ∀ d, Function.Injective (s d)
  all : ∀ d (f : V → ZMod 2) (b : V), (∀ v, v ≠ b → f v = f (s d v)) → ∀ v, f v = f b

def stars (s : Bool → V → V) (v : V) : Finset (Bool × V) :=
  univ.filter fun e => e.2 = v ∨ s e.1 e.2 = v

def pin (r : V) (d : Bool) := (d,r)

lemma inc (v : V) (e : Bool × V) :
    e ∈ stars s v ↔ e.2 = v ∨ s e.1 e.2 = v := by simp [stars]

lemma first (s : Bool → V → V) (v : V) (d : Bool) : (d,v) ∈ stars s v :=
  (inc _ _).mpr (.inl rfl)

lemma second (s : Bool → V → V) (v : V) (d : Bool) : (d,v) ∈ stars s (s d v) :=
  (inc _ _).mpr (.inr rfl)

lemma twice (h : Orders s) (e : Bool × V) :
    (univ.filter fun v => e ∈ stars s v).card = 2 := by
  have hs : (univ.filter fun v => e ∈ stars s v) = {e.2,s e.1 e.2} := by
    ext; simp [inc,eq_comm]
  rw [hs,card_pair (h.ne _ _)]

lemma original (h : Orders s) (r : V) : OP3440.Shade.pair (stars s) r (pin r) Prod.fst := by
  have hb : balanced (stars s) (pin r) Prod.fst := by
    refine ⟨fun _ => rfl,fun v d => ?_⟩
    obtain ⟨u,hu⟩ := Finite.surjective_of_injective (h.inj d) v
    have eq : atColor (stars s) Prod.fst v d = {(d,v),(d,u)} := by
      ext ⟨i,x⟩
      simp only [atColor,mem_filter,inc,mem_insert,mem_singleton,Prod.mk.injEq]
      constructor
      · rintro ⟨h0,rfl⟩
        rcases h0 with h0|h0
        · exact .inl ⟨rfl,h0⟩
        exact .inr ⟨rfl,h.inj _ (h0.trans hu.symm)⟩
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact ⟨.inl rfl,rfl⟩
      exact ⟨.inr hu,rfl⟩
    rw [eq,card_pair (fun he => h.ne d u (hu.trans (congrArg Prod.snd he)).symm)]
  refine ⟨hb,(tied_iff hb).mpr ?_⟩
  rintro B hB ⟨d,x⟩
  obtain ⟨u,hu⟩ := Finite.surjective_of_injective (h.inj d) r
  refine h.all d (fun v => B (d,v)) u ?_ x |>.trans ?_
  · intro v hv
    exact hB (s d v) (fun he => hv (h.inj d (he.trans hu.symm))) _ (second s v d)
      _ (first s _ d) rfl
  exact (h.all d (fun v => B (d,v)) u (fun v hv =>
    hB (s d v) (fun he => hv (h.inj d (he.trans hu.symm))) _ (second s v d)
      _ (first s _ d) rfl) r).symm

lemma blue_diff (h : Orders s) (A : Bool × V → Bool)
    (ha : OP3440.Shade.pair (stars s) r (pin r) A) (hd : A ≠ Prod.fst) :
    ∃ v, A (true,v) = false := by
  by_contra! hn
  have ht (v) : A (true,v) = true := Bool.eq_true_of_not_eq_false (hn v)
  apply hd
  funext e
  have he : A e = true ↔ e.1 = true := by
    have eq : atColor (stars s) Prod.fst e.2 true = atColor (stars s) A e.2 true := by
      apply eq_of_subset_of_card_le
      · rintro ⟨i,v⟩ hx
        obtain ⟨hi,rfl⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hi,ht _⟩
      rw [ha.1.2,(original h r).1.2]
    have hf : e ∈ stars s e.2 := first s _ _
    simpa only [atColor,mem_filter,hf,true_and] using
      (show e ∈ atColor (stars s) A e.2 true ↔ e ∈ atColor (stars s) Prod.fst e.2 true by rw [eq])
  exact Bool.eq_iff_iff.mpr he

end OP3440.Cord

namespace OP3440.Cord
open SimpleGraph SimpleGraph.Walk Finset Rect Fans Fans.Strong Cover Net Shade
variable {W : Type*} [DecidableEq W] {G : SimpleGraph W} {u v w x y z : W}
    {P : G.Walk u v} {R : G.Walk x w} {C : G.Walk w w} {Y : Finset W} {j : W → W}
    {p c : ℕ}
variable {a b : W} {Q : G.Walk a b} {g k : W → W}
    {X : Finset W} (f : Rim P X g) (t : Rim Q X k)

def successors (f : Rim P X g) (t : Rim Q X k) (d : Bool) : ↥X → ↥X :=
  if d then perm t else perm f

def walls (f : Rim P X g) (t : Rim Q X k) (e : Bool × ↥X) : Set W :=
  if e.1 then strip Q e.2 (k e.2) else strip P e.2 (g e.2)

def charge (f : Rim P X g) (t : Rim Q X k) (e : Bool × ↥X) : ℤ :=
  if e.1 then due Q (Q.length+1) e.2 (k e.2) else due P (Q.length+1) e.2 (g e.2)

def broken (f : Rim P X g) (t : Rim Q X k) (e : Bool × ↥X) : Prop :=
  e.1 = false ∧ backwards P e.2 (g e.2)

lemma orders : Orders (successors f t) := by
  constructor
  · intro d
    cases d
    · exact perm_ne f
    exact perm_ne t
  · intro d
    cases d
    · exact perm_inj f
    exact perm_inj t
  intro d F b
  cases d
  · exact fun H => propagate f F b H
  exact fun H => propagate t F b H

lemma apart (h : ∀ z ∈ P.support, z ∈ Q.support → z ∈ X) (i j : Bool × ↥X) (hn : i ≠ j) :
    Disjoint (walls f t i) (walls f t j) := by
  have mix (u v : ↥X) : Disjoint (strip P u (g u)) (strip Q v (k v)) :=
    Set.disjoint_left.mpr fun z ha hb => strip_out f u.property ha (h _ ha.1 hb.1)
  rcases i with ⟨d,i⟩
  rcases j with ⟨e,j⟩
  cases d <;> cases e
  · exact strip_sep f i.property j.property (fun he => hn (congrArg (Prod.mk false) (Subtype.ext he)))
  · exact mix i j
  · exact (mix j i).symm
  exact strip_sep t i.property j.property (fun he => hn (congrArg (Prod.mk true) (Subtype.ext he)))

lemma clear (i : Bool × ↥X) (z : W) (hz : z ∈ walls f t i) :
    z ∉ X ∧ (z ∈ P.support ∨ z ∈ Q.support) := by
  rcases i with ⟨d,i⟩
  cases d
  · change z ∈ strip P i (g i) at hz
    exact ⟨strip_out f i.property hz,.inl hz.1⟩
  change z ∈ strip Q i (k i) at hz
  exact ⟨strip_out t i.property hz,.inr hz.1⟩

lemma between (hp : P.IsPath) (hq : Q.IsPath) (adj : G.Adj b a)
    (x y : ↥X) (e : Bool × ↥X) (hn : x ≠ y)
    (hx : e ∈ stars (successors f t) x) (hy : e ∈ stars (successors f t) y) :
    Thread G P.length (Q.length+1) x y (walls f t e) (broken f t e) (charge f t e) := by
  have forward : Thread G P.length (Q.length+1) e.2 (successors f t e.1 e.2)
      (walls f t e) (broken f t e) (charge f t e) := by
    rcases e with ⟨d,e⟩
    cases d
    · simpa only [successors,perm,walls,charge,broken,Bool.false_eq_true,ite_false,true_and] using
        red_step hp (f.mem _ e.2) (f.mem _ (f.into _ e.2)) (f.ne _ e.2) (Q.length+1)
    simpa only [successors,perm,walls,charge,broken,Bool.true_eq_false,ite_true,false_and] using
      blue_step hq adj (t.mem _ e.2) (t.mem _ (t.into _ e.2)) (t.ne _ e.2) P.length
  rcases (inc _ _).mp hx with rfl|rfl <;> rcases (inc _ _).mp hy with rfl|rfl
  · exact (hn rfl).elim
  · exact forward
  · exact forward.rev
  exact (hn rfl).elim

lemma depict (hp : P.IsPath) (hq : Q.IsPath) (adj : G.Adj b a)
    (h : ∀ z ∈ P.support, z ∈ Q.support → z ∈ X) (hs : 2 ≤ X.card) (r : ↥X) :
    ∃ N : Scene G P.length (Q.length+1) ↥X (Bool × ↥X),
      N.I = stars (successors f t) ∧ N.pin = pin r ∧ N.root = r ∧ N.body = walls f t ∧
      ∀ v, N.room v = {v.val} := by
  have h1 : 2 ≤ Fintype.card ↥X := by simpa using hs
  have h2 : Fintype.card (Bool × ↥X) = 2 * Fintype.card ↥X := by simp
  refine ⟨⟨stars (successors f t),r,pin r,h1,h2,twice (orders f t),first _ r,
    fun v _ => v.val,fun v => {v.val},walls f t,charge f t,broken f t,
    ?_,apart f t h,?_,fun _ _ _ => rfl,?_,?_,between f t hp hq adj,?_⟩,
    rfl,rfl,rfl,rfl,fun _ => rfl⟩
  · intro x y hn
    exact Set.disjoint_singleton.mpr (fun he => hn (Subtype.ext he))
  · intro v e
    exact Set.disjoint_singleton_left.mpr fun hz => (clear f t _ _ hz).1 v.property
  · intro v e l _ _
    exact ⟨.nil,by simp,by simp⟩
  · rintro ⟨d,l⟩ ⟨e,m⟩ ⟨hd,hl⟩ ⟨he,hm⟩
    exact Prod.ext (hd.trans he.symm) (Subtype.ext (wrap_unique f l.property m.property hl hm))
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  have ha : (∑ v : ↥X, charge f t (true,v)) = (↑(Q.length+1 : ℕ) : ℤ) := by
    change (∑ v : ↥X, due Q (Q.length+1) v.val (k v.val)) = _
    rw [sum_coe_sort X (fun v => due Q (Q.length+1) v (k v)),due_sum t]
  have hb : (∑ v : ↥X, charge f t (false,v)) = (↑(Q.length+1 : ℕ) : ℤ) := by
    change (∑ v : ↥X, due P (Q.length+1) v.val (g v.val)) = _
    rw [sum_coe_sort X (fun v => due P (Q.length+1) v (g v)),due_sum f]
  rw [ha,hb,two_mul]

end OP3440.Cord

open SimpleGraph OP3440.Cord OP3440.Cover OP3440.Net in
theorem op3440_common_track_model {W : Type*} [DecidableEq W]
    {G : SimpleGraph W} {u v a b : W} {P : G.Walk u v} {Q : G.Walk a b}
    {X : Finset W} {g k : W → W} (f : Rim P X g) (t : Rim Q X k)
    (hp : P.IsPath) (hq : Q.IsPath) (adj : G.Adj b a)
    (h : ∀ z ∈ P.support, z ∈ Q.support → z ∈ X) (hs : 2 ≤ X.card) (r : ↥X) :
    Orders (successors f t) ∧
    ∃ N : Scene G P.length (Q.length+1) ↥X (Bool × ↥X),
      N.I = stars (successors f t) ∧ N.pin = pin r ∧ N.root = r ∧ N.body = walls f t ∧
      ∀ v, N.room v = {v.val} := by
  exact ⟨orders f t,depict f t hp hq adj h hs r⟩
