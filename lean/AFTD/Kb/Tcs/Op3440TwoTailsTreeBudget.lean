import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440BinaryCutBudget
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.Op3440MixedIntersectionGradedExterior
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440ExteriorSetCircumference
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.Bit
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Support

/-!
# op3440_two_tails_tree_budget

Topic: graphs   Node: 3ea7a493e9c1

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1. Track edges of the longest path in a tree outside a longest cycle and use the parity of crossings at the two free ends.

Let C be a longest cycle and p bound the lengths of all simple paths in G. Mark vertices Y of C with cyclic successor j without fixed points. Each mark has two chosen neighbors A,B off C, mutually reachable in a subgraph T of G whose edges avoid C. One step d to j d has vertex-disjoint simple paths R,S in T from A at these two marks to u,v respectively. For each edge index in E take a binary labeling constant on each component of T after removing that edge. Use the labels of A,B as the two words of the one-reversed-step bound, with the stated weights and parity rule, flagging exactly the coordinates separating u and v. Then |E|+2|Y| ≤ p.
-/

set_option maxHeartbeats 3000000
namespace OP3440.Forest
open Finset
variable {V ι : Type*} [DecidableEq V] {Y : Finset V} {j : V → V} {d : V}

def mass (w : ℕ) (a b r : Bool) :=
  if w = 2 then OP3440.Forest.bit a r + OP3440.Forest.bit b r else w * OP3440.Forest.bit a r

def fixedChoice (j : V → V) (d : V) (f g : V → Bool) (b : Bool) (x : V) :=
  if x = d ∨ x = j d then g x else if b then f x else g x

def trial (j : V → V) (d : V) (f g : V → Bool) (flip s t : Bool) (x : V) :=
  if x = d then OP3440.Forest.bit (f d) (if flip then !(f (j d)) else f (j d)) else
    OP3440.Forest.bit (fixedChoice j d f g s x) (fixedChoice j d f g t (j x))

lemma parity_count (hj : ∀ x ∈ Y, j x ∈ Y) (hne : ∀ x ∈ Y, x ≠ j x)
    (hin : Set.InjOn j ↑Y) (hc : ∀ S ⊂ Y, S.Nonempty → ∃ x ∈ S, j x ∉ S)
    (hd : d ∈ Y) (w : V → ℕ) (f g : V → Bool) (flip : Bool)
    (hm : ∀ x ∈ Y, f x ≠ g x → w x = 2)
    (hp : ∀ b, (∑ x ∈ Y, mass (w x) (f x) (g x) b) % 2 = if flip then 0 else 1) :
    4 ≤ ∑ x ∈ Y, (trial j d f g flip true true x + trial j d f g flip true false x +
      trial j d f g flip false true x + trial j d f g flip false false x) := by
  classical
  let L (x : V) := trial j d f g flip true true x + trial j d f g flip true false x +
    trial j d f g flip false true x + trial j d f g flip false false x
  change 4 ≤ ∑ x ∈ Y, L x
  let R := fixedChoice j d f g
  have he : Y.image j = Y := eq_of_subset_of_card_le
    (image_subset_iff.mpr hj) (card_image_of_injOn hin).ge
  have hs := hj _ hd
  have hds := hne _ hd
  by_cases h : ∃ x ∈ Y, R true x ≠ R false x
  · obtain ⟨x,hx,hmix⟩ := h
    have hx' : x ≠ d ∧ x ≠ j d := by
      constructor <;> intro e <;> rw [e] at hmix <;> simp [R,fixedChoice] at hmix
    obtain ⟨z,hz,hzx⟩ := mem_image.mp (show x ∈ Y.image j by rw [he]; exact hx)
    subst x
    have hz' : z ≠ d := fun h => hx'.2 (congrArg j h)
    have calc4 : ∀ a b c e : Bool, a ≠ b ∨ c ≠ e →
        OP3440.Forest.bit a c + OP3440.Forest.bit a e + OP3440.Forest.bit b c + OP3440.Forest.bit b e = 2 := by unfold OP3440.Forest.bit; decide
    have h1 : L z = 2 := by
      simp only [L,trial,if_neg hz']
      exact calc4 _ _ _ _ (.inr hmix)
    have h2 : L (j z) = 2 := by
      simp only [L,trial,if_neg hx'.1]
      exact calc4 _ _ _ _ (.inl hmix)
    have hsub : ({z,j z} : Finset V) ⊆ Y := by
      intro i hi
      rcases mem_insert.mp hi with rfl | h
      · exact hz
      exact (mem_singleton.mp h).symm ▸ hx
    have hh := sum_le_sum_of_subset_of_nonneg (f := L) hsub (by intros; omega)
    rw [sum_pair (hne z hz),h1,h2] at hh
    exact hh
  push Not at h
  by_contra! hlt
  have small (x) (hx : x ∈ Y) : L x < 4 :=
    lt_of_le_of_lt (single_le_sum (f := L) (fun _ _ => Nat.zero_le _) hx) hlt
  have regular (x) (hx : x ∈ Y) (hxd : x ≠ d) : R true x = R true (j x) := by
    have hh := small _ hx
    change fixedChoice j d f g true x = fixedChoice j d f g true (j x)
    have h1 : fixedChoice j d f g true x = fixedChoice j d f g false x := h x hx
    have h2 : fixedChoice j d f g true (j x) = fixedChoice j d f g false (j x) := h _ (hj _ hx)
    simp only [L,trial,if_neg hxd,← h1,← h2,OP3440.Forest.bit] at hh
    split at hh <;> first | assumption | omega
  let b := g d
  have uniformVal (x) (hx : x ∈ Y) : R true x = b := by
    let S := Y.filter fun z => R true z ≠ b
    by_contra hn
    have hd' : d ∉ S := by simp [S,R,fixedChoice,b]
    have hsub : S ⊂ Y := ⟨filter_subset _ _,fun h => hd' (h hd)⟩
    obtain ⟨z,hz,hz'⟩ := hc S hsub ⟨x,mem_filter.mpr ⟨hx,hn⟩⟩
    have hzd : z ≠ d := by rintro rfl; contradiction
    obtain ⟨hz,hz1⟩ := mem_filter.mp hz
    exact hz' (mem_filter.mpr ⟨hj _ hz,fun he => hz1 ((regular _ hz hzd).trans he)⟩)
  have zero (x) (hx : x ∈ Y) (hxd : x ≠ d) (hxs : x ≠ j d) : f x = b ∧ g x = b := by
    have h1 := uniformVal x hx
    have h2 := (h x hx).symm.trans h1
    exact ⟨by simpa [R,fixedChoice,hxd,hxs] using h1,by simpa [R,fixedChoice,hxd,hxs] using h2⟩
  have eqmass (x) (hx : x ∈ Y) : mass (w x) (f x) (g x) b =
      (if x = d then OP3440.Forest.bit (f d) b else 0) + (if x = j d then OP3440.Forest.bit (f (j d)) b else 0) := by
    have hg : g x = b := by simpa [R,fixedChoice] using ((h _ hx).symm.trans (uniformVal _ hx))
    have aux : mass (w x) (f x) (g x) b = OP3440.Forest.bit (f x) b := by
      by_cases he : f x = b
      · simp [mass,hg,he,OP3440.Forest.bit]
      have hw := hm _ hx (fun e => he (e.trans hg))
      simp [mass,hw,hg,OP3440.Forest.bit]
    rw [aux]
    by_cases hxd : x = d
    · subst x
      simp [hds]
    by_cases hxs : x = j d
    · subst x
      simp [hds.symm]
    simp [hxd,hxs,(zero _ hx hxd hxs).1,OP3440.Forest.bit]
  have hpar := hp b
  rw [sum_congr rfl eqmass,sum_add_distrib,sum_ite_eq',sum_ite_eq',if_pos hd,if_pos hs] at hpar
  have hs' := small d hd
  simp only [L,trial,↓reduceIte] at hs'
  generalize f d = u, f (j d) = v at hs' hpar
  generalize b = r at hpar
  have chk : ∀ a b c d : Bool, (OP3440.Forest.bit a d + OP3440.Forest.bit b d) % 2 = (if c then 0 else 1) →
      let n := OP3440.Forest.bit a (if c then !b else b)
      ¬ n + n + n + n < 4 := by unfold OP3440.Forest.bit; decide
  exact chk u v flip r hpar hs'

end OP3440.Forest
open Finset OP3440.Forest in
theorem op3440_one_reversed_cut_budget {V ι : Type*} [DecidableEq V]
    (Y : Finset V) (j : V → V) (d : V)
    (hj : ∀ x ∈ Y, j x ∈ Y) (hne : ∀ x ∈ Y, x ≠ j x)
    (hin : Set.InjOn j ↑Y) (hc : ∀ S ⊂ Y, S.Nonempty → ∃ x ∈ S, j x ∉ S)
    (hd : d ∈ Y) (E : Finset ι) (w : V → ℕ) (f g : ι → V → Bool) (flip : ι → Bool)
    (hm : ∀ e ∈ E, ∀ x ∈ Y, f e x ≠ g e x → w x = 2)
    (hp : ∀ e ∈ E, ∀ b, (∑ x ∈ Y, OP3440.Forest.mass (w x) (f e x) (g e x) b) % 2 =
      if flip e then 0 else 1)
    (r : V → ℕ)
    (hb : ∀ s t : Bool, ∀ x ∈ Y, (∑ e ∈ E, OP3440.Forest.trial j d (f e) (g e) (flip e) s t x) + 2 ≤ r x) :
    E.card + 2 * Y.card ≤ ∑ x ∈ Y, r x := by
  have hh (s t : Bool) := sum_le_sum (hb s t)
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at hh
  have h := sum_le_sum (s := E) (fun e he => parity_count hj hne hin hc hd w _ _ _ (hm e he) (hp e he))
  rw [sum_const,smul_eq_mul,sum_comm] at h
  simp only [sum_add_distrib] at h
  have h1 := hh true true
  have h2 := hh true false
  have h3 := hh false true
  have h4 := hh false false
  omega
set_option maxHeartbeats 3000000
namespace OP3440.Forest
open SimpleGraph SimpleGraph.Walk Finset Rect Fans Fans.Strong
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x y a b u v w : V}
  {C : G.Walk w w} {P : G.Walk a b} {T : SimpleGraph V}

lemma back_arc (h : P.IsPath) (e : G.Adj b a)
    (hx : x ∈ P.support) (hy : y ∈ P.support) (hn : x ≠ y) :
    ∃ D : G.Walk y x, D.IsPath ∧ D.support ⊆ P.support ∧
      D.length + span P x y = P.length + 1 := by
  unfold span
  split
  next hlt =>
    obtain ⟨l,m,r,rfl⟩ := ordered h hx hy hlt.le
    have hd : l.support.Disjoint r.support := by
      intro z hz hw
      by_cases he : z = y
      · subst z
        exact h.of_append_left.ne_of_mem_support_of_append hn.symm hz m.end_mem_support rfl
      exact h.ne_of_mem_support_of_append he (support_subset_support_append_left _ _ hz) hw rfl
    have hl := h.of_append_left.of_append_left
    have hr := h.of_append_right
    have hh := (cons_isPath_iff e l).mpr ⟨hl,fun hh => hd hh r.end_mem_support⟩
    refine ⟨r.append (cons e l),OP3440.join hr hh ?_,?_,?_⟩
    · intro z hz hw
      exact (List.mem_cons.mp hw).resolve_right (fun h => hd h hz)
    · intro z hz
      simp only [mem_support_append_iff,support_cons,List.mem_cons] at hz ⊢
      rcases hz with hz|rfl|hz
      · exact .inr hz
      · exact .inr r.end_mem_support
      exact .inl (.inl hz)
    have hpos := pos_middle h
    simp only [length_append,length_cons]
    omega
  next hlt =>
    obtain ⟨q,hq,h1,h2⟩ := slice h hy hx (by omega)
    have := pos_lt _ hx
    exact ⟨q,hq,fun _ h => (h2 _ h).1,by omega⟩

lemma disjoint_bypass {a b u v : V} {R : G.Walk a u} {S : G.Walk b v}
    (hR : R.IsPath) (hS : S.IsPath) (hd : R.support.Disjoint S.support)
    (hr : ∀ z ∈ R.support, z ∉ C.support) (hs : ∀ z ∈ S.support, z ∉ C.support)
    (hx : x ∈ C.support) (hy : y ∈ C.support) (hxy : x ≠ y)
    (ha : G.Adj x a) (hb : G.Adj y b) (hc : C.IsCycle)
    {p : ℕ} (hp : ∀ x y, ∀ Q : G.Walk x y, Q.IsPath → Q.length ≤ p) :
    R.length + S.length + 2 + C.length ≤ span C.dropLast x y + p := by
  obtain ⟨D,hD,hd',hl⟩ := back_arc hc.isPath_dropLast (adj_penultimate hc.not_nil)
    ((mem_dl hc _).mpr hx) ((mem_dl hc _).mpr hy) hxy
  have hsub (z) (hz : z ∈ D.support) : z ∈ C.support := (mem_dl hc _).mp (hd' hz)
  have hr' := (cons_isPath_iff ha R).mpr (show R.IsPath ∧ x ∉ R.support from ⟨hR,fun h => hr _ h hx⟩)
  have hs' := (cons_isPath_iff hb S).mpr (show S.IsPath ∧ y ∉ S.support from ⟨hS,fun h => hs _ h hy⟩)
  have hh := OP3440.join hs'.reverse hD (by
    intro z hz hw
    rw [support_reverse,List.mem_reverse,support_cons,List.mem_cons] at hz
    exact hz.resolve_right (fun h => hs _ h (hsub _ hw)))
  have h := hp _ _ _ (OP3440.join hh hr' (by
    intro z hz hw
    rcases List.mem_cons.mp hw with rfl|hw
    · rfl
    rcases (mem_support_append_iff _ _).mp hz with hz|hz
    · rw [support_reverse,List.mem_reverse,support_cons,List.mem_cons] at hz
      rcases hz with rfl|hz
      · exact (hr _ hw hy).elim
      exact (hd hw hz).elim
    exact (hr _ hw (hsub _ hz)).elim))
  simp only [length_append,length_reverse,length_cons] at h
  rw [length_dropLast_add_one hc.not_nil] at hl
  omega

omit [DecidableEq V] in
lemma outside_path (ht : ∀ a b, T.Adj a b → a ∉ C.support)
    (hb : b ∉ C.support) (Q : T.Walk a b) : ∀ z ∈ Q.support, z ∉ C.support := by
  induction Q with
  | nil => simpa using hb
  | cons e R ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · exact ht _ _ e
    exact ih hb _ h

def strain (E : Finset (Sym2 V)) (L : Sym2 V → V → Bool) (a b : V) :=
  ∑ e ∈ E, OP3440.Forest.bit (L e a) (L e b)

lemma strain_le (E : Finset (Sym2 V)) (L : Sym2 V → V → Bool)
    (hl : ∀ e ∈ E, ∀ a b, (T.deleteEdges {e}).Reachable a b → L e a = L e b)
    (Q : T.Walk a b) : strain E L a b ≤ Q.length := by
  have sub : (E.filter fun e => L e a ≠ L e b) ⊆ Q.edges.toFinset := by
    intro e he
    obtain ⟨he,hn⟩ := mem_filter.mp he
    rw [List.mem_toFinset]
    by_contra h
    apply hn
    apply hl e he
    obtain ⟨m,n⟩ := e
    exact reachable_deleteEdges_iff_exists_walk.mpr ⟨Q,h⟩
  have hh : strain E L a b = (E.filter fun e => L e a ≠ L e b).card := by
    unfold strain OP3440.Forest.bit
    trans ∑ e ∈ E, if L e a ≠ L e b then 1 else 0
    · apply sum_congr rfl
      intro e _
      by_cases h : L e a = L e b <;> simp [h]
    rw [sum_boole,Nat.cast_id]
  rw [hh]
  simpa using (card_le_card sub).trans (List.toFinset_card_le _)

lemma direct_pay {E : Finset (Sym2 V)} {L : Sym2 V → V → Bool}
    (hl : ∀ e ∈ E, ∀ a b, (T.deleteEdges {e}).Reachable a b → L e a = L e b)
    (ht : T ≤ G) (ho : ∀ a b, T.Adj a b → a ∉ C.support)
    (hx : x ∈ C.support) (hy : y ∈ C.support) (hxy : x ≠ y)
    (ha : G.Adj x a) (hb : G.Adj y b) (hout : b ∉ C.support) (hc : C.IsCycle)
    (hm : ∀ x, ∀ D : G.Walk x x, D.IsCycle → D.length ≤ C.length)
    (hr : T.Reachable a b) :
    strain E L a b + 2 ≤ span C.dropLast x y := by
  obtain ⟨Q,hQ⟩ := hr.exists_isPath
  have ho' : ∀ z ∈ (Q.mapLe ht).support, z ∉ C.support := by
    rw [support_mapLe_eq_support]
    exact outside_path ho hout Q
  have h1 : (cons ha (Q.mapLe ht)).IsPath := (cons_isPath_iff ha (Q.mapLe ht)).mpr (show (Q.mapLe ht).IsPath ∧ x ∉ (Q.mapLe ht).support from
    ⟨by simpa only [isPath_def,support_mapLe_eq_support] using hQ.support_nodup,fun h => ho' x h hx⟩)
  have h2 : (cons hb (cons ha (Q.mapLe ht)).reverse).IsPath := by
    apply (cons_isPath_iff _ _).mpr
    refine ⟨h1.reverse,?_⟩
    rw [support_reverse,List.mem_reverse,support_cons,List.mem_cons]
    exact fun h => h.elim (Ne.symm hxy) (fun h => ho' y h hy)
  have he := length_dropLast_add_one hc.not_nil
  have hlong : Long C.dropLast := ⟨hc.isPath_dropLast,
    edge_max (adj_penultimate hc.not_nil) he hc.three_le_length hm⟩
  apply span_jump hlong (fun z D h => (hm z D h).trans_eq he.symm)
    ((mem_dl hc _).mpr hx) ((mem_dl hc _).mpr hy) hxy
  refine ⟨_,h2.reverse,?_,?_⟩
  · have := strain_le E L hl Q
    simp only [length_reverse,length_cons,length_mapLe]
    omega
  intro z hz hz'
  simp only [support_reverse,List.mem_reverse,support_cons,List.mem_cons] at hz
  exact Or.symm (hz.imp_right (fun h => h.resolve_right (fun h => ho' z h ((mem_dl hc _).mp hz'))))

end OP3440.Forest

namespace OP3440.Forest
open SimpleGraph SimpleGraph.Walk Finset Rect Fans Fans.Strong Fans.Strong.Paired
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v a b w : V}
  {C : G.Walk w w} {T : SimpleGraph V} {Y : Finset V} {j : V → V}

lemma circuit {P : G.Walk u v} (hY : ∀ x ∈ Y, x ∈ P.support)
    (hj : ∀ x ∈ Y, j x ∈ Y ∧ ∀ y ∈ Y, span P x (j x) ≤ span P x y) :
    ∀ S ⊂ Y, S.Nonempty → ∃ x ∈ S, j x ∉ S := by
  intro S hS hn
  obtain ⟨y,hy,hy'⟩ := exists_of_ssubset hS
  have h := switch_count hY (fun _ => y) j hS.1 hj (fun _ _ => ⟨y,hy,.inl hy'⟩)
  obtain ⟨x,hx⟩ := card_pos.mp ((card_pos.mpr (hn.image (fun _ => y))).trans_le h)
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  exact ⟨x,hx,hx'.resolve_right (fun h => h rfl)⟩

def usePort (j : V → V) (d : V) (A B : V → V) (s : Bool) (x : V) :=
  if x = d ∨ x = j d then B x else if s then A x else B x

lemma tails_pay {E : Finset (Sym2 V)} {L : Sym2 V → V → Bool}
    (hl : ∀ e ∈ E, ∀ x y, (T.deleteEdges {e}).Reachable x y → L e x = L e y)
    (R : T.Walk a u) (S : T.Walk b v) :
    (∑ e ∈ E, OP3440.Forest.bit (L e a) (if decide (L e u ≠ L e v) then !(L e b) else L e b)) ≤ R.length + S.length := by
  have hh : ∀ a b c d : Bool, OP3440.Forest.bit a (if decide (c ≠ d) then !b else b) ≤ OP3440.Forest.bit a c + OP3440.Forest.bit b d := by
    unfold OP3440.Forest.bit
    decide
  apply le_trans _ (Nat.add_le_add (strain_le _ _ hl R) (strain_le _ _ hl S))
  unfold strain
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => hh _ _ _ _
end OP3440.Forest

open SimpleGraph SimpleGraph.Walk Finset OP3440 OP3440.Forest OP3440.Fans.Strong in
theorem op3440_two_tails_tree_budget {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : V} (C : G.Walk w w) (hc : C.IsCycle)
    (hm : ∀ x, ∀ D : G.Walk x x, D.IsCycle → D.length ≤ C.length)
    (p : ℕ) (hp : ∀ x y, ∀ Q : G.Walk x y, Q.IsPath → Q.length ≤ p)
    (Y : Finset V) (hY : ∀ x ∈ Y, x ∈ C.support)
    (j : V → V) (hj : ∀ x ∈ Y, j x ∈ Y ∧ ∀ y ∈ Y, span C.dropLast x (j x) ≤ span C.dropLast x y)
    (hne : ∀ x ∈ Y, x ≠ j x) (hin : Set.InjOn j ↑Y)
    (T : SimpleGraph V) (ht : T ≤ G) (ho : ∀ x y, T.Adj x y → x ∉ C.support)
    (A B : V → V) (hA : ∀ x ∈ Y, ∀ z, z = A x ∨ z = B x → G.Adj x z ∧ z ∉ C.support)
    (hr : ∀ x ∈ Y, ∀ y ∈ Y, ∀ a b, a = A x ∨ a = B x → b = A y ∨ b = B y → T.Reachable a b)
    (d : V) (hd : d ∈ Y) {u v : V} (R : T.Walk (A d) u) (S : T.Walk (A (j d)) v)
    (hR : R.IsPath) (hS : S.IsPath) (hdis : R.support.Disjoint S.support)
    (E : Finset (Sym2 V)) (L : Sym2 V → V → Bool)
    (hl : ∀ e ∈ E, ∀ a b, (T.deleteEdges {e}).Reachable a b → L e a = L e b)
    (m : V → ℕ) (hmix : ∀ x ∈ Y, A x ≠ B x → m x = 2)
    (hpar : ∀ e ∈ E, ∀ b, (∑ x ∈ Y, OP3440.Forest.mass (m x) (L e (A x)) (L e (B x)) b) % 2 =
      if decide (L e u ≠ L e v) then 0 else 1) :
    E.card + 2 * Y.card ≤ p := by
  have hy (x) (hx : x ∈ Y) := (mem_dl hc _).mpr (hY _ hx)
  let l x := span C.dropLast x (j x)
  let r x := if x = d then l x + p - C.length else l x
  have ha := hA d hd _ (.inl rfl)
  have hb := hA (j d) (hj _ hd).1 _ (.inl rfl)
  have h1 : R.length + S.length + 2 + C.length ≤ l d + p := by
    have hout {x y : V} (Q : T.Walk x y) (hx : x ∉ C.support) :
        ∀ z ∈ (Q.mapLe ht).support, z ∉ C.support := by
      rw [support_mapLe_eq_support]
      simpa only [support_reverse,List.mem_reverse] using outside_path ho hx Q.reverse
    have hpath {x y : V} (Q : T.Walk x y) (hq : Q.IsPath) : (Q.mapLe ht).IsPath := by
      simpa only [isPath_def,support_mapLe_eq_support] using hq.support_nodup
    have h := disjoint_bypass (hpath R hR) (hpath S hS)
      (by simpa only [support_mapLe_eq_support] using hdis) (hout R ha.2) (hout S hb.2)
      (hY _ hd) (hY _ (hj _ hd).1) (hne _ hd) ha.1 hb.1 hc hp
    simpa only [length_mapLe] using h
  have cap : ∑ x ∈ Y, r x ≤ p := by
    have he (x : V) (_hx : x ∈ Y) :
        r x + (if x = d then C.length else 0) = l x + (if x = d then p else 0) := by
      by_cases h : x = d
      · subst x; simp only [r,↓reduceIte]; omega
      simp [r,h]
    have hh := sum_congr rfl he
    rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq',if_pos hd,if_pos hd] at hh
    have h2 := span_count hy l (fun x hx => (hj x hx).2)
    rw [length_dropLast_add_one hc.not_nil] at h2
    omega
  apply le_trans _ cap
  apply op3440_one_reversed_cut_budget Y j d (fun x hx => (hj x hx).1) hne hin (circuit hy hj)
    hd E m (fun e x => L e (A x)) (fun e x => L e (B x)) (fun e => decide (L e u ≠ L e v))
    (fun _ _ x hx h => hmix _ hx (fun eq => h (congrArg _ eq))) hpar
  intro s t x hx
  by_cases he : x = d
  · subst x
    simp only [OP3440.Forest.trial,r,↓reduceIte]
    have h2 := tails_pay hl R S
    omega
  have pick (a : Bool) (y : V) : usePort j d A B a y = A y ∨ usePort j d A B a y = B y := by
    unfold usePort
    split_ifs <;> simp
  have huv := (hj _ hx).1
  have hs := hA x hx _ (pick s x)
  have ht' := hA (j x) huv _ (pick t (j x))
  have h2 := direct_pay hl ht ho (hY _ hx) (hY _ huv) (hne _ hx) hs.1 ht'.1 ht'.2 hc hm
    (hr _ hx _ huv _ _ (pick s x) (pick t (j x)))
  have eq (e : Sym2 V) (a : Bool) (y : V) :
      fixedChoice j d (fun z => L e (A z)) (fun z => L e (B z)) a y = L e (usePort j d A B a y) := by
    unfold fixedChoice usePort
    split_ifs <;> rfl
  simp only [OP3440.Forest.trial,if_neg he,r,eq]
  exact h2
