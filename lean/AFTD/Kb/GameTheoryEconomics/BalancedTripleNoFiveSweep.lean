import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedTriplePivotDichotomy

/-!
# balanced_triple_no_five_sweep

Topic: fair_division   Node: ed4f929b1214

Provenance: helper lemma. IN-3369, OP-3985. Balanced Fair Division, arXiv:2612.29275 §7. Frozen spare items in the two-rank test for balanced_triple_core_single_bad. Experiment 91539 and sweep.md. Reuses the one-to-two augmentation of balanced_triple_pivot_dichotomy.

Let α be a finite type with decidable equality. Let H be a predicate on finite subsets of α. Suppose every five-element subset contains a three-element subset on which H fails. There is a maximum-cardinality family M of pairwise disjoint three-element subsets satisfying H with the following property. For every e in M, if d and u in α are both outside every member of M, and every three-element subset of e ∪ {d} satisfies H and every three-element subset of e ∪ {u} satisfies H, then d = u. Maximal cardinality is over all families of disjoint H triples, without the additional property.
-/

open Finset Pivot3290
set_option maxHeartbeats 900000
namespace Frozen3369
variable {α : Type} [DecidableEq α]
variable {H : Finset α → Prop} {e f U S : Finset α} {M N : Family α} {x d u : α}

def tip (H : Finset α → Prop) (e : Finset α) (u : α) : Prop :=
  ∀ T ⊆ insert u e, T.card = 3 → H T

def risk (H : Finset α → Prop) (S e : Finset α) : Prop :=
  ∃ u ∈ S, tip H e u

def double (H : Finset α → Prop) (S e : Finset α) : Prop :=
  ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ tip H e u ∧ tip H e w

def hole (H : Finset α → Prop) :=
  ∀ A : Finset α, A.card = 5 → ∃ T ⊆ A, T.card = 3 ∧ ¬ H T

lemma exchange (hm : optimal H (insert d S) M) (he : e ∈ M)
    (ds : d ∉ S) (hu : u ∈ S) (td : tip H e d) (tu : tip H e u) (missing : hole H) :
    ∃ x ∈ e, let f := insert d (e.erase x)
             f.card = 3 ∧ H f ∧ ¬ risk H S f := by
  obtain ⟨ce,high,off⟩ := hm.1 e he
  have de : d ∉ e := disjoint_right.mp off (mem_insert_self ..)
  have ue : u ∉ e := disjoint_right.mp off (mem_insert_of_mem hu)
  have du : d ≠ u := fun h => ds (h.symm ▸ hu)
  obtain ⟨T,sub,ct,low⟩ := missing (insert d (insert u e))
    (by rw [card_insert_of_notMem (by simp [du,de]),card_insert_of_notMem ue,ce])
  obtain ⟨x,hx,xt⟩ : ∃ x ∈ e, x ∉ T := by
    by_contra! bad
    have eq := eq_of_subset_of_card_le (show e ⊆ T from fun a ha => bad a ha) (by omega)
    exact low (eq ▸ high)
  let f := insert d (e.erase x)
  have cf : f.card = 3 := pmCard ce hx de
  refine ⟨x,hx,cf,td f (insert_subset_insert d (erase_subset ..)) cf,?_⟩
  rintro ⟨w,hw,tw⟩
  change tip H f w at tw
  by_cases wu : w = u
  · subst w
    refine low (tw _ ?_ ct)
    intro a ha
    have ax : a ≠ x := fun h => xt (h ▸ ha)
    have h := sub ha
    simp only [f,mem_insert,mem_erase] at h ⊢
    grind only
  have we : w ∉ e := disjoint_right.mp off (mem_insert_of_mem hw)
  have wd : w ≠ d := fun h => ds (h ▸ hw)
  obtain ⟨y,z,yz,p⟩ := card_eq_two.mp
    (show (e.erase x).card = 2 by rw [card_erase_of_mem hx,ce])
  obtain ⟨yx,hy⟩ := mem_erase.mp (show y ∈ e.erase x by simp [p])
  obtain ⟨zx,hz⟩ := mem_erase.mp (show z ∈ e.erase x by simp [p])
  have ca : ({x,y,u} : Finset α).card = 3 :=
    card_eq_three.mpr ⟨x,y,u,yx.symm,by grind only,by grind only,rfl⟩
  have cb : ({z,d,w} : Finset α).card = 3 :=
    card_eq_three.mpr ⟨z,d,w,by grind only,by grind only,wd.symm,rfl⟩
  have ha : H {x,y,u} := tu _ (by simp [insert_subset_iff,hx,hy]) ca
  have hb : H {z,d,w} := tw _ (by simp [insert_subset_iff,f,p]) cb
  refine augOne hm he ?_ ?_ ca cb ?_ ha hb
  · simp [insert_subset_iff,hx,hy,hu]
  · simp [insert_subset_iff,hz,hw]
  · refine disjoint_left.mpr ?_
    intro a h k
    simp only [mem_insert,mem_singleton] at h k
    grind only

variable [Fintype α]

def spare (M : Family α) := (M.biUnion id)ᶜ

lemma unused (x : α) (M : Family α) : x ∈ spare M ↔ ∀ e ∈ M, x ∉ e := by
  simp [spare]

lemma maxSwap (hm : optimal H (spare M) M) (he : e ∈ M)
    (hx : x ∈ e) (hd : d ∈ spare M) (cf : f.card = 3) (hi : H f)
    (eq : f = insert d (e.erase x)) :
    let N := insert f (M.erase e)
    optimal H (spare N) N ∧ spare N = insert x ((spare M).erase d) := by
  let N := insert f (M.erase e)
  have outs := (unused d M).mp hd
  have far (g) (hg : g ∈ M.erase e) : Disjoint e g := by
    obtain ⟨ne,mg⟩ := mem_erase.mp hg
    exact hm.2.1 e he g mg ne.symm
  have sep (g) (hg : g ∈ M.erase e) : Disjoint f g := by
    rw [eq,disjoint_insert_left]
    exact ⟨outs g (mem_erase.mp hg).2,(far g hg).mono_left (erase_subset ..)⟩
  have fresh : f ∉ M.erase e := by
    intro h
    have z := (disjoint_self_iff_empty f).mp (sep _ h)
    simp [z] at cf
  have same : N.card = M.card := by
    rw [show N = insert f (M.erase e) from rfl,card_insert_of_notMem fresh,card_erase_add_one he]
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro g hg
    have off : Disjoint g (spare N) :=
      disjoint_right.mpr (fun z hz => (unused z N).mp hz _ hg)
    rcases mem_insert.mp hg with rfl|h
    · exact ⟨cf,hi,off⟩
    exact ⟨(hm.1 _ (mem_erase.mp h).2).1,(hm.1 _ (mem_erase.mp h).2).2.1,off⟩
  · intro g hg b hb ne
    rcases mem_insert.mp hg with rfl|h
    · exact sep _ ((mem_insert.mp hb).resolve_left ne.symm)
    rcases mem_insert.mp hb with rfl|k
    · exact (sep _ h).symm
    exact hm.2.1 _ (mem_erase.mp h).2 _ (mem_erase.mp k).2 ne
  · intro B ok ap
    exact (hm.2.2 B ok ap).trans same.ge
  · ext z
    rw [unused,mem_insert,mem_erase,unused]
    constructor
    · intro h
      have out := h f (mem_insert_self ..)
      rw [eq,mem_insert,mem_erase] at out
      by_cases zx : z = x
      · exact Or.inl zx
      refine Or.inr ⟨fun a => out (.inl a), fun g hg => ?_⟩
      by_cases ge : g = e
      · subst g
        exact fun a => out (.inr ⟨zx,a⟩)
      exact h _ (mem_insert_of_mem (mem_erase.mpr ⟨ge,hg⟩))
    · intro h g hg
      rcases mem_insert.mp hg with rfl|hg
      · rw [eq,mem_insert,mem_erase]
        have de := outs e he
        rcases h with rfl | ⟨zd,k⟩
        · grind only
        exact fun a => a.elim zd (fun r => k e he r.2)
      rcases h with rfl|⟨_,k⟩
      · exact disjoint_left.mp (far g hg) hx
      exact k _ (mem_erase.mp hg).2

noncomputable def hits (H : Finset α → Prop) (S : Finset α) (M : Family α) := by
  classical
  exact M.filter (risk H S)

noncomputable def errors (H : Finset α → Prop) (S : Finset α) (M : Family α) := by
  classical
  exact M.filter (double H S)

lemma improve (hm : optimal H (spare M) M) (he : e ∈ M)
    (free : spare M = insert d S) (ds : d ∉ S) (hu : u ∈ S)
    (td : tip H e d) (tu : tip H e u) (missing : hole H) :
    ∃ N : Family α, optimal H (spare N) N ∧
      (∃ x ∉ S, spare N = insert x S) ∧
      (hits H S N).card < (hits H S M).card ∧
      errors H S N ⊆ (errors H S M).erase e := by
  classical
  obtain ⟨x,hx,cf,hi,ok⟩ := exchange (free ▸ hm : optimal H (insert d S) M)
    he ds hu td tu missing
  let f := insert d (e.erase x)
  have hd : d ∈ spare M := free.symm ▸ mem_insert_self ..
  obtain ⟨opt,eq⟩ := maxSwap hm he hx hd cf hi (f := f) rfl
  rw [free,erase_insert ds] at eq
  have xs : x ∉ S := fun a => disjoint_left.mp (hm.1 e he).2.2 hx
    (by rw [free]; exact mem_insert_of_mem a)
  refine ⟨_,opt,⟨x,xs,eq⟩,card_lt_card ⟨?_,?_⟩,?_⟩
  · intro g hg
    obtain ⟨mg,hg⟩ := mem_filter.mp hg
    rcases mem_insert.mp mg with rfl|mg
    · exact (ok hg).elim
    exact mem_filter.mpr ⟨(mem_erase.mp mg).2,hg⟩
  · intro sub
    have hit : e ∈ hits H S M := mem_filter.mpr ⟨he,u,hu,tu⟩
    obtain ⟨mg,k⟩ := mem_filter.mp (sub hit)
    rcases mem_insert.mp mg with same|mg2
    · exact ok ((congrArg (risk H S) same).mp k)
    exact (mem_erase.mp mg2).1 rfl
  · intro g hg
    obtain ⟨mg,hg⟩ := mem_filter.mp hg
    rcases mem_insert.mp mg with rfl|mg
    · obtain ⟨a,ha,_,_,_,ta,_⟩ := hg
      exact (ok ⟨a,ha,ta⟩).elim
    obtain ⟨ne,m⟩ := mem_erase.mp mg
    exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨m,hg⟩⟩

lemma start (H : Finset α → Prop) : ∃ M : Family α, optimal H (spare M) M := by
  classical
  let F := (univ : Finset (Family α)).filter fun B =>
     (∀ a ∈ B, a.card = 3 ∧ H a) ∧ apart B
  have non : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [apart]⟩⟩
  obtain ⟨M,mem,mx⟩ := exists_max_image F card non
  obtain ⟨high,sep⟩ := (mem_filter.mp mem).2
  refine ⟨M,?_,sep,fun N a b => mx N (mem_filter.mpr ⟨mem_univ _,a,b⟩)⟩
  intro e he
  exact ⟨(high e he).1,(high e he).2,disjoint_right.mpr fun z hz => (unused z M).mp hz e he⟩

lemma sweepFree (missing : hole H) :
    ∃ M : Family α, optimal H (spare M) M ∧ ∀ e ∈ M, ¬ double H (spare M) e := by
  classical
  let P := (univ : Finset (Family α)).filter fun M => optimal H (spare M) M
  obtain ⟨B,hb⟩ := start H
  obtain ⟨M,m,mn⟩ := exists_min_image P (fun N => (errors H (spare N) N).card)
    ⟨B,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
  have hm := (mem_filter.mp m).2
  refine ⟨M,hm,?_⟩
  rintro e he ⟨d,hd,u,hu,du,td,tu⟩
  let S := (spare M).erase d
  have ds : d ∉ S := notMem_erase _ _
  have us : u ∈ S := mem_erase.mpr ⟨du.symm,hu⟩
  obtain ⟨N,opt,free,_,sub⟩ := improve hm he (insert_erase hd).symm ds us td tu missing
  let k := (errors H (spare M) M).card
  have less : (errors H S N).card < k := by
    refine card_lt_card ⟨?_,?_⟩
    · intro g hg
      obtain ⟨_,h⟩ := mem_erase.mp (sub hg)
      obtain ⟨mg,a,ha,b,hb,ne,t,w⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mg,a,(mem_erase.mp ha).2,b,(mem_erase.mp hb).2,ne,t,w⟩
    · intro le
      have bad : e ∈ errors H (spare M) M := mem_filter.mpr ⟨he,d,hd,u,hu,du,td,tu⟩
      exact (mem_erase.mp (sub (le bad))).1 rfl
  let Q := P.filter fun A =>
    (∃ x ∉ S, spare A = insert x S) ∧ (errors H S A).card < k
  have mem : N ∈ Q := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,opt⟩,free,less⟩
  obtain ⟨A,ma,minA⟩ := exists_min_image Q (fun A => (hits H S A).card) ⟨N,mem⟩
  obtain ⟨pa,⟨x,hx,eq⟩,lt⟩ := mem_filter.mp ma
  have lt' := lt.trans_le (mn A pa)
  have step (g) (mg : g ∈ A) (tx : tip H g x) (a) (ha : a ∈ S) (ta : tip H g a) : False := by
    obtain ⟨R,hr,fr,dec,subR⟩ := improve (mem_filter.mp pa).2 mg eq hx ha tx ta missing
    have keep := (card_le_card (subR.trans (erase_subset ..))).trans_lt lt
    exact dec.not_ge (minA R (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hr⟩,fr,keep⟩))
  apply lt'.not_ge
  refine card_le_card ?_
  intro g hg
  obtain ⟨mg,a,ha,b,hb,ne,ta,tb⟩ := mem_filter.mp hg
  rw [eq] at ha hb
  rcases mem_insert.mp ha with rfl|maS
  · exact (step _ mg ta b ((mem_insert.mp hb).resolve_left ne.symm) tb).elim
  rcases mem_insert.mp hb with rfl|mbS
  · exact (step _ mg tb a maS ta).elim
  exact mem_filter.mpr ⟨mg,a,maS,b,mbS,ne,ta,tb⟩

end Frozen3369

theorem balanced_triple_no_five_sweep {α : Type} [Fintype α] [DecidableEq α]
    (H : Finset α → Prop)
    (miss : ∀ A : Finset α, A.card = 5 → ∃ T ⊆ A, T.card = 3 ∧ ¬ H T) :
    ∃ M : Finset (Finset α),
      (∀ e ∈ M, e.card = 3 ∧ H e) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
      (∀ N : Finset (Finset α), (∀ e ∈ N, e.card = 3 ∧ H e) →
        (∀ e ∈ N, ∀ f ∈ N, e ≠ f → Disjoint e f) → N.card ≤ M.card) ∧
      ∀ e ∈ M, ∀ d u : α, (∀ g ∈ M, d ∉ g) → (∀ g ∈ M, u ∉ g) →
        (∀ T ⊆ insert d e, T.card = 3 → H T) →
        (∀ T ⊆ insert u e, T.card = 3 → H T) → d = u := by
  obtain ⟨M,hm,ok⟩ := Frozen3369.sweepFree miss
  refine ⟨M,fun e he => ⟨(hm.1 _ he).1,(hm.1 _ he).2.1⟩,hm.2.1,hm.2.2,?_⟩
  intro e he d u hd hu td tu
  by_contra ne
  exact ok e he ⟨d,(Frozen3369.unused _ _).mpr hd,u,(Frozen3369.unused _ _).mpr hu,ne,td,tu⟩
