import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedTripleNoFiveSweep
import AFTD.Kb.GameTheoryEconomics.BalancedTriplePivotDichotomy

/-!
# balanced_triple_complete_sweep

Topic: fair_division   Node: c006218b8c1f

Provenance: helper lemma. IN-3445, OP-3985, Balanced Fair Division, arXiv:2612.29275 §7. Towards balanced_triple_disjoint_rank_single_bad for four items per owner. Localize the missing-face exchange in balanced_triple_no_five_sweep. See induction3445.md.

For a predicate H on finite subsets of a finite type there is a maximum-cardinality matching of H triples with the following property. For every matched triple e and distinct points d,u missed by the matching, if every triple in e with d adjoined and every triple in e with u adjoined satisfies H, every triple in their five-point union satisfies H.
-/

open Finset Pivot3290 Frozen3369
set_option maxHeartbeats 900000
namespace Local3445
variable {α : Type} [DecidableEq α]
variable {H : Finset α → Prop} {e f U S : Finset α} {M N : Family α} {x d u : α}

def broken (H : Finset α → Prop) (S e : Finset α) : Prop :=
  ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ tip H e u ∧ tip H e w ∧
    ∃ T ⊆ insert u (insert w e), T.card = 3 ∧ ¬ H T

lemma exchange (hm : optimal H (insert d S) M) (he : e ∈ M)
    (ds : d ∉ S) (hu : u ∈ S) (td : tip H e d) (tu : tip H e u) (missing : ∃ T ⊆ insert d (insert u e), T.card = 3 ∧ ¬ H T) :
    ∃ x ∈ e, let f := insert d (e.erase x)
             f.card = 3 ∧ H f ∧ ¬ risk H S f := by
  obtain ⟨ce,high,off⟩ := hm.1 e he
  have de : d ∉ e := disjoint_right.mp off (mem_insert_self ..)
  have ue : u ∉ e := disjoint_right.mp off (mem_insert_of_mem hu)
  have du : d ≠ u := fun h => ds (h.symm ▸ hu)
  obtain ⟨T,sub,ct,low⟩ := missing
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

noncomputable def flaws (H : Finset α → Prop) (S : Finset α) (M : Family α) := by
  classical
  exact M.filter (broken H S)

lemma improve (hm : optimal H (spare M) M) (he : e ∈ M)
    (free : spare M = insert d S) (ds : d ∉ S) (hu : u ∈ S)
    (td : tip H e d) (tu : tip H e u) (missing : ∃ T ⊆ insert d (insert u e), T.card = 3 ∧ ¬ H T) :
    ∃ N : Family α, optimal H (spare N) N ∧
      (∃ x ∉ S, spare N = insert x S) ∧
      (hits H S N).card < (hits H S M).card ∧
      flaws H S N ⊆ (flaws H S M).erase e := by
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

lemma sweep :
    ∃ M : Family α, optimal H (spare M) M ∧ ∀ e ∈ M, ¬ broken H (spare M) e := by
  classical
  let P := (univ : Finset (Family α)).filter fun M => optimal H (spare M) M
  obtain ⟨B,hb⟩ := start H
  obtain ⟨M,m,mn⟩ := exists_min_image P (fun N => (flaws H (spare N) N).card)
    ⟨B,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
  have hm := (mem_filter.mp m).2
  refine ⟨M,hm,?_⟩
  rintro e he ⟨d,hd,u,hu,du,td,tu,missing⟩
  let S := (spare M).erase d
  have ds : d ∉ S := notMem_erase _ _
  have us : u ∈ S := mem_erase.mpr ⟨du.symm,hu⟩
  obtain ⟨N,opt,free,_,sub⟩ := improve hm he (insert_erase hd).symm ds us td tu missing
  let k := (flaws H (spare M) M).card
  have less : (flaws H S N).card < k := by
    refine card_lt_card ⟨?_,?_⟩
    · intro g hg
      obtain ⟨_,h⟩ := mem_erase.mp (sub hg)
      obtain ⟨mg,a,ha,b,hb,ne,t,w⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mg,a,(mem_erase.mp ha).2,b,(mem_erase.mp hb).2,ne,t,w⟩
    · intro le
      have bad : e ∈ flaws H (spare M) M := mem_filter.mpr ⟨he,d,hd,u,hu,du,td,tu,missing⟩
      exact (mem_erase.mp (sub (le bad))).1 rfl
  let Q := P.filter fun A =>
    (∃ x ∉ S, spare A = insert x S) ∧ (flaws H S A).card < k
  have mem : N ∈ Q := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,opt⟩,free,less⟩
  obtain ⟨A,ma,minA⟩ := exists_min_image Q (fun A => (hits H S A).card) ⟨N,mem⟩
  obtain ⟨pa,⟨x,hx,eq⟩,lt⟩ := mem_filter.mp ma
  have lt' := lt.trans_le (mn A pa)
  have step (g) (mg : g ∈ A) (tx : tip H g x) (a) (ha : a ∈ S) (ta : tip H g a)
      (missing : ∃ T ⊆ insert x (insert a g), T.card = 3 ∧ ¬ H T) : False := by
    obtain ⟨R,hr,fr,dec,subR⟩ := improve (mem_filter.mp pa).2 mg eq hx ha tx ta missing
    have keep := (card_le_card (subR.trans (erase_subset ..))).trans_lt lt
    exact dec.not_ge (minA R (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hr⟩,fr,keep⟩))
  apply lt'.not_ge
  refine card_le_card ?_
  intro g hg
  obtain ⟨mg,a,ha,b,hb,ne,ta,tb,bad⟩ := mem_filter.mp hg
  rw [eq] at ha hb
  rcases mem_insert.mp ha with rfl|maS
  · exact (step _ mg ta b ((mem_insert.mp hb).resolve_left ne.symm) tb bad).elim
  rcases mem_insert.mp hb with rfl|mbS
  · exact (step _ mg tb a maS ta (by rw [insert_comm]; exact bad)).elim
  exact mem_filter.mpr ⟨mg,a,maS,b,mbS,ne,ta,tb,bad⟩

end Local3445

theorem balanced_triple_complete_sweep {α : Type} [Fintype α] [DecidableEq α]
    (H : Finset α → Prop) :
    ∃ M : Finset (Finset α),
      (∀ e ∈ M, e.card = 3 ∧ H e) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
      (∀ N : Finset (Finset α), (∀ e ∈ N, e.card = 3 ∧ H e) →
        (∀ e ∈ N, ∀ f ∈ N, e ≠ f → Disjoint e f) → N.card ≤ M.card) ∧
      ∀ e ∈ M, ∀ d u : α, (∀ g ∈ M, d ∉ g) → (∀ g ∈ M, u ∉ g) → d ≠ u →
        (∀ T ⊆ insert d e, T.card = 3 → H T) →
        (∀ T ⊆ insert u e, T.card = 3 → H T) →
        ∀ T ⊆ insert d (insert u e), T.card = 3 → H T := by
  obtain ⟨M,hm,ok⟩ := Local3445.sweep (H := H)
  refine ⟨M,fun e he => ⟨(hm.1 _ he).1,(hm.1 _ he).2.1⟩,hm.2.1,hm.2.2,?_⟩
  intro e he d u hd hu ne td tu T sub ct
  by_contra bad
  exact ok e he ⟨d,(unused _ _).mpr hd,u,(unused _ _).mpr hu,ne,td,tu,T,sub,ct,bad⟩
