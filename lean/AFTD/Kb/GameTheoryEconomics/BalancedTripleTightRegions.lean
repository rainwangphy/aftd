import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedTripleNoFiveSweep
import AFTD.Kb.GameTheoryEconomics.BalancedTriplePivotDichotomy

/-!
# balanced_triple_tight_regions

Topic: fair_division   Node: 42f9374c8edc

Provenance: helper lemma. IN-3445, OP-3985, Balanced Fair Division, arXiv:2612.29275 §7. Towards balanced_triple_disjoint_rank_single_bad for four items per owner. The union-first matching technique from state/techniques/2026-12-27-op-87.md and the five-set absorption in sweep.md. See induction3445.md, transfer3445.md and linear3445.md.

Given a family H of triples on a finite type, there exist a matching N of H triples, a finite family B of regions and a natural number r with the following properties. All H matchings have size at most |N|+r. Let R be the points missed by N. No row of N and two distinct points of R span a complete H five-set. Distinct regions meet in at most one point. Every H triple inside R lies in some region. Each region is contained in R, has at least five points and can be partitioned into H triples after deleting any two of its points. For every set D of at most three points of R meeting every region in at most two points, there are r pairwise disjoint H triples inside R minus D.
-/

open Finset Pivot3290 Frozen3369
set_option maxHeartbeats 1000000
namespace Tight3445
variable {α : Type} [DecidableEq α]
variable {I J K M N : Family α} {H : Finset α → Prop} {D T R : Finset α}

def support (I : Family α) : Finset α := I.biUnion id
def matched (H : Finset α → Prop) (R : Finset α) (M : Family α) : Prop :=
  (∀ e ∈ M, e.card = 3 ∧ H e ∧ e ⊆ R) ∧ apart M
def rich (I : Family α) : Prop :=
  ∀ J ⊆ I, J.Nonempty → 3*J.card+2 ≤ (support J).card
def labels (H : Finset α → Prop) (I : Family α) : Prop :=
  ∀ A ∈ I, A.card = 5 ∧ ∀ Y ⊆ A, Y.card = 3 → H Y

lemma point {x : α} : x ∈ support I ↔ ∃ A ∈ I, x ∈ A := mem_biUnion

lemma mono (ji : J ⊆ I) : support J ⊆ support I := by
  intro a ha
  obtain ⟨A,m,h⟩ := point.mp ha
  exact point.mpr ⟨A,ji m,h⟩

lemma part (h : T ∈ I) : T ⊆ support I := fun _ ha => point.mpr ⟨_,h,ha⟩

lemma pack (labs : labels H I)
    (hall : ∀ J ⊆ I, J.Nonempty → 3*J.card ≤ (support J \ D).card) :
    ∃ M : Family α, M.card = I.card ∧ matched H (support I \ D) M := by
  classical
  let L (p : ↥I × Fin 3) := p.1.val \ D
  have h (s : Finset (↥I × Fin 3)) : s.card ≤ (s.biUnion L).card := by
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simp
    let J := s.image (fun p => p.1.val)
    have ji : J ⊆ I := by
      intro A h
      obtain ⟨p,_,rfl⟩ := mem_image.mp h
      exact p.1.property
    have cnt : s.card ≤ 3*J.card := by
      let f (p : ↥I × Fin 3) := (p.1.val,p.2)
      have inj : Function.Injective f := by
        rintro ⟨x,i⟩ ⟨y,j⟩ eq
        have e : x.val = y.val ∧ i = j := Prod.mk.inj eq
        exact Prod.ext (Subtype.ext e.1) e.2
      have sub : s.image f ⊆ J ×ˢ (univ : Finset (Fin 3)) := by
        intro y hy
        obtain ⟨p,hm,rfl⟩ := mem_image.mp hy
        exact mem_product.mpr ⟨mem_image.mpr ⟨p,hm,rfl⟩,mem_univ _⟩
      have := card_le_card sub
      rw [card_image_of_injective _ inj,card_product,card_univ,Fintype.card_fin,Nat.mul_comm] at this
      exact this
    refine cnt.trans ((hall J ji (hs.image _)).trans (card_le_card ?_))
    intro a ha
    obtain ⟨aJ,ad⟩ := mem_sdiff.mp ha
    obtain ⟨A,m,hA⟩ := point.mp aJ
    obtain ⟨p,hp,rfl⟩ := mem_image.mp m
    exact mem_biUnion.mpr ⟨p,hp,mem_sdiff.mpr ⟨hA,ad⟩⟩
  obtain ⟨f,inj,sel⟩ := (all_card_le_biUnion_card_iff_exists_injective L).mp h
  let E (i : ↥I) := (univ : Finset (Fin 3)).image fun j => f (i,j)
  have separate (i j : ↥I) (x : α) (hi : x ∈ E i) (hj : x ∈ E j) : i = j := by
    obtain ⟨r,_,rfl⟩ := mem_image.mp hi
    obtain ⟨t,_,ht⟩ := mem_image.mp hj
    exact (Prod.mk.inj (inj ht)).1.symm
  have uniqueE : Function.Injective E := by
    intro i j eq
    have m : f (i,0) ∈ E i := mem_image.mpr ⟨0,mem_univ _,rfl⟩
    exact separate i j _ m (eq ▸ m)
  refine ⟨I.attach.image E,by rw [card_image_of_injective _ uniqueE,card_attach],?_,?_⟩
  · intro A ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    have size : (E i).card = 3 := by
      rw [show E i = _ from rfl,card_image_of_injective _ (show Function.Injective
        (fun j : Fin 3 => f (i,j)) from fun _ _ eq => (Prod.mk.inj (inj eq)).2)]
      simp
    have sub : E i ⊆ i.val \ D := by
      intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact sel (i,j)
    exact ⟨size,(labs _ i.property).2 _ (sub.trans sdiff_subset) size,
      sub.trans (sdiff_subset_sdiff (part i.property) (Subset.refl D))⟩
  · intro A ha B hb ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact disjoint_left.mpr fun x hx hy => ne (congrArg E (separate i j x hx hy))

def tight (I : Family α) : Prop := I.Nonempty ∧ (support I).card = 3*I.card+2
def topPart (I J : Family α) : Prop :=
  J ⊆ I ∧ tight J ∧ ∀ K ⊆ I, tight K → J ⊆ K → K ⊆ J

lemma extend (ji : J ⊆ I) (tj : tight J) :
    ∃ K, topPart I K ∧ J ⊆ K := by
  classical
  let F := I.powerset.filter fun K => tight K ∧ J ⊆ K
  obtain ⟨K,hk,mx⟩ := exists_max_image F card
    ⟨J,mem_filter.mpr ⟨mem_powerset.mpr ji,tj,Subset.refl J⟩⟩
  obtain ⟨m,t,jk⟩ := mem_filter.mp hk
  refine ⟨K,⟨mem_powerset.mp m,t,?_⟩,jk⟩
  intro A ai ta ka
  have e := eq_of_subset_of_card_le ka (mx A
    (mem_filter.mpr ⟨mem_powerset.mpr ai,ta,jk.trans ka⟩))
  exact e.ge

lemma merge (r : rich I) (j : topPart I J) (k : topPart I K)
    (meet : 2 ≤ (support J ∩ support K).card) : J = K := by
  have bound : 3*(J ∩ K).card+2 ≤ (support J ∩ support K).card := by
    rcases (J ∩ K).eq_empty_or_nonempty with z|nz
    · simpa [z] using meet
    refine (r _ (inter_subset_left.trans j.1) nz).trans (card_le_card ?_)
    exact subset_inter (mono inter_subset_left) (mono inter_subset_right)
  have uk := union_subset j.1 k.1
  have tu : tight (J ∪ K) := by
    have pos : (J ∪ K).Nonempty := j.2.1.1.mono subset_union_left
    have h := r _ uk pos
    have sc := card_union_add_card_inter (support J) (support K)
    have ic := card_union_add_card_inter J K
    have eq : support (J ∪ K) = support J ∪ support K := union_biUnion
    have a := j.2.1.2
    have b := k.2.1.2
    rw [← eq] at sc
    exact ⟨pos,by omega⟩
  exact Subset.antisymm (subset_union_left.trans (k.2.2 _ uk tu subset_union_right))
    (subset_union_right.trans (j.2.2 _ uk tu subset_union_left))

noncomputable def groups (I : Family α) : Family α := by
  classical
  exact (I.powerset.filter (topPart I)).image support

lemma group {A : Finset α} : A ∈ groups I ↔ ∃ J, topPart I J ∧ support J = A := by
  classical
  constructor
  · intro h
    obtain ⟨J,m,e⟩ := mem_image.mp h
    exact ⟨J,(mem_filter.mp m).2,e⟩
  · rintro ⟨J,j,rfl⟩
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_powerset.mpr j.1,j⟩,rfl⟩

lemma avoid (r : rich I) (labs : labels H I) (ct : D.card ≤ 3)
    (few : ∀ B ∈ groups I, (D ∩ B).card ≤ 2) :
    ∃ M : Family α, M.card = I.card ∧ matched H (support I \ D) M := by
  apply pack labs
  intro J ji j
  have h := r J ji j
  have eq := card_sdiff_add_card_inter (support J) D
  have weak := card_le_card (inter_subset_right : support J ∩ D ⊆ D)
  by_cases t : (support J).card = 3*J.card+2
  · obtain ⟨K,k,jk⟩ := extend ji ⟨j,t⟩
    have a := few (support K) (group.mpr ⟨K,k,rfl⟩)
    have b : support J ∩ D ⊆ D ∩ support K :=
      subset_inter inter_subset_right (inter_subset_left.trans (mono jk))
    have := card_le_card b
    omega
  omega


lemma complete (r : rich I) (labs : labels H I) (t : tight I) (hd : D ⊆ support I)
    (cd : D.card = 2) :
    ∃ M : Family α, matched H (support I \ D) M ∧ support M = support I \ D := by
  obtain ⟨M,cm,row,ap⟩ := avoid r labs (D := D) (by omega) (by
    intro B _
    exact (card_le_card inter_subset_left).trans cd.le)
  refine ⟨M,⟨row,ap⟩,eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨A,a,h⟩ := point.mp hx
    exact (row _ a).2.2 h
  · have size := size_tiles (P := H) (M := M) (fun e he =>
      ⟨(row _ he).1,(row _ he).2.1⟩) ap
    rw [card_sdiff_of_subset hd,t.2,cd]
    change _ ≤ (M.biUnion id).card
    rw [size,cm]
    omega

variable [Fintype α]

def cert (H : Finset α → Prop) (k : ℕ) (N I : Family α) : Prop :=
  matched H univ N ∧ labels H I ∧ rich I ∧ support I ⊆ spare N ∧ N.card + I.card = k

lemma absorb {k : ℕ} (w : cert H k N I) (ht : T ∈ N) (hc : D.card = 5)
    (hcH : ∀ Y ⊆ D, Y.card = 3 → H Y) (sub : T ⊆ D) (outside : D ⊆ T ∪ spare N) :
    D ∉ I ∧ cert H k (N.erase T) (insert D I) := by
  obtain ⟨⟨row,ap⟩,labs,r,free,sz⟩ := w
  have sep : Disjoint T (spare N) := disjoint_right.mpr (fun x hx => (unused x _).mp hx _ ht)
  have ct := (row _ ht).1
  have new : D ∉ I := by
    intro m
    have bad := (disjoint_self_iff_empty _).mp (sep.mono_right ((sub.trans (part m)).trans free))
    simp [bad] at ct
  refine ⟨new,⟨fun e he => row e (mem_erase.mp he).2,
      fun a ha b hb => ap a (mem_erase.mp ha).2 b (mem_erase.mp hb).2⟩,?_,?_,?_,?_⟩
  · intro A ha
    rcases mem_insert.mp ha with rfl|h
    · exact ⟨hc,hcH⟩
    exact labs _ h
  · intro J ji pos
    by_cases dj : D ∈ J
    · have ji' : J.erase D ⊆ I := by
        intro a ha
        exact (mem_insert.mp (ji (mem_erase.mp ha).2)).resolve_left (mem_erase.mp ha).1
      have c := card_erase_add_one dj
      rcases (J.erase D).eq_empty_or_nonempty with empty|non
      · have := card_le_card (part dj)
        rw [empty,card_empty] at c
        omega
      have h := r _ ji' non
      have lt := card_le_card (show T ∪ support (J.erase D) ⊆ support J from
        union_subset (sub.trans (part dj)) (mono (erase_subset ..)))
      rw [card_union_of_disjoint (sep.mono_right ((mono ji').trans free))] at lt
      omega
    exact r J (fun a ha => (mem_insert.mp (ji ha)).resolve_left (by rintro rfl; exact dj ha)) pos
  · intro x hx
    obtain ⟨A,a,h⟩ := point.mp hx
    have z : x ∈ T ∪ spare N := by
      rcases mem_insert.mp a with rfl|m
      · exact outside h
      exact mem_union_right _ (free (point.mpr ⟨_,m,h⟩))
    refine (unused _ _).mpr ?_
    intro f hf
    obtain ⟨ne,m⟩ := mem_erase.mp hf
    exact (mem_union.mp z).elim (fun h => disjoint_left.mp (ap T ht f m ne.symm) h)
      fun s => (unused _ _).mp s _ m
  · rw [card_insert_of_notMem new]
    have := card_erase_add_one ht
    omega


lemma maximal (H : Finset α → Prop) :
    ∃ k : ℕ, ∃ N I : Family α, cert H k N I ∧
    (∀ A : Family α, (∀ e ∈ A, e.card = 3 ∧ H e) → apart A → A.card ≤ k) ∧
    ∀ e ∈ N, ∀ d ∈ spare N, ∀ u ∈ spare N, d ≠ u →
      ∃ T ⊆ insert d (insert u e), T.card = 3 ∧ ¬ H T := by
  classical
  obtain ⟨M,hm⟩ := start H
  let F := univ.filter (fun I : Family α => ∃ N, cert H M.card N I)
  have a : (∅ : Family α) ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _,M,⟨fun e he =>
      ⟨(hm.1 e he).1,(hm.1 e he).2.1,subset_univ _⟩,hm.2.1⟩,?_,?_,?_,?_⟩
    · simp [labels]
    · simp [rich]
    · simp [support]
    · simp
  obtain ⟨I,hi,mx⟩ := exists_max_image F card ⟨_,a⟩
  obtain ⟨N,w⟩ := (mem_filter.mp hi).2
  refine ⟨M.card,N,I,w,hm.2.2,?_⟩
  intro e he d hd u hu du
  by_contra! h
  have nd := (unused d N).mp hd e he
  have nu := (unused u N).mp hu e he
  have sz : (insert d (insert u e)).card = 5 := by simp [du,nd,nu,(w.1.1 _ he).1]
  obtain ⟨fresh,step⟩ := absorb w he sz h
    ((subset_insert u e).trans (subset_insert ..)) (by
      rw [insert_subset_iff,insert_subset_iff]
      exact ⟨mem_union_right _ hd,mem_union_right _ hu,subset_union_left⟩)
  have := mx _ (mem_filter.mpr ⟨mem_univ _,_,step⟩)
  rw [card_insert_of_notMem fresh] at this
  omega

lemma rank {k : ℕ} (w : cert H k N I)
    (bound : ∀ A : Family α, (∀ e ∈ A, e.card = 3 ∧ H e) → apart A → A.card ≤ k)
    (m : matched H (spare N) M) : M.card ≤ I.card := by
  have sep (e) (he : e ∈ N) (f) (hf : f ∈ M) : Disjoint e f :=
    disjoint_right.mpr (fun x hx => (unused x _).mp ((m.1 _ hf).2.2 hx) _ he)
  have dis : Disjoint N M := by
    refine disjoint_left.mpr ?_
    intro e he hm
    have ce := (w.1.1 _ he).1
    have z := (disjoint_self_iff_empty _).mp (sep e he e hm)
    simp [z] at ce
  have b := bound (N ∪ M) (by
    intro e he
    rcases mem_union.mp he with a|a
    · exact ⟨(w.1.1 _ a).1,(w.1.1 _ a).2.1⟩
    exact ⟨(m.1 _ a).1,(m.1 _ a).2.1⟩) (by
    intro e he f hf ne
    rcases mem_union.mp he with a|a <;> rcases mem_union.mp hf with c|c
    · exact w.1.2 _ a _ c ne
    · exact sep _ a _ c
    · exact (sep _ c _ a).symm
    exact m.2 _ a _ c ne)
  rw [card_union_of_disjoint dis] at b
  have := w.2.2.2.2
  omega

lemma capture {k : ℕ} (w : cert H k N I)
    (bound : ∀ A : Family α, (∀ e ∈ A, e.card = 3 ∧ H e) → apart A → A.card ≤ k)
    (sub : T ⊆ spare N) (ct : T.card = 3) (ht : H T) : ∃ B ∈ groups I, T ⊆ B := by
  by_contra! none
  have few (B) (hb : B ∈ groups I) : (T ∩ B).card ≤ 2 := by
    have lt : (T ∩ B).card < T.card :=
      card_lt_card ⟨inter_subset_left,fun back => none _ hb (back.trans inter_subset_right)⟩
    omega
  obtain ⟨M,cm,row,ap⟩ := avoid w.2.2.1 w.2.1 ct.le few
  have far (e) (he : e ∈ M) : Disjoint T e := disjoint_sdiff.mono_right (row _ he).2.2
  have fresh : T ∉ M := by
    intro h
    have z := (disjoint_self_iff_empty _).mp (far _ h)
    simp [z] at ct
  have step : matched H (spare N) (insert T M) := by
    constructor
    · intro e he
      rcases mem_insert.mp he with rfl|a
      · exact ⟨ct,ht,sub⟩
      exact ⟨(row _ a).1,(row _ a).2.1,((row _ a).2.2.trans sdiff_subset).trans w.2.2.2.1⟩
    · intro e he f hf ne
      rcases mem_insert.mp he with rfl|a
      · exact far f ((mem_insert.mp hf).resolve_left ne.symm)
      rcases mem_insert.mp hf with rfl|b
      · exact (far e a).symm
      exact ap _ a _ b ne
  have := rank w bound step
  rw [card_insert_of_notMem fresh,cm] at this
  omega

end Tight3445


open Tight3445

theorem balanced_triple_tight_regions {α : Type} [Fintype α] [DecidableEq α]
    (H : Finset α → Prop) :
    ∃ (N B : Finset (Finset α)) (r : ℕ),
      (∀ e ∈ N, e.card = 3 ∧ H e) ∧
      (∀ e ∈ N, ∀ f ∈ N, e ≠ f → Disjoint e f) ∧
      (∀ A : Finset (Finset α), (∀ e ∈ A, e.card = 3 ∧ H e) →
        (∀ e ∈ A, ∀ f ∈ A, e ≠ f → Disjoint e f) → A.card ≤ N.card+r) ∧
      let R := (N.biUnion id)ᶜ
      (∀ e ∈ N, ∀ d ∈ R, ∀ u ∈ R, d ≠ u →
        ∃ T ⊆ insert d (insert u e), T.card = 3 ∧ ¬ H T) ∧
      (∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → (X ∩ Y).card ≤ 1) ∧
      (∀ T ⊆ R, T.card = 3 → H T → ∃ X ∈ B, T ⊆ X) ∧
      (∀ X ∈ B, X ⊆ R ∧ 5 ≤ X.card ∧
        ∀ D ⊆ X, D.card = 2 → ∃ M : Finset (Finset α),
          (∀ e ∈ M, e.card = 3 ∧ H e) ∧
          (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧ M.biUnion id = X \ D) ∧
      ∀ D ⊆ R, D.card ≤ 3 → (∀ X ∈ B, (D ∩ X).card ≤ 2) →
        ∃ M : Finset (Finset α), M.card = r ∧
          (∀ e ∈ M, e.card = 3 ∧ H e ∧ e ⊆ R \ D) ∧
          (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) := by
  obtain ⟨k,N,I,w,mx,last⟩ := Tight3445.maximal H
  obtain ⟨⟨row,ap⟩,labs,r,free,sz⟩ := w
  refine ⟨N,groups I,I.card,fun e he => ⟨(row _ he).1,(row _ he).2.1⟩,ap,
    fun A a b => (mx A a b).trans sz.ge,last,?_,?_,?_,?_⟩
  · intro X x Y y ne
    obtain ⟨J,j,rfl⟩ := group.mp x
    obtain ⟨K,l,rfl⟩ := group.mp y
    by_contra! bad
    exact ne (congrArg Tight3445.support (merge r j l bad))
  · intro T
    exact capture (T := T) (N := N) (I := I) ⟨⟨row,ap⟩,labs,r,free,sz⟩ mx
  · intro X x
    obtain ⟨J,j,rfl⟩ := group.mp x
    have p := card_pos.mpr j.2.1.1
    have t := j.2.1.2
    refine ⟨(mono j.1).trans free,by omega,?_⟩
    intro D hd cd
    obtain ⟨M,⟨rm,dm⟩,eq⟩ := Tight3445.complete (H := H)
      (fun K s => r K (s.trans j.1)) (fun A m => labs A (j.1 m)) j.2.1 hd cd
    exact ⟨M,fun e he => ⟨(rm _ he).1,(rm _ he).2.1⟩,dm,eq⟩
  · intro D _ cd few
    obtain ⟨M,c,rm,dm⟩ := avoid r labs cd few
    exact ⟨M,c,fun e he => ⟨(rm _ he).1,(rm _ he).2.1,
      (rm _ he).2.2.trans (sdiff_subset_sdiff free (Subset.refl D))⟩,dm⟩
