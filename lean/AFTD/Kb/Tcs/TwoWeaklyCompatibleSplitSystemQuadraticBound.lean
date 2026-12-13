import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitSystemLogarithmicBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitDeletionExceptionsBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Rate

/-!
# two_weakly_compatible_split_system_quadratic_bound

Topic: combinatorics   Node: 724f92968577

Provenance: formalization of a published result. Source: Pei Wu, A near-quadratic upper bound for 2-weakly compatible split systems, arXiv:2612.01710, section 6, first open problem following Theorem 1.

There is an absolute natural constant C such that, for every n ≥ 0, any 2-weakly compatible system of unordered splits on n+1 labels has at most C times (n+1) squared members. Each split is represented uniquely by its side omitting the distinguished label 0, and the empty side is permitted.
-/

namespace OP2807.Finish
open Finset OP2807.Log OP2807.Bridge
set_option maxHeartbeats 1200000
variable {n K : ℕ} {S T : Finset (Finset (Fin n))} {A B C D P Q : Finset (Fin n)}
  {p q r s x y : Fin n}

def Below (K n : ℕ) : Prop :=
  ∀ m, 1 ≤ m → m < n → ∀ W : Finset (Finset (Fin m)),
    split_sides_two_weakly_compatible W → W.card ≤ K*m^2

lemma projection (ih : Below K n) (h : split_sides_two_weakly_compatible S)
    (l : 1 ≤ A.card) (u : A.card < n) :
    (Tr S A).card ≤ K*A.card^2 := by
  obtain ⟨T,t,e⟩ := relabel h A
  exact e.trans (ih _ l u _ t)

lemma save (d a K : ℕ) (ha : 4 ≤ a) (ha' : 5*a ≤ 3*(d+a)) (hn : 20000 ≤ d+a)
    (hk : 128 ≤ K) :
    8*(K*(d+3)^2 + 2*(K*a^2) + 8*d*a) + K*d*a ≤ 8*(K*(d+a)^2) := by
  have hd : 7900 ≤ d := by omega
  have gap : 4*((d+3)^2 + 2*a^2) + d*a ≤ 4*(d+a)^2 := by
    by_cases h : a ≤ 32
    · nlinarith only [Nat.mul_le_mul h h,hd,Nat.mul_le_mul_left d ha]
    · have h' : 32 ≤ a := by omega
      nlinarith only [Nat.mul_le_mul_left a ha',hd,Nat.mul_le_mul_left d h']
  nlinarith only [Nat.mul_le_mul_left K gap,Nat.mul_le_mul_right (d*a) hk,Nat.zero_le (d*a)]

lemma saved_cut (ih : Below K n) (hk : 128 ≤ K) (hn : 20000 ≤ n)
    (h : split_sides_two_weakly_compatible S) (hs : Closed S)
    (f : Fan S A P) (ha : 4 ≤ Aᶜ.card) (ha' : 5*Aᶜ.card ≤ 3*n) :
    8*S.card + K*A.card*Aᶜ.card ≤ 8*(K*n^2) := by
  have e := card_le_univ A
  rw [Fintype.card_fin] at e
  have nn : A.card + Aᶜ.card = n := by rw [card_compl,Fintype.card_fin]; omega
  have np : (A ∪ P).card = A.card+3 := by rw [card_union_of_disjoint f.2.1,f.1]
  have h1 := projection (A:=A ∪ P) ih h (by omega) (by omega)
  have h2 := projection (A:=Aᶜ) ih h (by omega) (by omega)
  rw [np] at h1
  have hb := save A.card Aᶜ.card K ha (by omega) (by omega) hk
  rw [nn] at hb
  have := cut h hs f
  omega

lemma trace_fan (h : split_sides_two_weakly_compatible S) (A : Finset (Fin n))
    (cs : C ⊆ A) (ps : P ⊆ C) (pc : P.card = 3)
    (drops : ∀ x ∈ P, C.erase x ∈ Tr S A) :
    ∃ T : Finset (Finset (Fin A.card)), split_sides_two_weakly_compatible T ∧
      Closed T ∧ (Tr S A).card ≤ T.card ∧
      ∃ U V, Fan T U V ∧ Uᶜ.card = C.card := by
  classical
  let e := A.equivFin.symm
  let g : Fin A.card ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  let F := fun B : Finset (Fin n) => univ.filter fun i => g i ∈ B
  have mem : ∀ (B : Finset (Fin n)) i, i ∈ F B ↔ g i ∈ B := by simp [F]
  have map : ∀ B, (F B).map g = B ∩ A := by
    intro B
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
      exact mem_inter.mpr ⟨(mem _ _).mp hi,(e i).property⟩
    · intro hz
      obtain ⟨hx,hxA⟩ := mem_inter.mp hz
      obtain ⟨i,hi⟩ := e.surjective ⟨z,hxA⟩
      have eq : g i = z := congrArg Subtype.val hi
      exact mem_map.mpr ⟨i,(mem _ _).mpr (by rwa [eq]),eq⟩
  have card : ∀ B ⊆ A, (F B).card = B.card := by
    intro B sub
    rw [← card_map g,map,inter_eq_left.mpr sub]
  have ht : split_sides_two_weakly_compatible (S.image F) := by
    rintro ⟨p,q,W,pq,pw,qw,cw,hw⟩
    apply h
    refine ⟨g p,g q,W.map g,g.injective.ne pq,by simpa using pw,by simpa using qw,by simpa using cw,?_⟩
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    obtain ⟨B,hb,eb,fb⟩ := hw i hi
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hb
    refine ⟨C,hc,by simpa only [mem] using eb,?_⟩
    intro b hb
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
    simpa only [mem,g.injective.eq_iff] using fb j hj
  obtain ⟨T,t,cl,ok⟩ := closed_hull ht
  refine ⟨T,ok,cl,?_,(F C)ᶜ,F P,⟨(card _ (ps.trans cs)).trans pc,?_,?_⟩,
    by rw [compl_compl,card _ cs]⟩
  · have sub : Tr S A ⊆ (S.image F).image (fun D => D.map g) := by
      intro D hd
      obtain ⟨B,hb,rfl⟩ := mem_image.mp hd
      exact mem_image.mpr ⟨F B,mem_image_of_mem _ hb,map B⟩
    exact (card_le_card sub).trans (card_image_le.trans (card_le_card t))
  · exact disjoint_left.mpr fun i hi pi =>
      mem_compl.mp hi ((mem _ _).mpr (ps ((mem _ _).mp pi)))
  · intro i hi
    right
    rw [compl_insert,compl_compl]
    obtain ⟨B,hb,u⟩ := mem_image.mp (drops (g i) ((mem _ _).mp hi))
    refine t (mem_image.mpr ⟨B,hb,?_⟩)
    ext j
    have ja : g j ∈ A := (e j).property
    have hw : g j ∈ B ∩ A ↔ g j ∈ C.erase (g i) := by rw [u]
    have ne : g j ≠ g i ↔ j ≠ i := not_congr g.injective.eq_iff
    simpa only [mem_inter,ja,and_true,mem_erase,ne,mem] using hw

def cost (S : Finset (Finset (Fin n))) (x : Fin n) :=
  ((edges S).filter fun z => z.1 = x).card

def Deficient (S : Finset (Finset (Fin n))) (C : Finset (Fin n)) : Prop :=
  ∃ x : Fin n, ∀ y, y ∈ C → C.erase y ∈ S → y = x

open scoped Classical

noncomputable def exceptions (S : Finset (Finset (Fin n))) (K : ℕ) : Finset (Finset (Fin n)) :=
  (S.filter fun C => 2*C.card ≤ n ∧ Deficient S C) ∪
    ((edges S).filter fun z => 8*K*n < cost S z.1).image Prod.snd

lemma prohibit (ih : Below K n) (hk : 128 ≤ K) (hn : 21000 ≤ n)
    (h : split_sides_two_weakly_compatible S) (big : K*n^2 < S.card)
    (cheap : cost S p ≤ 8*K*n)
    (cp : p ∉ C) (sz : 400 ≤ C.card) (low : 2*C.card ≤ n)
    (ps : P ⊆ C) (pc : P.card = 3)
    (drops : ∀ x ∈ P, C.erase x ∈ Tr S (univ.erase p)) : False := by
  let A := (univ : Finset (Fin n)).erase p
  have e : A.card + 1 = n := by
    unfold A
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  have ca : C ⊆ A := fun x hx => mem_erase.mpr ⟨ne_of_mem_of_not_mem hx cp,mem_univ _⟩
  obtain ⟨T,t,cl,ge,U,V,f,ec⟩ := trace_fan h A ca ps pc drops
  have i : Below K A.card := fun m hm lm => ih m hm (by omega)
  have save := saved_cut i hk (by omega) t cl f (by omega) (by omega)
  have q := card_le_univ U
  rw [Fintype.card_fin] at q
  have dim : U.card + Uᶜ.card = A.card := by rw [card_compl,Fintype.card_fin]; omega
  have z : 64*n ≤ U.card * Uᶜ.card := by
    have h1 : 3 * U.card ≥ n := by omega
    nlinarith only [h1,Nat.mul_le_mul_left U.card (show 400 ≤ Uᶜ.card by omega),Nat.zero_le n]
  have u : S.card ≤ T.card + 8*K*n :=
    (puncture S p).trans (Nat.add_le_add ge cheap)
  have bound : K*A.card^2 ≤ K*n^2 :=
    Nat.mul_le_mul_left K (Nat.pow_le_pow_left (by omega) 2)
  nlinarith only [Nat.mul_le_mul_left K z,bound,save,u,big]

lemma choices (hc : C ∈ S) (low : 2*C.card ≤ n) (ok : C ∉ exceptions S K) :
    ∀ x : Fin n, ∃ y, y ≠ x ∧ y ∈ C ∧ C.erase y ∈ S := by
  intro x
  by_contra! bad
  apply ok
  refine mem_union_left _ (mem_filter.mpr ⟨hc,low,x,?_⟩)
  exact fun y hy sy => Classical.byContradiction fun e => bad y e hy sy

lemma square (ih : Below K n) (hk : 128 ≤ K) (hn : 21000 ≤ n)
    (h : split_sides_two_weakly_compatible S) (big : K*n^2 < S.card)
    (hc : C ∈ S) (ok : C ∉ exceptions S K) (sz : 500 ≤ C.card) (low : 2*C.card ≤ n)
    (hp : p ∈ C ∧ C.erase p ∈ S) (hq : q ∈ C ∧ C.erase q ∈ S)
    (pq : p ≠ q) (ok' : C.erase p ∉ exceptions S K) :
    q ∈ C.erase p ∧ (C.erase p).erase q ∈ S := by
  have cheap : cost S p ≤ 8*K*n := by
    by_contra! bad
    exact ok (mem_union_right _ (mem_image.mpr ⟨(p,C),
      mem_filter.mpr ⟨(edge_iff _).mpr ⟨hc,hp⟩,bad⟩,rfl⟩))
  have l : (C.erase p).card = C.card - 1 := card_erase_of_mem hp.1
  have qp := mem_erase.mpr ⟨pq.symm,hq.1⟩
  refine ⟨qp,?_⟩
  by_contra fail
  have g := choices hp.2 (by omega) ok'
  obtain ⟨r,rq,hr,rs⟩ := g q
  obtain ⟨s,sr,hs,ss⟩ := g r
  have sq : s ≠ q := by rintro rfl; exact fail ss
  have e : ∀ B : Finset (Fin n), B ∩ univ.erase p = B.erase p := by
    intros; ext; simp [and_comm]
  apply prohibit (C:=C.erase p) (P:={q,r,s}) ih hk hn h big cheap (notMem_erase _ _)
    (by omega) (by omega)
    (insert_subset qp (insert_subset hr (singleton_subset_iff.mpr hs)))
    (by simp [Ne.symm sr,Ne.symm sq,Ne.symm rq])
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact mem_image.mpr ⟨_,hq.2,by rw [e,erase_right_comm]⟩
  · exact mem_image.mpr ⟨_,rs,by rw [e,erase_right_comm,erase_idem]⟩
  · exact mem_image.mpr ⟨_,ss,by rw [e,erase_right_comm,erase_idem]⟩

noncomputable def weak (S : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  S.filter fun C => 2*C.card ≤ n ∧ Deficient S C

lemma sparse_weak (h : split_sides_two_weakly_compatible S) (hs : Closed S)
    (hf : Free S) {k : ℕ} (hk : 5*k ≤ 3*n) (km : n ≤ 2*k) :
    (low S k).card + (weak S).card ≤ 2 * (S.filter fun C => C.card ≤ k).card + 3*n^2 := by
  let R := S.filter fun C => C.card ≤ k
  let d := fun C => ((low S k).filter fun z => z.2 = C).card
  have maps : Set.MapsTo (fun z : Fin n × Finset (Fin n) => z.2) (↑(low S k)) (↑R) := by
    intro z hz
    obtain ⟨hz,hc⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨((edge_iff _).mp hz).1,hc⟩
  have wr : weak S ⊆ R := by
    intro C hc
    obtain ⟨s,l,_⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨s,by omega⟩
  have wi : (weak S).card = ∑ C ∈ R, if C ∈ weak S then 1 else 0 := by
    rw [← sum_filter]
    have eq : (R.filter fun C => C ∈ weak S) = weak S :=
      Subset.antisymm (fun _ e => (mem_filter.mp e).2) (fun _ e => mem_filter.mpr ⟨wr e,e⟩)
    simp [eq]
  have one : ∀ C ∈ weak S, d C ≤ 1 := by
    intro C hc
    obtain ⟨_,_,x,hx⟩ := mem_filter.mp hc
    have eq : ∀ z ∈ (low S k).filter (fun z => z.2 = C), z = (x,C) := by
      rintro ⟨y,D⟩ hz
      obtain ⟨hz,e⟩ := mem_filter.mp hz
      change D = C at e
      subst D
      obtain ⟨_,m,g⟩ := (edge_iff _).mp (mem_filter.mp hz).1
      exact Prod.ext (hx _ m g) rfl
    exact card_le_one.mpr fun i hi j hj => (eq i hi).trans (eq j hj).symm
  rw [card_eq_sum_card_fiberwise maps,wi,← sum_add_distrib]
  calc
    _ ≤ ∑ C ∈ R, (2 + if C.card = 3 then 1 else 0) := by
      apply sum_le_sum
      intro C hc
      change d C + _ ≤ _
      by_cases e : C ∈ weak S
      · rw [if_pos e]; have := one _ e; omega
      · rw [if_neg e,add_zero]; exact degree hs hf hk C
    _ = 2 * R.card + (R.filter fun C => C.card = 3).card := by
      rw [sum_add_distrib,← sum_filter]
      simp [mul_comm]
    _ ≤ _ := by
      have sub : (R.filter fun C => C.card = 3) ⊆ (S.filter fun C => C.card = 3) := by
        intro C hc
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hc).1).1,(mem_filter.mp hc).2⟩
      exact Nat.add_le_add le_rfl ((card_le_card sub).trans (triples h))

lemma edge_slack (h : split_sides_two_weakly_compatible S)
    (hs : Closed S) (hf : Free S) (hn : 100 ≤ n) :
    n * ((edges S).card + (weak S).card) ≤ (2*n+12)*S.card + 6*n^3 := by
  obtain ⟨k,hk,hk',le⟩ := sparse_rank S hn
  have m := flip_bound S hs k
  have z : (edges S).card + (weak S).card ≤
      2 * (S.card + (S.filter fun C => C.card = k).card) + 6*n^2 := by
    have t := sum_at S hs (k:=k) (by omega)
    by_cases e : n ≤ 2*k
    · have := sparse_weak h hs hf hk e
      have := low_bound h hs hf hk'
      omega
    · have := sparse_weak h hs hf hk' (by omega)
      have := low_bound h hs hf hk
      omega
  nlinarith only [Nat.mul_le_mul_left n z,le]

def rate (K n : ℕ) := K*(2*n-1)

lemma rate_eq (K : ℕ) (hn : 1 ≤ n) :
    K*n^2 = K*(n-1)^2 + rate K n ∧ rate K n + K = 2*K*n := by
  cases n with
  | zero => omega
  | succ m =>
    unfold rate
    rw [show 2*(m+1)-1 = 2*m+1 by omega, Nat.add_sub_cancel]
    constructor <;> ring

lemma slack (M Y : ℕ) (hn : 100 ≤ n)
    (lower : n*M ≤ n*(K*(n-1)^2) + Y)
    (upper : n*Y ≤ (2*n+12)*M + 6*n^3) :
    Y ≤ n * rate K n + 26*(K*n+n^2) := by
  by_cases bad : Y ≤ n * rate K n
  · omega
  obtain ⟨W,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge bad)
  have e := rate_eq K (by omega : 1 ≤ n)
  have m : n*M ≤ n*(K*n^2)+W := by rw [e.1]; ring_nf at lower ⊢; exact lower
  have gap : n^2 * W ≤ (2*n+12)*W + 13*K*n^3 + 6*n^4 := by
    nlinarith only [Nat.mul_le_mul_left n upper,Nat.mul_le_mul_left (2*n+12) m,
      congrArg (fun z => n^3 * z) e.2]
  have hi : 2*(2*n+12) ≤ n^2 := by nlinarith
  apply Nat.add_le_add_left
  apply le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
  nlinarith only [gap,Nat.mul_le_mul_right W hi,Nat.zero_le (n^4)]

def heavy (S : Finset (Finset (Fin n))) (K : ℕ) :=
  (edges S).filter fun z => 8*K*n < cost S z.1

lemma heavy_bound (ih : Below K n) (hn : 100 ≤ n)
    (h : split_sides_two_weakly_compatible S) (big : K*n^2 < S.card) :
    2*(n * rate K n) + (heavy S K).card ≤ 2*(edges S).card := by
  have maps : Set.MapsTo (fun z : Fin n × Finset (Fin n) => z.1)
      (↑(edges S)) (↑(univ : Finset (Fin n))) := fun _ _ => mem_univ _
  have maps' : Set.MapsTo (fun z : Fin n × Finset (Fin n) => z.1)
      (↑(heavy S K)) (↑(univ : Finset (Fin n))) := fun _ _ => mem_univ _
  have sm : 2*(n * rate K n) = ∑ _x : Fin n, 2 * rate K n := by
    simp [mul_left_comm]
  rw [sm,card_eq_sum_card_fiberwise maps',card_eq_sum_card_fiberwise maps,
    ← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro x _
  change 2 * rate K n + ((heavy S K).filter fun z => z.1 = x).card ≤ 2 * cost S x
  by_cases high : 8*K*n < cost S x
  · have le : ((heavy S K).filter fun z => z.1 = x).card ≤ cost S x :=
      card_le_card (filter_subset_filter _ (filter_subset _ _))
    have e := (rate_eq K (by omega : 1 ≤ n)).2
    nlinarith only [e,high,le,Nat.zero_le K,Nat.zero_le (K*n)]
  have empty : (heavy S K).filter (fun z => z.1 = x) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨u,v⟩ := mem_filter.mp hz
    have d := (mem_filter.mp u).2
    rw [v] at d
    exact high d
  rw [empty,card_empty,add_zero]
  have e : ((univ : Finset (Fin n)).erase x).card = n-1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have l := projection (A:=univ.erase x) ih h (by omega) (by omega)
  rw [e] at l
  have p : S.card ≤ (Tr S (univ.erase x)).card + cost S x := puncture S x
  rw [(rate_eq K (by omega : 1 ≤ n)).1] at big
  omega

lemma exc_bound (ih : Below K n) (hn : 100 ≤ n)
    (h : split_sides_two_weakly_compatible S) (big : K*n^2 < S.card)
    (hs : Closed S) (hf : Free S) :
    (exceptions S K).card ≤ 52*(K*n+n^2) := by
  have small : n*S.card ≤ n*(K*(n-1)^2) + (edges S).card := by
    apply (all_drops S).trans
    apply Nat.add_le_add_right
    calc
      _ ≤ ∑ _x : Fin n, K*(n-1)^2 := by
        apply sum_le_sum
        intro x _
        have e : ((univ : Finset (Fin n)).erase x).card = n-1 := by
          rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
        simpa only [e] using projection (A:=univ.erase x) ih h (by omega) (by omega)
      _ = _ := by simp
  have h1 := slack (K:=K) S.card _ hn (by omega) (edge_slack h hs hf hn)
  have h2 := heavy_bound ih hn h big
  have h3 : (exceptions S K).card ≤ (weak S).card + (heavy S K).card :=
    (card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le)
  omega

lemma half (hs : Closed S) :
    S.card ≤ 2 * (S.filter fun C => 2*C.card ≤ n).card := by
  let F := S.filter fun C => 2*C.card ≤ n
  have sub : S ⊆ F ∪ F.image (·ᶜ) := by
    intro C hc
    by_cases e : 2*C.card ≤ n
    · exact mem_union_left _ (mem_filter.mpr ⟨hc,e⟩)
    · have l : 2*Cᶜ.card ≤ n := by rw [card_compl,Fintype.card_fin]; omega
      exact mem_union_right _ (mem_image.mpr ⟨Cᶜ,mem_filter.mpr ⟨hs _ hc,l⟩,compl_compl C⟩)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))

def Estimate (L : ℕ) : Prop :=
  ∀ (n : ℕ) (S X : Finset (Finset (Fin n))), 1 ≤ n →
      split_sides_two_weakly_compatible S →
      (∀ C ∈ S, C ∉ X → 500 ≤ C.card → 2*C.card ≤ n →
        (∀ x : Fin n, ∃ y, y ≠ x ∧ y ∈ C ∧ C.erase y ∈ S) ∧
        ∀ x y, (x ∈ C ∧ C.erase x ∈ S) → (y ∈ C ∧ C.erase y ∈ S) →
          x ≠ y → C.erase x ∉ X → y ∈ C.erase x ∧ (C.erase x).erase y ∈ S) →
      (S.filter fun B => 2*B.card ≤ n).card ≤ L*(n^2+X.card)

lemma step {L : ℕ} (est : Estimate L) (ih : Below K n) (hk : 128 ≤ K)
    (hn : 21000 ≤ n) (lK : 300*L ≤ K) (ln : 300*L ≤ n)
    (h : split_sides_two_weakly_compatible S) (hs : Closed S) : S.card ≤ K*n^2 := by
  by_contra! big
  have hf : Free S := by
    rintro ⟨A,P,f,a,u⟩
    have := saved_cut ih hk (by omega) h hs f a u
    omega
  have l := est n S (exceptions S K) (by omega) h (by
    intro C hc ok sz low
    exact ⟨choices hc low ok,fun _ _ hp hq e ok' =>
      square ih hk hn h big hc ok sz low hp hq e ok'⟩)
  have e := exc_bound ih (by omega) h big hs hf
  have less : S.card ≤ 2*(L*(n^2 + 52*(K*n+n^2))) :=
    (half hs).trans (Nat.mul_le_mul_left _ (l.trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left e _))))
  nlinarith only [less,big,Nat.mul_le_mul_right (n^2) lK,Nat.mul_le_mul_right (K*n) ln,
    Nat.zero_le (K*n^2)]

lemma all_sizes {L : ℕ} (est : Estimate L) (hk : 128 ≤ K) (lk : 300*L ≤ K)
    (base : 2^(21000 + 300*L) ≤ K) (n : ℕ) (hn : 1 ≤ n)
    (S : Finset (Finset (Fin n))) (h : split_sides_two_weakly_compatible S) :
    S.card ≤ K*n^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases l : 21000 + 300*L ≤ n
    · obtain ⟨T,st,hs,ht⟩ := closed_hull h
      have below : Below K n := fun m hm lt U u => ih m lt hm U u
      exact (card_le_card st).trans (step est below hk (by omega) lk (by omega) ht hs)
    · have lim : S.card ≤ 2^n := by
        simpa only [Fintype.card_finset,Fintype.card_fin] using card_le_univ S
      have gt : 1 ≤ n^2 := by nlinarith
      exact lim.trans ((Nat.pow_le_pow_right (by decide) (le_of_not_ge l)).trans
        (base.trans (Nat.le_mul_of_pos_right K gt)))

lemma finish : ∃ K : ℕ, ∀ (n : ℕ), 1 ≤ n → ∀ S : Finset (Finset (Fin n)),
    split_sides_two_weakly_compatible S → S.card ≤ K*n^2 := by
  obtain ⟨L,est⟩ := two_weakly_compatible_split_deletion_exceptions_bound
  let K := 128 + 300*L + 2^(21000 + 300*L)
  have hk : 128 ≤ K := (Nat.le_add_right 128 (300*L)).trans (Nat.le_add_right _ _)
  have lk : 300*L ≤ K := (Nat.le_add_left (300*L) 128).trans (Nat.le_add_right _ _)
  have bk : 2^(21000 + 300*L) ≤ K := Nat.le_add_left _ _
  exact ⟨K,all_sizes (L:=L) est hk lk bk⟩

end OP2807.Finish

theorem two_weakly_compatible_split_system_quadratic_bound :
    ∃ C : ℕ, ∀ (n : ℕ) (S : Finset (Finset (Fin (n + 1)))),
      (∀ B ∈ S, (0 : Fin (n + 1)) ∉ B) →
      split_sides_two_weakly_compatible S → S.card ≤ C * (n + 1)^2 := by
  obtain ⟨K,h⟩ := OP2807.Finish.finish
  exact ⟨K,fun n S _ hs => h (n+1) (by omega) S hs⟩
