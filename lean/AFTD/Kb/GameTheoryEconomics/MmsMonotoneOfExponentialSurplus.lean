import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MmsDisjointBundlesOfExponentialSurplus
import AFTD.Kb.GameTheoryEconomics.MmsExistsMonotone
import AFTD.Kb.GameTheoryEconomics.MmsExistsMonotoneOfPartitionCover
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# mms_monotone_of_exponential_surplus

Topic: fair_division   Node: f6fc3e4a2e32

Provenance: original. Related work: OP-87 and IN-2888. Quantitative form of the lower threshold sought in Section 3 of arXiv:2610.06125. Uses the small set reduction of Lemma 8 and the new counting argument in mms_disjoint_bundles_of_exponential_surplus.

For all natural numbers n and c satisfying 40(c+1)·2^c ≤ n, every instance with n agents and exactly n+c goods whose real valuations are monotone under inclusion and vanish on the empty set admits an allocation giving each agent at least her maximin share.
-/

set_option maxHeartbeats 1800000

namespace MmsSmallCore
open Finset
open scoped Classical
noncomputable section
variable {n m c : ℕ}
abbrev Profile (n m : ℕ) := Fin n → Fin m → Fin n
def accepts (P : Profile n m) (i : Fin n) (x : Fin m) :=
  ∃ j, bundle_of (P i) j ⊆ {x}

def Covers (P : Profile n m) (I : Finset (Fin n)) (K : Finset (Fin m)) :=
  ∃ A : Fin n → Finset (Fin m), (∀ i ∈ I, A i ⊆ K ∧ ∃ j, bundle_of (P i) j ⊆ A i) ∧
    (I : Set (Fin n)).PairwiseDisjoint A

def labels (P : Profile n m) (i : Fin n) (K : Finset (Fin m)) :=
  ((Kᶜ).image (P i))ᶜ

variable {P : Profile n m} {I J : Finset (Fin n)} {K G : Finset (Fin m)}

lemma Covers.merge (a : Covers P I K) (b : Covers P J G) (h : Disjoint K G) :
    Covers P (I ∪ J) (K ∪ G) := by
  obtain ⟨A,ha,da⟩ := a
  obtain ⟨B,hb,db⟩ := b
  refine ⟨fun i => if i ∈ I then A i else B i,?_,?_⟩
  · intro i hi
    by_cases e : i ∈ I
    · simp only [if_pos e]
      exact ⟨(ha i e).1.trans subset_union_left,(ha i e).2⟩
    have z := (mem_union.mp hi).resolve_left e
    simp only [if_neg e]
    exact ⟨(hb i z).1.trans subset_union_right,(hb i z).2⟩
  intro i hi j hj ne
  change i ∈ I ∪ J at hi
  change j ∈ I ∪ J at hj
  simp only [Function.onFun]
  split_ifs with u v v
  · exact da u v ne
  · exact Disjoint.mono (ha i u).1 (hb j ((mem_union.mp hj).resolve_left v)).1 h
  · exact Disjoint.mono (hb i ((mem_union.mp hi).resolve_left u)).1 (ha j v).1 h.symm
  exact db ((mem_union.mp hi).resolve_left u) ((mem_union.mp hj).resolve_left v) ne

lemma Covers.finish (hn : 1 ≤ n) (h : Covers P univ univ) :
    ∃ σ : Fin m → Fin n, ∀ i, ∃ k, bundle_of (P i) k ⊆ bundle_of σ i := by
  obtain ⟨A,ha,da⟩ := h
  let σ : Fin m → Fin n := fun x => if h : ∃ i, x ∈ A i then h.choose else ⟨0, hn⟩
  refine ⟨σ,fun i => ?_⟩
  obtain ⟨k,hk⟩ := (ha i (mem_univ _)).2
  refine ⟨k,hk.trans ?_⟩
  intro x hx
  have h : ∃ i, x ∈ A i := ⟨i,hx⟩
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  simp only [σ,dif_pos h]
  by_contra ne
  exact disjoint_left.mp (da (mem_univ _) (mem_univ _) ne) h.choose_spec hx

lemma Covers.singleton {i : Fin n} {x : Fin m} (e : accepts P i x) : Covers P {i} {x} := by
  refine ⟨fun _ => {x},?_,?_⟩
  · intro j hj
    obtain rfl := mem_singleton.mp hj
    exact ⟨Subset.rfl,e⟩
  intro j hj k hk ne
  exact (ne ((mem_singleton.mp hj).trans (mem_singleton.mp hk).symm)).elim

lemma labels_lower (P : Profile n m) (i : Fin n) (K : Finset (Fin m)) (hm : m = n+c) :
    K.card ≤ (labels P i K).card + c := by
  have h : (Kᶜ.image (P i)).card ≤ (Kᶜ).card := card_image_le
  have b : K.card ≤ m := by simpa using card_le_card (subset_univ K)
  simp only [labels,card_compl,Fintype.card_fin] at h ⊢
  omega

lemma labels_sub {i j : Fin n} (h : j ∈ labels P i K) :
    bundle_of (P i) j ⊆ K := by
  intro x hx
  by_contra hn
  exact (mem_compl.mp h) (mem_image.mpr ⟨x,mem_compl.mpr hn,(mem_filter.mp hx).2⟩)

lemma labels_dis (f : Fin m → Fin n) (L : Finset (Fin n)) :
    (L : Set (Fin n)).PairwiseDisjoint (bundle_of f) := by
  intro a _ b _ h
  refine disjoint_left.mpr fun x hx hy => h ?_
  exact (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2

lemma labels_size {i j : Fin n} (hk : K.Nonempty) (no : ∀ x ∈ K, ¬ accepts P i x)
    (hj : j ∈ labels P i K) : 2 ≤ (bundle_of (P i) j).card := by
  by_contra! h
  rcases eq_or_ne (bundle_of (P i) j) ∅ with h0|h0
  · obtain ⟨x,hx⟩ := hk
    exact no _ hx ⟨j,by rw [h0]; exact empty_subset _⟩
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr h0)
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (bundle_of (P i) j).card = 1 by omega)
  exact no x (labels_sub hj (by simp [hx])) ⟨j,hx.subset⟩

lemma no_small (hm : m = n+c) {i : Fin n} (no : ∀ x ∈ K, ¬ accepts P i x) :
    K.card ≤ 2*c := by
  rcases K.eq_empty_or_nonempty with e|k
  · simp [e]
  let L := labels P i K
  have lo : K.card ≤ L.card+c := labels_lower P i K hm
  have sub : L.biUnion (bundle_of (P i)) ⊆ K := by
    intro x hx
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
    exact labels_sub hj hx
  have h : L.card * 2 ≤ K.card := by
    calc
      _ = ∑ _j ∈ L, 2 := by simp
      _ ≤ ∑ j ∈ L, (bundle_of (P i) j).card :=
        sum_le_sum (fun _ hj => labels_size k no hj)
      _ = _ := (card_biUnion (labels_dis (P i) L)).symm
      _ ≤ _ := card_le_card sub
  omega

lemma few_misses (P : Profile n m) (i : Fin n) (K : Finset (Fin m)) (hm : m = n+c) :
    (K.filter fun x => ¬ accepts P i x).card ≤ 2*c :=
  no_small (P:=P) (i:=i) hm (fun x hx => (mem_filter.mp hx).2)

def fans (P : Profile n m) (x : Fin m) := univ.filter fun i => accepts P i x
def rare (P : Profile n m) (c : ℕ) := univ.filter fun x => (fans P x).card ≤ 5*c

lemma rare_bound (P : Profile n m) (hm : m = n+c) (hn : 0 < n) (hc : 10*c ≤ n) :
    (rare P c).card ≤ 4*c := by
  let R := rare P c
  have h : R.card * (n-5*c) ≤ n * (2*c) := by
    calc
      _ = ∑ _x ∈ R, (n-5*c) := by simp
      _ ≤ ∑ x ∈ R, ∑ i : Fin n, if ¬ accepts P i x then 1 else 0 := by
        apply sum_le_sum
        intro x hx
        rw [←card_filter]
        have e := card_filter_add_card_filter_not (s:=univ) (fun i => accepts P i x)
        rw [card_fin] at e
        have b : (fans P x).card ≤ 5*c := (mem_filter.mp hx).2
        unfold fans at b
        omega
      _ = ∑ i : Fin n, (R.filter fun x => ¬ accepts P i x).card := by
        rw [sum_comm]
        simp only [card_filter]
      _ ≤ ∑ _i : Fin n, 2*c := sum_le_sum (fun i _ => few_misses P i R hm)
      _ = _ := by simp
  change R.card ≤ _
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n-5*c by omega)
  exact h.trans (by nlinarith [Nat.mul_le_mul_right (2*c) (show n ≤ 2*(n-5*c) by omega)])

end
end MmsSmallCore

namespace MmsSmallCore
open Finset
open scoped Classical
noncomputable section
variable {n m c : ℕ} {P : Profile n m} {I J : Finset (Fin n)} {K G : Finset (Fin m)}

lemma popular (hm : m = n+c) (hi : n ≤ I.card+3*c)
    (hg : I.card ≤ G.card) (hx : ∀ x ∈ G, 5*c < (fans P x).card) :
    Covers P I G := by
  let F := fun i : I => G.filter (accepts P i)
  have hall (s : Finset I) : s.card ≤ (s.biUnion F).card := by
    rcases s.eq_empty_or_nonempty with e|⟨i,his⟩
    · simp [e]
    have size : s.card ≤ I.card := by simpa using card_le_card (subset_univ s)
    by_cases h : s.card + 2*c ≤ G.card
    · have a : G.card ≤ (F i).card + 2*c := by
        have w := card_filter_add_card_filter_not (s:=G) (accepts P i)
        have t := few_misses P i G hm
        unfold F
        omega
      have sub : F i ⊆ s.biUnion F := fun x hm => mem_biUnion.mpr ⟨i,his,hm⟩
      exact le_trans (by omega) (card_le_card sub)
    have all : G ⊆ s.biUnion F := by
      intro x mx
      by_contra hmiss
      let T : Finset (Fin n) := s.image Subtype.val
      have t : T.card = s.card := card_image_of_injective _ Subtype.val_injective
      have sub : fans P x ⊆ Tᶜ := by
        intro j mj
        refine mem_compl.mpr fun hj => ?_
        obtain ⟨k,mk,rfl⟩ := mem_image.mp hj
        exact hmiss (mem_biUnion.mpr ⟨k,mk,mem_filter.mpr ⟨mx,(mem_filter.mp mj).2⟩⟩)
      have b := card_le_card sub
      rw [card_compl,Fintype.card_fin,t] at b
      have := hx x mx
      omega
    exact size.trans (hg.trans (card_le_card all))
  obtain ⟨f,inj,good⟩ := (all_card_le_biUnion_card_iff_existsInjective' F).mp hall
  let A : Fin n → Finset (Fin m) := fun i => if h : i ∈ I then {f ⟨i,h⟩} else ∅
  refine ⟨A,?_,?_⟩
  · intro i hi
    have e := mem_filter.mp (good ⟨i,hi⟩)
    simp only [A,dif_pos hi]
    exact ⟨singleton_subset_iff.mpr e.1,e.2⟩
  intro i mi j mj ne
  change i ∈ I at mi
  change j ∈ I at mj
  change Disjoint (A i) (A j)
  simp only [A,dif_pos mi,dif_pos mj,disjoint_singleton_left,mem_singleton]
  exact fun e => ne (congrArg Subtype.val (inj e))

lemma selects (hm : m = n+c) (i : Fin n)
    (k : c < K.card) (no : ∀ x ∈ K, ¬ accepts P i x) :
    ∃ F : Finset (Finset (Fin m)), F.card = K.card-c ∧
      (∀ S ∈ F, S ⊆ K ∧ 2 ≤ S.card ∧ ∃ j, S = bundle_of (P i) j) ∧
      (F : Set (Finset (Fin m))).PairwiseDisjoint id := by
  obtain ⟨L,sub,size⟩ := exists_subset_card_eq
    (show K.card-c ≤ (labels P i K).card by have := labels_lower P i K hm; omega)
  have ne (j) (hj : j ∈ L) : 2 ≤ (bundle_of (P i) j).card :=
    labels_size (card_pos.mp (by omega)) no (sub hj)
  have inj : Set.InjOn (bundle_of (P i)) (L : Set (Fin n)) := by
    intro a ha b hb eq
    obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (ne a ha))
    by_contra w
    exact disjoint_left.mp (labels_dis (P i) L ha hb w) hx (eq ▸ hx)
  refine ⟨L.image (bundle_of (P i)),(card_image_iff.mpr inj).trans size,?_,?_⟩
  · intro S hS
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hS
    exact ⟨labels_sub (sub hj),ne _ hj,_,rfl⟩
  intro A hA B hB h
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hA
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hB
  exact labels_dis (P i) L ha hb (fun z => h (congrArg _ z))

end
end MmsSmallCore

namespace MmsSmallCore
open Finset
open scoped Classical
noncomputable section

def Rainbow : Prop := ∀
    (n m c d : ℕ) (I : Finset (Fin n)) (K : Finset (Fin m))
    (F : Fin n → Finset (Finset (Fin m))) (hk : K.card = c + d)
    (hd : 1 ≤ d) (hdc : d ≤ c) (hbig : 16 * (c+1) * 2^c < I.card)
    (hcard : ∀ i ∈ I, (F i).card = d)
    (hsub : ∀ i ∈ I, ∀ S ∈ F i, S ⊆ K)
    (hsize : ∀ i ∈ I, ∀ S ∈ F i, 2 ≤ S.card)
    (hdis : ∀ i ∈ I, (F i : Set (Finset (Fin m))).PairwiseDisjoint id),
    ∃ J ⊆ I, J.card = d ∧ ∃ S : Fin n → Finset (Fin m),
      (∀ i ∈ J, S i ∈ F i) ∧ (J : Set (Fin n)).PairwiseDisjoint S

variable {n m c : ℕ}

lemma low (rain : Rainbow) (P : Profile n m) (hm : m = n+c)
    (I : Finset (Fin n)) (K : Finset (Fin m))
    (hi : 16 * (c+1) * 2^c + K.card < I.card) :
    ∃ J ⊆ I, J.card = K.card-c ∧ Covers P J K := by
  by_cases small : K.card ≤ c
  · refine ⟨∅,empty_subset _,by simp [Nat.sub_eq_zero_of_le small],
      fun _ => ∅,fun i h => (notMem_empty _ h).elim,?_⟩
    exact fun i h => (notMem_empty _ h).elim
  by_cases pair : ∃ i ∈ I, ∃ x ∈ K, accepts P i x
  · obtain ⟨i,mi,x,mx,e⟩ := pair
    have a := card_erase_of_mem mi
    have b := card_erase_of_mem mx
    obtain ⟨J,sj,cj,w⟩ := low rain P hm (I.erase i) (K.erase x) (by omega)
    have ni : i ∉ J := fun h => (mem_erase.mp (sj h)).1 rfl
    have z := (Covers.singleton e).merge w
      (disjoint_singleton_left.mpr (notMem_erase _ _))
    rw [singleton_union,singleton_union,insert_erase mx] at z
    refine ⟨insert i J,insert_subset mi (sj.trans (erase_subset _ _)),?_,z⟩
    rw [card_insert_of_notMem ni]
    omega
  push Not at pair
  have large : 16 * (c+1) * 2^c < I.card := by omega
  obtain ⟨a,ma⟩ := card_pos.mp (show 0 < I.card by omega)
  have k := no_small hm (pair a ma)
  choose! F sz wh ds using fun i (h : i ∈ I) => selects hm i (not_le.mp small) (pair i h)
  obtain ⟨J,sj,cj,S,ms,dis⟩ := rain n m c (K.card-c) I K F (by omega) (by omega)
    (by omega) large sz (fun i h s u => (wh i h s u).1)
    (fun i h s u => (wh i h s u).2.1) ds
  refine ⟨J,sj,cj,S,?_,dis⟩
  intro i hi
  obtain ⟨sub,_,j,hj⟩ := wh i (sj hi) _ (ms i hi)
  exact ⟨sub,j,hj.symm.subset⟩
termination_by K.card
decreasing_by omega

lemma reduce (rain : Rainbow) (n c : ℕ) (hbig : 40 * (c+1) * 2^c ≤ n) :
    mms_exists_monotone n (n+c) := by
  have lo : c + 1 ≤ (c+1)*2^c := Nat.le_mul_of_pos_right _ (by positivity)
  rw [Nat.mul_assoc] at hbig
  have hn : 1 ≤ n := by omega
  apply mms_exists_monotone_of_partition_cover _ _ hn
  intro P
  let K := rare P c
  have k : K.card ≤ 4*c := rare_bound P rfl hn (by omega)
  obtain ⟨J,sj,cj,w⟩ := low rain P (c:=c) rfl univ K (by
    rw [card_fin,Nat.mul_assoc]
    omega)
  have high : Covers P Jᶜ Kᶜ := by
    apply popular (c:=c) (by rfl)
    · rw [card_compl,Fintype.card_fin]; omega
    · rw [card_compl,card_compl,Fintype.card_fin,Fintype.card_fin]; omega
    intro x hx
    exact lt_of_not_ge fun m => (mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ _,m⟩)
  have dis : Disjoint K Kᶜ := disjoint_left.mpr fun _ h m => (mem_compl.mp m) h
  have h := w.merge high dis
  rw [union_compl,union_compl] at h
  exact h.finish hn

end
end MmsSmallCore

theorem mms_monotone_of_exponential_surplus (n c : ℕ) (hbig : 40 * (c+1) * 2^c ≤ n) :
    mms_exists_monotone n (n+c) := by
  exact MmsSmallCore.reduce mms_disjoint_bundles_of_exponential_surplus n c hbig
