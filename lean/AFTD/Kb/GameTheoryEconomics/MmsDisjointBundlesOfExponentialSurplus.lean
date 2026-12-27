import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# mms_disjoint_bundles_of_exponential_surplus

Topic: fair_division   Node: 0430fa204c89

Provenance: original. Related work: OP-87 and IN-2888. A direct counting argument for the small set of goods in arXiv:2610.06125, Lemmas 8, 12 and 13. The proof uses the incompatibility of bundles from different agents that comes from failure of the requested allocation.

Let n,m,c,d be natural numbers with 1≤d≤c. Let I be a subset of Fin n with more than 16(c+1)·2^c members and K a subset of Fin m of size c+d. For each index in Fin n let F assign a finite family of subsets of Fin m. For every i in I assume F(i) consists of d pairwise disjoint subsets of K, each of size at least two. There exist a d-element subset J of I and a function S from Fin n to subsets of Fin m such that S(i) belongs to F(i) for each i in J and the sets S(i) indexed by J are pairwise disjoint. The families need not cover K.
-/

set_option maxHeartbeats 1800000
open Finset
namespace MMSCoreCount

variable {n m c d : ℕ}
variable (I : Finset (Fin n)) (F : Fin n → Finset (Finset (Fin m)))

def agents (s : Finset (Fin m)) : Finset (Fin n) := I.filter fun i => s ∈ F i
def rare (d : ℕ) (i : Fin n) := (F i).filter fun s => (agents I F s).card < d

def win (d : ℕ) : Prop :=
    ∃ J ⊆ I, J.card = d ∧ ∃ S : Fin n → Finset (Fin m),
      (∀ i ∈ J, S i ∈ F i) ∧ (J : Set (Fin n)).PairwiseDisjoint S

lemma extend (W : Finset (Finset (Fin m))) (hcard : d ≤ W.card)
    (hp : (W : Set (Finset (Fin m))).PairwiseDisjoint id)
    (g : Finset (Fin m) → Fin n)
    (hm : ∀ s ∈ W, (agents I F s).card < d → g s ∈ agents I F s)
    (hi : ∀ s ∈ W, ∀ t ∈ W, (agents I F s).card < d →
      (agents I F t).card < d → g s = g t → s = t) : win I F d := by
  classical
  obtain ⟨T,ht,htd⟩ := exists_subset_card_eq hcard
  let B (s : ↥T) := agents I F s.val
  have hall : ∀ U : Finset ↥T, U.card ≤ (U.biUnion B).card := by
    intro U
    by_cases h : ∃ s ∈ U, d ≤ (B s).card
    · obtain ⟨s,hs,h⟩ := h
      have hc : U.card ≤ d := by simpa [htd] using card_le_univ U
      exact hc.trans (h.trans (card_le_card (subset_biUnion_of_mem B hs)))
    push Not at h
    apply card_le_card_of_injOn (fun s : ↥T => g s.val)
    · intro s hs
      exact mem_biUnion.mpr ⟨s,hs,hm _ (ht s.property) (h s hs)⟩
    · intro s hs t htu he
      exact Subtype.ext (hi _ (ht s.property) _ (ht t.property) (h s hs) (h t htu) he)
  obtain ⟨a,ha,ha'⟩ := (all_card_le_biUnion_card_iff_existsInjective' B).mp hall
  let pick (i : Fin n) : Finset (Fin m) :=
    if h : ∃ t : ↥T, a t = i then h.choose.val else ∅
  have pick_a (t : ↥T) : pick (a t) = t.val := by
    have h : ∃ s : ↥T, a s = a t := ⟨t,rfl⟩
    simp only [pick,dif_pos h,ha h.choose_spec]
  refine ⟨T.attach.image a,?_,?_,pick,?_,?_⟩
  · intro i hi'
    obtain ⟨t,_,rfl⟩ := mem_image.mp hi'
    exact (mem_filter.mp (ha' t)).1
  · rw [card_image_of_injective _ ha,card_attach,htd]
  · intro i hi'
    obtain ⟨t,_,rfl⟩ := mem_image.mp hi'
    rw [pick_a]
    exact (mem_filter.mp (ha' t)).2
  intro i hi' j hj' ne
  obtain ⟨s,_,rfl⟩ := mem_image.mp hi'
  obtain ⟨t,_,rfl⟩ := mem_image.mp hj'
  change Disjoint (pick (a s)) (pick (a t))
  rw [pick_a,pick_a]
  exact hp (ht s.property) (ht t.property) (fun e => ne (congrArg a (Subtype.ext e)))

lemma mix {i j : Fin n} (hii : i ∈ I) (hjj : j ∈ I) (hne : i ≠ j)
    (hdis : ∀ l ∈ I, (F l : Set (Finset (Fin m))).PairwiseDisjoint id)
    (hsz : ∀ l ∈ I, ∀ s ∈ F l, 2 ≤ s.card)
    (U V : Finset (Finset (Fin m))) (hu : U ⊆ F i) (hv : V ⊆ F j)
    (u : (U ∩ rare I F d i).card ≤ 1) (v : (V ∩ rare I F d j).card ≤ 1)
    (hcross : ∀ s ∈ U, ∀ t ∈ V, Disjoint s t)
    (hc : d ≤ U.card + V.card) : win I F d := by
  have huv : Disjoint U V := by
    refine disjoint_left.mpr fun s hs ht => ?_
    have he := disjoint_self.mp (hcross s hs s ht)
    have := hsz _ hii s (hu hs)
    simp [he] at this
  let g (s : Finset (Fin m)) := if s ∈ U then i else j
  refine extend I F (U ∪ V) (by rw [card_union_of_disjoint huv]; exact hc) ?_ g ?_ ?_
  · intro s hs t ht ne
    rcases mem_union.mp hs with a|a <;> rcases mem_union.mp ht with b|b
    · exact hdis i hii (hu a) (hu b) ne
    · exact hcross s a t b
    · exact (hcross t b s a).symm
    · exact hdis j hjj (hv a) (hv b) ne
  · intro s hs _
    by_cases h : s ∈ U
    · exact mem_filter.mpr (by simp only [g,if_pos h]; exact ⟨hii,hu h⟩)
    · exact mem_filter.mpr (by simp only [g,if_neg h]; exact ⟨hjj,hv ((mem_union.mp hs).resolve_left h)⟩)
  · intro s hs t ht h₁ h₂ eq
    rcases mem_union.mp hs with a|a <;> rcases mem_union.mp ht with b|b
    · exact card_le_one.mp u s (mem_inter.mpr ⟨a,mem_filter.mpr ⟨hu a,h₁⟩⟩)
        t (mem_inter.mpr ⟨b,mem_filter.mpr ⟨hu b,h₂⟩⟩)
    · simp [g,a,disjoint_right.mp huv b,hne] at eq
    · simp [g,b,disjoint_right.mp huv a,Ne.symm hne] at eq
    · exact card_le_one.mp v s (mem_inter.mpr ⟨a,mem_filter.mpr ⟨hv a,h₁⟩⟩)
        t (mem_inter.mpr ⟨b,mem_filter.mpr ⟨hv b,h₂⟩⟩)

def colors (d : ℕ) (i : Fin n) : Finset (Finset (Fin m)) :=
  ((F i).powerset.filter (fun U =>
    (U ∩ rare I F d i).card ≤ 1 ∧ ((F i \ U) ∩ rare I F d i).card ≤ 1)).image
      (fun U => U.biUnion id)

lemma cross {j : Fin n} (hj : j ∈ I)
    (hdis : ∀ l ∈ I, (F l : Set (Finset (Fin m))).PairwiseDisjoint id)
    {U V : Finset (Finset (Fin m))} (hv : V ⊆ F j)
    (he : U.biUnion id = V.biUnion id) :
    ∀ s ∈ U, ∀ t ∈ F j \ V, Disjoint s t := by
  intro s hs t ht
  refine disjoint_left.mpr fun x hx hxt => ?_
  have hm : x ∈ U.biUnion id := mem_biUnion.mpr ⟨s,hs,hx⟩
  rw [he] at hm
  obtain ⟨v,hv',hxv⟩ := mem_biUnion.mp hm
  obtain ⟨htj,hn⟩ := mem_sdiff.mp ht
  exact disjoint_left.mp (hdis j hj (hv hv') htj (fun eq => hn (eq ▸ hv'))) hxv hxt

lemma exclusive (hdis : ∀ l ∈ I, (F l : Set (Finset (Fin m))).PairwiseDisjoint id)
    (hsz : ∀ l ∈ I, ∀ s ∈ F l, 2 ≤ s.card)
    (hc : ∀ i ∈ I, (F i).card = d) (hno : ¬ win I F d) :
    (I : Set (Fin n)).PairwiseDisjoint (colors I F d) := by
  intro i hi j hj hne
  refine disjoint_left.mpr fun X hiX hjX => ?_
  obtain ⟨U,hU,hu⟩ := mem_image.mp hiX
  obtain ⟨V,hV,hv⟩ := mem_image.mp hjX
  obtain ⟨hur,u,u'⟩ := mem_filter.mp hU
  obtain ⟨hvr,v,v'⟩ := mem_filter.mp hV
  have a := mem_powerset.mp hur
  have b := mem_powerset.mp hvr
  apply hno
  rcases le_total V.card U.card with h|h
  · refine mix I F hi hj hne hdis hsz U (F j \ V) a sdiff_subset u v'
      (cross I F hj hdis b (hu.trans hv.symm)) ?_
    rw [card_sdiff_of_subset b,hc j hj]
    omega
  · refine mix I F hj hi (Ne.symm hne) hdis hsz V (F i \ U) b sdiff_subset v u'
      (cross I F hi hdis a (hv.trans hu.symm)) ?_
    rw [card_sdiff_of_subset a,hc i hi]
    omega

lemma recover {i : Fin n}
    (hdis : (F i : Set (Finset (Fin m))).PairwiseDisjoint id)
    (hsz : ∀ s ∈ F i, 2 ≤ s.card)
    {U V : Finset (Finset (Fin m))} (hu : U ⊆ F i) (hv : V ⊆ F i)
    (he : U.biUnion id = V.biUnion id) : U ⊆ V := by
  intro s hs
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card from lt_of_lt_of_le (by decide) (hsz s (hu hs)))
  have hm : x ∈ U.biUnion id := mem_biUnion.mpr ⟨s,hs,hx⟩
  rw [he] at hm
  obtain ⟨t,ht,hxt⟩ := mem_biUnion.mp hm
  have eq : s = t := pairwiseDisjoint_iff.mp hdis (hu hs) (hv ht) ⟨x,mem_inter.mpr ⟨hx,hxt⟩⟩
  exact eq.symm ▸ ht

lemma many {i : Fin n} (hdis : (F i : Set (Finset (Fin m))).PairwiseDisjoint id)
    (hsz : ∀ s ∈ F i, 2 ≤ s.card) (hc : (F i).card = d) (h : (rare I F d i).card ≤ 2) :
    2^d ≤ 4*(colors I F d i).card := by
  let R := rare I F d i
  have hr : R ⊆ F i := filter_subset _ _
  obtain ⟨L,hl,hcl⟩ := exists_subset_card_eq (show min 1 R.card ≤ R.card from min_le_right _ _)
  let P := F i \ R
  have a : ∀ G ∈ P.powerset, L ∪ G ⊆ F i := by
    intro G hg
    exact union_subset (hl.trans hr) ((mem_powerset.mp hg).trans sdiff_subset)
  have b : ∀ G ∈ P.powerset, ∀ H ∈ P.powerset, L ∪ G ⊆ L ∪ H → G ⊆ H := by
    intro G hg H _ hgh t ht
    exact (mem_union.mp (hgh (mem_union_right _ ht))).resolve_left
      (fun hlt => (mem_sdiff.mp (mem_powerset.mp hg ht)).2 (hl hlt))
  have bound : P.powerset.card ≤ (colors I F d i).card := by
    apply card_le_card_of_injOn (fun G => (L ∪ G).biUnion id)
    · intro G hg
      refine mem_image.mpr ⟨L ∪ G,mem_filter.mpr ⟨mem_powerset.mpr (a G hg),?_,?_⟩,rfl⟩
      · refine (card_le_card (show (L ∪ G) ∩ R ⊆ L from ?_)).trans (hcl.le.trans (min_le_left _ _))
        intro s hs
        obtain ⟨hs',hsr⟩ := mem_inter.mp hs
        exact (mem_union.mp hs').resolve_right fun hsg =>
          (mem_sdiff.mp (mem_powerset.mp hg hsg)).2 hsr
      · have h' : R.card ≤ 2 := h
        have hrl : (R \ L).card ≤ 1 := by rw [card_sdiff_of_subset hl]; omega
        refine (card_le_card ?_).trans hrl
        intro s hs
        obtain ⟨h₁,h₂⟩ := mem_inter.mp hs
        exact mem_sdiff.mpr ⟨h₂, fun hh => (mem_sdiff.mp h₁).2 (mem_union_left _ hh)⟩
    · intro G hg H hh he
      exact Subset.antisymm
        (b G hg H hh (recover F hdis hsz (a G hg) (a H hh) he))
        (b H hh G hg (recover F hdis hsz (a H hh) (a G hg) he.symm))
  rw [card_powerset] at bound
  have he : d ≤ 2 + P.card := by
    have h' : R.card ≤ 2 := h
    dsimp only [P]
    rw [card_sdiff_of_subset hr]
    omega
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans
  rw [pow_add]
  exact Nat.mul_le_mul_left 4 bound

lemma few_colors (K : Finset (Fin m)) (hk : K.card = c + d)
    (hdis : ∀ i ∈ I, (F i : Set (Finset (Fin m))).PairwiseDisjoint id)
    (hsz : ∀ i ∈ I, ∀ s ∈ F i, 2 ≤ s.card)
    (hsub : ∀ i ∈ I, ∀ s ∈ F i, s ⊆ K)
    (hc : ∀ i ∈ I, (F i).card = d) (hno : ¬ win I F d) :
    (I.filter fun i => (rare I F d i).card ≤ 2).card ≤ 4 * 2^c := by
  let E := I.filter fun i => (rare I F d i).card ≤ 2
  have hcol : (E.biUnion (colors I F d)) ⊆ K.powerset := by
    intro X hx
    obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp hx
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hx'
    have a := mem_powerset.mp (mem_filter.mp hU).1
    exact mem_powerset.mpr (biUnion_subset.mpr fun s hs => hsub i (mem_filter.mp hi).1 _ (a hs))
  have hpd := (exclusive I F hdis hsz hc hno).subset
    (show (E : Set (Fin n)) ⊆ ↑I from fun _ h => (mem_filter.mp h).1)
  apply le_of_mul_le_mul_right _ (show 0 < 2^d from by positivity)
  change E.card * 2^d ≤ _
  calc
    _ = ∑ _i ∈ E, 2^d := by simp
    _ ≤ ∑ i ∈ E, 4 * (colors I F d i).card := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨h,hr⟩ := mem_filter.mp hi
      exact many I F (hdis i h) (hsz i h) (hc i h) hr
    _ = 4 * (E.biUnion (colors I F d)).card := by rw [card_biUnion hpd,mul_sum]
    _ ≤ 4 * K.powerset.card := Nat.mul_le_mul_left _ (card_le_card hcol)
    _ = _ := by rw [card_powerset,hk,pow_add,mul_assoc]

lemma small_count (K : Finset (Fin m)) (hk : K.card = c + d) (hd : d ≤ c) :
    (K.powerset.filter fun s => 3*s.card + d ≤ c+6).card ≤ 9 * 2^c := by
  let t := (c+6-d)/3
  let X := K.powerset.filter fun s => 3*s.card + d ≤ c+6
  have h : X.card * 3^(c+d-t) ≤ 4^(c+d) := by
    calc
      _ = ∑ _s ∈ X, 3^(c+d-t) := by simp
      _ ≤ ∑ s ∈ X, 3^(K \ s).card := by
        refine sum_le_sum fun s hs => ?_
        obtain ⟨hs,hst⟩ := mem_filter.mp hs
        rw [card_sdiff_of_subset (mem_powerset.mp hs),hk]
        apply Nat.pow_le_pow_right (by decide)
        dsimp only [t]
        omega
      _ ≤ ∑ s ∈ K.powerset, 3^(K \ s).card :=
        sum_le_sum_of_subset (filter_subset _ _)
      _ = 4^(c+d) := by
        have hh := prod_add (fun _ : Fin m => (1:ℕ)) (fun _ => 3) K
        simpa [hk] using hh.symm
  apply le_of_mul_le_mul_right _ (show 0 < 3^(c+d-t) from by positivity)
  apply h.trans
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  have ht : 2*c+4*d ≤ 6+(c+d-t)*3 := by dsimp only [t]; omega
  calc
    (4^(c+d))^3 = 64^c * 64^d := by rw [← pow_mul,mul_comm (c+d),pow_mul,pow_add]; rfl
    _ ≤ 72^c * 81^d := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
    _ = (2^c)^3 * 3^(2*c+4*d) := by
      rw [pow_add,pow_mul,pow_mul,← pow_mul,mul_comm c,pow_mul,← mul_assoc,← mul_pow]
      rfl
    _ ≤ (2^c)^3 * 3^(6+(c+d-t)*3) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ht)
    _ = _ := by rw [pow_add,pow_mul (3:ℕ) (c+d-t),mul_pow,mul_pow]; ring

lemma small_member (K : Finset (Fin m)) (hk : K.card = c+d)
    {i : Fin n} (hc : (F i).card = d)
    (hdis : (F i : Set (Finset (Fin m))).PairwiseDisjoint id)
    (hsz : ∀ s ∈ F i, 2 ≤ s.card) (hsub : ∀ s ∈ F i, s ⊆ K)
    (hr : 3 ≤ (rare I F d i).card) :
    ∃ s ∈ rare I F d i, 3*s.card + d ≤ c+6 := by
  obtain ⟨T,hT,h₃⟩ := exists_subset_card_eq hr
  have ht : T ⊆ F i := hT.trans (filter_subset _ _)
  obtain ⟨s,hs,hmin⟩ := exists_min_image T Finset.card (card_pos.mp (by omega))
  refine ⟨s,hT hs,?_⟩
  have total := card_le_card (show (F i).biUnion id ⊆ K from biUnion_subset.mpr hsub)
  rw [card_biUnion hdis,hk] at total
  change ∑ t ∈ F i, t.card ≤ _ at total
  rw [← sum_sdiff ht] at total
  have large : (∑ _t ∈ F i \ T, 2) ≤ ∑ t ∈ F i \ T, t.card :=
    sum_le_sum fun t h => hsz t (mem_sdiff.mp h).1
  have small : (∑ _t ∈ T, s.card) ≤ ∑ t ∈ T, t.card := sum_le_sum hmin
  simp only [sum_const, smul_eq_mul, card_sdiff_of_subset ht, hc,h₃] at large small
  omega

lemma few_triples (K : Finset (Fin m)) (hk : K.card = c+d) (hd : d ≤ c)
    (hdis : ∀ i ∈ I, (F i : Set (Finset (Fin m))).PairwiseDisjoint id)
    (hsz : ∀ i ∈ I, ∀ s ∈ F i, 2 ≤ s.card)
    (hsub : ∀ i ∈ I, ∀ s ∈ F i, s ⊆ K)
    (hc : ∀ i ∈ I, (F i).card = d) :
    (I.filter fun i => ¬ (rare I F d i).card ≤ 2).card ≤ 9 * 2^c * d := by
  let X := K.powerset.filter fun s => 3*s.card+d ≤ c+6
  let owners (s : Finset (Fin m)) :=
    if (agents I F s).card < d then agents I F s else ∅
  have h : (I.filter fun i => ¬ (rare I F d i).card ≤ 2) ⊆ X.biUnion owners := by
    intro i hi
    obtain ⟨hi,hr⟩ := mem_filter.mp hi
    obtain ⟨s,hs,h⟩ := small_member I F K hk (hc i hi) (hdis i hi) (hsz i hi) (hsub i hi) (by omega)
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hs
    refine mem_biUnion.mpr ⟨s,mem_filter.mpr ⟨mem_powerset.mpr (hsub i hi s h₁),h⟩,?_⟩
    simp only [owners,if_pos h₂]
    exact mem_filter.mpr ⟨hi,h₁⟩
  refine (card_le_card h).trans ((card_biUnion_le_card_mul X owners d ?_).trans
    (Nat.mul_le_mul_right _ (small_count K hk hd)))
  intro s _
  dsimp only [owners]
  split
  · omega
  · exact Nat.zero_le _

end MMSCoreCount

theorem mms_disjoint_bundles_of_exponential_surplus
    (n m c d : ℕ) (I : Finset (Fin n)) (K : Finset (Fin m))
    (F : Fin n → Finset (Finset (Fin m))) (hk : K.card = c + d)
    (hd : 1 ≤ d) (hdc : d ≤ c) (hbig : 16 * (c+1) * 2^c < I.card)
    (hcard : ∀ i ∈ I, (F i).card = d)
    (hsub : ∀ i ∈ I, ∀ S ∈ F i, S ⊆ K)
    (hsize : ∀ i ∈ I, ∀ S ∈ F i, 2 ≤ S.card)
    (hdis : ∀ i ∈ I, (F i : Set (Finset (Fin m))).PairwiseDisjoint id) :
    ∃ J ⊆ I, J.card = d ∧ ∃ S : Fin n → Finset (Fin m),
      (∀ i ∈ J, S i ∈ F i) ∧ (J : Set (Fin n)).PairwiseDisjoint S := by
  change MMSCoreCount.win I F d
  by_contra hn
  have he := MMSCoreCount.few_colors I F K hk hdis hsize hsub hcard hn
  have ht := MMSCoreCount.few_triples I F K hk hdc hdis hsize hsub hcard
  have add := card_filter_add_card_filter_not (s := I) (fun i => (MMSCoreCount.rare I F d i).card ≤ 2)
  have ht' := ht.trans (Nat.mul_le_mul_left _ hdc)
  have hs : I.card ≤ 4 * 2^c + 9 * 2^c * c := by omega
  have hm : 4 * 2^c + 9 * 2^c * c ≤ 16 * (c+1) * 2^c := by
    nlinarith [Nat.zero_le (2^c),Nat.zero_le (2^c*c)]
  exact hbig.not_ge (hs.trans hm)
