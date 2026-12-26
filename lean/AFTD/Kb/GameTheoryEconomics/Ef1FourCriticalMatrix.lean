import AFTD.Prelude

/-!
# ef1_four_critical_matrix

Topic: fair_division   Node: 23394b2e5beb

Provenance: helper lemma. Step toward ef1_arbitrary_valuations_four_agents (OP-4560), extending the local argument of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf, §4 to four agents.

For two off-diagonal systems of sets on four indices, take membership in the first to be complementary to transposed membership in the second. At every index with a nonfull set, that set is contained in the set at its designated different successor, using the same successors for the two systems. A full set in one system requires a nonempty set in the other at that index. A row labels each index either by itself if its set has size at least two, or by its successor if its set is nonfull. If together both rows use all four labels, at least one row is constant.
-/

namespace EfMatrix
open Finset

lemma avoid_one {S : Finset (Fin 4)} {a : Fin 4} (ha : a ∉ S) : S.card ≤ 3 := by
  have h := card_le_univ (insert a S)
  rw [card_insert_of_notMem ha,Fintype.card_fin] at h
  omega

lemma avoid_two {S : Finset (Fin 4)} {a b : Fin 4} (ha : a ∉ S) (hb : b ∉ S)
    (hab : a ≠ b) : S.card ≤ 2 := by
  have h := avoid_one (a := a) (S := insert b S) (by simp [hab,ha])
  rw [card_insert_of_notMem hb] at h
  omega

lemma avoid_three {S : Finset (Fin 4)} {a b c : Fin 4} (ha : a ∉ S) (hb : b ∉ S) (hc : c ∉ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : S.card ≤ 1 := by
  have h := avoid_two (a := a) (b := b) (S := insert c S) (by simp [hac,ha]) (by simp [hbc,hb]) hab
  rw [card_insert_of_notMem hc] at h
  omega

structure Rows (I J : Fin 4 → Finset (Fin 4)) (d u v : Fin 4 → Fin 4) : Prop where
  hd : ∀ p, d p ≠ p
  hI : ∀ p, p ∉ I p
  hJ : ∀ p, p ∉ J p
  hIJ : ∀ p q, p ≠ q → (p ∈ I q ↔ q ∉ J p)
  hi : ∀ p, (I p).card < 3 → I p ⊆ I (d p)
  hj : ∀ p, (J p).card < 3 → J p ⊆ J (d p)
  hi0 : ∀ p, (I p).card = 3 → (J p).Nonempty
  hj0 : ∀ p, (J p).card = 3 → (I p).Nonempty
  hu : ∀ p, (u p = p ∧ 2 ≤ (I p).card) ∨ (u p = d p ∧ (I p).card < 3)
  hv : ∀ p, (v p = p ∧ 2 ≤ (J p).card) ∨ (v p = d p ∧ (J p).card < 3)
  hall : ∀ p, (∃ i, u i = p) ∨ ∃ i, v i = p

namespace Rows
variable {I J : Fin 4 → Finset (Fin 4)} {d u v : Fin 4 → Fin 4}

lemma flip (h : Rows I J d u v) : Rows J I d v u := by
  refine ⟨h.hd,h.hJ,h.hI,?_,h.hj,h.hi,h.hj0,h.hi0,h.hv,h.hu,fun p => (h.hall p).symm⟩
  intro p q hpq
  rw [h.hIJ q p hpq.symm,not_not]

lemma mem_full (h : Rows I J d u v) {a b : Fin 4} (ha : (I a).card = 3)
    (hne : b ≠ a) : b ∈ I a := by
  by_contra hb
  have := avoid_two hb (h.hI a) hne
  omega

lemma off (h : Rows I J d u v) {p q : Fin 4} (hp : p ∈ J q) : p ≠ q := by
  rintro rfl
  exact h.hJ _ hp

lemma excludes (h : Rows I J d u v) {p q : Fin 4} (hp : p ∈ J q) : q ∉ I p :=
  (h.flip.hIJ p q (h.off hp)).mp hp

lemma low (h : Rows I J d u v) {p q : Fin 4} (hp : p ∈ J q) : (I p).card < 3 :=
  Nat.lt_succ_of_le (avoid_two (h.hI p) (h.excludes hp) (h.off hp))

lemma gains (h : Rows I J d u v) {p : Fin 4} (hp : (I p).card < 3) : p ∈ J (d p) := by
  by_contra he
  exact h.hI _ (h.hi p hp ((h.hIJ _ _ (h.hd p)).mpr he))

lemma grows (h : Rows I J d u v) {p : Fin 4} (hp : (I p).card < 3)
    (hq : (J p).card < 3) : (J p).card < (J (d p)).card :=
  card_lt_card ⟨h.hj _ hq,fun hle => h.hJ p (hle (h.gains hp))⟩

lemma incoming (h : Rows I J d u v) {p : Fin 4} (hi : (I p).card ≤ 1)
    (hj : (J p).card ≤ 1) :
    ∃ t, d t = p ∧ ((I t).card < 3 ∨ (J t).card < 3) := by
  rcases h.hall p with ⟨t,ht⟩ | ⟨t,ht⟩
  · rcases h.hu t with ⟨he,hs⟩ | ⟨he,hs⟩
    · rw [← he,ht] at hs; omega
    exact ⟨t,he.symm.trans ht,.inl hs⟩
  · rcases h.hv t with ⟨he,hs⟩ | ⟨he,hs⟩
    · rw [← he,ht] at hs; omega
    exact ⟨t,he.symm.trans ht,.inr hs⟩

lemma two_maxima (h : Rows I J d u v) (nj : ∀ i, (J i).card < 3)
    {p : Fin 4} (hp : (I p).card < 3) :
    ∃ a b, a ≠ b ∧ (I a).card = 3 ∧ (I b).card = 3 ∧ p ∈ J a ∧ p ∈ J b := by
  let T := univ.filter fun a => p ∈ J a
  have mt (a) : a ∈ T ↔ p ∈ J a := by simp [T]
  obtain ⟨a,ha,hm⟩ := T.exists_max_image (fun k => (J k).card) ⟨d p,(mt _).mpr (h.gains hp)⟩
  have hpa := (mt a).mp ha
  have hsub := h.hj a (nj a)
  have max_full (b) (hb : p ∈ J b) (hle : (J a).card ≤ (J b).card) : (I b).card = 3 := by
    refine le_antisymm (avoid_one (h.hI b)) (le_of_not_gt ?_)
    intro hlt
    have he := hm (d b) ((mt _).mpr (h.hj b (nj b) hb))
    exact (not_lt_of_ge (he.trans hle)) (h.grows hlt (nj b))
  exact ⟨a,d a,(h.hd a).symm,max_full a hpa le_rfl,
    max_full (d a) (hsub hpa) (card_le_card hsub),hpa,hsub hpa⟩

lemma has_full (h : Rows I J d u v) : ∃ p, (J p).card = 3 := by
  by_contra! miss
  have nj (i) : (J i).card < 3 := lt_of_le_of_ne (avoid_one (h.hJ i)) (miss i)
  let S := univ.filter fun q => (I q).card < 3
  have ms (q) : q ∈ S ↔ (I q).card < 3 := by simp [S]
  have hn : S.Nonempty := by
    rcases (avoid_one (h.hI 0)).eq_or_lt with hz | hz
    · obtain ⟨q,hq⟩ := h.hi0 0 hz
      exact ⟨q,(ms _).mpr (h.low hq)⟩
    exact ⟨0,(ms _).mpr hz⟩
  obtain ⟨p,hp,hmin⟩ := S.exists_min_image (fun i => (J i).card) hn
  obtain ⟨a,b,hab,ha,hb,hpa,hpb⟩ := h.two_maxima nj ((ms p).mp hp)
  have hia := h.excludes hpa
  have hib := h.excludes hpb
  have hja := h.flip.excludes (h.mem_full ha (h.off hpa))
  have hjb := h.flip.excludes (h.mem_full hb (h.off hpb))
  obtain ⟨t,ht,_⟩ := h.incoming (avoid_three (h.hI p) hia hib (h.off hpa) (h.off hpb) hab)
    (avoid_three (h.hJ p) hja hjb (h.off hpa) (h.off hpb) hab)
  have htp : p ∉ J t := by
    intro he
    have hw := h.hj t (nj t) he
    rw [ht] at hw
    exact h.hJ p hw
  have hta : t ≠ a := by rintro rfl; contradiction
  have htb : t ≠ b := by rintro rfl; contradiction
  have hpt : p ≠ t := ht ▸ h.hd t
  rcases (avoid_one (h.hI t)).eq_or_lt with hfull | hlow
  · have hna := h.flip.excludes (h.mem_full ha hta)
    have hnb := h.flip.excludes (h.mem_full hb htb)
    have hl := avoid_three (S := insert p (J t)) (a := t) (b := a) (c := b)
      (by simp [hpt.symm,h.hJ t]) (by simp [(h.off hpa).symm,hna])
      (by simp [(h.off hpb).symm,hnb]) hta htb hab
    rw [card_insert_of_notMem htp] at hl
    have := card_pos.mpr (h.hi0 t hfull)
    omega
  · have he := h.grows hlow (nj t)
    rw [ht] at he
    exact not_lt_of_ge (hmin _ ((ms _).mpr hlow)) he

lemma small (h : Rows I J d u v) {s p : Fin 4} (hs : (J s).card = 3)
    (hp : p ≠ s) (hd : d p ≠ s) : (I p).card ≤ 1 :=
  have hm := h.flip.mem_full hs hp
  have hx : d p ∉ I p := fun he => h.hI _ (h.hi p (h.low hm) he)
  avoid_three (h.hI p) (h.excludes hm) hx hp (h.hd p).symm hd.symm

lemma all_runners (h : Rows I J d u v) {s : Fin 4} (hs : (I s).card = 3)
    (hs' : (J s).card = 3) (p : Fin 4) (hp : p ≠ s) : d p = s := by
  by_contra hdp
  let S := univ.filter fun i => i ≠ s ∧ d i ≠ s
  have ms (i) : i ∈ S ↔ i ≠ s ∧ d i ≠ s := by simp [S]
  obtain ⟨q,hq,hmin⟩ := S.exists_min_image (fun i => (J i).card)
    ⟨p,(ms p).mpr ⟨hp,hdp⟩⟩
  obtain ⟨hqs,hdq⟩ := (ms _).mp hq
  obtain ⟨t,ht,hlt⟩ := h.incoming (h.small hs' hqs hdq) (h.flip.small hs hqs hdq)
  have hts : t ≠ s := by rintro rfl; omega
  have hdts : d t ≠ s := by rw [ht]; exact hqs
  have hg := h.grows (h.low (h.flip.mem_full hs' hts)) (h.flip.low (h.mem_full hs hts))
  rw [ht] at hg
  exact not_lt_of_ge (hmin _ ((ms t).mpr ⟨hts,hdts⟩)) hg

lemma label_large (h : Rows I J d u v) {s p : Fin 4} (hs : (I s).card = 3)
    (hs' : (J s).card = 3) (hp : u p ≠ s) : p ≠ s ∧ u p = p ∧ 2 ≤ (I p).card := by
  rcases h.hu p with ⟨he,hn⟩ | ⟨he,hn⟩
  · exact ⟨fun hps => hp (he.trans hps),he,hn⟩
  have hps : p ≠ s := by rintro rfl; omega
  exact (hp (he.trans (h.all_runners hs hs' p hps))).elim

lemma opposite (h : Rows I J d u v) {s p q : Fin 4} (hs : (I s).card = 3)
    (hs' : (J s).card = 3) (hp : u p ≠ s) (hq : v q ≠ s) : p = q := by
  obtain ⟨hps,_,hi⟩ := h.label_large hs hs' hp
  obtain ⟨hqs,_,hj⟩ := h.flip.label_large hs' hs hq
  by_contra hpq
  by_cases hqp : q ∈ I p
  · have hn := h.flip.excludes hqp
    have hle := avoid_three (h.hJ q) (h.flip.excludes (h.mem_full hs hqs)) hn hqs (Ne.symm hpq) hps.symm
    omega
  · have hle := avoid_three (h.hI p) (h.excludes (h.flip.mem_full hs' hps)) hqp hps hpq hqs.symm
    omega

lemma constant (h : Rows I J d u v) : (∃ p, ∀ i, u i = p) ∨ ∃ p, ∀ i, v i = p := by
  obtain ⟨s,hs⟩ := h.flip.has_full
  obtain ⟨t,ht⟩ := h.has_full
  have he : t = s := by
    by_contra hts
    exact h.excludes (h.flip.mem_full ht (Ne.symm hts)) (h.mem_full hs hts)
  subst t
  by_contra! hn
  obtain ⟨p,hp⟩ := hn.1 s
  obtain ⟨q,hq⟩ := hn.2 s
  have hpq := h.opposite hs ht hp hq
  have hps := (h.label_large hs ht hp).1
  obtain ⟨r,hrp,hrs⟩ : ∃ r : Fin 4, r ≠ p ∧ r ≠ s := by
    by_contra! hm
    have hfull : (univ : Finset (Fin 4)) = {p,s} := by
      ext i
      by_cases hi : i = p
      · simp [hi]
      simp [hm i hi]
    have hc := congrArg Finset.card hfull
    simp [hps] at hc
  rcases h.hall r with ⟨i,hi⟩|⟨i,hi⟩
  · have his : u i ≠ s := by rw [hi]; exact hrs
    exact hrp (hi.symm.trans ((h.label_large hs ht his).2.1.trans
      ((h.opposite hs ht his hq).trans hpq.symm)))
  · have his : v i ≠ s := by rw [hi]; exact hrs
    exact hrp (hi.symm.trans ((h.flip.label_large ht hs his).2.1.trans
      (h.opposite hs ht hp his).symm))

end Rows
end EfMatrix

theorem ef1_four_critical_matrix (I J : Fin 4 → Finset (Fin 4)) (d u v : Fin 4 → Fin 4)
    (hd : ∀ p, d p ≠ p)
    (hI : ∀ p, p ∉ I p) (hJ : ∀ p, p ∉ J p)
    (hIJ : ∀ p q, p ≠ q → (p ∈ I q ↔ q ∉ J p))
    (hi : ∀ p, (I p).card < 3 → I p ⊆ I (d p))
    (hj : ∀ p, (J p).card < 3 → J p ⊆ J (d p))
    (hi0 : ∀ p, (I p).card = 3 → (J p).Nonempty)
    (hj0 : ∀ p, (J p).card = 3 → (I p).Nonempty)
    (hu : ∀ p, (u p = p ∧ 2 ≤ (I p).card) ∨ (u p = d p ∧ (I p).card < 3))
    (hv : ∀ p, (v p = p ∧ 2 ≤ (J p).card) ∨ (v p = d p ∧ (J p).card < 3))
    (hall : ∀ p, (∃ i, u i = p) ∨ ∃ i, v i = p) :
    (∃ p, ∀ i, u i = p) ∨ ∃ p, ∀ i, v i = p := by
  exact EfMatrix.Rows.constant ⟨hd,hI,hJ,hIJ,hi,hj,hi0,hj0,hu,hv,hall⟩
