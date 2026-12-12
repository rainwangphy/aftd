import AFTD.Prelude
import AFTD.Kb.Tcs.DisjointPathsAvoidingSmallCuts
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.Tcs.Op3440KConnectedLongestCycleLengthGt
import AFTD.Kb.Tcs.TwoDisjointPathsOfAvoidsOne
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.F

/-!
# op3440_matched_interval_separator

Topic: graphs   Node: e0ebd4df36a1

Provenance: original. Related work: OP-3440, arXiv:2612.14683, Conjecture 1 and Section 2, and the interval method of arXiv:2508.17438, Proposition 2.2. The source proves the mixed intersection conjecture for k ≤ 7. This counts a separator using only the unmatched intervals for arbitrary k. Both paths can be longest for their own endpoints.

Let G be a finite simple k-connected graph. Let P and R be walks with at least k vertices each, counting length in edges plus one. Assume the two layout conditions OP3440.Layout P R S X U s t and OP3440.Layout R P S Y W s t for sets S, X, Y, families of sets U, W and vertex families s, t indexed by Fin n. Thus each walk is a longest path between its own endpoints, S is the common set, U and W are exclusive interiors of matched subpaths between the same respective endpoints, and X and Y are the exclusive remainders. For every i in Fin r assume OP3440.Band P S X (A i) (H i), and for every j in Fin m assume OP3440.Band R S Y (B j) (K j). These bands require that paths within a set or to an assigned common vertex have interior in the corresponding remainder. Require that A covers X and B covers Y. Then k is at most the cardinality of S plus the number of pairs (i,j) in Fin r × Fin m for which H i and K j are disjoint.
-/

namespace OP3440
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V} {a b c d x y z w : V}
  {P : G.Walk a b} {R : G.Walk c d} {n : ℕ}
  {S X Y A B H K T : Set V} {U W : Fin n → Set V} {s t : Fin n → V}

lemma select_avoiding [Fintype V] (h : Layout P R S X U s t) (k : Layout R P S Y W s t)
    (hc : Within G T) (ha : ∀ v ∈ T, v ∉ S ∪ X) :
    ∃ Q : G.Walk a b, ∃ D : G.Walk c d, Long Q ∧ Long D ∧
      Retains P Q (S ∪ X)ᶜ ∧ Retains R D (S ∪ Y)ᶜ ∧
      (∀ v ∈ T, v ∉ Q.support) ∧ (∀ v ∈ T, v ∈ D.support → v ∈ Y) ∧
      (∀ v ∈ X, v ∉ D.support) ∧ (∀ v ∈ Y, v ∉ Q.support) := by
  classical
  let F := Finset.univ.filter fun i => ∃ v ∈ T, v ∈ U i
  have he (i) : i ∈ F ↔ ∃ v ∈ T, v ∈ U i := by simp [F]
  have hu (i) : ∀ v ∈ T, v ∉ Selected U W F i := by
    intro v hv hv'
    unfold Selected at hv'
    split at hv'
    · rename_i hi
      obtain ⟨u,hu,hu'⟩ := (he i).mp hi
      obtain ⟨p,hp⟩ := hc _ hu _ hv
      exact no_parallel h k _ hu' hv' p (fun _ hx => ha _ (hp _ hx))
    · rename_i hi
      exact hi ((he i).mpr ⟨_,hv,hv'⟩)
  obtain ⟨Q,hQ,hq,-,hr⟩ := select_many h k F
  obtain ⟨D,hD,hd,-,ht⟩ := select_many k h Fᶜ
  have heq (i) : Selected W U Fᶜ i = Selected U W F i := by
    by_cases hi : i ∈ F <;> simp [Selected,hi]
  simp only [heq] at hd
  refine ⟨Q,D,hQ,hD,hr,ht,?_,?_,?_,?_⟩
  · intro v hv hv'
    rcases (hq v).mp hv' with hs|hx|⟨i,hi⟩
    · exact ha _ hv (.inl hs)
    · exact ha _ hv (.inr hx)
    · exact hu i _ hv hi
  · intro v hv hv'
    rcases (hd v).mp hv' with hs|hy|⟨i,hi⟩
    · exact (ha _ hv (.inl hs)).elim
    · exact hy
    · exact (hu i _ hv hi).elim
  · intro v hv hv'
    rcases (hd v).mp hv' with hs|hy|⟨i,hi⟩
    · exact h.free _ hv (k.core hs)
    · exact h.free _ hv (k.rest hy)
    · unfold Selected at hi
      split at hi
      · exact h.free _ hv (k.incl hi)
      · exact h.away _ _ hi hv
  · intro v hv hv'
    rcases (hq v).mp hv' with hs|hx|⟨i,hi⟩
    · exact k.free _ hv (h.core hs)
    · exact k.free _ hv (h.rest hx)
    · unfold Selected at hi
      split at hi
      · exact k.away _ _ hi hv
      · exact k.free _ hv (h.incl hi)

lemma Arc.keep {Q : G.Walk a b} (h : Arc P x y X) (hr : Retains P Q (S ∪ X)ᶜ)
    (hx : x ∈ X) (hy : y ∈ S ∪ X) : Arc Q x y X := by
  obtain ⟨m,hm,he⟩ := h
  have ha : ∀ v ∈ m.support, v ∉ (S ∪ X)ᶜ := by
    intro v hv ha
    rcases he _ hv with hx'|rfl|rfl
    · exact ha (.inr hx')
    · exact ha (.inr hx)
    · exact ha hy
  exact ⟨m,hm.imp (fun h => hr _ h ha) (fun h => hr _ h (by simpa using ha)),he⟩

structure Band (P : G.Walk a b) (S X A H : Set V) : Prop where
  sub : A ⊆ X
  marks : H ⊆ S
  arc : ∀ x ∈ A, ∀ y ∈ A ∪ H, Arc P x y X

lemma Band.keep {Q : G.Walk a b} (h : Band P S X A H)
    (hr : Retains P Q (S ∪ X)ᶜ) : Band Q S X A H :=
  ⟨h.sub,h.marks,fun _ hx _ hy => (h.arc _ hx _ hy).keep hr (h.sub hx)
    (hy.elim (fun hv => .inr (h.sub hv)) (fun hv => .inl (h.marks hv)))⟩

end OP3440

namespace OP3440
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V} {a b c d x y z w : V}
  {P : G.Walk a b} {R : G.Walk c d} {n : ℕ}
  {S X Y A B H K T : Set V} {U W : Fin n → Set V} {s t : Fin n → V}

def Region (G : SimpleGraph V) (S X B : Set V) : Set V :=
  {x | ∃ y ∈ B, ∃ p : G.Walk x y, ∀ v ∈ p.support, v ∉ S ∪ X}

lemma away_region : ∀ v ∈ Region G S X B, v ∉ S ∪ X := by
  rintro v ⟨y,-,p,hp⟩
  exact hp _ p.start_mem_support

lemma region_sub {p : G.Walk x y} (hy : y ∈ B) (hp : ∀ v ∈ p.support, v ∉ S ∪ X) :
    ∀ v ∈ p.support, v ∈ Region G S X B := by
  intro v hv
  obtain ⟨l,r,rfl⟩ := mem_support_iff_exists_append.mp hv
  exact ⟨_,hy,r,fun _ h => hp _ (support_subset_support_append_right l r h)⟩

lemma connect_region (h : Layout P R S X U s t) (k : Layout R P S Y W s t)
    (hb : Band R S Y B K) : Within G (Region G S X B) := by
  rintro u ⟨x,hx,p,hp⟩ v ⟨y,hy,q,hq⟩
  obtain ⟨m,-,hm⟩ := hb.arc x hx y (.inl hy)
  have hclear : ∀ v ∈ m.support, v ∉ S ∪ X := by
    intro v hv
    have hv' : v ∈ Y := by
      rcases hm v hv with hu|rfl|rfl
      · exact hu
      · exact hb.sub hx
      · exact hb.sub hy
    rintro (hs|hx)
    · exact k.free _ hv' (h.core hs)
    · exact k.free _ hv' (h.rest hx)
  refine ⟨(p.append m).append q.reverse,fun w hw => ?_⟩
  simp only [mem_support_append_iff,support_reverse,List.mem_reverse] at hw
  rcases hw with (hw|hw)|hw
  · exact region_sub hx hp _ hw
  · exact region_sub hy hclear _ hw
  · exact region_sub hy hq _ hw

def Route (S X Y : Set V) (p : G.Walk x y) : Prop :=
  p.IsPath ∧ (∀ v ∈ p.support, v ∉ S) ∧
    (∀ v ∈ p.support, v ∈ X → v = x) ∧ (∀ v ∈ p.support, v ∈ Y → v = y)

lemma choose_for_band [Fintype V] (h : Layout P R S X U s t) (k : Layout R P S Y W s t)
    (hb : Band R S Y B K) :
    ∃ Q : G.Walk a b, ∃ D : G.Walk c d, Long Q ∧ Long D ∧
      Retains P Q (S ∪ X)ᶜ ∧ Band D S Y B K ∧
      (∀ v ∈ X, v ∉ D.support) ∧ (∀ v ∈ Y, v ∉ Q.support) ∧
      ∀ x ∈ X, ∀ y ∈ B, ∀ p : G.Walk x y, Route S X Y p → Clean Q D p := by
  obtain ⟨Q,D,hQ,hD,hr,ht,hq,hd,hx,hy⟩ :=
    select_avoiding h k (connect_region h k hb) away_region
  refine ⟨Q,D,hQ,hD,hr,hb.keep ht,hx,hy,?_⟩
  intro x hu y hv p hp
  have hmem : ∀ v ∈ p.support, v ≠ x → v ∈ Region G S X B := by
    intro v hw hn
    obtain ⟨l,r,rfl⟩ := mem_support_iff_exists_append.mp hw
    refine ⟨y,hv,r,fun u hr => ?_⟩
    have ht := support_subset_support_append_right l r hr
    rintro (hs|hx)
    · exact hp.2.1 _ ht hs
    · have he := hp.2.2.1 _ ht hx
      rw [he] at hr
      exact hp.1.ne_of_mem_support_of_append hn.symm l.start_mem_support hr rfl
  refine ⟨hp.1,?_,?_⟩
  · intro v hw hw'
    by_contra hn
    exact hq _ (hmem _ hw hn) hw'
  · intro v hw hw'
    have hn : v ≠ x := by rintro rfl; exact hx _ hu hw'
    exact hp.2.2.2 _ hw (hd _ (hmem _ hw hn) hw')
end OP3440

namespace OP3440
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V} {a b c d x y z w : V}
  {P : G.Walk a b} {R : G.Walk c d} {n : ℕ}
  {S X Y A B H K T : Set V} {U W : Fin n → Set V} {s t : Fin n → V}

lemma band_blocker [Fintype V] (h : Layout P R S X U s t) (k : Layout R P S Y W s t)
    (ha : Band P S X A H) (hb : Band R S Y B K) :
    ∃ z : V, ∀ x ∈ A, ∀ y ∈ B, ∀ p : G.Walk x y, Route S X Y p →
      Disjoint H K ∧ z ∈ p.support := by
  classical
  letI : Nonempty V := ⟨a⟩
  obtain ⟨Q,D,hQ,hD,hr,hb',hx,hy,hp⟩ := choose_for_band h k hb
  have ha' := ha.keep hr
  have hne : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := by
    rintro x hu y hv rfl
    exact h.free _ (ha.sub hu) (k.rest (hb.sub hv))
  have hopen : ∀ x ∈ A, ∀ y ∈ B, ∀ p : G.Walk x y, Route S X Y p → Disjoint H K := by
    intro x hu y hv p hm
    apply Set.disjoint_left.mpr
    intro v hv₁ hv₂
    exact no_touch hQ hD (ha'.arc x hu v (.inr hv₁)) (hb'.arc y hv v (.inr hv₂))
      hx hy (hp x (ha.sub hu) y hv p hm) (hne _ hu _ hv)
  let I : Finset V := Finset.univ.filter fun v => v ∉ S ∧ v ∉ X ∧ v ∉ Y
  by_contra! hn
  have hall : ∀ z, Link G A B I z := by
    intro z
    obtain ⟨x,hu,y,hv,p,hm,hz⟩ := hn z
    refine ⟨x,hu,y,hv,p,?_,hz (hopen x hu y hv p hm)⟩
    intro v hv
    by_cases h1 : v = x
    · exact .inl h1
    by_cases h2 : v = y
    · exact .inr (.inl h2)
    exact .inr (.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm.2.1 _ hv,
      fun he => h1 (hm.2.2.1 v hv he),fun he => h2 (hm.2.2.2 v hv he)⟩))
  have good : ∀ x ∈ A, ∀ y ∈ B, ∀ p : G.Walk x y, p.IsPath → Inside I p → Clean Q D p := by
    intro x hu y hv p hm hi
    apply hp _ (ha.sub hu) _ hv
    refine ⟨hm,?_,?_,?_⟩
    · intro v hw hs
      rcases hi v hw with rfl|rfl|hi'
      · exact h.free _ (ha.sub hu) (k.core hs)
      · exact k.free _ (hb.sub hv) (h.core hs)
      · exact (Finset.mem_filter.mp hi').2.1 hs
    · intro v hw ht
      rcases hi v hw with he|rfl|hi'
      · exact he
      · exact (h.free _ ht (k.rest (hb.sub hv))).elim
      · exact ((Finset.mem_filter.mp hi').2.2.1 ht).elim
    · intro v hw ht
      rcases hi v hw with rfl|he|hi'
      · exact (k.free _ ht (h.rest (ha.sub hu))).elim
      · exact he
      · exact ((Finset.mem_filter.mp hi').2.2.2 ht).elim
  obtain ⟨x,hu,z,hz,y,hv,w,hw,p,q,hm,hn,hi,hj,hd⟩ :=
    two_disjoint_paths_of_avoids_one G A B I hall
  exact no_links hQ hD (ha'.arc _ hu _ (.inl hv)) (hb'.arc _ hz _ (.inl hw))
    hx hy (good _ hu _ hz _ hm hi) (good _ hv _ hw _ hn hj) hd (hne _ hu _ hz)

lemma residue [Fintype V] (h : Layout P R S X U s t) (k : Layout R P S Y W s t)
    {D : Finset V} (hn : D.card < P.length + 1)
    (hc : Within G (D : Set V)ᶜ) (hs : S ⊆ D) : ∃ x ∈ X, x ∉ D := by
  classical
  by_contra! hx
  obtain ⟨Q,_,hQ,-,-,-,hh,-⟩ := select_avoiding h k hc
    (fun v hv ha => hv (ha.elim (fun h0 => hs h0) (hx _)))
  have hsub : Q.support.toFinset ⊆ D := by
    intro v hv
    by_contra hw
    exact hh v hw (List.mem_toFinset.mp hv)
  have hle := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hQ.1.support_nodup,length_support] at hle
  have := hQ.2 _ h.longest.1
  omega
end OP3440

namespace OP3440
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V} {a b c d : V}
  {P : G.Walk a b} {R : G.Walk c d} {n r m : ℕ}
  {S X Y : Set V} {U W : Fin n → Set V} {s t : Fin n → V}

lemma sum_bands [Fintype V] {k : ℕ} (hG : simple_graph_is_k_connected G k)
    (h : Layout P R S X U s t) (g : Layout R P S Y W s t)
    (hp : k ≤ P.length + 1) (hr : k ≤ R.length + 1)
    (A H : Fin r → Set V) (B K : Fin m → Set V)
    (ha : ∀ i, Band P S X (A i) (H i)) (hb : ∀ j, Band R S Y (B j) (K j))
    (hu : ∀ x ∈ X, ∃ i, x ∈ A i) (hv : ∀ y ∈ Y, ∃ j, y ∈ B j) :
    k ≤ S.ncard + {e : Fin r × Fin m | Disjoint (H e.1) (K e.2)}.ncard := by
  classical
  choose f hf using fun i j => band_blocker h g (ha i) (hb j)
  let E := {e : Fin r × Fin m | Disjoint (H e.1) (K e.2)}
  let D := S.toFinset ∪ E.toFinset.image (fun e => f e.1 e.2)
  have hD : D.card ≤ S.ncard + E.ncard := by
    have h0 : D.card ≤ S.toFinset.card + E.toFinset.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    rw [← Set.ncard_coe_finset S.toFinset,← Set.ncard_coe_finset E.toFinset] at h0
    simpa only [Set.coe_toFinset] using h0
  by_contra! hn
  have hlt := hD.trans_lt hn
  have hc := within_cut hG hlt
  have hs : S ⊆ (D : Set V) := fun _ hx => Finset.mem_union_left _ (Set.mem_toFinset.mpr hx)
  obtain ⟨x,hx,hx'⟩ := residue h g (hlt.trans_le hp) hc hs
  obtain ⟨y,hy,hy'⟩ := residue g h (hlt.trans_le hr) hc hs
  obtain ⟨p,hp⟩ := hc x hx' y hy'
  obtain ⟨u,hu',v,hv',q,hq,hq',-,h1,h2⟩ := time_to_hit (p := p) hx hy
    (fun _ _ hx hy => h.free _ hx (g.rest hy))
  obtain ⟨i,hi⟩ := hu _ hu'
  obtain ⟨j,hj⟩ := hv _ hv'
  obtain ⟨he,hh⟩ := hf i j u hi v hj q
    ⟨hq',fun _ hw hw' => hp _ (hq hw) (hs hw'),h1,h2⟩
  exact hp _ (hq hh) (Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(i,j),Set.mem_toFinset.mpr he,rfl⟩))
end OP3440

theorem op3440_matched_interval_separator {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hG : simple_graph_is_k_connected G k)
    {a b c d : V} (P : G.Walk a b) (R : G.Walk c d)
    (hp : k ≤ P.length + 1) (hr : k ≤ R.length + 1)
    {n r m : ℕ} (S X Y : Set V) (U W : Fin n → Set V) (s t : Fin n → V)
    (h : OP3440.Layout P R S X U s t) (g : OP3440.Layout R P S Y W s t)
    (A H : Fin r → Set V) (B K : Fin m → Set V)
    (ha : ∀ i, OP3440.Band P S X (A i) (H i)) (hb : ∀ j, OP3440.Band R S Y (B j) (K j))
    (hu : ∀ x ∈ X, ∃ i, x ∈ A i) (hv : ∀ y ∈ Y, ∃ j, y ∈ B j) :
    k ≤ S.ncard + {e : Fin r × Fin m | Disjoint (H e.1) (K e.2)}.ncard := by
  exact OP3440.sum_bands hG h g hp hr A H B K ha hb hu hv
