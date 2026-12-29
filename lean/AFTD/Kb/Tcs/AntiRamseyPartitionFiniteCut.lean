import AFTD.Prelude
import AFTD.Kb.Tcs.AntiRamseyPartitionFinitePenultimate
import AFTD.Kb.Tcs.AntiRamseyPartitionSharpSixSeven
import AFTD.Kb.Tcs.AntiRamseyPartitionSharpFive
import AFTD.Kb.Tcs.AntiRamseyPartitionShadowBound
import AFTD.Kb.Tcs.AntiRamseyPartitionStarStability
import AFTD.Kb.Tcs.AntiRamseyPartitionCyclicBound
import AFTD.Kb.Tcs.RainbowZeroSumFreeNumber
import AFTD.Kb.Tcs.AntiRamseyPartitionLayerMode
import AFTD.Kb.Tcs.AntiRamseyPartitionLowPalette

/-!
# anti_ramsey_partition_finite_cut

Topic: combinatorics   Node: 2561a7360b1d

Provenance: helper lemma. OP-4114, arXiv:2612.30376 Question 6.1. Auxiliary estimate for the remaining odd orders. Uses minimum representatives and the collision method of Section 4.1 of https://sarveshkapre.com/papers/rainbow-partitions/rainbow-partitions.pdf (26 December 2026).

For a colouring with minimum representatives on 9, 11, 13 or 15 points, respectively, at least 52, 199, 765 or 2951 representatives at rank floor(r/2) suffice to give the bound binom(r−1,ceil(r/2)) + c(ceil(r/2)) on the palette.
-/

set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

namespace ARSmall.Cut
open Finset

/-- A point whose star has at most w missing representatives. The three
count bounds pay for the completion choices at the bottom, in the interior,
and at the top of the low ranks. -/
structure Frame (r c k w : ℕ) where
  d : Data r c
  v : Fin r
  hr : r = 2*k+1
  hk : 4 ≤ k
  top : k ≤ 7
  miss : ((powersetCard k (univ : Finset (Fin r))).filter
    fun A => v ∈ A ∧ A ∉ d.layer k).card ≤ w
  one : 2*w < (2*k-2).choose (k-2)
  many : ∀ a : ℕ, 2 ≤ a → a ≤ (k+1)/2 → 2*w < (2*k-a).choose (k+1-a)
  last : w < (2*k-(k+1)/2+1).choose (k-(k+1)/2)

namespace Frame
variable {r c k w : ℕ} (s : Frame r c k w)

def U := (univ : Finset (Fin r)).erase s.v

lemma size : s.U.card = 2*k := by
  rw [U,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,s.hr]
  omega

lemma ordinary {X : Finset (Fin r)} : X ⊆ s.U ↔ s.v ∉ X := by
  rw [U,subset_erase]
  exact and_iff_right (subset_univ _)

lemma high {X : Finset (Fin r)} (h : X ∈ s.d.layer k) :
    (s.d.R (s.d.f X)).card = k := by
  obtain ⟨e,hx⟩ := s.d.at_layer h
  rw [hx,e]

lemma low {X : Finset (Fin r)} (h : 0 < X.card) (l : X.card < k) :
    (s.d.R (s.d.f X)).card < k := by
  have hr := s.hr
  exact (s.d.least X (card_pos.mp h) (Data.lt_univ (by omega))).trans_lt l

lemma same {X Y : Finset (Fin r)}
    (hx : 0 < X.card) (hy : 0 < Y.card) (lx : X.card < k) (ly : Y.card < k)
    (dis : Disjoint X Y) (h : (s.d.R (s.d.f (X ∪ Y))).card = k) :
    s.d.f X = s.d.f Y := by
  have hr := s.hr
  have proper : X ∪ Y ≠ univ :=
    Data.lt_univ (by rw [card_union_of_disjoint dis]; omega)
  rcases s.d.tri X Y (card_pos.mp hx) (card_pos.mp hy) dis proper with e|e|e
  · exact e
  · rw [e] at h
    exact ((s.low hx lx).ne h).elim
  · rw [e] at h
    exact ((s.low hy ly).ne h).elim

/-- Each choice C gives a star F C from which G recovers C. -/
def completion (L : Finset (Finset (Fin r))) (F G : Finset (Fin r) → Finset (Fin r)) :=
  ∀ C ∈ L, (F C).card = k ∧ s.v ∈ F C ∧ G (F C) = C

variable {L : Finset (Finset (Fin r))} {F G F' G' : Finset (Fin r) → Finset (Fin r)}

lemma failures (hf : s.completion L F G) :
    (L.filter fun C => F C ∉ s.d.layer k).card ≤ w := by
  refine le_trans ?_ s.miss
  refine card_le_card_of_injOn F ?_ ?_
  · intro C hc
    obtain ⟨hc,hm⟩ := mem_filter.mp hc
    obtain ⟨e,hv,_⟩ := hf C hc
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,e⟩,hv,hm⟩
  · intro C hc D hd e
    exact (hf C (mem_filter.mp hc).1).2.2.symm.trans
      ((congrArg G e).trans (hf D (mem_filter.mp hd).1).2.2)

lemma choose_one (hf : s.completion L F G) (count : w < L.card) :
    ∃ C ∈ L, F C ∈ s.d.layer k := by
  by_contra! no
  have h := s.failures hf
  rw [filter_eq_self.mpr no] at h
  exact count.not_ge h

lemma choose_two (hf : s.completion L F G) (hf' : s.completion L F' G')
    (count : 2*w < L.card) : ∃ C ∈ L, F C ∈ s.d.layer k ∧ F' C ∈ s.d.layer k := by
  by_contra no
  have sub : L ⊆ (L.filter fun C => F C ∉ s.d.layer k) ∪
      (L.filter fun C => F' C ∉ s.d.layer k) := by
    intro C hc
    by_cases h : F C ∈ s.d.layer k
    · exact mem_union_right _ (mem_filter.mpr ⟨hc,fun h' => no ⟨C,hc,h,h'⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hc,h⟩)
  have bound := ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add (s.failures hf) (s.failures hf'))
  omega

/-- Two ordinary singletons can use the same marked partner of size k-1. -/
lemma singleton_eq {X Y : Finset (Fin r)} (hx : X ⊆ s.U) (hy : Y ⊆ s.U)
    (ex : X.card = 1) (ey : Y.card = 1) : s.d.f X = s.d.f Y := by
  have hk := s.hk
  let B := X ∪ Y
  let P := powersetCard (k-2) (s.U \ B)
  have sub : B ⊆ s.U := union_subset hx hy
  have count : 2*w < P.card := by
    have hb : B.card ≤ 2 := by
      unfold B
      exact (card_union_le X Y).trans (by omega)
    rw [show P = powersetCard (k-2) (s.U \ B) from rfl,card_powersetCard,
      card_sdiff_of_subset sub,s.size]
    exact s.one.trans_le (Nat.choose_le_choose _ (by omega))
  have aux {A C : Finset (Fin r)} (ha : A ⊆ B) (hc : C ∈ P) :
      Disjoint A (insert s.v C) ∧ s.v ∉ C ∧ (insert s.v C).card = k-1 := by
    obtain ⟨hc,ec⟩ := mem_powersetCard.mp hc
    obtain ⟨hu,dis⟩ := subset_sdiff.mp hc
    have hv := s.ordinary.mp hu
    exact ⟨disjoint_insert_right.mpr ⟨s.ordinary.mp (ha.trans sub),
      disjoint_of_subset_left ha dis.symm⟩,hv,by rw [card_insert_of_notMem hv,ec]; omega⟩
  have build (A : Finset (Fin r)) (ha : A ⊆ B) (ea : A.card = 1) :
      s.completion P (fun C => A ∪ insert s.v C) (fun T => (T \ A).erase s.v) := by
    intro C hc
    obtain ⟨dis,hv,ec⟩ := aux ha hc
    refine ⟨?_,mem_union_right _ (mem_insert_self _ _),?_⟩
    · rw [card_union_of_disjoint dis,ea,ec]
      omega
    · simp only [union_sdiff_cancel_left dis,erase_insert hv]
  obtain ⟨C,hc,h1,h2⟩ := s.choose_two (build X subset_union_left ex)
    (build Y subset_union_right ey) count
  obtain ⟨dx,_,ec⟩ := aux (A := X) subset_union_left hc
  have dy := (aux (A := Y) subset_union_right hc).1
  exact (s.same (by omega) (by omega) (by omega) (by omega) dx (s.high h1)).trans
    (s.same (by omega) (by omega) (by omega) (by omega) dy (s.high h2)).symm

/-- An ordinary a-set and a marked (a-1)-set with nested ordinary parts
complete to a star complement and a star with the same partner. -/
lemma compare {a : ℕ} (ha : 2 ≤ a) (ua : a ≤ (k+1)/2)
    {X Z : Finset (Fin r)} (hx : X ⊆ s.U) (hz : Z ⊆ X)
    (ex : X.card = a) (ez : Z.card = a-2) :
    s.d.f X = s.d.f (insert s.v Z) := by
  have hk := s.hk
  have hr := s.hr
  have ey : (insert s.v Z).card = a-1 := by
    rw [card_insert_of_notMem (s.ordinary.mp (hz.trans hx)),ez]; omega
  let P := powersetCard (k+1-a) (s.U \ X)
  have count : 2*w < P.card := by
    unfold P
    rw [card_powersetCard,card_sdiff_of_subset hx,s.size,ex]
    exact s.many a ha ua
  have aux {C : Finset (Fin r)} (hc : C ∈ P) :
      C.card = k+1-a ∧ C ⊆ s.U ∧ Disjoint X C ∧ Disjoint (insert s.v Z) C := by
    obtain ⟨hc,ec⟩ := mem_powersetCard.mp hc
    obtain ⟨hu,dis⟩ := subset_sdiff.mp hc
    exact ⟨ec,hu,dis.symm,disjoint_insert_left.mpr
      ⟨s.ordinary.mp hu,disjoint_of_subset_left hz dis.symm⟩⟩
  have left : s.completion P (fun C => (X ∪ C)ᶜ) (fun T => Tᶜ \ X) := by
    intro C hc
    obtain ⟨ec,hu,dx,_⟩ := aux hc
    refine ⟨?_,mem_compl.mpr (s.ordinary.mp (union_subset hx hu)),?_⟩
    · rw [card_compl,Fintype.card_fin,card_union_of_disjoint dx,ex,ec]; omega
    · simp only [compl_compl,union_sdiff_cancel_left dx]
  have right : s.completion P (fun C => insert s.v Z ∪ C) (fun T => T \ insert s.v Z) := by
    intro C hc
    obtain ⟨ec,_,_,dy⟩ := aux hc
    refine ⟨?_,mem_union_left _ (mem_insert_self _ _),union_sdiff_cancel_left dy⟩
    rw [card_union_of_disjoint dy,ey,ec]; omega
  obtain ⟨C,hc,h1,h2⟩ := s.choose_two left right count
  obtain ⟨ec,_,dx,dy⟩ := aux hc
  have big := s.high h1
  rw [s.d.flip] at big
  exact (s.same (by omega) (by omega) (by omega) (by omega) dx big).trans
    (s.same (by omega) (by omega) (by omega) (by omega) dy (s.high h2)).symm

lemma ordinary_eq {a : ℕ} (ha : 0 < a) (ua : a ≤ (k+1)/2)
    {X Y : Finset (Fin r)} (hx : X ⊆ s.U) (hy : Y ⊆ s.U)
    (ex : X.card = a) (ey : Y.card = a) : s.d.f X = s.d.f Y := by
  by_cases h : a = 1
  · exact s.singleton_eq hx hy (ex.trans h) (ey.trans h)
  have top := s.top
  have hk := s.hk
  have lo : 2 ≤ a := by omega
  obtain ⟨Z,hz,ez⟩ := exists_subset_card_eq (show a-2 ≤ X.card by omega)
  obtain ⟨T,ht,et⟩ := exists_subset_card_eq (show a-2 ≤ Y.card by omega)
  have small : (Z ∪ T).card ≤ a := (card_union_le Z T).trans (by omega)
  obtain ⟨B,hb,bu,eb⟩ := exists_subsuperset_card_eq
    (union_subset (hz.trans hx) (ht.trans hy)) small (by rw [s.size]; omega)
  obtain ⟨zb,tb⟩ := union_subset_iff.mp hb
  calc
    s.d.f X = s.d.f (insert s.v Z) := s.compare lo ua hx hz ex ez
    _ = s.d.f B := (s.compare lo ua bu zb eb ez).symm
    _ = s.d.f (insert s.v T) := s.compare lo ua bu tb eb et
    _ = s.d.f Y := (s.compare lo ua hy ht ey et).symm

lemma last_choice {A : Finset (Fin r)} (hv : s.v ∈ A) (ea : A.card = (k+1)/2) :
    ∃ C : Finset (Fin r), C ⊆ s.U ∧ C.card = k-(k+1)/2 ∧ Disjoint A C ∧
      A ∪ C ∈ s.d.layer k := by
  have hr := s.hr
  have hk := s.hk
  let P := powersetCard (k-(k+1)/2) Aᶜ
  have count : w < P.card := by
    unfold P
    rw [card_powersetCard,card_compl,Fintype.card_fin,ea,
      show r-(k+1)/2 = 2*k-(k+1)/2+1 by omega]
    exact s.last
  have aux {C : Finset (Fin r)} (hc : C ∈ P) :
      Disjoint A C ∧ C.card = k-(k+1)/2 := by
    obtain ⟨hc,ec⟩ := mem_powersetCard.mp hc
    exact ⟨disjoint_of_subset_right hc disjoint_compl_right,ec⟩
  have build : s.completion P (fun C => A ∪ C) (fun T => T \ A) := by
    intro C hc
    obtain ⟨dis,ec⟩ := aux hc
    refine ⟨?_,mem_union_left _ hv,union_sdiff_cancel_left dis⟩
    rw [card_union_of_disjoint dis,ea,ec]
    omega
  obtain ⟨C,hc,good⟩ := s.choose_one build count
  obtain ⟨dis,ec⟩ := aux hc
  exact ⟨C,s.ordinary.mpr (disjoint_left.mp dis hv),ec,dis,good⟩

lemma big_ordinary :
    ∃ T : Finset (Fin r), T ⊆ s.U ∧ T.card = k+1 ∧ (s.d.R (s.d.f T)).card = k := by
  have hk := s.hk
  have hr := s.hr
  obtain ⟨Z,hz,ez⟩ := exists_subset_card_eq
    (show (k+1)/2-1 ≤ s.U.card by rw [s.size]; omega)
  have e : (insert s.v Z).card = (k+1)/2 := by
    rw [card_insert_of_notMem (s.ordinary.mp hz),ez]; omega
  obtain ⟨C,_,_,_,h⟩ := s.last_choice (mem_insert_self _ _) e
  refine ⟨(insert s.v Z ∪ C)ᶜ,s.ordinary.mpr ?_,?_,?_⟩
  · intro hc
    exact mem_compl.mp hc (mem_union_left _ (mem_insert_self _ _))
  · rw [card_compl,Fintype.card_fin,(s.d.at_layer h).1]; omega
  · rw [s.d.flip]
    exact s.high h

def colors (p : ℕ → Fin c) : Prop :=
  ∀ a : ℕ, 0 < a → a ≤ (k+1)/2 →
    ∀ X : Finset (Fin r), X ⊆ s.U → X.card = a → s.d.f X = p a

lemma has_colors : ∃ p, s.colors p := by
  have hk := s.hk
  have pick (a : ℕ) : ∃ X ⊆ s.U, X.card = min a s.U.card :=
    exists_subset_card_eq (min_le_right _ _)
  choose X hX eX using pick
  refine ⟨fun a => s.d.f (X a),?_⟩
  intro a ha ua A hA eA
  exact s.ordinary_eq ha ua hA (hX a) eA
    ((eX a).trans (min_eq_left (by rw [s.size]; omega)))

variable {p : ℕ → Fin c}

/-- Every representative at a low rank uses an ordinary colour. -/
lemma low_color (hp : s.colors p) {A : Finset (Fin r)}
    (ha : 0 < A.card) (ua : A.card ≤ (k+1)/2) :
    ∃ b : ℕ, 0 < b ∧ b ≤ (k+1)/2 ∧ s.d.f A = p b := by
  have hk := s.hk
  by_cases hv : s.v ∈ A
  · by_cases last : A.card = (k+1)/2
    · obtain ⟨C,hc,ec,dis,good⟩ := s.last_choice hv last
      exact ⟨C.card,by omega,by omega,
        (s.same ha (by omega) (by omega) (by omega) dis (s.high good)).trans
          (hp _ (by omega) (by omega) C hc rfl)⟩
    have hZ : A.erase s.v ⊆ s.U := s.ordinary.mpr (notMem_erase _ _)
    have eZ := card_erase_of_mem hv
    obtain ⟨X,hx,hu,ex⟩ := exists_subsuperset_card_eq hZ
      (show (A.erase s.v).card ≤ A.card+1 by omega) (by rw [s.size]; omega)
    have e := s.compare (a := A.card+1) (by omega) (by omega) hu hx ex (by omega)
    rw [insert_erase hv] at e
    exact ⟨A.card+1,by omega,by omega,e.symm.trans (hp _ (by omega) (by omega) X hu ex)⟩
  exact ⟨A.card,ha,ua,hp _ ha ua A (s.ordinary.mpr hv) rfl⟩

lemma add_colors (hp : s.colors p) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (small : a+b ≤ (k+1)/2) :
    p a = p b ∨ p (a+b) = p a ∨ p (a+b) = p b := by
  have hr := s.hr
  have hk := s.hk
  obtain ⟨A,B,_,sub,ea,eb,_,ab,_⟩ := ARMix.take3 s.U a b 0 (by rw [s.size]; omega)
  have hu := (union_subset_iff.mp sub).1
  obtain ⟨huA,huB⟩ := union_subset_iff.mp hu
  have e : (A ∪ B).card = a+b := by rw [card_union_of_disjoint ab,ea,eb]
  have H := s.d.tri A B (card_pos.mp (by omega)) (card_pos.mp (by omega)) ab
    (Data.lt_univ (by omega))
  rwa [hp a ha (by omega) A huA ea,hp b hb (by omega) B huB eb,
    hp _ (by omega) small _ hu e] at H

/-- A selected star has an ordinary complement. If its three parts all have
low rank then the colour of the complement cannot match any of the three. -/
lemma triple_colors (hp : s.colors p) {a b t : ℕ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) (ua : a ≤ (k+1)/2) (ub : b ≤ (k+1)/2) (ut : t ≤ (k+1)/2)
    (sum : a+b+t = k+1) : p a = p b ∨ p a = p t ∨ p b = p t := by
  have hr := s.hr
  have hk := s.hk
  obtain ⟨T,hu,et,big⟩ := s.big_ordinary
  obtain ⟨A,B,C,sub,ea,eb,ec,ab,bc⟩ := ARMix.take3 T a b t (by omega)
  have e : (A ∪ B ∪ C).card = k+1 := by
    rw [card_union_of_disjoint bc,card_union_of_disjoint ab,ea,eb,ec,sum]
  have all : A ∪ B ∪ C = T := eq_of_subset_of_card_le sub (by omega)
  obtain ⟨huAB,huC⟩ := union_subset_iff.mp (sub.trans hu)
  obtain ⟨huA,huB⟩ := union_subset_iff.mp huAB
  rw [← hp a ha ua A huA ea,← hp b hb ub B huB eb,← hp t ht ut C huC ec]
  have sz := card_union_of_disjoint ab
  have H := s.d.tri A B (card_pos.mp (by omega)) (card_pos.mp (by omega)) ab
    (Data.lt_univ (by omega))
  have G := s.d.tri (A ∪ B) C (card_pos.mp (by omega)) (card_pos.mp (by omega)) bc
    (Data.lt_univ (by omega))
  rw [all] at G
  have ne {X : Finset (Fin r)} (pos : 0 < X.card) (sm : X.card < k) :
      s.d.f T ≠ s.d.f X := by
    intro hx
    rw [hx] at big
    exact (s.low pos sm).ne big
  have na := ne (X := A) (by omega) (by omega)
  have nb := ne (X := B) (by omega) (by omega)
  have nc := ne (X := C) (by omega) (by omega)
  rcases H with h|h|h
  · exact Or.inl h
  · rw [h] at G
    exact Or.inr (Or.inl (G.resolve_right (not_or.mpr ⟨na,nc⟩)))
  · rw [h] at G
    exact Or.inr (Or.inr (G.resolve_right (not_or.mpr ⟨nb,nc⟩)))

lemma bound :
    ((univ : Finset (Fin c)).filter fun i => (s.d.R i).card ≤ (k+1)/2).card ≤
      rainbow_zero_sum_free_number (k+1) := by
  have hk := s.hk
  obtain ⟨p,hp⟩ := s.has_colors
  let q := fun a : ℕ => p (min a (k+1-a))
  have small (a : ℕ) (ua : a ≤ (k+1)/2) : q a = p a :=
    congrArg p (min_eq_left (by omega))
  have large {a b t : ℕ} (ha : 0 < a) (hb : 0 < b) (e : a+b+t = k+1)
      (hi : (k+1)/2 < t) : q a = q b ∨ q t = q a ∨ q t = q b := by
    have et : q t = p (a+b) := congrArg p (by omega)
    rw [small a (by omega),small b (by omega),et]
    exact s.add_colors hp ha hb (by omega)
  refine le_trans (b := ((Ico 1 (k+1)).image q).card) (card_le_card ?_)
    (anti_ramsey_partition_cyclic_bound (by omega) q ?_ ?_)
  · intro i hi
    obtain ⟨a,ha,ua,e⟩ := s.low_color hp (card_pos.mpr (s.d.rank i).1) (mem_filter.mp hi).2
    exact mem_image.mpr ⟨a,mem_Ico.mpr ⟨ha,by omega⟩,
      (small _ ua).trans (e.symm.trans (s.d.rank i).2.2)⟩
  · intro a b ha hb e
    exact congrArg p (show min a (k+1-a) = min b (k+1-b) by omega)
  · intro a b t ha hb ht e
    by_cases ua : a ≤ (k+1)/2
    · by_cases ub : b ≤ (k+1)/2
      · by_cases ut : t ≤ (k+1)/2
        · rw [small _ ua,small _ ub,small _ ut]
          exact s.triple_colors hp ha hb ht ua ub ut e
        rcases large ha hb e (by omega) with h|h|h
        · exact Or.inl h
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inr h.symm)
      rcases large (t := b) ha ht (by omega) (by omega) with h|h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr h)
    rcases large (t := a) hb ht (by omega) (by omega) with h|h|h
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

end Frame
end ARSmall.Cut

namespace ARSmall.Data
open Finset
variable {r c : ℕ}

theorem cut_palette (d : Data r c) {k w : ℕ} (hr : r = 2*k+1)
    (hk : 4 ≤ k) (top : k ≤ 7) (v : Fin r)
    (miss : ((powersetCard k (univ : Finset (Fin r))).filter
      fun A => v ∈ A ∧ A ∉ d.layer k).card ≤ w)
    (one : 2*w < (2*k-2).choose (k-2))
    (many : ∀ a : ℕ, 2 ≤ a → a ≤ (k+1)/2 → 2*w < (2*k-a).choose (k+1-a))
    (last : w < (2*k-(k+1)/2+1).choose (k-(k+1)/2)) :
    ((univ : Finset (Fin c)).filter fun i => (d.R i).card ≤ (k+1)/2).card ≤
      rainbow_zero_sum_free_number (k+1) :=
  Cut.Frame.bound (r := r) (c := c) (k := k) (w := w)
    ⟨d,v,hr,hk,top,miss,one,many,last⟩

theorem cut_palette_sum (d : Data r c) {k w : ℕ} (hr : r = 2*k+1)
    (hk : 4 ≤ k) (top : k ≤ 7) (v : Fin r)
    (miss : ((powersetCard k (univ : Finset (Fin r))).filter
      fun A => v ∈ A ∧ A ∉ d.layer k).card ≤ w)
    (one : 2*w < (2*k-2).choose (k-2))
    (many : ∀ a : ℕ, 2 ≤ a → a ≤ (k+1)/2 → 2*w < (2*k-a).choose (k+1-a))
    (last : w < (2*k-(k+1)/2+1).choose (k-(k+1)/2)) :
    ∑ a ∈ Icc 1 ((k+1)/2), (d.layer a).card ≤ rainbow_zero_sum_free_number (k+1) := by
  have inj : Function.Injective d.R :=
    Function.LeftInverse.injective (g := d.f) (fun i => (d.rank i).2.2)
  simp_rw [layer,card_image_of_injective _ inj]
  rw [sum_card_fiberwise_eq_card_filter _ _ (fun i => (d.R i).card)]
  refine le_trans (card_le_card ?_) (d.cut_palette hr hk top v miss one many last)
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(mem_Icc.mp (mem_filter.mp hi).2).2⟩

end ARSmall.Data

set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

namespace ARSmall.Data
open Finset
open scoped FinsetFamily
variable {r c k n B w : ℕ} (d : Data r c)

-- Each step rules out an interval of possible outsider counts. The second
-- estimate retains the dependence of the average degree on the family size.
def certify (r k B n w : ℕ) : ℕ → List ℕ → Bool
  | hi, [] => decide (B + hi ≤ n + w)
  | hi, a::rest =>
    decide (B+hi < ARShadow.sh r a k + n ∨
      (B+hi)*(k+1) < ARShadow.sh r a k*(k+1) + r*a) &&
      certify r k B n w (a-1) rest

lemma certify_sound {x t : ℕ} (hn : n ≤ t) (ratio : r*x ≤ t*(k+1))
    (sh : ∀ a ≤ x, ARShadow.sh r a k + t ≤ B + x)
    {hi : ℕ} (hx : x ≤ hi) {L : List ℕ} (check : certify r k B n w hi L = true) :
    B + x ≤ t + w := by
  induction L generalizing hi with
  | nil =>
    rw [certify,decide_eq_true_eq] at check
    omega
  | cons a rest ih =>
    rw [certify,Bool.and_eq_true,decide_eq_true_eq] at check
    apply ih _ check.2
    by_contra! big
    have h := sh a (by omega)
    rcases check.1 with u|u
    · omega
    have v := Nat.mul_le_mul_right (k+1) (show ARShadow.sh r a k + t ≤ B+hi by omega)
    rw [Nat.add_mul] at v
    have z := Nat.mul_le_mul_left r (show a ≤ x by omega)
    omega

lemma pivot_exact (hr : r = 2*k+1) (H : Finset (Block r)) (hu : (H : Set (Block r)).Sized k) :
    ∃ v : Fin r, r * (H.filter (fun S => v ∉ S)).card ≤ H.card*(k+1) := by
  let out (v : Fin r) := (H.filter (fun S => v ∉ S)).card
  obtain ⟨v,_,he⟩ := exists_min_image univ out (univ_nonempty_iff.mpr
    ⟨⟨0,by omega⟩⟩)
  have one (s : Block r) (hs : s ∈ H) :
      (∑ i : Fin r, if i ∉ s then 1 else 0 : ℕ) = k+1 := by
    rw [sum_boole,Nat.cast_id,show univ.filter (fun i => i ∉ s) = sᶜ by ext; simp,
      card_compl,Fintype.card_fin,hu hs]; omega
  refine ⟨v,?_⟩
  calc
    _ = ∑ _i : Fin r, out v := by simp [out]
    _ ≤ ∑ i : Fin r, out i := sum_le_sum he
    _ = ∑ s ∈ H, ∑ i : Fin r, if i ∉ s then 1 else 0 := by
      rw [sum_comm]; simp only [out,sum_boole,Nat.cast_id]
    _ = H.card*(k+1) := by
      rw [sum_congr rfl one,sum_const,nsmul_eq_mul,Nat.cast_id]

lemma concentrated (hr : r = 2*k+1) (hk : 4 ≤ k) (hn : n ≤ (d.layer k).card)
    {hi : ℕ} (hi' : (2*k).choose (k-1)*(k+1)/r ≤ hi)
    {L : List ℕ} (check : certify r k ((2*k).choose (k-1)) n w hi L = true) :
    ∃ v : Fin r, ((powersetCard k (univ : Block r)).filter
      fun A => v ∈ A ∧ A ∉ d.layer k).card ≤ w := by
  let H := d.layer k
  have hu : (H : Set (Block r)).Sized k := fun _ h => (d.at_layer h).1
  have inter := d.inter k (by omega) (by omega) (by omega)
  have hb := erdos_ko_rado inter hu (by omega)
  rw [show r-1 = 2*k by omega] at hb
  obtain ⟨v,ratio⟩ := pivot_exact hr H hu
  obtain ⟨X,xu,xc,cap⟩ := ARShadow.obstruct hr H inter hu v
  rw [← xc] at ratio
  have xh : X.card ≤ hi := by
    refine le_trans ((Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr ?_) hi'
    rw [Nat.mul_comm]
    exact ratio.trans (Nat.mul_le_mul_right _ hb)
  have sh : ∀ a ≤ X.card, ARShadow.sh r a k + H.card ≤ (2*k).choose (k-1) + X.card :=
    fun a ha => (Nat.add_le_add_right (ARShadow.sh_le xu ha) _).trans cap
  have cost := certify_sound hn ratio sh xh check
  let I := H.filter (fun A => v ∈ A)
  let W := (powersetCard k (univ : Block r)).filter fun A => v ∈ A ∧ A ∉ H
  have eq : I.card + X.card = H.card := by
    rw [xc]
    exact card_filter_add_card_filter_not (s := H) (fun A => v ∈ A)
  have dj : Disjoint I W := disjoint_left.mpr fun _ h t =>
    (mem_filter.mp t).2.2 (mem_filter.mp h).1
  have yes (A : Block r) (h : A ∈ I ∪ W) : v ∈ A ∧ A.card = k := by
    rcases mem_union.mp h with h|h
    · exact ⟨(mem_filter.mp h).2,hu (mem_filter.mp h).1⟩
    exact ⟨(mem_filter.mp h).2.1,(mem_powersetCard.mp (mem_filter.mp h).1).2⟩
  have max : (I ∪ W).card ≤ (powersetCard (k-1) ((univ : Block r).erase v)).card := by
    apply card_le_card_of_injOn (fun A => A.erase v)
    · intro A h
      exact mem_powersetCard.mpr ⟨erase_subset_erase v (subset_univ _),
        by rw [card_erase_of_mem (yes A h).1,(yes A h).2]⟩
    intro A h C t e
    simpa only [insert_erase (yes A h).1,insert_erase (yes C t).1] using
      congrArg (insert v) (show A.erase v = C.erase v from e)
  rw [card_union_of_disjoint dj,card_powersetCard,card_erase_of_mem (mem_univ v),
    card_univ,Fintype.card_fin,show r-1 = 2*k by omega] at max
  refine ⟨v,show W.card ≤ w from ?_⟩
  change (2*k).choose (k-1) + X.card ≤ H.card + w at cost
  omega

-- Once all low colours have been identified, the number of representatives
-- on the remaining intermediate levels must exceed the top deficit.
lemma finish_cut (hr : r = 2*k+1) (hk : 4 ≤ k) (top : k ≤ 7)
    (hn : n ≤ (d.layer k).card) {hi : ℕ} {L : List ℕ}
    (check : certify r k ((2*k).choose (k-1)) n w hi L = true)
    (tests : (2*k).choose (k-1)*(k+1)/r ≤ hi ∧
      2*w < (2*k-2).choose (k-2) ∧
      (∀ a ∈ Icc 2 ((k+1)/2), 2*w < (2*k-a).choose (k+1-a)) ∧
      w < (2*k-(k+1)/2+1).choose (k-(k+1)/2))
    (large : B + rainbow_zero_sum_free_number (k+1) < c) :
    B < (d.layer k).card + ∑ a ∈ Icc ((k+1)/2+1) (k-1), (d.layer a).card := by
  obtain ⟨hi',one,many,last⟩ := tests
  obtain ⟨v,miss⟩ := d.concentrated hr hk hn hi' check
  have bound := d.cut_palette_sum hr hk top v miss one
    (fun a lo up => many a (mem_Icc.mpr ⟨lo,up⟩)) last
  have all := d.sum_eq hr
  have eq : Icc 1 k = insert k (Icc 1 ((k+1)/2) ∪ Icc ((k+1)/2+1) (k-1)) := by
    ext i
    simp only [mem_Icc,mem_insert,mem_union]
    omega
  have dis : Disjoint (Icc 1 ((k+1)/2)) (Icc ((k+1)/2+1) (k-1)) := by
    simp only [disjoint_left,mem_Icc]
    omega
  rw [eq,sum_insert (by simp only [mem_union,mem_Icc]; omega),sum_union dis] at all
  omega

lemma improve (hr : r = 2*k+1)
    (bad : B < (d.layer k).card + ∑ a ∈ Icc ((k+1)/2+1) (k-1), (d.layer a).card)
    (hn : n ≤ (d.layer k).card) (u : ℕ)
    (test : r.choose k - n - ARShadow.sh r n (k+1) < ARShadow.sh r (u+1) (k+2)) :
    B+1-u ≤ (d.layer k).card := by
  have bound := d.high_cap hr ((d.holes_cap hr hn).trans_lt test)
  omega

lemma top_max (hr : r = 2*k+1) (hk : 4 ≤ k) :
    (d.layer k).card ≤ (r-1).choose (k+1) := by
  rw [Nat.choose_symm_of_eq_add (show r-1 = k+1+(k-1) by omega)]
  exact erdos_ko_rado (d.inter k (by omega) (by omega) (by omega))
    (fun _ h => (d.at_layer h).1) (by omega)

lemma end9 (d : Data 9 c) (hn : 52 ≤ (d.layer 4).card)
    (large : 56 + rainbow_zero_sum_free_number 5 < c) : False := by
  have bad := d.finish_cut (k := 4) (w := 7) (hi := 31)
    (L := [31,29,28,26,25,22,19,16,15,12,9,6,4])
    rfl (by decide) (by decide) hn (by decide +kernel) (by decide +kernel) large
  have h := d.improve (k := 4) rfl bad hn 0 (by decide +kernel)
  have t : (d.layer 4).card ≤ 56 := d.top_max (k := 4) rfl (by decide)
  omega

lemma end11 (d : Data 11 c) (hn : 199 ≤ (d.layer 5).card)
    (large : 210 + rainbow_zero_sum_free_number 6 < c) : False := by
  have bad := d.finish_cut (k := 5) (w := 17) (hi := 114)
    (L := [112,110,109,108,107,104,100,94,88,78,68,59,53,43,33,24,20,14,11,8,7])
    rfl (by decide) (by decide) hn (by decide +kernel) (by decide +kernel) large
  have h := d.improve (k := 5) rfl bad hn 2 (by decide +kernel)
  have h' := d.improve (k := 5) rfl bad h 0 (by decide +kernel)
  have t : (d.layer 5).card ≤ 210 := d.top_max (k := 5) rfl (by decide)
  omega

lemma end13 (d : Data 13 c) (hn : 765 ≤ (d.layer 6).card)
    (large : 792 + rainbow_zero_sum_free_number 7 < c) : False := by
  have bad := d.finish_cut (k := 6) (w := 62) (hi := 426)
    (L := [418,413,410,407,406,400,386,371,349,325,289,253,222,197,160,123,93,71,51,36])
    rfl (by decide) (by decide) hn (by decide +kernel) (by decide +kernel) large
  have h := d.improve (k := 6) rfl bad hn 7 (by decide +kernel)
  have h' := d.improve (k := 6) rfl bad h 0 (by decide +kernel)
  have t : (d.layer 6).card ≤ 792 := d.top_max (k := 6) rfl (by decide)
  omega

lemma end15 (d : Data 15 c) (hn : 2951 ≤ (d.layer 7).card)
    (large : 3003 + rainbow_zero_sum_free_number 8 < c) : False := by
  have bad := d.finish_cut (k := 7) (w := 104) (hi := 1601)
    (L := [1592,1554,1510,1433,1331,1239,1103,967,842,725,581,440,339,239,158,119,78,53])
    rfl (by decide) (by decide) hn (by decide +kernel) (by decide +kernel) large
  have h := d.improve (k := 7) rfl bad hn 13 (by decide +kernel)
  have h' := d.improve (k := 7) rfl bad h 1 (by decide +kernel)
  have h'' := d.improve (k := 7) rfl bad h' 0 (by decide +kernel)
  have t : (d.layer 7).card ≤ 3003 := d.top_max (k := 7) rfl (by decide)
  omega
end ARSmall.Data

theorem anti_ramsey_partition_finite_cut {r c : ℕ} (d : ARSmall.Data r c)
    (h : (r = 9 ∧ 52 ≤ (d.layer 4).card) ∨ (r = 11 ∧ 199 ≤ (d.layer 5).card) ∨
      (r = 13 ∧ 765 ≤ (d.layer 6).card) ∨ (r = 15 ∧ 2951 ≤ (d.layer 7).card)) :
    c ≤ (r - 1).choose ((r + 1) / 2) + rainbow_zero_sum_free_number ((r + 1) / 2) := by
  by_contra! large
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · exact d.end9 h large
  · exact d.end11 h large
  · exact d.end13 h large
  exact d.end15 h large
