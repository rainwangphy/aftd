import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NecklaceThreeRainbowSquare
import AFTD.Kb.GameTheoryEconomics.NecklaceThreeWindingCertificate
import AFTD.Kb.GameTheoryEconomics.NecklaceUniformPrefixRounding
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsFairNecklaceSplitting
import AFTD.Kb.GameTheoryEconomics.IsEf1NecklaceSplitting
import AFTD.Kb.GameTheoryEconomics.OpenNecklaceCuts
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# fair_ef1_necklace_three_one_extra

Topic: fair_division   Node: 9748a6ccc483

Provenance: original. Related work: OP-3243, arXiv:2612.09956 Conjecture 1.2 and Question 6.1, first part. The paper gives the sharp result for three recipients in the single-color case.

For any natural numbers n and k, consider n ordered beads on an open line colored by k colors with every color count divisible by three. Give the beads any one shared nonnegative real valuation. There exists an assignment to three recipients with at most 2(k+1)+1 transitions between adjacent letters. Every recipient gets the same number of beads of each color as every other recipient. The assignment is EF1 for this valuation, meaning that for each ordered pair of recipients i and j, the value of the bundle of i is at least that of the bundle of j after removing at most one bead of j.
-/

set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
namespace NeckFill
noncomputable section
open Finset NeckWalk NeckPrism NeckBridge NeckWind
variable {n k : ℕ} {color : Fin n → Fin k} {s : Supp n} {x y z w : Word n}
  {U V : Finset (Fin n)} {p : Fin n ≃ Fin n}

def seg (U : Finset (Fin n)) (x : Word n) (i : Fin 3) :=
  U.filter fun b => x b = i

def hits (p : Fin n ≃ Fin n) (U : Finset (Fin n)) (x : Word n) (i : Fin 3) (j : Fin n) :=
  ((seg U x i).filter fun b => p.symm b ≤ j).card

def dom (p : Fin n ≃ Fin n) (U : Finset (Fin n)) (x y : Word n) (i : Fin 3) :=
  ∀ j, hits p U x i j ≤ hits p U y i j

def One (U : Finset (Fin n)) (x : Word n) := ∀ i, (seg U x i).card ≤ 1

structure Move (U : Finset (Fin n)) (x z : Word n) : Prop where
  ne : ∀ b ∈ U, x b ≠ z b
  eq : ∀ i, (seg U x i).card = (seg U z i).card
  src : One U x
  dst : One U z
  lo : 2 ≤ U.card
  hi : U.card ≤ 3

lemma Move.symm (h : Move U x z) : Move U z x :=
  ⟨fun b hb => (h.ne _ hb).symm,fun i => (h.eq i).symm,h.dst,h.src,h.lo,h.hi⟩

lemma One.inj (h : One U x) {a b : Fin n} (ha : a ∈ U) (hb : b ∈ U) (e : x a = x b) :
    a = b := card_le_one_iff.mp (h (x b)) (mem_filter.mpr ⟨ha,e⟩) (mem_filter.mpr ⟨hb,rfl⟩)

lemma One.hits (h : One U x) (p : Fin n ≃ Fin n) (i : Fin 3) (j : Fin n) :
    hits p U x i j ≤ 1 := (card_filter_le _ _).trans (h i)

lemma hits_pos (p : Fin n ≃ Fin n) (U : Finset (Fin n)) (x : Word n) (i : Fin 3) (j : Fin n) :
    0 < hits p U x i j ↔ ∃ b ∈ U, x b = i ∧ p.symm b ≤ j := by
  simp [hits,seg,Finset.card_pos,Finset.Nonempty,and_assoc]

lemma dom_early (h : One U x) {i : Fin 3} {a : Fin n}
    (ha : a ∈ U) (hy : y a = i)
    (hp : ∀ b ∈ U, x b = i → p.symm a ≤ p.symm b) : dom p U x y i := by
  intro j
  by_cases e : 0 < hits p U x i j
  · obtain ⟨b,hb,hx,hj⟩ := (hits_pos _ _ _ _ _).mp e
    exact (h.hits _ _ _).trans ((hits_pos _ _ _ _ _).mpr ⟨a,ha,hy,(hp b hb hx).trans hj⟩)
  · omega

lemma dom_total (p : Fin n ≃ Fin n) (hx : One U x) (hy : One U y) (i : Fin 3) :
    dom p U x y i ∨ dom p U y x i := by
  by_cases h : ∃ a ∈ U, x a = i
  · obtain ⟨a,ha,e⟩ := h
    by_cases h : ∃ b ∈ U, y b = i
    · obtain ⟨b,hb,f⟩ := h
      rcases le_total (p.symm a) (p.symm b) with hl|hl
      · exact Or.inr (dom_early hy ha e (fun j hj hj' => by rw [hy.inj hj hb (hj'.trans f.symm)];exact hl))
      · exact Or.inl (dom_early hx hb f (fun j hj hj' => by rw [hx.inj hj ha (hj'.trans e.symm)];exact hl))
    · right
      intro j
      by_contra! hh
      obtain ⟨b,hb,h',_⟩ := (hits_pos _ _ _ _ _).mp (lt_of_le_of_lt (Nat.zero_le _) hh)
      exact h ⟨b,hb,h'⟩
  · left
    intro j
    by_contra! hh
    obtain ⟨b,hb,h',_⟩ := (hits_pos _ _ _ _ _).mp (lt_of_le_of_lt (Nat.zero_le _) hh)
    exact h ⟨b,hb,h'⟩

lemma part (a : Word n) (U : Finset (Fin n)) (i : Fin 3) :
    ∑ b ∈ U, (if a b = i then 1 else (0:ℕ)) = (seg U a i).card := by simp [seg]

lemma splits (a : Word n) (U : Finset (Fin n)) (i : Fin 3) :
    (bundle_of a i).card = (seg U a i).card + (seg Uᶜ a i).card := by
  simpa [seg,bundle_of] using (sum_add_sum_compl U (fun b => if a b = i then 1 else (0:ℕ))).symm

lemma same_total (hx : Allowed color s x) (hy : Allowed color s y) (i : Fin 3) :
    (bundle_of x i).card = (bundle_of y i).card := by
  have h (a : Word n) : (bundle_of a i).card = ∑ l, ∑ b, load color a i l b := by
    rw [sum_comm]
    simp [bundle_of,load,ite_and]
  rw [h,h]
  exact sum_congr rfl (fun l _ => loads hx hy i l)

lemma restrict_color (a : Word n) (i : Fin 3) (l : Fin k) (U : Finset (Fin n))
    (hu : ∀ b ∈ U, color b = l) :
    ∑ b ∈ U, load color a i l b = (seg U a i).card := by
  rw [← part]
  exact sum_congr rfl (fun b hb => by simp [load,hu _ hb])

lemma seg_eq_of_eq (h : ∀ b ∈ U, x b = y b) (i : Fin 3) : seg U x i = seg U y i := by
  ext a; simp [seg]; exact fun ha => by rw [h _ ha]

lemma move (hx : Allowed color s x) (hy : Allowed color s y)
    (hh : (diff x y).card ≤ 3) (hne : x ≠ y) : Move (diff x y) x y := by
  have eq (i) : (seg (diff x y) x i).card = (seg (diff x y) y i).card := by
    have h := same_total hx hy i
    rw [splits x (diff x y),splits y (diff x y)] at h
    have he : ∀ b ∈ (diff x y)ᶜ, x b = y b := by simp
    rw [seg_eq_of_eq he] at h
    omega
  have hu (i) : (seg (diff x y) x i).card ≤ 1 := by
    have hsub : seg (diff x y) x i ∪ seg (diff x y) y i ⊆ diff x y :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have hd : Disjoint (seg (diff x y) x i) (seg (diff x y) y i) := by
      rw [disjoint_left]
      intro a ha hb
      exact memdiff.mp (mem_filter.mp ha).1 ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    have h := card_le_card hsub
    rw [card_union_of_disjoint hd,← eq] at h
    omega
  obtain ⟨u,hs,hl,_⟩ := short hx hy hne
  exact ⟨fun _ h => memdiff.mp h,eq,hu,fun i => (eq i).symm.le.trans (hu i),
    hl.trans (card_le_card hs),hh⟩

lemma mono_edge (hx : Allowed color s x) (hy : Allowed color s y)
    (hh : (diff x y).card ≤ 3) (hne : x ≠ y) :
    ∃ l, ∀ b ∈ diff x y, color b = l := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hne
  refine ⟨color a,?_⟩
  intro b hb
  by_contra hc
  obtain ⟨d,hd,cd,ed⟩ := forward hx hy a ha
  obtain ⟨e,he,ce,ee⟩ := forward hx hy b (memdiff.mp hb)
  have hda : d ≠ a := by intro h; subst d; exact ha hd
  have heb : e ≠ b := by intro h; subst e; exact (memdiff.mp hb) he
  have hba : b ≠ a := by grind
  have hbd : b ≠ d := by grind
  have hea : e ≠ a := by grind
  have hed : e ≠ d := by grind
  have hsub : ({e,b,d,a} : Finset _) ⊆ diff x y := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with h|h|h|h
    · rw [h]; exact memdiff.mpr ee
    · rw [h]; exact hb
    · rw [h]; exact memdiff.mpr ed
    · rw [h]; exact memdiff.mpr ha
  have h4 : ({e,b,d,a} : Finset _).card = 4 := by simp [heb,hed,hea,hba,hbd,hda]
  have := card_le_card hsub
  omega


lemma hitSum (p : Fin n ≃ Fin n) (U : Finset (Fin n)) (x : Word n) (i : Fin 3) (j : Fin n) :
    hits p U x i j = ∑ b ∈ U, if x b = i ∧ p.symm b ≤ j then 1 else (0:ℕ) := by
  simp [hits,seg,filter_filter]

lemma hit_eq (p : Fin n ≃ Fin n) (h : ∀ b ∈ U, x b = y b) (i : Fin 3) (j : Fin n) :
    hits p U x i j = hits p U y i j := by
  simp only [hits,seg_eq_of_eq h]

lemma split_hits (x : Word n) (U : Finset (Fin n)) (i : Fin 3) (j : Fin n) :
    hits p univ x i j = hits p U x i j + hits p Uᶜ x i j := by
  simp only [hitSum]
  exact (sum_add_sum_compl _ _).symm

lemma near_iff : Near p x y 0 ↔ ∀ i j, hits p univ x i j ≤ hits p univ y i j + 1 ∧
    hits p univ y i j ≤ hits p univ x i j + 1 := by
  simp only [Near,Close,hits,seg,bundle_of,add_zero,forall_and]

lemma near_step (p : Fin n ≃ Fin n) (hx : Allowed color s x) (hy : Allowed color s y)
    (hh : (diff x y).card ≤ 3) : Near p x y 0 := by
  rw [near_iff]
  intro i j
  by_cases he : x = y
  · simp [he]
  have h := move hx hy hh he
  have h' : ∀ b ∈ (diff x y)ᶜ, x b = y b := by simp
  rw [split_hits x (diff x y),split_hits y (diff x y),hit_eq _ h']
  have := h.src.hits p i j
  have := h.dst.hits p i j
  omega

def Box (x z : Word n) (U V : Finset (Fin n)) (y : Word n) :=
  ((∀ b ∈ U, y b = x b) ∨ (∀ b ∈ U, y b = z b)) ∧
  ((∀ b ∈ V, y b = x b) ∨ (∀ b ∈ V, y b = z b)) ∧
  ∀ b ∈ (U ∪ V)ᶜ, y b = x b

lemma Box.swap (h : Box x z U V y) : Box x z V U y :=
  ⟨h.2.1,h.1,by rw [union_comm]; exact h.2.2⟩

lemma Box.rev (he : U ∪ V = diff x z) (h : Box x z U V y) : Box z x U V y := by
  refine ⟨h.1.symm,h.2.1.symm,?_⟩
  intro b hb
  rw [h.2.2 _ hb]
  simpa [he] using hb

lemma decompose (hx : Allowed color s x) (hy : Allowed color s y) (hz : Allowed color s z)
    (hxy : (diff x y).card ≤ 3) (hyz : (diff y z).card ≤ 3)
    (h : ¬ ∃ l, ∀ b ∈ diff x z, color b = l) (hnxz : x ≠ z) :
    ∃ u v, u ≠ v ∧
      (∀ b ∈ diff x y, color b = u) ∧ (∀ b ∈ diff y z, color b = v) ∧
      x ≠ y ∧ y ≠ z ∧ Disjoint (diff x y) (diff y z) ∧ diff x y ∪ diff y z = diff x z := by
  have hxy' : x ≠ y := by
    intro e; subst y
    exact h (mono_edge hx hz hyz hnxz)
  have hyz' : y ≠ z := by
    intro e; subst z; exact h (mono_edge hx hy hxy hxy')
  obtain ⟨u,hu⟩ := mono_edge hx hy hxy hxy'
  obtain ⟨v,hv⟩ := mono_edge hy hz hyz hyz'
  have hn : u ≠ v := by
    intro e; subst v
    apply h
    refine ⟨u,fun b hb => ?_⟩
    by_cases he : x b = y b
    · exact hv b (memdiff.mpr (by rw [← he]; exact memdiff.mp hb))
    · exact hu b (memdiff.mpr he)
  have hd : Disjoint (diff x y) (diff y z) :=
    disjoint_left.mpr fun b hb hb' => hn ((hu b hb).symm.trans (hv b hb'))
  refine ⟨u,v,hn,hu,hv,hxy',hyz',hd,?_⟩
  ext b
  have hm : x b ≠ y b → ¬y b ≠ z b :=
    fun h h' => disjoint_left.mp hd (memdiff.mpr h) (memdiff.mpr h')
  simp; grind

lemma split_box (hx : Allowed color s x) (hy : Allowed color s y) (hz : Allowed color s z)
    (hxy : (diff x y).card ≤ 3) (hyz : (diff y z).card ≤ 3)
    (h : ¬ ∃ l, ∀ b ∈ diff x z, color b = l) (hn : x ≠ z)
    (hUV : U ∪ V = diff x z) {u v : Fin k} (hu : ∀ b ∈ U, color b = u)
    (hv : ∀ b ∈ V, color b = v) :
    Box x z U V y := by
  obtain ⟨a,b,hab,ha,hb,_,_,_,he⟩ := decompose hx hy hz hxy hyz h hn
  have help (T : Finset (Fin n)) (l : Fin k) (ht : ∀ i ∈ T, color i = l) :
      (∀ i ∈ T, y i = x i) ∨ (∀ i ∈ T, y i = z i) := by
    by_cases e : l = a
    · right; intro i hi
      by_contra h'
      exact hab (e.symm.trans ((ht i hi).symm.trans (hb _ (memdiff.mpr h'))))
    · left; intro i hi
      by_contra h'
      exact e ((ht i hi).symm.trans (ha _ (memdiff.mpr (Ne.symm h'))))
  refine ⟨help _ _ hu,help _ _ hv,?_⟩
  intro i hi
  by_contra h'
  exact (mem_compl.mp hi) (by rw [hUV,← he]; exact mem_union_left _ (memdiff.mpr (Ne.symm h')))


open NeckCirculation
variable {i : Fin 3} {j : Fin n}

def unit (p : Fin n ≃ Fin n) (x : Word n) (i : Fin 3) (b : Fin n) : ℝ :=
  if x (p b) = i then 1 else 0

lemma unit_pref (p : Fin n ≃ Fin n) (x : Word n) (i : Fin 3) (j : Fin n) :
    pref (unit p x i) j = hits p univ x i j := by
  rw [hitSum,Nat.cast_sum]
  unfold pref
  symm
  rw [← Equiv.sum_comp p]
  apply sum_congr rfl
  intro b _
  simp only [unit,p.symm_apply_apply]
  split_ifs <;> norm_num <;> grind

lemma unit_read (a : Fin 3 → Fin n → ℕ) (p : Fin n ≃ Fin n)
    (h : ∀ b, ∑ i, a i b = 1) :
    ∃ y, ∀ i b, (a i b : ℝ) = unit p y i b := by
  have nz (b : Fin n) : ∃ i, a i b ≠ 0 := by
    by_contra! hh; have := h b; simp [hh] at this
  choose f hf using nz
  refine ⟨fun b => f (p.symm b),fun i b => ?_⟩
  have h1 := h b
  have h2 := hf b
  simp only [unit,p.symm_apply_apply]
  split
  · rename_i e
    subst i
    have h3 : a (f b) b ≤ ∑ i, a i b := single_le_sum (f := fun i => a i b)
      (fun _ _ => Nat.zero_le _) (mem_univ _)
    rw [show a (f b) b = 1 by omega]; simp
  · rename_i e
    have h3 := sum_le_sum_of_subset (f := fun i => a i b) (subset_univ ({f b,i} : Finset _))
    rw [sum_pair e] at h3
    rw [show a i b = 0 by omega]; simp

lemma rounded (p : Fin n ≃ Fin n) (x z : Word n) :
    ∃ y : Word n, (∀ b, y b = x b ∨ y b = z b) ∧
      ∀ i j, 2 * hits p univ y i j ≤ hits p univ x i j + hits p univ z i j + 1 ∧
        hits p univ x i j + hits p univ z i j ≤ 2 * hits p univ y i j + 1 := by
  let H := fun i b => (unit p x i b + unit p z i b) / 2
  have ht (b) : ∑ i, H i b = 1 := by
    simp [H,← sum_div,sum_add_distrib,unit]
    <;> norm_num
  obtain ⟨a,ha,he,hp⟩ := necklace_uniform_prefix_rounding H
    (by intro i b; simp only [H,unit]; split_ifs <;> norm_num)
    (fun b => ⟨1,by simp [ht]⟩)
  obtain ⟨y,hy⟩ := unit_read a p (fun b => by exact_mod_cast (ha b).trans (ht b))
  refine ⟨y,?_,?_⟩
  · intro b
    by_contra! h
    have h' := he (y b) (p.symm b)
    rw [hy] at h'
    simp [H,unit,h.1.symm,h.2.symm] at h'
  · intro i j
    have h' := (hp i j).trans (sub_lt_self _ (margin_pos _ _))
    have eh : pref (H i) j = (pref (unit p x i) j + pref (unit p z i) j) / 2 := by
      simp only [pref,H,← sum_add_distrib,sum_div]
      apply sum_congr rfl
      intro b _
      split <;> simp
    rw [eh,show (fun b => (a i b : ℝ)) = unit p y i from funext (hy i),
      unit_pref,unit_pref,unit_pref,abs_lt] at h'
    have h1 : (2 * hits p univ y i j : ℕ) <
        hits p univ x i j + hits p univ z i j + 2 := by
      apply Nat.cast_lt (α := ℝ) |>.mp
      push_cast; linarith
    have h2 : hits p univ x i j + hits p univ z i j < 2 * hits p univ y i j + 2 := by
      apply Nat.cast_lt (α := ℝ) |>.mp
      push_cast; linarith
    omega

lemma midpoint (p : Fin n ≃ Fin n) (hx : Allowed color s x) (hz : Allowed color s z)
    (hcommon : ∃ y, Near p x y 0 ∧ Near p z y 0)
    (mono : ∃ l, ∀ b ∈ diff x z, color b = l) :
    ∃ e, Allowed color s e ∧ Near p x e 0 ∧ Near p z e 0 ∧
    ∀ y, Near p x y 0 → Near p z y 0 → Near p y e 0 := by
  obtain ⟨e,he,hr⟩ := rounded p x z
  have etot (i : Fin 3) : (bundle_of e i).card = (bundle_of x i).card := by
    by_cases hn : 0 < n
    · let j : Fin n := ⟨n-1,by omega⟩
      have hj (a : Word n) : hits p univ a i j = (bundle_of a i).card := by
        have hh (b : Fin n) : p.symm b ≤ j := by
          rw [Fin.le_def]; dsimp [j]; omega
        simp [hits,seg,bundle_of,hh]
      have h := hr i j
      rw [hj,hj,hj,← same_total hx hz] at h
      omega
    · have heq : e = x := by funext b; have := b.isLt; omega
      rw [heq]
  obtain ⟨l,hl⟩ := mono
  have eq (i) : (seg (diff x z) e i).card = (seg (diff x z) x i).card := by
    have hc : ∀ b ∈ (diff x z)ᶜ, e b = x b := by
      intro b hb
      have hh : x b = z b := by simpa using hb
      exact (he b).elim id (fun h => h.trans hh.symm)
    have h := etot i
    rw [splits e (diff x z),splits x (diff x z),seg_eq_of_eq hc] at h
    omega
  have eb (i c) : ∑ b, load color e i c b = ∑ b, load color x i c b := by
    rw [← sum_add_sum_compl (diff x z),← sum_add_sum_compl (diff x z) (load color x i c)]
    congr 1
    · by_cases h : c = l
      · subst c; rw [restrict_color e _ _ _ hl,restrict_color x _ _ _ hl,eq]
      · apply sum_congr rfl; intro b hb; simp [load,hl b hb,Ne.symm h]
    · apply sum_congr rfl; intro b hb
      have hh : x b = z b := by simpa using hb
      have h : e b = x b := (he b).elim id (fun h => h.trans hh.symm)
      simp [load,h]
  refine ⟨e,⟨?_,?_⟩,?_,?_,?_⟩
  · intro b
    rcases he b with h|h
    · rw [h]; exact hx.1 _
    · rw [h]; exact hz.1 _
  · rw [fair]
    intro i j c; rw [eb,eb]; exact (fair _ _).mp hx.2 _ _ _
  · obtain ⟨y,h1,h2⟩ := hcommon
    apply near_iff.mpr
    intro i j
    have := near_iff.mp h1 i j; have := near_iff.mp h2 i j; have := hr i j
    omega
  · obtain ⟨y,h1,h2⟩ := hcommon
    apply near_iff.mpr
    intro i j
    have := near_iff.mp h1 i j; have := near_iff.mp h2 i j; have := hr i j
    omega
  · intro y hxy hzy
    rw [near_iff] at hxy hzy ⊢
    intro i j
    have := hxy i j; have := hzy i j; have := hr i j
    omega


def cone (p : Fin n ≃ Fin n) (color : Fin n → Fin k) (s : Supp n)
    (x z : Word n) (U V : Finset (Fin n)) :=
  ∃ e : Word n, is_fair_necklace_splitting color e ∧ open_necklace_cuts e ≤ 2*(k+1)+1 ∧
    ∀ a, Box x z U V a → Near p a e 0

lemma cone.swap (h : cone p color s x z U V) : cone p color s x z V U := by
  obtain ⟨e,he,he',hne⟩ := h
  exact ⟨e,he,he',fun a ha => hne a ha.swap⟩

lemma cone.rev (he : U ∪ V = diff x z) (h : cone p color s z x U V) :
    cone p color s x z U V := by
  obtain ⟨e,h1,h2,h3⟩ := h
  exact ⟨e,h1,h2,fun a ha => h3 a (ha.rev he)⟩

def rank_ok (p : Fin n ≃ Fin n) (U V : Finset (Fin n)) (x z f : Word n) :=
  ∀ i j,
    (hits p U x i j < hits p U z i j →
      hits p V x i j ≤ hits p V f i j ∧ hits p V z i j ≤ hits p V f i j) ∧
    (hits p U z i j < hits p U x i j →
      hits p V f i j ≤ hits p V x i j ∧ hits p V f i j ≤ hits p V z i j)

lemma hits_union (hd : Disjoint U V) (x : Word n) (i : Fin 3) (j : Fin n) :
    hits p (U ∪ V) x i j = hits p U x i j + hits p V x i j := by
  simp only [hitSum,sum_union hd]

lemma hits_safe (hu : Move U x z) (hv : Move V x z) (hd : Disjoint U V)
    {f a : Word n} (hf : One V f) (hr : rank_ok p U V x z f) (ha : Box x z U V a) :
    Near p a (blend x f V) 0 := by
  have heu : ∀ b ∈ U, blend x f V b = x b := fun b hb =>
    if_neg (disjoint_left.mp hd hb)
  have hev : ∀ b ∈ V, blend x f V b = f b := fun b hb => if_pos hb
  have heo : ∀ b ∈ (U ∪ V)ᶜ, blend x f V b = x b := fun b hb =>
    if_neg (fun h => mem_compl.mp hb (mem_union_right _ h))
  rw [near_iff]
  intro i j
  rw [split_hits a (U ∪ V),split_hits (blend x f V) (U ∪ V),hit_eq p heo,hit_eq p ha.2.2,
    hits_union hd,hits_union hd,hit_eq p heu,hit_eq p hev]
  have h1 := hu.src.hits p i j; have h2 := hu.dst.hits p i j
  have h3 := hv.src.hits p i j; have h4 := hv.dst.hits p i j; have h5 := hf.hits p i j
  have := hr i j
  rcases ha.1 with h|h <;> rcases ha.2.1 with h'|h' <;>
    rw [hit_eq p h,hit_eq p h'] <;> omega

lemma build (hs : Good (2*(k+1)) s) (hx : Allowed color s x) (hz : Allowed color s z)
    (hu : Move U x z) (hv : Move V x z) (hd : Disjoint U V)
    (mono : ∃ l, ∀ b ∈ V, color b = l)
    {f : Word n} (hf : ∀ i, (seg V f i).card = (seg V x i).card)
    (hfix : ∃ b ∈ V, ∀ a ∈ V, a ≠ b → f a = x a ∨ f a = z a)
    (hr : rank_ok p U V x z f) : cone p color s x z U V := by
  have hone : One V f := fun i => (hf i).le.trans (hv.src i)
  refine ⟨blend x f V,?_,?_,fun a => hits_safe hu hv hd hone hr⟩
  · obtain ⟨l,hl⟩ := mono
    have he (i t) : ∑ b, load color (blend x f V) i t b = ∑ b, load color x i t b := by
      rw [← sum_add_sum_compl V,← sum_add_sum_compl V (load color x i t)]
      congr 1
      · by_cases h : t = l
        · subst t
          have hev : ∀ b ∈ V, blend x f V b = f b := fun b hb => if_pos hb
          rw [restrict_color _ _ _ _ hl,restrict_color x _ _ _ hl,seg_eq_of_eq hev,hf]
        · apply sum_congr rfl; intro b hb; simp [load,hl _ hb,Ne.symm h]
      · apply sum_congr rfl; intro b hb; simp [load,blend,mem_compl.mp hb]
    rw [fair]
    intro i j l
    rw [he,he]; exact (fair _ _).mp hx.2 _ _ _
  · obtain ⟨b,hb,hfix⟩ := hfix
    let a := Function.update (blend x f V) b (x b)
    have ha : ∀ i, a i ∈ s i := by
      intro i
      by_cases he : i = b
      · subst i; simpa [a] using hx.1 b
      dsimp only [a]
      rw [Function.update_of_ne he]
      unfold blend
      split
      · rename_i hi
        rcases hfix i hi he with h|h
        · rw [h]; exact hx.1 i
        · rw [h]; exact hz.1 i
      · exact hx.1 i
    have h := (hs.2 a ha).2 b ⟨x b,hx.1 _,z b,hz.1 _,hv.ne _ hb⟩ (blend x f V b)
    simpa [a] using h

lemma move_mono (h : Move U x z) (p : Fin n ≃ Fin n) :
    ∃ a ∈ U, ∀ b ∈ U, p.symm a ≤ p.symm b :=
  exists_min_image _ p.symm (card_pos.mp (by have := h.lo;omega))

lemma end_two (h : Move U x z) (hu : U.card = 2)
    {a : Fin n} (ha : a ∈ U) (i : Fin 3) (hi : i ≠ x a) (hi' : i ≠ z a) :
    ∀ b ∈ U, x b ≠ i ∧ z b ≠ i := by
  have hp : 0 < (seg U x (x a)).card := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  have hq : 0 < (seg U z (z a)).card := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  rw [h.eq] at hp
  obtain ⟨b,hb⟩ := card_pos.mp hp
  obtain ⟨hb,eb⟩ := mem_filter.mp hb
  have hba : b ≠ a := by intro e; subst b; exact (h.ne _ ha) eb.symm
  have he : U = {a,b} := by
    symm; apply eq_of_subset_of_card_le (by simp [insert_subset,ha,hb])
    simp [hu,hba.symm]
  have hzb : z a = x b := by
    rw [← h.eq] at hq
    obtain ⟨c,hc⟩ := card_pos.mp hq
    obtain ⟨hc,ec⟩ := mem_filter.mp hc
    have : c = b := by
      rw [he] at hc
      rcases mem_insert.mp hc with e|e
      · subst c; exact (h.ne _ ha ec).elim
      · exact mem_singleton.mp e
    exact ec.symm.trans (congrArg x this)
  rw [he]
  simp [hi.symm,hi'.symm,eb,← hzb]

lemma hit_none (p : Fin n ≃ Fin n) {i : Fin 3} (j : Fin n) (h : ∀ a ∈ U, x a ≠ i) :
    hits p U x i j = 0 := by
  by_contra! he
  obtain ⟨a,ha,ea,_⟩ := (hits_pos _ _ _ _ _).mp (by omega : 0 < hits p U x i j)
  exact h a ha ea


lemma after_two (h : Move U x z) (hu : U.card = 2)
    {a : Fin n} (ha : a ∈ U) (hp : ∀ b ∈ U, p.symm a ≤ p.symm b)
    {i : Fin 3} (hi : i ≠ x a) : dom p U x z i := by
  by_cases he : i = z a
  · exact dom_early h.src ha he.symm (fun b hb _ => hp _ hb)
  intro j
  rw [hit_none p j (fun b hb => (end_two h hu ha i hi he b hb).1)]
  exact Nat.zero_le _

lemma two_choose (hu : Move U x z) (hv : Move V x z) (h2 : U.card = 2) (h2' : V.card = 2)
    (p : Fin n ≃ Fin n) :
    ∃ f, (f = x ∨ f = z) ∧ rank_ok p U V x z f := by
  obtain ⟨a,ha,ea⟩ := move_mono hu p
  obtain ⟨b,hb,eb⟩ := move_mono hv p
  have hu' := hu.ne a ha
  have hv' := hv.ne b hb
  have up (i j) (ht : hits p U x i j < hits p U z i j) : i = z a := by
    by_contra he
    exact ht.not_ge (after_two hu.symm h2 ha ea he j)
  have dn (i j) (ht : hits p U z i j < hits p U x i j) : i = x a := by
    by_contra he
    exact ht.not_ge (after_two hu h2 ha ea he j)
  by_cases he : z a ≠ z b ∧ x a ≠ x b
  · refine ⟨x,Or.inl rfl,fun i j => ⟨fun h => ⟨le_rfl,?_⟩,fun h => ⟨le_rfl,?_⟩⟩⟩
    · exact after_two hv.symm h2' hb eb ((up _ _ h).symm ▸ he.1) j
    · exact after_two hv h2' hb eb ((dn _ _ h).symm ▸ he.2) j
  · refine ⟨z,Or.inr rfl,fun i j => ⟨fun h => ⟨?_,le_rfl⟩,fun h => ⟨?_,le_rfl⟩⟩⟩
    · apply after_two hv h2' hb eb _ j
      have := up _ _ h; grind
    · apply after_two hv.symm h2' hb eb _ j
      have := dn _ _ h; grind

lemma two_cone (hs : Good (2*(k+1)) s) (hx : Allowed color s x) (hz : Allowed color s z)
    (hu : Move U x z) (hv : Move V x z) (hd : Disjoint U V)
    (mono : ∃ l, ∀ b ∈ V, color b = l) (h2 : U.card = 2) (h2' : V.card = 2)
    (p : Fin n ≃ Fin n) : cone p color s x z U V := by
  obtain ⟨f,hf,hr⟩ := two_choose hu hv h2 h2' p
  refine build hs hx hz hu hv hd mono (f := f) ?_ ?_ hr
  · intro i
    rcases hf with rfl|rfl
    · rfl
    · exact (hv.eq i).symm
  · obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < V.card)
    refine ⟨b,hb,fun a _ _ => ?_⟩
    exact hf.imp (fun h => congrFun h a) (fun h => congrFun h a)

structure Triple (p : Fin n ≃ Fin n) (V : Finset (Fin n)) (h m l : Fin n) : Prop where
  hm : p.symm h < p.symm m
  ml : p.symm m < p.symm l
  set : V = {h,m,l}

lemma arrange (p : Fin n ≃ Fin n) (hv : V.card = 3) :
    ∃ h m l, Triple p V h m l := by
  obtain ⟨h,hh,hh'⟩ := exists_min_image V p.symm (card_pos.mp (by omega))
  have h2 := card_erase_of_mem hh
  obtain ⟨m,hm,hm'⟩ := exists_min_image (V.erase h) p.symm (card_pos.mp (by omega))
  have h1 := card_erase_of_mem hm
  obtain ⟨l,hl⟩ := card_pos.mp (by omega : 0 < ((V.erase h).erase m).card)
  obtain ⟨hlm,hl⟩ := mem_erase.mp hl
  obtain ⟨hmh,hmm⟩ := mem_erase.mp hm
  obtain ⟨hlh,hll⟩ := mem_erase.mp hl
  refine ⟨h,m,l,lt_of_le_of_ne (hh' m hmm) (p.symm.injective.ne hmh.symm),
    lt_of_le_of_ne (hm' l (mem_erase.mpr ⟨hlh,hll⟩)) (p.symm.injective.ne hlm.symm),?_⟩
  symm
  apply eq_of_subset_of_card_le (by simp [insert_subset,hh,hmm,hll])
  simp [hv,hmh.symm,hlh.symm,hlm.symm]

lemma Triple.dist {h m l : Fin n} (ht : Triple p V h m l) : h ≠ m ∧ m ≠ l ∧ h ≠ l :=
  ⟨fun e => ht.hm.ne (congrArg _ e),fun e => ht.ml.ne (congrArg _ e),
   fun e => (ht.hm.trans ht.ml).ne (congrArg _ e)⟩

lemma Triple.mem {h m l : Fin n} (ht : Triple p V h m l) : h ∈ V ∧ m ∈ V ∧ l ∈ V := by
  simp [ht.set]

lemma Triple.ord {h m l : Fin n} (ht : Triple p V h m l) {b} (hb : b ∈ V) :
    p.symm h ≤ p.symm b ∧ p.symm b ≤ p.symm l := by
  simp [ht.set] at hb
  rcases hb with rfl|rfl|rfl <;> have := ht.hm <;> have := ht.ml <;> omega

lemma Triple.mid {h m l : Fin n} (ht : Triple p V h m l) {b} (hb : b ∈ V) (he : b ≠ h) :
    p.symm m ≤ p.symm b := by
  simp [ht.set,he] at hb
  rcases hb with rfl|rfl
  · exact le_rfl
  · exact ht.ml.le

lemma One.all {h m l : Fin n} (ht : Triple p V h m l) (hx : One V x) (i : Fin 3) :
    i = x h ∨ i = x m ∨ i = x l := by
  obtain ⟨ha,hb,hc⟩ := ht.mem
  obtain ⟨he,hf,hg⟩ := ht.dist
  have e1 : x h ≠ x m := fun e => he (hx.inj ha hb e)
  have e2 : x m ≠ x l := fun e => hf (hx.inj hb hc e)
  have e3 : x h ≠ x l := fun e => hg (hx.inj ha hc e)
  omega

lemma One.full {h m l : Fin n} (ht : Triple p V h m l) (hx : One V x) (i : Fin 3) :
    (seg V x i).card = 1 := by
  refine le_antisymm (hx i) (card_pos.mpr ?_)
  obtain ⟨ha,hb,hc⟩ := ht.mem
  rcases One.all ht hx i with e|e|e
  · exact ⟨h,mem_filter.mpr ⟨ha,e.symm⟩⟩
  · exact ⟨m,mem_filter.mpr ⟨hb,e.symm⟩⟩
  · exact ⟨l,mem_filter.mpr ⟨hc,e.symm⟩⟩


variable {h m l : Fin n} {r d t : Fin 3}

lemma make_perm (ht : Triple p V h m l) (hv : Move V x z)
    (hrd : r ≠ d) (hrt : r ≠ t) (hdt : d ≠ t)
    (hallow : d = x h ∨ d = z h) :
    ∃ f : Word n, One V f ∧ f h = d ∧ f m = t ∧ f l = r ∧
      ∃ b ∈ V, ∀ a ∈ V, a ≠ b → f a = x a ∨ f a = z a := by
  let f : Word n := fun a => if a = h then d else if a = m then t else r
  obtain ⟨a,b,c⟩ := ht.mem
  obtain ⟨ab,bc,ac⟩ := ht.dist
  have fh : f h = d := by simp [f]
  have fm : f m = t := by simp [f,ab.symm]
  have fl : f l = r := by simp [f,ac.symm,bc.symm]
  refine ⟨f,?_,fh,fm,fl,?_⟩
  · intro i
    rw [card_le_one]
    intro j hj k hk
    obtain ⟨hu,he⟩ := mem_filter.mp hj
    obtain ⟨hv,hg⟩ := mem_filter.mp hk
    simp [ht.set] at hu hv
    rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
      simp only [fh,fm,fl] at he hg <;> grind
  have hrest : (t = x m ∨ t = z m) ∨ (r = x l ∨ r = z l) := by
    have hm : x h ≠ x m := fun e => ab (hv.src.inj a b e)
    have hl : x h ≠ x l := fun e => ac (hv.src.inj a c e)
    have hml : x m ≠ x l := fun e => bc (hv.src.inj b c e)
    have zm : z h ≠ z m := fun e => ab (hv.dst.inj a b e)
    have zl : z h ≠ z l := fun e => ac (hv.dst.inj a c e)
    have zml : z m ≠ z l := fun e => bc (hv.dst.inj b c e)
    have em := hv.ne _ b; have el := hv.ne _ c
    by_contra! he
    rcases hallow with h0|h0
    · have e : x m = r := by omega
      have e' : x l = t := by omega
      have e1 : z m = d := by omega
      have e2 : z l = d := by omega
      exact zml (e1.trans e2.symm)
    · have e : z m = r := by omega
      have e' : z l = t := by omega
      have e1 : x m = d := by omega
      have e2 : x l = d := by omega
      exact hml (e1.trans e2.symm)
  rcases hrest with e|e
  · refine ⟨l,c,fun j hj hj' => ?_⟩
    simp [ht.set,hj'] at hj
    rcases hj with rfl|rfl
    · rw [fh]; exact hallow
    · rw [fm]; exact e
  · refine ⟨m,b,fun j hj hj' => ?_⟩
    simp [ht.set,hj'] at hj
    rcases hj with rfl|rfl
    · rw [fh]; exact hallow
    · rw [fl]; exact e

lemma before_mid (ht : Triple p V h m l) {f : Word n}
    (hi : p.symm m ≤ j) (hf : f m = t) :
    0 < hits p V f t j := (hits_pos _ _ _ _ _).mpr ⟨m,ht.mem.2.1,hf,hi⟩

lemma triple_rank (ht : Triple p V h m l) (hv : Move V x z)
    (hrd : r ≠ d) (hrt : r ≠ t) (hdt : d ≠ t)
    (hr : dom p U z x r) (hd : dom p U x z d) (htt : dom p U x z t)
    (hlate : ∀ j, hits p U x t j < hits p U z t j → p.symm m ≤ j) :
    ∃ f, (∀ i, (seg V f i).card = (seg V x i).card) ∧
      (∃ b ∈ V, ∀ a ∈ V, a ≠ b → f a = x a ∨ f a = z a) ∧ rank_ok p U V x z f := by
  have help (f : Word n) (hf : One V f) (fl : f l = r)
      (fd : dom p V x f d ∧ dom p V z f d)
      (ft : ∀ j, p.symm m ≤ j → 0 < hits p V f t j) : rank_ok p U V x z f := by
    intro i j
    have e : i = r ∨ i = d ∨ i = t := by omega
    rcases e with g|g|g
    · subst g
      refine ⟨fun h => (h.not_ge (hr j)).elim, fun _ => ⟨?_,?_⟩⟩
      · by_cases hp : 0 < hits p V f i j
        · obtain ⟨a,ha,ea,pa⟩ := (hits_pos _ _ _ _ _).mp hp
          rw [hf.inj ha ht.mem.2.2 (ea.trans fl.symm)] at pa
          have h := One.full ht hv.src i
          obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (seg V x i).card by omega)
          obtain ⟨hb,eb⟩ := mem_filter.mp hb
          exact (hf.hits p i j).trans ((hits_pos _ _ _ _ _).mpr ⟨b,hb,eb,(ht.ord hb).2.trans pa⟩)
        · omega
      · by_cases hp : 0 < hits p V f i j
        · obtain ⟨a,ha,ea,pa⟩ := (hits_pos _ _ _ _ _).mp hp
          rw [hf.inj ha ht.mem.2.2 (ea.trans fl.symm)] at pa
          have h := One.full ht hv.dst i
          obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (seg V z i).card by omega)
          obtain ⟨hb,eb⟩ := mem_filter.mp hb
          exact (hf.hits p i j).trans ((hits_pos _ _ _ _ _).mpr ⟨b,hb,eb,(ht.ord hb).2.trans pa⟩)
        · omega
    · subst d
      exact ⟨fun _ => ⟨fd.1 j,fd.2 j⟩,fun h => (h.not_ge (hd j)).elim⟩
    · subst t
      exact ⟨fun h => ⟨(hv.src.hits _ _ _).trans (ft j (hlate j h)),
          (hv.dst.hits _ _ _).trans (ft j (hlate j h))⟩, fun h => (h.not_ge (htt j)).elim⟩
  by_cases e : d = x h ∨ d = z h
  · obtain ⟨f,hf,fh,fm,fl,fix⟩ := make_perm ht hv hrd hrt hdt e
    refine ⟨f,fun i => by rw [One.full ht hf,One.full ht hv.src],fix,help f hf fl ?_ ?_⟩
    · exact ⟨dom_early hv.src ht.mem.1 fh (fun _ hb _ => (ht.ord hb).1),
        dom_early hv.dst ht.mem.1 fh (fun _ hb _ => (ht.ord hb).1)⟩
    · exact fun j hj => before_mid ht hj fm
  · have e' : t = x h ∨ t = z h := by have := hv.ne _ ht.mem.1; omega
    obtain ⟨f,hf,fh,fm,fl,fix⟩ := make_perm ht hv hrt hrd hdt.symm e'
    refine ⟨f,fun i => by rw [One.full ht hf,One.full ht hv.src],fix,help f hf fl ?_ ?_⟩
    · push Not at e
      exact ⟨dom_early hv.src ht.mem.2.1 fm (fun _ hb he => ht.mid hb
              (by intro eq; subst eq; exact e.1 he.symm)),
        dom_early hv.dst ht.mem.2.1 fm (fun _ hb he => ht.mid hb
              (by intro eq; subst eq; exact e.2 he.symm))⟩
    · exact fun j hj => (hits_pos _ _ _ _ _).mpr ⟨h,ht.mem.1,fh,ht.hm.le.trans hj⟩


lemma choose_orient (hs : Good (2*(k+1)) s) (hx : Allowed color s x) (hz : Allowed color s z)
    (hu : Move U x z) (hv : Move V x z) (hd : Disjoint U V) (he : U ∪ V = diff x z)
    (mono : ∃ l, ∀ b ∈ V, color b = l)
    (ht : Triple p V h m l)
    {a : Fin n} (ha : a ∈ U) (hea : ∀ b ∈ U, p.symm a ≤ p.symm b)
    (hth : ∀ i, i ≠ x a → i ≠ z a → ∀ j, j < p.symm m → hits p U x i j = hits p U z i j) :
    cone p color s x z U V := by
  have hne := hu.ne a ha
  obtain ⟨t,htx,htz⟩ : ∃ i : Fin 3, i ≠ x a ∧ i ≠ z a := by
    by_contra! h
    have := h 0; have := h 1; have := h 2; omega
  have hr := dom_early hu.dst ha (rfl : x a = x a) (fun b hb _ => hea _ hb)
  have hd' := dom_early hu.src ha (rfl : z a = z a) (fun b hb _ => hea _ hb)
  rcases dom_total p hu.src hu.dst t with hle|hle
  · obtain ⟨f,eq,fix,hrank⟩ := triple_rank ht hv hne htx.symm htz.symm hr hd' hle
      (fun j hh => le_of_not_gt fun hl => hh.ne (hth t htx htz j hl))
    exact build hs hx hz hu hv hd mono eq fix hrank
  · obtain ⟨f,eq,fix,hrank⟩ := triple_rank ht hv.symm hne.symm htz.symm htx.symm hd' hr hle
      (fun j hh => le_of_not_gt fun hl => hh.ne (hth t htx htz j hl).symm)
    exact cone.rev he (build hs hz hx hu.symm hv.symm hd mono eq fix hrank)

lemma short_long (hs : Good (2*(k+1)) s) (hx : Allowed color s x) (hz : Allowed color s z)
    (hu : Move U x z) (hv : Move V x z) (hd : Disjoint U V) (he : U ∪ V = diff x z)
    (mono : ∃ l, ∀ b ∈ V, color b = l) (p : Fin n ≃ Fin n)
    (h2 : U.card = 2) (h3 : V.card = 3) : cone p color s x z U V := by
  obtain ⟨h,m,l,ht⟩ := arrange p h3
  obtain ⟨a,ha,ea⟩ := move_mono hu p
  refine choose_orient hs hx hz hu hv hd he mono ht ha ea ?_
  intro i hi hi' j _
  have hn := end_two hu h2 ha i hi hi'
  rw [hit_none p j (fun b hb => (hn b hb).1),hit_none p j (fun b hb => (hn b hb).2)]

lemma long_long (hs : Good (2*(k+1)) s) (hx : Allowed color s x) (hz : Allowed color s z)
    (hu : Move U x z) (hv : Move V x z) (hd : Disjoint U V) (he : U ∪ V = diff x z)
    (mono : ∃ l, ∀ b ∈ V, color b = l)
    {a b c : Fin n} (tu : Triple p U a b c) (tv : Triple p V h m l)
    (hmed : p.symm m ≤ p.symm b) : cone p color s x z U V := by
  refine choose_orient hs hx hz hu hv hd he mono tv tu.mem.1 (fun i hi => (tu.ord hi).1) ?_
  intro i hi hi' j hj
  have hit (f : Word n) (hh : i ≠ f a) : hits p U f i j = 0 := by
    by_contra! hn
    obtain ⟨d,hd,hf,hp⟩ := (hits_pos _ _ _ _ _).mp (by omega : 0 < hits p U f i j)
    have hn : d ≠ a := fun e => hh (hf.symm.trans (congrArg f e))
    exact hj.not_ge ((hmed.trans (tu.mid hd hn)).trans hp)
  rw [hit x hi,hit z hi']

lemma box_cone (hs : Good (2*(k+1)) s) (hx : Allowed color s x) (hz : Allowed color s z)
    (hu : Move U x z) (hv : Move V x z) (hd : Disjoint U V) (he : U ∪ V = diff x z)
    (mu : ∃ l, ∀ b ∈ U, color b = l) (mv : ∃ l, ∀ b ∈ V, color b = l)
    (p : Fin n ≃ Fin n) : cone p color s x z U V := by
  have hu' : U.card = 2 ∨ U.card = 3 := by have := hu.lo; have := hu.hi; omega
  have hv' : V.card = 2 ∨ V.card = 3 := by have := hv.lo; have := hv.hi; omega
  have he' : V ∪ U = diff x z := (union_comm _ _).trans he
  rcases hu' with hu'|hu' <;> rcases hv' with hv'|hv'
  · exact two_cone hs hx hz hu hv hd mv hu' hv' p
  · exact short_long hs hx hz hu hv hd he mv p hu' hv'
  · exact (short_long hs hx hz hv hu hd.symm he' mu p hv' hu').swap
  · obtain ⟨a,b,c,tu⟩ := arrange p hu'
    obtain ⟨h,m,l,tv⟩ := arrange p hv'
    rcases le_total (p.symm m) (p.symm b) with e|e
    · exact long_long hs hx hz hu hv hd he mv tu tv e
    · exact (long_long hs hx hz hv hu hd.symm he' mu tv tu e).swap


lemma Move.change (hu : Move U x y) (hx : ∀ b ∈ U, x b = z b)
    (hy : ∀ b ∈ U, y b = w b) : Move U z w where
  ne := fun b hb => by rw [←hx b hb,←hy b hb]; exact hu.ne _ hb
  eq := fun i => by rw [← seg_eq_of_eq hx,← seg_eq_of_eq hy]; exact hu.eq _
  src := fun i => by rw [← seg_eq_of_eq hx]; exact hu.src _
  dst := fun i => by rw [← seg_eq_of_eq hy]; exact hu.dst _
  lo := hu.lo
  hi := hu.hi

lemma fill (p : Fin n ≃ Fin n) (hs : Good (2*(k+1)) s)
    (hx : Allowed color s x) (hy : Allowed color s y)
    (hz : Allowed color s z) (hw : Allowed color s w)
    (hxy : (diff x y).card ≤ 3) (hyz : (diff y z).card ≤ 3)
    (hxw : (diff x w).card ≤ 3) (hwz : (diff w z).card ≤ 3)
    (hne : x ≠ z) :
    ∃ e : Word n, is_fair_necklace_splitting color e ∧ open_necklace_cuts e ≤ 2*(k+1)+1 ∧
      Near p x e 0 ∧ Near p y e 0 ∧ Near p z e 0 ∧ Near p w e 0 := by
  by_cases mono : ∃ l, ∀ b ∈ diff x z, color b = l
  · have a := near_step p hx hy hxy
    have b := near_step p hz hy (by rwa [sym z y])
    obtain ⟨e,he,h1,h2,h3⟩ := midpoint p hx hz ⟨y,a,b⟩ mono
    exact ⟨e,he.2,Nat.le_succ_of_le (hs.2 _ he.1).1,h1,h3 y a b,h2,
      h3 w (near_step p hx hw hxw) (near_step p hz hw (by rwa [sym z w]))⟩
  · obtain ⟨u,v,_,hu,hv,h1,h2,hd,he⟩ := decompose hx hy hz hxy hyz mono hne
    have eu : ∀ b ∈ diff x y, y b = z b := by
      intro a ha; by_contra hn; exact disjoint_left.mp hd ha (memdiff.mpr hn)
    have ev : ∀ b ∈ diff y z, y b = x b := by
      intro a ha; by_contra hn; exact disjoint_left.mp hd (memdiff.mpr (Ne.symm hn)) ha
    have mu := (move hx hy hxy h1).change (z := x) (fun _ _ => rfl) eu
    have mv := (move hy hz hyz h2).change (w := z) ev (fun _ _ => rfl)
    obtain ⟨e,hf,hc,hp⟩ := box_cone hs hx hz mu mv hd he ⟨u,hu⟩ ⟨v,hv⟩ p
    refine ⟨e,hf,hc,hp x ⟨Or.inl (fun _ _ => rfl),Or.inl (fun _ _ => rfl),fun _ _ => rfl⟩,
      hp y (split_box hx hy hz hxy hyz mono hne he hu hv),hp z ?_,
      hp w (split_box hx hw hz hxw hwz mono hne he hu hv)⟩
    refine ⟨Or.inr (fun _ _ => rfl),Or.inr (fun _ _ => rfl),?_⟩
    intro i hi
    symm; simpa [he] using hi


lemma rich_turn (v : Fin n → ℝ) (x : Word n) (i : Fin 3) :
    Rich v (turn x) (i+1) ↔ Rich v x i := by
  have he (i : Fin 3) : bundle_of (turn x) (i+1) = bundle_of x i := by
    ext b
    rw [bundle_of,bundle_of,mem_filter,mem_filter]
    exact and_congr_right (fun _ => add_left_inj (1 : Fin 3))
  unfold Rich
  constructor
  · rintro ⟨j,hj⟩
    refine ⟨j-1,?_⟩
    have he' : bundle_of (turn x) j = bundle_of x (j-1) := by simpa using he (j-1)
    rwa [he,he'] at hj
  · rintro ⟨j,hj⟩
    exact ⟨j+1,by rwa [he,he]⟩

lemma rich_exists (v : Fin n → ℝ) (x : Word n) (h : ¬ is_ef1_necklace_splitting v x) :
    ∃ i, Rich v x i := by
  unfold is_ef1_necklace_splitting at h
  push Not at h
  obtain ⟨i,j,hj⟩ := h
  refine ⟨j,i,?_⟩
  push Not
  exact hj

lemma choose_rich (v : Fin n → ℝ) (b : Fin n) :
    ∃ L : Word n → Fin 3, (∀ x, L (turn x) = L x + 1) ∧
      ∀ x, ¬ is_ef1_necklace_splitting v x → Rich v x (L x) := by
  classical
  have no (x : Word n) : ∃ i, ¬ Rich v x i := by
    obtain ⟨i,_,hi⟩ := exists_min_image univ
      (fun i => ∑ b ∈ bundle_of x i, v b) univ_nonempty
    exact ⟨i,fun ⟨j,hj⟩ => hj (Or.inl (hi j (mem_univ _)))⟩
  let L := fun x => if ∃ i, Rich v x i then pick (Rich v x) else x b
  refine ⟨L,?_,?_⟩
  · intro x
    have h : (∃ i, Rich v (turn x) i) ↔ ∃ i, Rich v x i := by
      constructor
      · rintro ⟨i,hi⟩
        exact ⟨i-1,(rich_turn _ _ _).mp (by simpa using hi)⟩
      · rintro ⟨i,hi⟩
        exact ⟨i+1,(rich_turn _ _ _).mpr hi⟩
    dsimp only [L]
    by_cases hn : ∃ i, Rich v x i
    · rw [if_pos (h.mpr hn),if_pos hn]
      exact pick_rot hn (no x) (rich_turn v x)
    · rw [if_neg (mt h.mp hn),if_neg hn]; rfl
  · intro x hx
    have h := rich_exists v x hx
    dsimp only [L]
    rw [if_pos h]
    exact (pick_spec _ h (no x)).1

lemma no_rainbow (v : Fin n → ℝ) (hv : ∀ b, 0 ≤ v b) (hp : Antitone (fun j => v (p j)))
    (hs : Good (2*(k+1)) s)
    (hx : Allowed color s x) (hy : Allowed color s y)
    (hz : Allowed color s z) (hw : Allowed color s w)
    (hxy : (diff x y).card ≤ 3) (hyz : (diff y z).card ≤ 3)
    (hzw : (diff z w).card ≤ 3) (hwx : (diff w x).card ≤ 3)
    (L : Word n → Fin 3) (hr : ∀ a, ¬ is_ef1_necklace_splitting v a → Rich v a (L a))
    (lab : rainbow (L x) (L y) (L z) (L w)) :
    ∃ a : Word n, open_necklace_cuts a ≤ 2*(k+1)+1 ∧
      is_fair_necklace_splitting color a ∧ is_ef1_necklace_splitting v a := by
  by_contra! no
  have hh (a : Word n) (ha : Allowed color s a) :=
    hr _ (no a (Nat.le_succ_of_le (hs.2 _ ha.1).1) ha.2)
  obtain ⟨eq,ne1,ne2,ne3⟩ := lab
  obtain ⟨e,hf,hc,h1,h2,h3,h4⟩ := fill p hs hx hy hz hw hxy hyz
    (by rwa [sym x w]) (by rwa [sym w z]) (fun h => ne1 (congrArg L h))
  have he := hr e (no e hc hf)
  have hA := two_agree p v hv hp y z e _ _ _ 0 0 (hh _ hy) (hh _ hz) he
    (near_step p hy hz hyz) h3 h2
  have hB := two_agree p v hv hp z w e _ _ _ 0 0 (hh _ hz) (hh _ hw) he
    (near_step p hz hw hzw) h4 h3
  have hC := two_agree p v hv hp w x e _ _ _ 0 0 (hh _ hw) (hh _ hx) he
    (near_step p hw hx hwx) h1 h4
  simp only [add_zero] at hA hB hC
  grind

end
end NeckFill

open Finset in
theorem fair_ef1_necklace_three_one_extra {n k : ℕ} (color : Fin n → Fin k)
    (hdiv : ∀ c, 3 ∣ (univ.filter fun i => color i = c).card)
    (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) :
    ∃ σ : Fin n → Fin 3, open_necklace_cuts σ ≤ 2*(k+1)+1 ∧
      is_fair_necklace_splitting color σ ∧ is_ef1_necklace_splitting v σ := by
  by_cases hn : 0 < n
  · let p := Tuple.sort (fun b => -v b)
    have hp : Antitone (fun i => v (p i)) := by
      intro i j hij
      exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun b => -v b) hij)
    obtain ⟨L,hL,hR⟩ := NeckFill.choose_rich v ⟨0,hn⟩
    obtain ⟨s,hs,hs',x,y,z,w,hx,hy,hz,hw,h1,h2,h3,h4,lab⟩ :=
      necklace_three_rainbow_square color hdiv L hL
    exact NeckFill.no_rainbow (color := color) (p := p) (s := s)
      (x := x) (y := y) (z := z) (w := w) v hv hp ⟨hs,hs'⟩
      hx hy hz hw h1 h2 h3 h4 L hR lab
  · have h : n = 0 := by omega
    subst n
    exact ⟨fun _ => 0,by simp [open_necklace_cuts],by simp [is_fair_necklace_splitting,bundle_of],
      by simp [is_ef1_necklace_splitting,bundle_of]⟩
