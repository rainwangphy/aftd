import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# subadditive_half_mms_common_prices

Topic: fair_division   Node: 12a8056bbe25

Provenance: original. Related work: OP-4106, session 5 of subadditive_half_mms. Sufficient condition by common good prices with one unrestricted class per agent. Related greedy schedules in experiments 76285 and 76286. See state/campaigns/subadditive_half_mms/session5.md. Compare arXiv:2612.31277 §4, arXiv:2502.05141 on half-MMS and arXiv:2612.35816 on separate price bounds.

Let n and m be natural numbers with n positive. Give each of n agents a real-valued monotone subadditive valuation on subsets of m goods, normalized to zero on the empty set. For each agent i let C i j, indexed by j in Fin n, be n pairwise disjoint subsets each worth at least that agent’s n-way maximin share. They need not cover the goods. Let p assign strictly positive real prices to the goods, common to all agents. Each agent i designates one exceptional index e i in Fin n. Within any single nonexceptional class C i j, every inclusion-minimal subset worth at least half the agent’s n-way maximin share has the same total price as every other such subset of this class. Prices of minimal subsets can vary between classes. Then there exists a complete allocation in which every agent receives at least half of their n-way maximin share.
-/

set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

namespace MmsPrices
open Finset Classical
noncomputable section

variable {m n : ℕ}
abbrev Pool (m : ℕ) := Finset (Fin m)

def cost (p : Fin m → ℝ) (S : Pool m) := ∑ x ∈ S, p x

structure System (n m : ℕ) where
  p : Fin m → ℝ
  pos : ∀ x, 0 < p x
  V : Fin n → Pool m → Prop
  C : Fin n → Fin n → Pool m
  sep : ∀ i, Pairwise fun j l => Disjoint (C i j) (C i l)
  e : Fin n → Fin n
  last : ∀ i, V i (C i (e i))
  c : Fin n → Fin n → ℝ
  cp : ∀ i j, j ≠ e i → 0 < c i j
  rule : ∀ i j, j ≠ e i → ∀ S, c i j ≤ cost p (C i j ∩ S) ∨
    ∃ T, V i T ∧ Disjoint T S ∧ cost p T ≤ c i j

variable (F : System n m)

def regular (i : Fin n) := (univ : Finset (Fin n)).erase (F.e i)
def budget (R : Finset (Fin n)) (S : Pool m) :=
  ∀ i ∈ R, ∀ A ⊆ regular F i, A.card + R.card = n → cost F.p S ≤ ∑ j ∈ A, F.c i j

lemma bound {i : Fin n} {S : Pool m} {A : Finset (Fin n)}
    (hits : ∀ j ∈ A, F.c i j ≤ cost F.p (F.C i j ∩ S)) :
    (∑ j ∈ A, F.c i j) ≤ cost F.p S ∧
    (cost F.p S ≤ ∑ j ∈ A, F.c i j → S ⊆ A.biUnion fun j => F.C i j ∩ S) := by
  let U := A.biUnion fun j => F.C i j ∩ S
  have sub : U ⊆ S := by
    intro x hx
    obtain ⟨j,_,h⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp h).2
  have lo : (∑ j ∈ A, F.c i j) ≤ ∑ x ∈ U, F.p x := by
    unfold U
    rw [sum_biUnion (by
      intro j _ l _ d
      exact (F.sep i d).mono inter_subset_left inter_subset_left)]
    exact sum_le_sum hits
  refine ⟨lo.trans (sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => (F.pos x).le)), ?_⟩
  intro a x hx
  by_contra h
  exact (sum_lt_sum_of_subset (f:=F.p) sub hx h (F.pos x)
    (fun y _ _ => (F.pos y).le)).not_ge (a.trans lo)

lemma alive {R : Finset (Fin n)} {S : Pool m} (b : budget F R S)
    {i : Fin n} (hi : i ∈ R) : ∃ T, F.V i T ∧ Disjoint T S := by
  have h := card_pos.mpr (show R.Nonempty from ⟨i,hi⟩)
  have k := card_le_univ R
  rw [Fintype.card_fin] at k
  obtain ⟨A,sub,sz⟩ := exists_subset_card_eq (s:=regular F i) (n:=n-R.card) (by
    rw [regular,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega)
  by_contra! bad
  have hits : ∀ j ∈ A, F.c i j ≤ cost F.p (F.C i j ∩ S) := by
    intro j hj
    rcases F.rule i j (mem_erase.mp (sub hj)).1 S with u|⟨T,hT,dT,_⟩
    · exact u
    exact False.elim (bad T hT dT)
  have t := (bound F hits).2 (b i hi A sub (by omega))
  apply bad _ (F.last i)
  apply disjoint_left.mpr
  intro x hx xs
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp (t xs)
  exact disjoint_left.mp (F.sep i (mem_erase.mp (sub hj)).1) (mem_inter.mp h).1 hx

lemma step {R : Finset (Fin n)} {S T : Pool m} {r : Fin n}
    (b : budget F R S) (hr : r ∈ R) (dis : Disjoint T S)
    (cheap : ∀ i ∈ R, ∀ U, F.V i U → Disjoint U S → cost F.p T ≤ cost F.p U) :
    budget F (R.erase r) (T ∪ S) := by
  intro i hi A sub sz
  have ih := (mem_erase.mp hi).2
  rw [card_erase_of_mem hr] at sz
  have k := card_le_univ R
  rw [Fintype.card_fin] at k
  have h := card_pos.mpr (show R.Nonempty from ⟨r,hr⟩)
  have ne : A.Nonempty := card_pos.mp (by omega)
  have cut (j) (hj : j ∈ A) : F.c i j + cost F.p S ≤ ∑ l ∈ A, F.c i l := by
    rw [← add_sum_erase A (F.c i) hj]
    apply add_le_add_right
    exact b i ih _ (Subset.trans (erase_subset _ _) sub) (by rw [card_erase_of_mem hj]; omega)
  obtain ⟨j,hj,sm⟩ : ∃ j ∈ A, cost F.p T ≤ F.c i j := by
    by_contra! bad
    have hits : ∀ j ∈ A, F.c i j ≤ cost F.p (F.C i j ∩ S) := by
      intro j hj
      rcases F.rule i j (mem_erase.mp (sub hj)).1 S with u|⟨U,w,d,c⟩
      · exact u
      exact False.elim ((bad _ hj).not_ge ((cheap i ih U w d).trans c))
    obtain ⟨j,hj⟩ := ne
    have u := (bound F hits).1
    have v := cut j hj
    have w := F.cp i j (mem_erase.mp (sub hj)).1
    linarith
  have eq : cost F.p (T ∪ S) = cost F.p T + cost F.p S := sum_union dis
  rw [eq]
  exact (add_le_add_left sm _).trans (cut j hj)

lemma build (hn : 0 < n) (p : Fin m → ℝ) (V : Fin n → Pool m → Prop)
    (B : Finset (Fin n) → Pool m → Prop)
    (pick : ∀ R S, B R S → R.Nonempty → ∃ i ∈ R, ∃ T, V i T ∧ Disjoint T S)
    (next : ∀ R S, B R S → ∀ r ∈ R, ∀ T, V r T → Disjoint T S →
      (∀ i ∈ R, ∀ U, V i U → Disjoint U S → cost p T ≤ cost p U) →
      B (R.erase r) (T ∪ S))
    (d : ℕ) (R : Finset (Fin n)) (S : Pool m)
    (sz : R.card = d) (b : B R S) :
    ∃ σ : Fin m → Fin n, ∀ i ∈ R, ∃ T, V i T ∧ Disjoint T S ∧ T ⊆ bundle_of σ i := by
  induction d generalizing R S with
  | zero =>
    rw [card_eq_zero.mp sz]
    exact ⟨fun _ => ⟨0,hn⟩,fun i hi => False.elim (notMem_empty _ hi)⟩
  | succ d ih =>
    have hnR := card_pos.mp (show 0 < R.card by omega)
    obtain ⟨i,hi,U,u,v⟩ := pick R S b hnR
    let candidates := (univ : Finset (Fin n × Pool m)).filter fun a =>
      a.1 ∈ R ∧ V a.1 a.2 ∧ Disjoint a.2 S
    have non : candidates.Nonempty := ⟨(i,U),mem_filter.mpr ⟨mem_univ _,hi,u,v⟩⟩
    obtain ⟨⟨r,T⟩,mem,mn⟩ := candidates.exists_min_image (fun a => cost p a.2) non
    obtain ⟨hr,w,dis⟩ := (mem_filter.mp mem).2
    change r ∈ R at hr
    have bb := next R S b r hr T w dis (fun j hj V a c =>
      mn (j,V) (mem_filter.mpr ⟨mem_univ _,hj,a,c⟩))
    obtain ⟨σ,hσ⟩ := ih _ _ (by rw [card_erase_of_mem hr]; omega) bb
    refine ⟨fun x => if x ∈ T then r else σ x, fun j hj => ?_⟩
    by_cases e : j = r
    · subst j
      exact ⟨T,w,dis,fun x hx => mem_filter.mpr ⟨mem_univ _,if_pos hx⟩⟩
    obtain ⟨A,a,dd,ss⟩ := hσ j (mem_erase.mpr ⟨e,hj⟩)
    refine ⟨A,a,dd.mono_right subset_union_right,fun x hx => mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    have off : x ∉ T := fun t => disjoint_left.mp dd hx (mem_union_left _ t)
    exact (if_neg off).trans (mem_filter.mp (ss hx)).2

lemma full (hn : 0 < n) :
    ∃ σ : Fin m → Fin n, ∀ i, ∃ T, F.V i T ∧ T ⊆ bundle_of σ i := by
  obtain ⟨σ,s⟩ := build hn F.p F.V (budget F)
    (fun _ _ b h => by obtain ⟨i,hi⟩ := h; exact ⟨i,hi,alive F b hi⟩) (fun _ _ b _ hr _ _ d c => step F b hr d c)
    n univ ∅ (by simp) (by
    intro _ _ A _ h
    simp only [card_univ,Fintype.card_fin] at h
    rw [card_eq_zero.mp (show A.card = 0 by omega)]
    simp [cost])
  exact ⟨σ,fun i => by obtain ⟨T,h,_,s'⟩ := s i (mem_univ _); exact ⟨T,h,s'⟩⟩

def MinWin (V : Pool m → Prop) (S : Pool m) : Prop :=
  V S ∧ ∀ T ⊂ S, ¬ V T

lemma shrink (V : Pool m → Prop) {S : Pool m} (v : V S) :
    ∃ T ⊆ S, MinWin V T := by
  let L := S.powerset.filter V
  obtain ⟨T,h,lo⟩ := L.exists_min_image Finset.card
    (show L.Nonempty from ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,v⟩⟩)
  obtain ⟨a,b⟩ := mem_filter.mp h
  have t := mem_powerset.mp a
  exact ⟨T,t,b,fun U hu vu => (card_lt_card hu).not_ge
    (lo U (mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans hu.1 t),vu⟩))⟩

lemma ticket (p : Fin m → ℝ) (pos : ∀ x, 0 < p x) (V : Pool m → Prop) (C : Pool m)
    (cut : ∀ S, V (C ∩ S) ∨ V (C \ S))
    (same : ∀ X ⊆ C, MinWin V X → ∀ Y ⊆ C, MinWin V Y → cost p X = cost p Y) :
    ∃ a : ℝ, 0 < a ∧ ∀ S, a ≤ cost p (C ∩ S) ∨
        ∃ T, V T ∧ Disjoint T S ∧ cost p T ≤ a := by
  by_cases z : V ∅
  · exact ⟨1,one_pos,fun S => .inr ⟨∅,z,by simp,by simp [cost]⟩⟩
  have whole : V C := by simpa [z] using cut ∅
  obtain ⟨X,sx,hx⟩ := shrink V whole
  have nx : X.Nonempty := nonempty_iff_ne_empty.mpr (by rintro rfl; exact z hx.1)
  refine ⟨cost p X,sum_pos (fun x _ => pos x) nx,fun S => ?_⟩
  rcases cut S with v|v
  · obtain ⟨Y,sy,hy⟩ := shrink V v
    left
    rw [same X sx hx Y (Subset.trans sy inter_subset_left) hy]
    exact sum_le_sum_of_subset_of_nonneg sy (fun x _ _ => (pos x).le)
  obtain ⟨Y,sy,hy⟩ := shrink V v
  exact .inr ⟨Y,hy.1,disjoint_left.mpr (fun _ h => (mem_sdiff.mp (sy h)).2),
    (same Y (Subset.trans sy sdiff_subset) hy X sx hx).le⟩

end
end MmsPrices

theorem subadditive_half_mms_common_prices (n m : ℕ) (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (C : Fin n → Fin n → Finset (Fin m))
    (sep : ∀ i, Pairwise fun j l => Disjoint (C i j) (C i l))
    (bench : ∀ i j, maximin_share (v i) n ≤ v i (C i j))
    (p : Fin m → ℝ) (pos : ∀ x, 0 < p x) (e : Fin n → Fin n)
    (same : ∀ i j, j ≠ e i →
      ∀ X ⊆ C i j, (1 / 2 : ℝ) * maximin_share (v i) n ≤ v i X →
        (∀ Z ⊂ X, v i Z < (1 / 2 : ℝ) * maximin_share (v i) n) →
      ∀ Y ⊆ C i j, (1 / 2 : ℝ) * maximin_share (v i) n ≤ v i Y →
        (∀ Z ⊂ Y, v i Z < (1 / 2 : ℝ) * maximin_share (v i) n) →
        (∑ x ∈ X, p x) = ∑ x ∈ Y, p x) :
    ∃ σ : Fin m → Fin n, ∀ i, (1 / 2 : ℝ) * maximin_share (v i) n ≤ v i (bundle_of σ i) := by
  classical
  open MmsPrices Finset in
  let V (i : Fin n) (S : Pool m) := (1 / 2 : ℝ) * maximin_share (v i) n ≤ v i S
  have cut (i j) (S : Pool m) : V i (C i j ∩ S) ∨ V i (C i j \ S) := by
    have eq : C i j ∩ S ∪ (C i j \ S) = C i j := by
      ext x
      simp only [mem_union,mem_inter,mem_sdiff]
      tauto
    have b := (hv i).2.2 (C i j ∩ S) (C i j \ S)
    rw [eq] at b
    dsimp [V]
    by_contra! h
    linarith [bench i j]
  have last (i) : V i (C i (e i)) := by
    have a := (hv i).2.1.2 ∅ (C i (e i)) (empty_subset _)
    rw [(hv i).1] at a
    dsimp [V]
    linarith [bench i (e i)]
  have get (i j : Fin n) :
      ∃ a : ℝ, (j ≠ e i → 0 < a) ∧ ∀ _ : j ≠ e i, ∀ S,
        a ≤ cost p (C i j ∩ S) ∨ ∃ T, V i T ∧ Disjoint T S ∧ cost p T ≤ a := by
    by_cases eq : j = e i
    · exact ⟨0,fun h => (h eq).elim,fun h => (h eq).elim⟩
    obtain ⟨a,h,g⟩ := ticket p pos (V i) (C i j) (cut i j) (by
      intro X sx hx Y sy hy
      exact same i j eq X sx hx.1 (fun Z h => lt_of_not_ge (hx.2 Z h))
        Y sy hy.1 (fun Z h => lt_of_not_ge (hy.2 Z h)))
    exact ⟨a,fun _ => h,fun _ => g⟩
  choose c cp rule using get
  let F : MmsPrices.System n m := ⟨p,pos,V,C,sep,e,last,c,cp,rule⟩
  obtain ⟨σ,hσ⟩ := full F hn
  refine ⟨σ,fun i => ?_⟩
  obtain ⟨T,t,s⟩ := hσ i
  exact le_trans (show (1 / 2 : ℝ) * maximin_share (v i) n ≤ v i T from t) ((hv i).2.1.2 _ _ s)
