import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSeventhFirstLayer
import AFTD.Kb.GameTheoryEconomics.MmsSeventhPricePotential
import AFTD.Kb.GameTheoryEconomics.MmsSingleDeletionOrientation
import AFTD.Kb.GameTheoryEconomics.MmsSeventhTwoFourColorRegions
import AFTD.Kb.GameTheoryEconomics.MmsSeventhTwoFailedTrials
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.MmsSeventhThreePickingBoards
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# mms_seventh_two_rank_selection

Topic: fair_division   Node: 7f1b36a97061

Provenance: helper lemma. OP-4106, IN-2882. Combines the two allocations and the sparse-board method in mms_single_deletion_orientation. See state/campaigns/subadditive_one_seventh_mms/layers.md.

For n positive and finite goods, let the players have increasing winning predicates with the empty set, singletons and pairs losing. Each player has a family of disjoint classes, some strong. The number of classes plus the number of strong classes is 2n for each player. Six losing sets never cover a class and seven never cover a strong class. Then the players have disjoint winning sets.
-/

open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
namespace MmsVII
open Finset MmsPicking
variable {α : Type} [DecidableEq α] [Fintype α] [Nonempty α]

lemma optimal (F : Finset α → Prop) (D : Finset α) (z : ¬F ∅)
    (s : ∀ x, ¬F {x}) (t : F D) : ∃ d, Tariff F D d := by
  let A := D.powerset.filter (fun S => ¬F S)
  have hA : A.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),z⟩⟩
  let v (S : Finset α) (w : stdSimplex ℝ α) := ∑ x ∈ D \ S, w.val x
  let g (w : stdSimplex ℝ α) := A.inf' hA (fun S => v S w)
  have cg : Continuous g := by
    apply Continuous.finset_inf'_apply (f := v) hA
    intro S _
    unfold v
    fun_prop
  obtain ⟨w,_,hw⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cg.continuousOn
  rw [isMaxOn_iff] at hw
  have cap : (∑ x ∈ D, w.val x) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun x _ _ => w.property.1 x)).trans
      w.property.2.le
  have lo : ∀ S ⊆ D, ¬F S → g w ≤ ∑ x ∈ D \ S, w.val x := by
    intro S h k
    exact inf'_le (fun S => v S w) (show S ∈ A from mem_filter.mpr ⟨mem_powerset.mpr h,k⟩)
  have test : ∀ r : α → ℝ, (∀ x, 0 ≤ r x) → 0 < ∑ x ∈ D, r x →
      ∃ S ⊆ D, ¬F S ∧ (∑ x ∈ D \ S, r x) ≤ g w * ∑ x ∈ D, r x := by
    intro r nr hr
    let a (x : α) := if x ∈ D then r x / (∑ y ∈ D, r y) else 0
    have sa : a ∈ stdSimplex ℝ α := by
      refine ⟨fun x => ?_,?_⟩
      · unfold a
        split
        · exact div_nonneg (nr x) hr.le
        exact le_rfl
      · unfold a
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_div, div_self hr.ne']
    let b : stdSimplex ℝ α := ⟨a,sa⟩
    obtain ⟨S,hS,e⟩ := exists_mem_eq_inf' hA (fun S => v S b)
    obtain ⟨hs,k⟩ := mem_filter.mp hS
    refine ⟨S,mem_powerset.mp hs,k,(div_le_iff₀ hr).mp ?_⟩
    calc
      _ = v S b := by
        rw [sum_div]
        apply sum_congr rfl
        intro x hx
        exact (if_pos (mem_sdiff.mp hx).1 : a x = _).symm
      _ = g b := e.symm
      _ ≤ _ := hw b (Set.mem_univ _)
  have nd : D.Nonempty := nonempty_iff_ne_empty.mpr (by rintro rfl; exact z t)
  have pos : 0 < g w := by
    have h : 0 < ∑ _x ∈ D, (1:ℝ) := sum_pos (fun _ _ => one_pos) nd
    obtain ⟨S,hS,k,u⟩ := test (fun _ => 1) (fun _ => zero_le_one) h
    have ne : (D \ S).Nonempty :=
      sdiff_nonempty.mpr (fun hs => k ((Subset.antisymm hs hS) ▸ t))
    exact pos_of_mul_pos_left ((sum_pos (fun _ _ => one_pos) ne).trans_le u) h.le
  have lt : g w < 1 := by
    have hp := pos.trans_le (lo ∅ (empty_subset _) z)
    rw [sdiff_empty] at hp
    obtain ⟨x,hx,h⟩ : ∃ x ∈ D, 0 < w.val x := by
      by_contra! no
      exact hp.not_ge (sum_nonpos no)
    have e := sum_sdiff (f := w.val) (singleton_subset_iff.mpr hx)
    rw [sum_singleton] at e
    linarith only [e,h,lo {x} (singleton_subset_iff.mpr hx) (s x),cap]
  refine ⟨g w,pos,lt,⟨w.val,w.property.1,cap,lo⟩,fun r nr => ?_⟩
  rcases (sum_nonneg (s := D) (f := r) (fun x _ => nr x)).eq_or_lt with e | e
  · exact ⟨∅,empty_subset _,z,by rw [sdiff_empty,←e,mul_zero]⟩
  exact test r nr e

omit [Fintype α] [Nonempty α] in
lemma rate_le {W : Finset α → Prop} (m : Monotone W) {D : Finset α} {q p : ℝ}
    (dq : Tariff (fun S => play S W false) D q) (dp : Tariff (fun S => play S W true) D p) :
    q ≤ p := by
  obtain ⟨w,nn,cap,h⟩ := dq.2.2.1
  obtain ⟨S,hS,k,t⟩ := dp.2.2.2 w nn
  exact le_trans (h S hS (fun u => k (tempo _ _ m u).1)) (t.trans (mul_le_of_le_one_right dp.1.le cap))

omit [DecidableEq α] [Fintype α] [Nonempty α] in
lemma clipped (C : Finset (Finset α)) (n : ℕ) (hn : 0 < n) (nc : n ≤ C.card)
    (Q P : Finset α → ℝ) (pos : ∀ D ∈ C, 0 < Q D) (ord : ∀ D ∈ C, Q D ≤ P D) :
    ∃ q p : ℝ, 0 < q ∧ q ≤ p ∧ (∑ D ∈ C, min (Q D) (2*q)) = n*q ∧
      (∑ D ∈ C, P D) = n*p := by
  obtain ⟨D,hD,minD⟩ := exists_min_image C Q (card_pos.mp (hn.trans_le nc))
  let p := (∑ E ∈ C, P E) / (n:ℝ)
  have nr : 0 < (n:ℝ) := by exact_mod_cast hn
  have e : (∑ E ∈ C, P E) = n*p := (mul_div_cancel₀ _ nr.ne').symm
  let g (x : ℝ) := (n:ℝ)*x - ∑ E ∈ C, min (Q E) (2*x)
  have cg : Continuous g := by unfold g; fun_prop
  have dp := pos D hD
  have le : (n:ℝ)*Q D ≤ ∑ E ∈ C, min (Q E) (2*Q D) := by
    calc
      _ ≤ (C.card:ℝ)*Q D := mul_le_mul_of_nonneg_right (by exact_mod_cast nc) dp.le
      _ = ∑ _E ∈ C, Q D := by simp
      _ ≤ _ := sum_le_sum (fun E hE => le_min (minD E hE) (by linarith))
  have right (x) : (∑ E ∈ C, min (Q E) (2*x)) ≤ n*p := by
    rw [←e]
    exact sum_le_sum fun E hE => (min_le_left _ _).trans (ord E hE)
  have b := le_of_mul_le_mul_left (le.trans (right _)) nr
  obtain ⟨q,⟨a,c⟩,eq⟩ := intermediate_value_Icc b cg.continuousOn
    (show (0:ℝ) ∈ Set.Icc (g (Q D)) (g p) from ⟨sub_nonpos.mpr le, sub_nonneg.mpr (right p)⟩)
  exact ⟨q,p,dp.trans_le a,c,(sub_eq_zero.mp eq).symm,e⟩

lemma build {n : ℕ} (hn : 0 < n) (W : Finset α → Prop) (C : Finset (Finset α))
    (m : Monotone W) (z : ¬W ∅) (s : ∀ x, ¬W {x}) (nc : n ≤ C.card)
    (rank : ∀ D ∈ C, ∀ f : Fin 6 → Finset α, (∀ j, ¬W (f j)) → ∃ x ∈ D, ∀ j, x ∉ f j) :
    Nonempty (Profile n W C) := by
  have wins (D) (hD : D ∈ C) : play D W false := by
    by_contra no
    obtain ⟨a,A,B,u,v,c⟩ := MmsSeventhOpenings.denial m (Classical.arbitrary α) D no
    obtain ⟨x,hx,b⟩ := rank D hD ![A,B,{a},∅,∅,∅] (by
      intro j; fin_cases j <;> first | exact u | exact v | exact s a | exact z)
    exact (c x hx).elim (fun e => b 2 (show x ∈ ({a} : Finset α) from mem_singleton.mpr e))
      (fun h => h.elim (b 0) (b 1))
  have firstNo (x : α) : ¬ play {x} W true := by
    intro yes
    obtain ⟨y,hy,p⟩ := (first (singleton_nonempty x)).mp yes
    have : y = x := mem_singleton.mp hy
    subst y
    rw [erase_singleton] at p
    exact s x ((finish (not_nonempty_empty) false).mp p)
  have ex (t : Bool) (D : Finset α) : ∃ d : ℝ, D ∈ C → Tariff (fun S => play S W t) D d := by
    by_cases h : D ∈ C
    · obtain ⟨d,b⟩ := optimal (fun S => play S W t) D
        (fun e => z ((finish not_nonempty_empty t).mp e))
        (fun x e => firstNo x (by cases t; exact (tempo _ _ m e).1; exact e))
        (by cases t; exact wins D h; exact (tempo _ _ m (wins D h)).1)
      exact ⟨d,fun _ => b⟩
    exact ⟨0,fun hd => (h hd).elim⟩
  choose rate ht using ex
  have ho (D) (h : D ∈ C) := rate_le m (ht false D h) (ht true D h)
  obtain ⟨q,p,hq,hp,hQ,hP⟩ := clipped C n hn nc (rate false) (rate true)
    (fun D h => (ht false D h).1) ho
  exact ⟨⟨rate,q,p,ht,ho,hq,hp,hQ,hP⟩⟩

end MmsVII
end

set_option maxHeartbeats 1600000
namespace MmsVII
open Finset MmsPicking
variable {α ι : Type} [DecidableEq α]

lemma sparse_of_layers (S B U : ι → Finset α)
    (dis : Pairwise fun i j => Disjoint (S i) (S j))
    (sep : Pairwise fun i j => Disjoint (B i) (B j))
    (sub : ∀ i, U i ⊆ S i ∪ B i) : sparse U := by
  intro x i j k a b c ij ik
  by_contra jk
  have s {u v} (ne : u ≠ v) : x ∈ S u → x ∉ S v :=
    fun h h' => disjoint_left.mp (dis ne) h h'
  have t {u v} (ne : u ≠ v) : x ∈ B u → x ∉ B v :=
    fun h h' => disjoint_left.mp (sep ne) h h'
  have u := mem_union.mp (sub j b)
  have v := mem_union.mp (sub k c)
  rcases mem_union.mp (sub i a) with h | h
  · exact t jk (u.resolve_left (s ij h)) (v.resolve_left (s ik h))
  exact s jk (u.resolve_right (t ij h)) (v.resolve_right (t ik h))

end MmsVII

open Finset MmsVII MmsPicking MmsDenials in
theorem mms_seventh_merge_layers {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    (W : Fin n → Finset α → Prop) (C : Fin n → Finset (Finset α))
    (d : ∀ i, MmsVII.Profile n (W i) (C i))
    (m : ∀ i, Monotone (W i)) (z : ∀ i, ¬ W i ∅)
    (S : Fin n → Finset α) (dis : Pairwise fun i j => Disjoint (S i) (S j))
    (cost : (∑ i, MmsVII.charge (W i) (C i) (d i).q (d i).p (S i)) ≤ n)
    (rescue : ∀ (R : Finset (Fin n)) (X : Finset α),
      (∀ i ∈ R, ¬ play (S i) (W i) false) →
      (∀ i ∈ R, MmsVII.LocalWin (W i) (C i) (S i) → 1/2 < (d i).p) →
      (∑ i ∈ R, MmsVII.charge (W i) (C i) (d i).q (d i).p (S i)) +
        2 * (X.card : ℝ) ≤ n →
      ∃ B : Fin n → Finset α, (Pairwise fun i j => Disjoint (B i) (B j)) ∧
        (∀ i, Disjoint (B i) X) ∧ ∀ i ∈ R, play (S i ∪ B i) (W i) false) :
    ∃ A : Fin n → Finset α, (∀ i, W i (A i)) ∧ Pairwise fun i j => Disjoint (A i) (A j) := by
  classical
  let t := fun i => MmsVII.charge (W i) (C i) (d i).q (d i).p (S i)
  let O := univ.filter fun i => ¬ play (S i) (W i) false ∧
      LocalWin (W i) (C i) (S i) ∧ (d i).p ≤ 1/2
  let R := (Oᶜ).filter fun i => ¬ play (S i) (W i) false
  have req (i) (hi : i ∈ R) : ¬ play (S i) (W i) false := (mem_filter.mp hi).2
  have high (i) (hi : i ∈ R) (h : LocalWin (W i) (C i) (S i)) : 1/2 < (d i).p :=
    lt_of_not_ge fun g => mem_compl.mp (mem_filter.mp hi).1
      (mem_filter.mpr ⟨mem_univ _,req i hi,h,g⟩)
  have osum : (∑ i ∈ O, t i) = 2 * (O.card : ℝ) := by
    calc
      _ = ∑ _ ∈ O, (2:ℝ) := by
        apply sum_congr rfl
        intro i hi
        obtain ⟨a,b,c⟩ := (mem_filter.mp hi).2
        have p := (d i).pos.trans_le (d i).le
        have h : 2 ≤ 1 / (d i).p := (le_div_iff₀ p).mpr (by linarith)
        simp only [t,MmsVII.charge,if_neg a,if_pos b,min_eq_left h]
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]
  have rsum : (∑ i ∈ R, t i) = ∑ i ∈ Oᶜ, t i := by
    unfold R
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : play (S i) (W i) false
    · simp [t,MmsVII.charge,h]
    simp [h]
  -- Give every opener the first move of its winning strategy.
  have step (i : ↥O) :
      ∃ x ∈ S i.val, play ((S i.val).erase x) (fun T => W i.val (insert x T)) false := by
    obtain ⟨D,_,h⟩ := (mem_filter.mp i.property).2.2.1
    have win := enlarge (m i.val) inter_subset_left true h
    have ne : (S i.val).Nonempty := by
      by_contra no
      exact z i.val ((finish no true).mp win)
    exact (first ne).mp win
  choose f fmem stepwin using step
  let X := univ.image f
  have count : X.card ≤ O.card := card_image_le.trans (by rw [card_univ,Fintype.card_coe])
  have budget : (∑ i ∈ R, t i) + 2 * (X.card : ℝ) ≤ n := by
    have h : (X.card : ℝ) ≤ O.card := by exact_mod_cast count
    change (∑ i, t i) ≤ n at cost
    rw [← sum_add_sum_compl O,osum,← rsum] at cost
    linarith
  obtain ⟨B,sep,avoid,help⟩ := rescue R X req high budget
  let G := fun i => if h : i ∈ O then ({f ⟨i,h⟩} : Finset α) else ∅
  let U := fun i => (S i ∪ B i) \ X
  let F := fun i (T : Finset α) => W i (G i ∪ T)
  have mm (i) : Monotone (F i) := fun _ _ h => m i (union_subset_union (Subset.refl _) h)
  have own (i) : G i ⊆ S i ∧ G i ⊆ X := by
    dsimp only [G]
    split
    · exact ⟨singleton_subset_iff.mpr (fmem _),
        singleton_subset_iff.mpr (mem_image_of_mem f (mem_univ _))⟩
    exact ⟨empty_subset _,empty_subset _⟩
  have out (i) (x) (hx : x ∈ S i) (hx' : x ∈ X) : x ∈ G i := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx'
    have eq : j.val = i := by
      by_contra ne
      exact disjoint_left.mp (dis ne) (fmem j) hx
    subst i
    simp [G,j.property]
  have ok (i) : play (U i) (F i) false := by
    by_cases o : i ∈ O
    · let j : ↥O := ⟨i,o⟩
      have g : G i = {f j} := dif_pos o
      have sub : (S i).erase (f j) ⊆ U i := by
        intro x hx
        obtain ⟨ne,s⟩ := mem_erase.mp hx
        exact mem_sdiff.mpr ⟨mem_union_left _ s,fun h =>
          ne (mem_singleton.mp (g ▸ out i x s h : x ∈ ({f j} : Finset α)))⟩
      apply enlarge (mm i) sub false
      simpa only [F,g,singleton_union] using stepwin j
    have g : G i = ∅ := dif_neg o
    have sub : S i ∪ B i ⊆ U i := by
      intro x hx
      refine mem_sdiff.mpr ⟨hx,?_⟩
      intro h
      rcases mem_union.mp hx with a | b
      · exact notMem_empty x (g ▸ out i x a h)
      exact disjoint_left.mp (avoid i) b h
    have good : play (S i ∪ B i) (W i) false := by
      by_cases h : play (S i) (W i) false
      · exact enlarge (m i) subset_union_left false h
      exact help i (mem_filter.mpr ⟨mem_compl.mpr o,h⟩)
    apply enlarge (mm i) sub false
    simpa only [F,g,empty_union] using good
  obtain ⟨A,hA,pw⟩ := allocate univ U F (fun _ => subset_univ _) mm
    (sparse_of_layers S B U dis sep (fun _ => sdiff_subset))
    (fun i h => (h (ok i)).elim)
  refine ⟨fun i => G i ∪ A i,fun i => (hA i).2,?_⟩
  have back (i j) : Disjoint (A i) (G j) := disjoint_left.mpr fun _ a b =>
    (mem_sdiff.mp ((hA i).1 a)).2 ((own j).2 b)
  intro i j ne
  exact disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨(dis ne).mono (own i).1 (own j).1,(back j i).symm⟩,
      disjoint_union_right.mpr ⟨back i j,pw ne⟩⟩

open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
namespace MmsVII
open Finset MmsPicking MmsDenials
variable {α : Type} [DecidableEq α] [Nonempty α] {n : ℕ}
  {W : Finset α → Prop} {C : Finset (Finset α)}

lemma avoid (X : Finset α) (dis : Set.PairwiseDisjoint (C : Set (Finset α)) id)
    (u r : Finset α → ℝ) (k : ℝ) (nk : 0 ≤ k)
    (cap : ∀ D ∈ C, u D ≤ k) (le : ∀ D ∈ C, u D ≤ r D) :
    (∑ D ∈ C, u D) ≤ (∑ D ∈ C.filter (fun D => Disjoint D X), r D) + k * (X.card : ℝ) := by
  let H := C.filter (fun D => ¬Disjoint D X)
  have meet (D) (h : D ∈ H) : ∃ x, x ∈ D ∧ x ∈ X :=
    not_disjoint_iff.mp (mem_filter.mp h).2
  choose! f hf using meet
  have card : H.card ≤ X.card := by
    apply card_le_card_of_injOn f (fun D h => (hf D h).2)
    intro D hD E hE e
    by_contra ne
    have de : Disjoint D E := dis (mem_filter.mp hD).1 (mem_filter.mp hE).1 ne
    exact disjoint_left.mp de (hf D hD).1 (e.symm ▸ (hf E hE).1)
  rw [←sum_filter_add_sum_filter_not C (fun D => Disjoint D X) u]
  apply add_le_add (sum_le_sum fun D h => le D (mem_filter.mp h).1)
  calc
    _ ≤ ∑ _D ∈ H, k := sum_le_sum fun D h => cap D (mem_filter.mp h).1
    _ = k * H.card := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast card) nk

lemma menu (d : Profile n W C) (m : Monotone W) (dis : Set.PairwiseDisjoint (C : Set (Finset α)) id)
    (S X : Finset α) (bad : ¬ play S W false) (high : LocalWin W C S → 1/2 < d.p) :
    0 < charge W C d.q d.p S ∧
    ∃ (G : Finset (Finset α)) (t : Bool), G ⊆ C ∧ (∀ D ∈ G, Disjoint D X) ∧
      (∀ D ∈ G, ∀ A ⊆ D, play A W t → play (S ∪ A) W false) ∧
      (n:ℝ) - 2*X.card < charge W C d.q d.p S * ((∑ D ∈ G, d.rate t D) + 1) := by
  have hq := d.pos
  have hp := hq.trans_le d.le
  by_cases lw : LocalWin W C S
  · have p2 := high lw
    have e : charge W C d.q d.p S = 1/d.p := by
      rw [charge,if_neg bad,if_pos lw,min_eq_right ((div_le_iff₀ hp).mpr (by linarith only [p2]))]
    rw [e]
    obtain ⟨E,hE,win⟩ := lw
    let G := (C.erase E).filter (fun D => Disjoint D X)
    refine ⟨by positivity,G,true,fun D h => (mem_erase.mp (mem_filter.mp h).1).2,
      fun D h => (mem_filter.mp h).2,?_,?_⟩
    · intro D h A sub pr
      obtain ⟨ne,hD⟩ := mem_erase.mp (mem_filter.mp h).1
      apply MmsFourthColors.merge (D := E) (E := D) m (dis hE hD ne.symm)
      · exact enlarge m (inter_subset_inter subset_union_left (Subset.refl _)) true win
      exact enlarge m (subset_inter subset_union_right sub) true pr
    have de : Set.PairwiseDisjoint (C.erase E : Set (Finset α)) id :=
      fun _ a _ b h => dis (mem_erase.mp a).2 (mem_erase.mp b).2 h
    have est := avoid X de (d.rate true) (d.rate true) 1 zero_le_one
      (fun D h => (d.tariff true D (mem_erase.mp h).2).2.1.le) (fun _ _ => le_rfl)
    have eq := sum_erase_add _ (d.rate true) hE
    rw [d.psum] at eq
    have small := (d.tariff true E hE).2.1
    rw [one_div,inv_mul_eq_div]
    apply (lt_div_iff₀ hp).mpr
    unfold G
    nlinarith only [est,eq,small,mul_le_mul_of_nonneg_right p2.le (Nat.cast_nonneg (α := ℝ) X.card)]
  rw [charge,if_neg bad,if_neg lw]
  refine ⟨by positivity,C.filter (fun D => Disjoint D X),false,filter_subset _ _,
    fun D h => (mem_filter.mp h).2,fun _ _ _ _ w => enlarge m subset_union_right false w,?_⟩
  have est := avoid X dis (fun D => min (d.rate false D) (2*d.q)) (d.rate false) (2*d.q)
    (by positivity) (fun _ _ => min_le_right _ _) (fun _ _ => min_le_left _ _)
  rw [d.qsum] at est
  rw [one_div,inv_mul_eq_div]
  apply (lt_div_iff₀ hq).mpr
  linarith only [est]

lemma rescue [Fintype α] (V : Fin n → Finset α → Prop)
    (K : Fin n → Finset (Finset α)) (d : ∀ i, Profile n (V i) (K i))
    (m : ∀ i, Monotone (V i)) (dis : ∀ i, Set.PairwiseDisjoint (K i : Set (Finset α)) id)
    (S : Fin n → Finset α) (R : Finset (Fin n)) (X : Finset α)
    (bad : ∀ i ∈ R, ¬play (S i) (V i) false)
    (high : ∀ i ∈ R, LocalWin (V i) (K i) (S i) → 1/2 < (d i).p)
    (cost : (∑ i ∈ R, charge (V i) (K i) (d i).q (d i).p (S i)) + 2 * (X.card : ℝ) ≤ n) :
    ∃ B : Fin n → Finset α, (Pairwise fun i j => Disjoint (B i) (B j)) ∧
      (∀ i, Disjoint (B i) X) ∧ ∀ i ∈ R, play (S i ∪ B i) (V i) false := by
  let a (i : Fin n) := charge (V i) (K i) (d i).q (d i).p (S i)
  have menus (i : R) := menu (d i) (m i) (dis i) (S i) X (bad i i.property) (high i i.property)
  choose G t valid using (fun i : R => (menus i).2)
  let delta (i : R) := (d i).rate (t i)
  have weights (i : R) (D) (h : D ∈ G i) :=
    ((d i).tariff (t i) D ((valid i).1 h)).2.2.1
  choose! w hw using weights
  have sep (i : R) : Set.PairwiseDisjoint (G i : Set (Finset α)) id :=
    fun _ h _ k ne => dis i ((valid i).1 h) ((valid i).1 k) ne
  have enough (i : R) : (∑ j : R, a j) < a i * ((∑ D ∈ G i, delta i D) + 1) := by
    rw [univ_eq_attach, sum_attach R a]
    exact lt_of_le_of_lt (le_sub_iff_add_le.mpr cost) (valid i).2.2.2
  obtain ⟨A,ad,pr⟩ := mms_seventh_price_potential G (fun i : R => a i) delta w sep
    (fun i => (menus i).1) (fun i D h => (hw i D h).1)
    (fun i D h => (hw i D h).2.1) enough
  let B (i : Fin n) := if h : i ∈ R then A ⟨i,h⟩ else ∅
  refine ⟨B,?_,?_,?_⟩
  · intro i j ne
    unfold B
    split_ifs with hi hj
    · exact ad (fun h => ne (congrArg Subtype.val h))
    · exact disjoint_empty_right _
    · exact disjoint_empty_left _
    · exact disjoint_empty_left _
  · intro i
    unfold B
    split_ifs with hi
    · let j : R := ⟨i,hi⟩
      obtain ⟨D,hD,sub,_⟩ := pr j
      exact Disjoint.mono_left sub ((valid j).2.1 D hD)
    exact disjoint_empty_left _
  intro i hi
  let j : R := ⟨i,hi⟩
  obtain ⟨D,hD,sub,r⟩ := pr j
  rw [show B i = A j from dif_pos hi]
  apply (valid j).2.2.1 D hD _ sub
  exact Classical.byContradiction (fun no => r.not_ge ((hw j D hD).2.2 _ sub no))

end MmsVII
end

open Finset MmsVII MmsPicking
set_option maxHeartbeats 1800000

theorem mms_seventh_two_rank_selection :
    ∀ {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}, 0 < n →
      ∀ (W : Fin n → Finset α → Prop) (C strong : Fin n → Finset (Finset α)),
      (∀ i, Monotone (W i)) →
      (∀ i, ¬ W i ∅) →
      (∀ i x y, ¬ W i {x,y}) →
      (∀ i, strong i ⊆ C i) →
      (∀ i, (strong i).card + (C i).card = 2*n) →
      (∀ i, Set.PairwiseDisjoint (↑(C i) : Set (Finset α)) id) →
      (∀ i D, D ∈ C i → ∀ f : Fin 6 → Finset α,
        (∀ j, ¬ W i (f j)) → ∃ z ∈ D, ∀ j, z ∉ f j) →
      (∀ i D, D ∈ strong i → ∀ f : Fin 7 → Finset α,
        (∀ j, ¬ W i (f j)) → ∃ z ∈ D, ∀ j, z ∉ f j) →
      ∃ S : Fin n → Finset α, (∀ i, W i (S i)) ∧ Pairwise fun i j => Disjoint (S i) (S j) := by
  classical
  intro α _ _ n hn W C large m z sm ss count dis weakRank strongRank
  have sizes (i) : n ≤ (C i).card := by
    have h := card_le_card (ss i)
    have := count i
    omega
  let i₀ : Fin n := ⟨0,hn⟩
  obtain ⟨E,hE⟩ := card_pos.mp (hn.trans_le (sizes i₀))
  obtain ⟨x,_⟩ := weakRank i₀ E hE (fun _ => ∅) (fun _ => z i₀)
  let : Nonempty α := ⟨x⟩
  have small (i) (a) : ¬ W i {a} := by simpa using sm i a a
  let d (i) := Classical.choice (MmsVII.build hn (W i) (C i) (m i) (z i) (small i)
    (sizes i) (weakRank i))
  obtain ⟨S,sep,cost⟩ := mms_seventh_first_layer hn W C large m sm ss count dis weakRank strongRank d
  exact mms_seventh_merge_layers W C d m z S sep cost (rescue W C d m dis S)
