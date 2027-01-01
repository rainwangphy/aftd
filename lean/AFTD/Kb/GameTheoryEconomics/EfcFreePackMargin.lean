import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MonotoneShortSlotsEfcSubsidies
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.AllocationIsEfc
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.CommonRankBelowTopEfxEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.EfcOfTrimmedCopyMenu
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# efc_free_pack_margin

Topic: fair_division   Node: f928f49be353

Provenance: original. Related work: OP-4563, IN-3550, related to arXiv:2610.14994. Alternating-path criterion for the first t goods beyond cn. Experiments 94177, 94192, 94193 and 94207. Compare monotone_short_slots_efc_subsidies and the one-copy criterion.

Let D be a nonempty set of at most c out of n agents, and let m equal nc plus the size of D. The valuations on m goods are monotone and nonnegative. Let δ be real. For each agent in D, the difference in values of any two sets of size c is at most δ. For every other agent, every set of size c is worth at least δ more than each of its singleton subsets. There exists a complete allocation A that is EFc and envy-freeable. Moreover, for every permutation reassigning the slots of A and all agents i and j, replace the slot going to i with a copy of the original slot of j. One can delete at most c goods from the copy so that the sum of values in this modified assignment is at most the original sum of values in A.
-/

set_option maxHeartbeats 1500000
namespace FreePack
open Finset

def Valid {n m : ℕ} (H : Finset (Fin n)) (P : Finset (Fin m)) (c : ℕ)
    (B : Fin n → Finset (Fin m)) : Prop :=
  (∀ i ∈ H, B i ⊆ P ∧ (B i).card = c) ∧
  ∀ i ∈ H, ∀ j ∈ H, i ≠ j → Disjoint (B i) (B j)

set_option maxHeartbeats 1500000 in
lemma assemble {n m c : ℕ} (D : Finset (Fin n)) (hd : D.Nonempty)
    (hc : D.card ≤ c) (hm : m = n*c+D.card)
    (v : Fin n → Finset (Fin m) → ℝ) (hv : ∀ i, is_monotone_valuation (v i)) :
    ∃ (A : Fin m → Fin n) (P : Finset (Fin m)), let B := allocation_bundle A;
      Valid Dᶜ P c B ∧ (∀ i, (B i).card = if i ∈ D then c+1 else c) ∧
      (∀ W, Valid Dᶜ P c W → (∑ i ∈ Dᶜ, v i (W i)) ≤ ∑ i ∈ Dᶜ, v i (B i)) ∧
      (∀ j ∈ D, ∀ i ∈ D, ∀ k, ∃ g ∈ B j, v i {g} ≤ v i (B k)) ∧
      ∀ j ∈ D, ∃ Y ⊆ P, Y.card = c ∧ (∀ l ∈ Dᶜ, Disjoint Y (B l)) ∧
        (Y ∩ B j).Nonempty := by
  classical
  let H := Dᶜ
  have hp : 0 < D.card := card_pos.mpr hd
  have cp : 0 < c := hp.trans_le hc
  have hn : H.card + D.card = n := by
    have h := card_le_univ D
    rw [Fintype.card_fin] at h
    unfold H
    rw [card_compl,Fintype.card_fin,Nat.sub_add_cancel h]
  have total : H.card*c + D.card*(c+1) = m := by
    rw [mul_add,mul_one,← add_assoc,← add_mul,hn,hm]
  have spare : D.card*D.card + c ≤ D.card*(c+1) := by
    have h := Nat.mul_le_mul_left (c-D.card) (show 1 ≤ D.card from hp)
    rw [mul_one] at h
    have e := Nat.sub_add_cancel hc
    nlinarith only [h, e, congrArg (fun a => a * D.card) e]
  -- Reserve a different cheap singleton for each ordered pair in D.
  obtain ⟨Q,M,qsize,qd,cheap,rest⟩ := Guard.localReserve D (univ : Finset (Fin m)) hp
    (by rw [card_univ,Fintype.card_fin]; omega) (fun i g => -v i {g})
  let P := (D.biUnion Q)ᶜ
  have qp (i) (hi : i ∈ D) (g) (hg : g ∈ Q i) : g ∉ P :=
    fun h => mem_compl.mp h (mem_biUnion.mpr ⟨i,hi,hg⟩)
  have pc : H.card*c + c ≤ P.card := by
    have bound : (D.biUnion Q).card ≤ D.card*D.card := by
      refine card_biUnion_le.trans_eq ?_
      calc
        _ = ∑ _i ∈ D, D.card := sum_congr rfl (fun i hi => (qsize i hi).2)
        _ = D.card*D.card := by rw [sum_const,smul_eq_mul]
    have countP : P.card = m - (D.biUnion Q).card := by
      unfold P
      rw [card_compl,Fintype.card_fin]
    omega
  -- Optimize the small slots over all disjoint packs in the remaining pool.
  obtain ⟨W₀,_,init,apart,_,_⟩ := Guard.localReserve H P cp (by omega) (fun _ _ => 0)
  let F := univ.filter (Valid H P c)
  have start : W₀ ∈ F := mem_filter.mpr ⟨mem_univ _,init,apart⟩
  obtain ⟨W,mem,best⟩ := exists_max_image F (fun Z => ∑ i ∈ H, v i (Z i)) ⟨W₀,start⟩
  have ok : Valid H P c W := (mem_filter.mp mem).2
  let E := H.biUnion W
  have used : E.card = H.card*c := by
    unfold E
    rw [card_biUnion (fun i hi j hj ne => ok.2 i hi j hj ne)]
    calc
      _ = ∑ _i ∈ H, c := sum_congr rfl (fun i hi => (ok.1 i hi).2)
      _ = H.card*c := by rw [sum_const,smul_eq_mul]
  have ep : E ⊆ P := by
    intro g hg
    obtain ⟨i,hi,hg⟩ := mem_biUnion.mp hg
    exact (ok.1 i hi).1 hg
  -- The same free c-set can meet every large slot.
  obtain ⟨Y,ys,yc⟩ := exists_subset_card_eq
    (show c ≤ (P \ E).card by rw [card_sdiff_of_subset ep]; omega)
  obtain ⟨L,ls,lc⟩ := exists_subset_card_eq (show D.card ≤ Y.card by omega)
  have ql (i) (hi : i ∈ D) : Disjoint (Q i) L :=
    disjoint_left.mpr fun g hg h => qp i hi g hg (mem_sdiff.mp (ys (ls h))).1
  obtain ⟨Z,zb,zd,zl,zq⟩ := Guard.markers D D Q L lc (fun i hi => (qsize i hi).2) qd ql
  have room : (Eᶜ).card = D.card*(c+1) := by
    rw [card_compl,Fintype.card_fin,used]
    omega
  have bound (j) (hj : j ∈ D) : Z j ⊆ Eᶜ ∧ (Z j).card ≤ c+1 := by
    refine ⟨?_,by rw [(zb j hj).2]; omega⟩
    intro g hg
    apply mem_compl.mpr
    rcases mem_union.mp ((zb j hj).1 hg) with h | h
    · exact (mem_sdiff.mp (ys (ls h))).2
    exact fun he => mem_compl.mp (ep he) h
  obtain ⟨T,tb,keep,td,fill⟩ := Guard.fillExtend D Eᶜ Z (c:=c+1) room.le bound zd
  have ts (j) (hj : j ∈ D) : (T j).card = c+1 := by
    apply le_antisymm (tb j hj).2
    by_contra! small
    have less : (∑ i ∈ D, (T i).card) < ∑ _i ∈ D, (c+1) :=
      sum_lt_sum (fun i hi => (tb i hi).2) ⟨j,hj,small⟩
    have cov : Eᶜ ⊆ D.biUnion T := fun g h => mem_biUnion.mpr (fill g h)
    have le := (card_le_card cov).trans card_biUnion_le
    rw [sum_const,smul_eq_mul,← room] at less
    exact less.not_ge le
  -- Join the two disjoint partitions.
  let C (j : Fin n) := if j ∈ D then T j else W j
  have wh (l) (hl : l ∉ D) : W l ⊆ E :=
    fun _ h => mem_biUnion.mpr ⟨l,mem_compl.mpr hl,h⟩
  have cross (j) (hj : j ∈ D) (l) (hl : l ∉ D) : Disjoint (T j) (W l) :=
    disjoint_left.mpr fun _ x y => mem_compl.mp ((tb j hj).1 x) (wh l hl y)
  have sep (i j) (ne : i ≠ j) : Disjoint (C i) (C j) := by
    unfold C
    split_ifs with hi hj hj
    · exact td i hi j hj ne
    · exact cross i hi j hj
    · exact (cross j hj i hi).symm
    exact ok.2 i (mem_compl.mpr hi) j (mem_compl.mpr hj) ne
  have cov (g : Fin m) : ∃ i, g ∈ C i := by
    by_cases he : g ∈ E
    · obtain ⟨i,hi,hg⟩ := mem_biUnion.mp he
      exact ⟨i,by simpa only [C,if_neg (mem_compl.mp hi)] using hg⟩
    obtain ⟨i,hi,hg⟩ := fill g (mem_compl.mpr he)
    exact ⟨i,by simpa only [C,if_pos hi] using hg⟩
  choose A ha using cov
  have fiber (j) : allocation_bundle A j = C j := by
    ext g
    simp only [allocation_bundle,mem_filter,mem_univ,true_and]
    constructor
    · intro h
      rw [← h]
      exact ha _
    intro hg
    by_contra ne
    exact disjoint_left.mp (sep _ _ ne) (ha g) hg
  have large (j) (hj : j ∈ D) : allocation_bundle A j = T j :=
    (fiber j).trans (if_pos hj)
  have small (j) (hj : j ∈ H) : allocation_bundle A j = W j :=
    (fiber j).trans (if_neg (mem_compl.mp hj))
  have yhit (j) (hj : j ∈ D) : (Y ∩ allocation_bundle A j).Nonempty := by
    obtain ⟨g,hg⟩ := zl j hj
    obtain ⟨hz,hl⟩ := mem_inter.mp hg
    rw [large j hj]
    exact ⟨g,mem_inter.mpr ⟨ls hl,keep j hj hz⟩⟩
  have yp : Y ⊆ P := fun _ h => (mem_sdiff.mp (ys h)).1
  have live (k) : ∃ g ∈ allocation_bundle A k, g ∈ P := by
    by_cases hk : k ∈ D
    · obtain ⟨g,hg⟩ := yhit k hk
      obtain ⟨hy,hb⟩ := mem_inter.mp hg
      exact ⟨g,hb,yp hy⟩
    have hk' : k ∈ H := mem_compl.mpr hk
    obtain ⟨g,hg⟩ := card_pos.mp (show 0 < (W k).card by rw [(ok.1 k hk').2]; exact cp)
    rw [small k hk']
    exact ⟨g,hg,(ok.1 k hk').1 hg⟩
  refine ⟨A,P,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro j hj
    rw [small j hj]
    exact ok.1 j hj
  · intro i hi j hj ne
    rw [small i hi,small j hj]
    exact ok.2 i hi j hj ne
  · intro i
    by_cases hi : i ∈ D
    · rw [if_pos hi,large i hi,ts i hi]
    have hi' : i ∈ H := mem_compl.mpr hi
    rw [if_neg hi,small i hi',(ok.1 i hi').2]
  · intro V valid
    exact (best V (mem_filter.mpr ⟨mem_univ _,valid⟩)).trans_eq
      (sum_congr rfl (fun i hi => congrArg (v i) (small i hi).symm))
  · intro j hj i hi k
    obtain ⟨g,hg⟩ := zq j hj i hi
    obtain ⟨hz,hq⟩ := mem_inter.mp hg
    obtain ⟨b,hb,bp⟩ := live k
    have low : -v i {b} ≤ M i := rest i hi b (mem_univ _)
      (fun l hl x => mem_compl.mp bp (mem_biUnion.mpr ⟨l,hl,x⟩))
    have cmp : v i {g} ≤ v i {b} := neg_le_neg_iff.mp (low.trans (cheap i hi g hq))
    rw [large j hj]
    exact ⟨g,keep j hj hz,cmp.trans ((hv i).2 _ _ (singleton_subset_iff.mpr hb))⟩
  · intro j hj
    refine ⟨Y,yp,yc,?_,yhit j hj⟩
    intro l hl
    rw [small l hl]
    exact disjoint_left.mpr fun _ h h' =>
      (mem_sdiff.mp (ys h)).2 (wh l (mem_compl.mp hl) h')

end FreePack

namespace FreePack
open Finset
variable {n m c : ℕ}
abbrev Bag (m : ℕ) := Finset (Fin m)
abbrev Score (n m : ℕ) := Fin n → Bag m → ℝ

lemma restore (D : Finset (Fin n)) (v : Score n m) (B : Fin n → Bag m) (P : Bag m)
    (pack : Valid Dᶜ P c B)
    (best : ∀ W, Valid Dᶜ P c W → (∑ x ∈ Dᶜ, v x (W x)) ≤ ∑ x ∈ Dᶜ, v x (B x))
    (i : Fin n) (S : Finset (Fin n)) (start : i ∈ S) (allH : S ⊆ Dᶜ)
    (p : Equiv.Perm (Fin n)) (perm : S.image p = S)
    (Y : Bag m) (sub : Y ⊆ P) (sz : Y.card = c)
    (sep : ∀ l ∈ Dᶜ, Disjoint Y (B l)) :
    (∑ x ∈ S.erase i, v x (B (p x))) + v i Y ≤ ∑ x ∈ S, v x (B x) := by
  classical
  let W (x : Fin n) := if x = i then Y else if x ∈ S then B (p x) else B x
  have inside (x) (hx : x ∈ S) : p x ∈ S := perm ▸ (mem_image_of_mem p hx : p x ∈ S.image p)
  have valid : Valid Dᶜ P c W := by
    constructor
    · intro x hx
      by_cases xi : x = i
      · simpa only [W,if_pos xi] using And.intro sub sz
      by_cases xs : x ∈ S
      · simpa only [W,if_neg xi,if_pos xs] using pack.1 (p x) (allH (inside x xs))
      simpa only [W,if_neg xi,if_neg xs] using pack.1 x hx
    intro x hx y hy ne
    by_cases xi : x = i
    · have yi : y ≠ i := ne.symm.trans_eq xi
      unfold W
      rw [if_pos xi,if_neg yi]
      split
      · rename_i h; exact sep _ (allH (inside _ h))
      exact sep _ hy
    by_cases yi : y = i
    · unfold W
      rw [if_neg xi,if_pos yi]
      split
      · rename_i h; exact (sep _ (allH (inside _ h))).symm
      exact (sep _ hx).symm
    simp only [W,if_neg xi,if_neg yi]
    split_ifs with xs ys ys
    · exact pack.2 _ (allH (inside x xs)) _ (allH (inside y ys)) (p.injective.ne ne)
    · exact pack.2 _ (allH (inside x xs)) _ hy (fun e => ys (e ▸ inside x xs))
    · exact pack.2 _ hx _ (allH (inside y ys)) (fun e => xs (e.symm ▸ inside y ys))
    exact pack.2 _ hx _ hy ne
  have h := best W valid
  have eq : (∑ x ∈ Dᶜ \ S, v x (W x)) = ∑ x ∈ Dᶜ \ S, v x (B x) := by
    apply sum_congr rfl
    intro x hx
    have out := (mem_sdiff.mp hx).2
    have ne : x ≠ i := fun e => out (e.symm ▸ start)
    simp only [W,if_neg ne,if_neg out]
  rw [← sum_sdiff allH,← sum_sdiff allH (f := fun x => v x (B x)),eq] at h
  have q := le_of_add_le_add_left h
  have changeW : (∑ x ∈ S.erase i, v x (W x)) = ∑ x ∈ S.erase i, v x (B (p x)) := by
    apply sum_congr rfl
    intro x hx
    obtain ⟨a,b⟩ := mem_erase.mp hx
    simp only [W,if_neg a,if_pos b]
  rw [← sum_erase_add _ _ start,changeW,show W i = Y from if_pos rfl] at q
  exact q


lemma exchange (D : Finset (Fin n)) (v : Score n m) (B : Fin n → Bag m) (P : Bag m)
    (pack : Valid Dᶜ P c B)
    (best : ∀ W, Valid Dᶜ P c W → (∑ x ∈ Dᶜ, v x (W x)) ≤ ∑ x ∈ Dᶜ, v x (B x))
    (π : Equiv.Perm (Fin n)) (i : Fin n) (hi : i ∉ D)
    (Y : Bag m) (sub : Y ⊆ P) (sz : Y.card = c)
    (sep : ∀ l ∈ Dᶜ, Disjoint Y (B l)) (z : ℝ) (zy : z ≤ v i Y)
    (swing : ∀ k ∈ D, ∀ j ∈ Dᶜ, v k (B j) - v k (B (π i)) ≤ v i Y - z) :
    ∃ σ : Equiv.Perm (Fin n), (∑ x ∈ univ.erase i, v x (B (π x))) + z ≤
      ∑ x, v x (B (σ x)) := by
  classical
  obtain ⟨S,k,start,hk,onlyI,eq⟩ := Guard.closePath π (Equiv.refl _) (insert i D) i
    (mem_insert_self _ _)
  have allH : S ⊆ Dᶜ := by
    intro x hx
    apply mem_compl.mpr
    intro xd
    exact hi (onlyI x hx (mem_insert_of_mem xd) ▸ xd)
  let p := (Equiv.swap i k).trans π
  have perm : S.image p = S := by simpa only [Equiv.coe_refl,image_id] using eq
  have h := restore D v B P pack best i S start allH p perm Y sub sz sep
  obtain ⟨σ,defn⟩ := Guard.splicePerm (Equiv.refl _) p S eq.symm
  refine ⟨σ,?_⟩
  have inside : (∑ x ∈ S, v x (B x)) = ∑ x ∈ S, v x (B (σ x)) := by
    apply sum_congr rfl
    intro x hx
    rw [defn,if_pos hx,Equiv.refl_apply]
  have outside : (∑ x ∈ univ \ S, v x (B (p x))) = ∑ x ∈ univ \ S, v x (B (σ x)) := by
    apply sum_congr rfl
    intro x hx
    rw [defn,if_neg (mem_sdiff.mp hx).2]
  have gain : (∑ x ∈ univ.erase i, v x (B (p x))) + v i Y ≤ ∑ x, v x (B (σ x)) := by
    have extend := add_le_add_right h (∑ x ∈ univ \ S, v x (B (p x)))
    rw [inside,← add_assoc] at extend
    have right : (∑ x ∈ univ \ S, v x (B (p x))) +
        (∑ x ∈ S, v x (B (σ x))) = ∑ x, v x (B (σ x)) := by
      rw [outside,sum_sdiff (subset_univ _)]
    have left : (∑ x ∈ univ \ S, v x (B (p x))) +
        (∑ x ∈ S.erase i, v x (B (p x))) = ∑ x ∈ univ.erase i, v x (B (p x)) := by
      have xq := sum_sdiff (subset_univ S) (f := fun x => v x (B (p x)))
      have yq := sum_erase_add S (fun x => v x (B (p x))) start
      have zq := sum_erase_add univ (fun x => v x (B (p x))) (mem_univ i)
      linarith only [xq,yq,zq]
    rw [right,left] at extend
    exact extend
  apply le_trans _ gain
  rcases mem_insert.mp hk with e|kd
  · subst k
    have pp : p = π := by simp [p]
    rw [pp]
    exact add_le_add_right zy _
  have ne : k ≠ i := fun e => hi (e ▸ kd)
  have j : π k ∈ Dᶜ := by
    apply allH
    have mem : p i ∈ S.image p := mem_image_of_mem _ start
    rw [perm,show p i = π k by simp [p]] at mem
    exact mem
  have stable : (∑ x ∈ (univ.erase i).erase k, v x (B (π x))) =
      ∑ x ∈ (univ.erase i).erase k, v x (B (p x)) := by
    apply sum_congr rfl
    intro x hx
    obtain ⟨xk,xi⟩ := mem_erase.mp hx
    simp only [p, Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (mem_erase.mp xi).1 xk]
  have out : k ∈ univ.erase i := mem_erase.mpr ⟨ne,mem_univ _⟩
  rw [← sum_erase_add _ _ out,← sum_erase_add _ (fun x => v x (B (p x))) out,stable,
    show p k = π i by simp [p]]
  linarith only [swing k kd (π k) j]

lemma compare (D : Finset (Fin n)) (hd : D.Nonempty) (hc : D.card ≤ c)
    (hm : m = n*c+D.card) (v : Score n m) (hv : ∀ i, is_monotone_valuation (v i))
    (δ : ℝ)
    (spread : ∀ i ∈ D, ∀ U V : Bag m, U.card = c → V.card = c → v i U - v i V ≤ δ)
    (lift : ∀ i ∉ D, ∀ U : Bag m, U.card = c → ∀ g ∈ U, δ ≤ v i U - v i {g}) :
    ∃ A : Fin m → Fin n, ∀ (π : Equiv.Perm (Fin n)) (i j : Fin n),
        ∃ R ⊆ allocation_bundle A j, R.card ≤ c ∧ ∃ σ : Equiv.Perm (Fin n),
          (∑ h ∈ univ.erase i, v h (allocation_bundle A (π h))) +
              v i (allocation_bundle A j \ R) ≤
            ∑ h, v h (allocation_bundle A (σ h)) := by
  classical
  obtain ⟨A,P,pack,sz,best,low,free⟩ := assemble D hd hc hm v hv
  let B := allocation_bundle A
  refine ⟨A,?_⟩
  intro π i j
  have trivialCopy (R : Bag m) (sub : R ⊆ B j) (lim : R.card ≤ c)
      (bound : v i (B j \ R) ≤ v i (B (π i))) :
      ∃ R ⊆ B j, R.card ≤ c ∧ ∃ σ : Equiv.Perm (Fin n),
          (∑ h ∈ univ.erase i, v h (B (π h))) + v i (B j \ R) ≤ ∑ h, v h (B (σ h)) := by
    refine ⟨R,sub,lim,π,?_⟩
    conv_rhs => rw [← sum_erase_add _ _ (mem_univ i)]
    exact add_le_add_right bound _
  by_cases jd : j ∈ D
  case neg =>
    exact trivialCopy (B j) Subset.rfl (by rw [show (B j).card = _ from sz j,if_neg jd])
      ((hv i).2 _ _ (by simp))
  have large : (B j).card = c+1 := (sz j).trans (if_pos jd)
  have trim (g) (mem : g ∈ B j) : (B j \ (B j).erase g) ⊆ {g} := by
    intro x hx
    obtain ⟨m',n'⟩ := mem_sdiff.mp hx
    exact mem_singleton.mpr (by by_contra n; exact n' (mem_erase.mpr ⟨n,m'⟩))
  by_cases id : i ∈ D
  · obtain ⟨g,mem,le⟩ := low j jd i id (π i)
    refine trivialCopy ((B j).erase g) (erase_subset _ _) ?_ (((hv i).2 _ _ (trim g mem)).trans le)
    rw [card_erase_of_mem mem,large]
    omega
  obtain ⟨Y,hY,cy,sep,g,hg⟩ := free j jd
  obtain ⟨gy,gb⟩ := mem_inter.mp hg
  let R := (B j).erase g
  have le := (hv i).2 _ _ (trim g gb)
  have ltY := (hv i).2 _ _ (singleton_subset_iff.mpr gy)
  refine ⟨R,erase_subset _ _,?_,exchange D v B P pack best π i id Y hY cy sep _
    (le.trans ltY) ?_⟩
  · unfold R
    rw [card_erase_of_mem gb,large]
    omega
  intro k kd l hl
  have siz : c ≤ (B (π i)).card := by
    rw [show (B (π i)).card = _ from sz _]
    split <;> omega
  obtain ⟨V,sub,cv⟩ := exists_subset_card_eq siz
  have s := spread k kd (B l) V (pack.1 _ hl).2 cv
  have t := lift i id Y cy g gy
  have u := (hv k).2 _ _ sub
  change v k (B l) - v k (B (π i)) ≤ v i Y - v i (B j \ (B j).erase g)
  linarith only [s,t,u,le]

end FreePack

open Finset in
/-- Let D be a nonempty set of at most c out of n agents, and let m equal nc plus the size of D. The valuations on m goods are monotone and nonnegative. Let δ be real. For each agent in D, the difference in values of any two sets of size c is at most δ. For every other agent, every set of size c is worth at least δ more than each of its singleton subsets. There exists a complete allocation A that is EFc and envy-freeable. Moreover, for every permutation reassigning the slots of A and all agents i and j, replace the slot going to i with a copy of the original slot of j. One can delete at most c goods from the copy so that the sum of values in this modified assignment is at most the original sum of values in A. -/
theorem efc_free_pack_margin {n m c : ℕ}
    (D : Finset (Fin n)) (hd : D.Nonempty) (hc : D.card ≤ c)
    (hm : m = n*c+D.card) (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, is_monotone_valuation (v i)) (δ : ℝ)
    (spread : ∀ i ∈ D, ∀ U V : Finset (Fin m),
        U.card = c → V.card = c → v i U - v i V ≤ δ)
    (lift : ∀ i ∉ D, ∀ U : Finset (Fin m),
        U.card = c → ∀ g ∈ U, δ ≤ v i U - v i {g}) :
    ∃ A : Fin m → Fin n, allocation_is_efc c v A ∧ allocation_is_envy_freeable v A ∧
      ∀ (ρ : Equiv.Perm (Fin n)) (i j : Fin n),
        ∃ R ⊆ allocation_bundle A j, R.card ≤ c ∧
          (∑ h ∈ univ.erase i, v h (allocation_bundle A (ρ h))) +
              v i (allocation_bundle A j \ R) ≤ ∑ h, v h (allocation_bundle A h) := by
  classical
  obtain ⟨A,good⟩ := FreePack.compare D hd hc hm v hv δ spread lift
  obtain ⟨π,p,lo,support⟩ := PersonalTop.reassign A v
  have optimal (σ : Equiv.Perm (Fin n)) :
      (∑ l, v l (allocation_bundle A (σ l))) ≤ ∑ l, v l (allocation_bundle A (π l)) := by
    let τ := σ.trans π.symm
    have e (l) : π (τ l) = σ l := π.apply_symm_apply _
    have q := sum_le_sum (s := univ) (fun i _ => support i (τ i))
    simp only [e,sum_add_distrib,Equiv.sum_comp τ p] at q
    linarith
  let B (x : Fin m) := π.symm (A x)
  have eq (i) : allocation_bundle B i = allocation_bundle A (π i) := by
    ext x
    simp [allocation_bundle,B,Equiv.symm_apply_eq]
  refine ⟨B,?_,⟨p,lo,?_⟩,?_⟩
  · intro i j
    obtain ⟨R,r,t,σ,b⟩ := good π i (π j)
    have u := b.trans (optimal σ)
    conv_rhs at u => rw [← sum_erase_add _ _ (mem_univ i)]
    rw [eq,eq]
    exact ⟨R,r,t,le_of_add_le_add_left u⟩
  · intro i j
    rw [eq,eq]
    exact support i j
  intro ρ i j
  obtain ⟨R,r,t,σ,b⟩ := good (ρ.trans π) i (π j)
  simp only [eq]
  exact ⟨R,r,t,b.trans (optimal σ)⟩
