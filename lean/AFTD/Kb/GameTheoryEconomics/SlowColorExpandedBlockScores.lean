import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SumColorCost
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxSuperadditive
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxReply
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxMono
import AFTD.Kb.GameTheoryEconomics.SlowColorTwelveScores
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# slow_color_expanded_block_scores

Topic: combinatorial_games   Node: 32e6e235eb3f

Provenance: helper lemma. Helper for slow_color_degenerate_ratio_every_k, OP-4562, Hexagon 2612.07336v1, Question 7.1 (degeneracy). Extends the construction of sum_color_cost_degenerate_three_block_counterexample.

For any positive p=n+1 the following two doubled slow-color bounds hold. In any finite graph on a small type take a set containing eleven disjoint cliques labelled a,b,P,Q,R,S,T,r,X,Y,Z in order. Require complete joins for ab,aT,PT,QS,RT, from X to P,Q,R,T, from Y to a,b,P,S,T and from Z to S,T,r. Require at least one vertex in each of the first seven cliques, at least p in X and Y and at least p+1 in Z. The doubled cost of this set is at least 3p(p+1)+14p+24, even with r empty. When r has at least one vertex the doubled cost is at least 3p(p+1)+14p+28.
-/

set_option maxHeartbeats 1000000

namespace SCExpand
abbrev Ty := Fin 11
def edge (i j : Ty) : Prop :=
  ((![578,513,832,288,320,1544,1813,1024,92,103,224] : Ty → ℕ) i).testBit j.val = true
instance : DecidableRel edge := fun i j => by unfold edge; infer_instance
def w (p : ℕ) : Ty → ℕ := ![1,1,1,1,1,1,1,1,p,p,p+1]
end SCExpand

namespace SCExpand
open Finset
variable {U : Type} [Fintype U] [DecidableEq U] (G : SimpleGraph U)

noncomputable def score (S : Finset U) := 2 * sumColorCost.aux G S.card S le_rfl

lemma addScore {A B S : Finset U} (sa : A ⊆ S) (sb : B ⊆ S) (dis : Disjoint A B) :
    score G A + score G B ≤ score G S := by
  unfold score
  rw [← Nat.left_distrib]
  exact Nat.mul_le_mul_left _ (slow_color_aux_superadditive G A B S sa sb dis _ _ _ le_rfl le_rfl le_rfl)

lemma raise {M S : Finset U} (ms : M ⊆ S) :
    ∃ I ⊆ M, G.IsIndepSet (I : Set U) ∧ 2 * M.card + score G (S \ I) ≤ score G S := by
  obtain ⟨I,n,hn,im,_,ind,v⟩ := slow_color_aux_reply G S M ms _ le_rfl
  have h := slow_color_aux_mono G _ _ _ _ (Subset.refl _) le_rfl hn
  exact ⟨I, im, ind, by unfold score; omega⟩

def total (a : ℕ) := a*(a+1)

lemma oneClique (S : Finset U) (C : Finset U) (cs : C ⊆ S)
    (cl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) : total C.card ≤ score G S := by
  induction C using Finset.strongInductionOn generalizing S with
  | _ C ih =>
    by_cases h : C.Nonempty
    · obtain ⟨I, ic, ind, v⟩ := raise G cs
      obtain ⟨x,hx,sub⟩ : ∃ x ∈ C, I ⊆ {x} := by
        by_cases t : I.Nonempty
        · obtain ⟨x,hx⟩ := t
          refine ⟨x,ic hx,?_⟩
          intro y hy
          rw [mem_singleton]
          by_contra ne
          exact ind hy hx ne (cl y (ic hy) x (ic hx) ne)
        · obtain ⟨x,hx⟩ := h
          exact ⟨x,hx,by simp [not_nonempty_iff_eq_empty.mp t]⟩
      have hle : C.erase x ⊆ S \ I := by
        intro y hy
        exact mem_sdiff.mpr ⟨cs (mem_of_mem_erase hy),fun e => (mem_erase.mp hy).1 (mem_singleton.mp (sub e))⟩
      have j := ih (C.erase x) (erase_ssubset hx) _ hle
        (fun a ha b hb => cl _ (mem_of_mem_erase ha) _ (mem_of_mem_erase hb))
      have size := card_erase_add_one hx
      unfold total at *
      conv_lhs => rw [← size]
      nlinarith
    · simp [not_nonempty_iff_eq_empty.mp h,total]

lemma withThree (S C D : Finset U) (cs : C ⊆ S) (ds : D ⊆ S)
    (three : 3 ≤ D.card) (sep : Disjoint C D)
    (cl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y)
    (join : ∀ x ∈ C, ∀ y ∈ D, G.Adj x y) :
    total C.card + 4*C.card + 6 ≤ score G S := by
  induction C using Finset.strongInductionOn generalizing S with
  | _ C ih =>
    obtain ⟨E,ed,ce⟩ := exists_subset_card_eq (show 2 ≤ D.card by omega)
    obtain ⟨z,zd,ze⟩ : ∃ z ∈ D, z ∉ E := by
      by_contra! all
      have := card_le_card (show D ⊆ E from fun _ h => all _ h)
      omega
    by_cases hc : C.Nonempty
    · have u : C ∪ E ⊆ S := union_subset cs (ed.trans ds)
      obtain ⟨I, ie, ind, v⟩ := raise G u
      rw [card_union_of_disjoint (sep.mono_right ed),ce] at v
      by_cases meet : ∃ x ∈ C, x ∈ I
      · obtain ⟨x,cx,ix⟩ := meet
        have sub : I ⊆ {x} := by
          intro y hy
          rw [mem_singleton]
          by_contra ne
          apply ind ix hy (Ne.symm ne)
          rcases mem_union.mp (ie hy) with cy|ey
          · exact cl x cx y cy (Ne.symm ne)
          · exact join _ cx _ (ed ey)
        have avoid : ∀ y, y ≠ x → y ∉ I := fun _ ne e => ne (mem_singleton.mp (sub e))
        have c' : C.erase x ⊆ S \ I := fun _ hy =>
          mem_sdiff.mpr ⟨cs (mem_of_mem_erase hy),avoid _ (mem_erase.mp hy).1⟩
        have d' : D ⊆ S \ I := fun _ hy =>
          mem_sdiff.mpr ⟨ds hy,avoid _ (fun e => disjoint_left.mp sep cx (e ▸ hy))⟩
        have r := ih (C.erase x) (erase_ssubset cx) _ c' d' (sep.mono_left (erase_subset _ _))
          (fun _ ha _ hb => cl _ (mem_of_mem_erase ha) _ (mem_of_mem_erase hb))
          (fun _ ha => join _ (mem_of_mem_erase ha))
        have size := card_erase_add_one cx
        unfold total at *
        conv_lhs => rw [← size]
        nlinarith
      · push Not at meet
        have sub : insert z C ⊆ S \ I := by
          intro x hx
          rcases mem_insert.mp hx with rfl|h
          · refine mem_sdiff.mpr ⟨ds zd,fun h => ?_⟩
            exact (mem_union.mp (ie h)).elim (fun c => meet _ c h) ze
          · exact mem_sdiff.mpr ⟨cs h,meet _ h⟩
        have r := oneClique G _ _ sub (by
          intro a ha b hb h
          rcases mem_insert.mp ha with rfl|ca <;> rcases mem_insert.mp hb with rfl|cb
          · exact (h rfl).elim
          · exact (join _ cb _ zd).symm
          · exact join _ ca _ zd
          · exact cl _ ca _ cb h)
        rw [card_insert_of_notMem (disjoint_right.mp sep zd)] at r
        unfold total at *
        nlinarith
    · obtain ⟨I,_,_,h⟩ := raise G ds
      simp only [not_nonempty_iff_eq_empty.mp hc,card_empty,total]
      omega
end SCExpand

namespace SCExpand
open Finset
variable {U : Type} [Fintype U] [DecidableEq U]

def legal (G : SimpleGraph U) (C : Ty → Finset U) : Prop :=
  (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
  ∀ i j, i = j ∨ edge i j → ∀ x ∈ C i, ∀ y ∈ C j, x ≠ y → G.Adj x y

def Win (v : Ty → ℕ) (t : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (C : Ty → Finset V)
    (S : Finset V), legal G C → (∀ i, C i ⊆ S) →
    (∀ i, v i ≤ (C i).card) → t ≤ score G S

def pile (C : Ty → Finset U) (M : List Ty) := M.toFinset.biUnion C

def count (v : Ty → ℕ) (M : List Ty) := (M.map v).sum

lemma lift_count {G : SimpleGraph U} {C : Ty → Finset U} {v : Ty → ℕ}
    (l : legal G C) (en : ∀ i, v i ≤ (C i).card)
    (M : List Ty) (nd : M.Nodup) : count v M ≤ (pile C M).card := by
  unfold pile count
  rw [card_biUnion (fun i _ j _ ne => l.1 i j ne), List.sum_toFinset _ nd]
  exact List.sum_le_sum (by intro i hi; exact en i)

lemma pile_dis {G : SimpleGraph U} {C : Ty → Finset U} (l : legal G C)
    (M N : List Ty) (nd : ∀ i ∈ M, i ∉ N) : Disjoint (pile C M) (pile C N) := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨i,im,xi⟩ := mem_biUnion.mp hx
  obtain ⟨j,jn,xj⟩ := mem_biUnion.mp hy
  exact disjoint_left.mp (l.1 i j (fun e => nd i (List.mem_toFinset.mp im)
    (e.symm ▸ List.mem_toFinset.mp jn))) xi xj

lemma pile_le {C : Ty → Finset U} {S : Finset U} (sub : ∀ i, C i ⊆ S) (M : List Ty) :
    pile C M ⊆ S := by
  intro x hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  exact sub i hi

def reduce (v : Ty → ℕ) (R : List Ty) (i : Ty) := if i ∈ R then v i - 1 else v i

lemma play (v : Ty → ℕ) (t : ℕ) (M : List Ty) (rs : List (List Ty)) (base : ℕ)
    (checks : M.Nodup ∧ ∀ I ∈ M.sublists,
        (∀ i ∈ I, ∀ j ∈ I, ¬edge i j) → ∃ R ∈ rs, ∀ i ∈ I, i ∈ R)
    (fee : t ≤ 2 * count v M + base)
    (next : ∀ R ∈ rs, Win (reduce v R) base) : Win v t := by
  intro V ft de G C S leg sub en
  obtain ⟨I,im,ind,le⟩ := raise G (pile_le sub M)
  classical
  let J := M.filter fun i => (C i ∩ I).Nonempty
  have hit : ∀ i ∈ J, ∃ x ∈ C i, x ∈ I := by
    intro i hi
    have e : (C i ∩ I).Nonempty := of_decide_eq_true (List.mem_filter.mp hi).2
    obtain ⟨x,hx⟩ := e
    exact ⟨x,mem_inter.mp hx⟩
  have hJ : ∀ i ∈ J, ∀ j ∈ J, ¬edge i j := by
    intro i hi j hj e
    obtain ⟨x,hx,xi⟩ := hit i hi
    obtain ⟨y,hy,yi⟩ := hit j hj
    have ne : i ≠ j := by
      rintro rfl
      exact (show ∀ i, ¬edge i i by decide +kernel) i e
    have xy : x ≠ y := fun eq => disjoint_left.mp (leg.1 i j ne) hx (eq.symm ▸ hy)
    exact ind xi yi xy (leg.2 i j (.inr e) _ hx _ hy xy)
  obtain ⟨R,hr,inc⟩ := checks.2 J (List.mem_sublists.mpr (List.filter_sublist)) hJ
  let C' := fun i => C i \ I
  have l' : legal G C' := by
    constructor
    · intro i j ne
      exact (leg.1 i j ne).mono sdiff_subset sdiff_subset
    · intro i j e x hx y hy
      exact leg.2 _ _ e x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1
  have en' : ∀ i, reduce v R i ≤ (C' i).card := by
    intro i
    by_cases ex : (C i ∩ I).Nonempty
    · obtain ⟨x,hx⟩ := ex
      obtain ⟨xc,xi⟩ := mem_inter.mp hx
      have mi : i ∈ M := by
        obtain ⟨j,hj,y⟩ := mem_biUnion.mp (im xi)
        by_cases e : i = j
        · exact e.symm ▸ List.mem_toFinset.mp hj
        · exact (disjoint_left.mp (leg.1 i j e) xc y).elim
      have ri := inc i (List.mem_filter.mpr ⟨mi,decide_eq_true (show (C i ∩ I).Nonempty from ⟨x,hx⟩)⟩)
      have sub' : (C i).erase x ⊆ C' i := by
        intro y hy
        obtain ⟨ne,cy⟩ := mem_erase.mp hy
        exact mem_sdiff.mpr ⟨cy,fun yi => ind yi xi ne (leg.2 _ _ (.inl rfl) y cy x xc ne)⟩
      rw [reduce,if_pos ri]
      exact le_trans (by rw [card_erase_of_mem xc]; exact Nat.sub_le_sub_right (en i) 1)
        (card_le_card sub')
    · have stay : C i ⊆ C' i := fun x hx => mem_sdiff.mpr ⟨hx, fun xi => ex ⟨x,mem_inter.mpr ⟨hx,xi⟩⟩⟩
      exact le_trans (by unfold reduce; split <;> omega : reduce v R i ≤ v i)
        ((en i).trans (card_le_card stay))
  have z := next R hr G C' (S \ I) l' (fun i => sdiff_subset_sdiff (sub i) (Subset.refl _)) en'
  have y := lift_count leg en M checks.1
  omega
end SCExpand

namespace SCExpand
open Finset

abbrev Piece := List Ty × List Ty

def items (p : Piece) := p.1 ++ p.2

def price (v : Ty → ℕ) (p : Piece) :=
  let a := count v p.1
  total a + (if 3 ≤ count v p.2 then 4*a + 6 else 0)

lemma terminal (v : Ty → ℕ) (t : ℕ) (P : List Piece)
    (good : (P.flatMap items).Nodup ∧
        ∀ p ∈ P, ∀ i ∈ p.1, ∀ j ∈ items p, i = j ∨ edge i j)
    (paid : t ≤ (P.map (price v)).sum) : Win v t := by
  intro V ft de G C S leg sub en
  apply paid.trans
  suffices h : (P.map (price v)).sum ≤ score G (pile C (P.flatMap items)) by
    have j := slow_color_aux_mono G _ _ _ _ (pile_le sub (P.flatMap items)) le_rfl le_rfl
    exact h.trans (Nat.mul_le_mul_left 2 j)
  clear paid
  induction P with
  | nil => simp
  | cons p ps ih =>
    rw [List.flatMap_cons] at good ⊢
    have ⟨nd,nt,dj⟩ := List.nodup_append'.mp good.1
    have ht := ih ⟨nt,fun q hq => good.2 q (List.mem_cons_of_mem _ hq)⟩
    have ⟨n1,n2,off⟩ := List.nodup_append'.mp nd
    have one : price v p ≤ score G (pile C (items p)) := by
      have ca := lift_count leg en p.1 n1
      have cb := lift_count leg en p.2 n2
      have sep := pile_dis leg p.1 p.2 off
      have sub1 : pile C p.1 ⊆ pile C (items p) := by
        intro x hx
        obtain ⟨i,h,hx⟩ := mem_biUnion.mp hx
        exact mem_biUnion.mpr ⟨i,List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp h)),hx⟩
      have sub2 : pile C p.2 ⊆ pile C (items p) := by
        intro x hx
        obtain ⟨i,h,hx⟩ := mem_biUnion.mp hx
        exact mem_biUnion.mpr ⟨i,List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp h)),hx⟩
      have join : ∀ x ∈ pile C p.1, ∀ y ∈ pile C (items p), x ≠ y → G.Adj x y := by
        intro x hx y hy ne
        obtain ⟨i,h1,hx⟩ := mem_biUnion.mp hx
        obtain ⟨j,h2,hy⟩ := mem_biUnion.mp hy
        exact leg.2 i j (good.2 p (by simp) _ (List.mem_toFinset.mp h1) _ (List.mem_toFinset.mp h2)) x hx y hy ne
      have cl := fun x hx y hy => join x hx y (sub1 hy)
      have bound : total (count v p.1) ≤ total (pile C p.1).card :=
        Nat.mul_le_mul ca (Nat.add_le_add_right ca 1)
      simp only [price]
      split
      next h =>
        have b := withThree G _ _ _ sub1 sub2 (h.trans cb) sep cl
          (fun x hx y hy => join x hx y (sub2 hy) (fun e => disjoint_left.mp sep hx (e.symm ▸ hy)))
        omega
      next h => exact (Nat.add_zero _).le.trans (bound.trans (oneClique G _ _ sub1 cl))
    rw [List.map_cons,List.sum_cons]
    apply (Nat.add_le_add one ht).trans
    apply addScore G _ _ (pile_dis leg (items p) (ps.flatMap items) dj)
    · intro x hx
      obtain ⟨i,h,hx⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨i,List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp h)),hx⟩
    · intro x hx
      obtain ⟨i,h,hx⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨i,List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp h)),hx⟩
end SCExpand

namespace SCExpand

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

lemma transfer {v w : Ty → ℕ} {t b : ℕ} (h : Win w b) (e : v = w) (le : t ≤ b) :
    Win v t := by
  subst v
  intro U ft de G C S a s c
  exact le.trans (h G C S a s c)

lemma twoPaths (n z : ℕ) : Win ![1,0,1,1,1,1,0,1,n,n,z] (2*total n + 6*n + 12 + total (z+1)) := by
  induction n with
  | zero =>
    apply terminal _ _ [([3,5],[]),([0],[]),([2],[]),([4],[]),([10,7],[])] (by decide +kernel)
    change _ ≤ ((total (1+(1+(0))) + 0)+((total (1+(0)) + 0)+((total (1+(0)) + 0)+((total (1+(0)) + 0)+((total (z+(1+(0))) + 0)+(0))))))
    unfold total; ring_nf; omega
  | succ n ih =>
    -- Mark XYPQS.
    refine @play _ _ [8,9,2,3,5] [[8,9],[8,5],[9,3],[2,3],[2,5]] (2*total n + 6*n + 12 + total (z+1)) (by decide +kernel) ?_ ?_
    · change _ ≤ 2 * ((n+1)+((n+1)+(1+(1+(1+(0)))))) + (2*total n + 6*n + 12 + total (z+1))
      unfold total; ring_nf; omega
    intro R h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · -- Reply XY
      refine transfer ih ?_ ?_
      · funext i; fin_cases i <;> rfl
      · unfold total; ring_nf; omega
    · -- Reply XS
      apply terminal _ _ [([8,3],[]),([4],[]),([9,0],[]),([2],[]),([10,7],[])] (by decide +kernel)
      change _ ≤ ((total (n+(1+(0))) + 0)+((total (1+(0)) + 0)+((total ((n+1)+(1+(0))) + 0)+((total (1+(0)) + 0)+((total (z+(1+(0))) + 0)+(0))))))
      unfold total; ring_nf; omega
    · -- Reply YQ
      apply terminal _ _ [([8,2],[]),([4],[]),([9,0],[]),([5],[]),([10,7],[])] (by decide +kernel)
      change _ ≤ ((total ((n+1)+(1+(0))) + 0)+((total (1+(0)) + 0)+((total (n+(1+(0))) + 0)+((total (1+(0)) + 0)+((total (z+(1+(0))) + 0)+(0))))))
      unfold total; ring_nf; omega
    · -- Reply PQ
      apply terminal _ _ [([8,4],[]),([9,0],[]),([5],[]),([10,7],[])] (by decide +kernel)
      change _ ≤ ((total ((n+1)+(1+(0))) + 0)+((total ((n+1)+(1+(0))) + 0)+((total (1+(0)) + 0)+((total (z+(1+(0))) + 0)+(0)))))
      unfold total; ring_nf; omega
    · -- Reply PS
      apply terminal _ _ [([8,3],[]),([4],[]),([9,0],[]),([10,7],[])] (by decide +kernel)
      change _ ≤ ((total ((n+1)+(1+(0))) + 0)+((total (1+(0)) + 0)+((total ((n+1)+(1+(0))) + 0)+((total (z+(1+(0))) + 0)+(0)))))
      unfold total; ring_nf; omega

lemma stepH (n : ℕ)
    (ih : Win ![1,1,1,1,1,1,1,0,n,n,(n+1)] (3*total n + 14*n + 24)) :
    Win ![1,1,1,1,1,1,1,0,(n+1),(n+1),(n+2)] (3*total (n+1) + 14*(n+1) + 24) := by
  -- Mark XYPQRST.
  refine @play _ _ [8,9,2,3,4,5,6] [[6,5],[6,3],[2,3,4],[2,4,5],[8,5],[9,3,4],[8,9]] (3*total n + 16*n + 30) (by decide +kernel) ?_ ?_
  · change _ ≤ 2 * ((n+1)+((n+1)+(1+(1+(1+(1+(1+(0)))))))) + (3*total n + 16*n + 30)
    unfold total; ring_nf; omega
  intro R h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- Reply TS
    apply terminal _ _ [([8],[2,3,4]),([9,0,1],[]),([10],[])] (by decide +kernel)
    change _ ≤ ((total ((n+1)+(0)) + (4*((n+1)+(0))+6))+((total ((n+1)+(1+(1+(0)))) + 0)+((total ((n+2)+(0)) + 0)+(0))))
    unfold total; ring_nf; omega
  · -- Reply TQ
    apply terminal _ _ [([8,2],[]),([4],[]),([9,0,1],[]),([10,5],[])] (by decide +kernel)
    change _ ≤ ((total ((n+1)+(1+(0))) + 0)+((total (1+(0)) + 0)+((total ((n+1)+(1+(1+(0)))) + 0)+((total ((n+2)+(1+(0))) + 0)+(0)))))
    unfold total; ring_nf; omega
  · -- Reply PQR
    apply terminal _ _ [([8,6],[]),([9,0,1],[]),([10,5],[])] (by decide +kernel)
    change _ ≤ ((total ((n+1)+(1+(0))) + 0)+((total ((n+1)+(1+(1+(0)))) + 0)+((total ((n+2)+(1+(0))) + 0)+(0))))
    unfold total; ring_nf; omega
  · -- Reply PRS
    apply terminal _ _ [([8,3],[]),([9,0,1],[]),([10,6],[])] (by decide +kernel)
    change _ ≤ ((total ((n+1)+(1+(0))) + 0)+((total ((n+1)+(1+(1+(0)))) + 0)+((total ((n+2)+(1+(0))) + 0)+(0))))
    unfold total; ring_nf; omega
  · -- Reply XS
    apply terminal _ _ [([8],[2,3,4]),([9,0,1],[]),([10,6],[])] (by decide +kernel)
    change _ ≤ ((total (n+(0)) + (4*(n+(0))+6))+((total ((n+1)+(1+(1+(0)))) + 0)+((total ((n+2)+(1+(0))) + 0)+(0))))
    unfold total; ring_nf; omega
  · -- Reply YQR
    apply terminal _ _ [([8,2,6],[]),([9,0,1],[]),([10,5],[])] (by decide +kernel)
    change _ ≤ ((total ((n+1)+(1+(1+(0)))) + 0)+((total (n+(1+(1+(0)))) + 0)+((total ((n+2)+(1+(0))) + 0)+(0))))
    unfold total; ring_nf; omega
  · -- Reply XY
    have eq : reduce ![1,1,1,1,1,1,1,0,(n+1),(n+1),(n+2)] [8,9] = (![1,1,1,1,1,1,1,0,n,n,(n+2)] : Ty → ℕ) := by
      funext i; fin_cases i <;> rfl
    rw [eq]
    -- Mark ZS.
    refine @play _ _ [10,5] [[10],[5]] (3*total n + 14*n + 24) (by decide +kernel) ?_ ?_
    · change _ ≤ 2 * ((n+2)+(1+(0))) + (3*total n + 14*n + 24)
      unfold total; ring_nf; omega
    intro R h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · -- Reply Z
      refine transfer ih ?_ ?_
      · funext i; fin_cases i <;> rfl
      · unfold total; ring_nf; omega
    · -- Reply S
      apply terminal _ _ [([8],[2,3,4]),([9,0,1],[]),([10,6],[])] (by decide +kernel)
      change _ ≤ ((total (n+(0)) + (4*(n+(0))+6))+((total (n+(1+(1+(0)))) + 0)+((total ((n+2)+(1+(0))) + 0)+(0))))
      unfold total; ring_nf; omega

lemma stepB (n : ℕ)
    (ih : Win ![1,1,1,1,1,1,1,1,(n+1),(n+1),(n+2)] (3*total (n+1) + 14*(n+1) + 28)) :
    Win ![1,1,1,1,1,1,1,1,(n+2),(n+2),(n+3)] (3*total (n+2) + 14*(n+2) + 28) := by
  -- Mark XYabPRT.
  refine @play _ _ [8,9,0,1,2,4,6] [[9,4],[8,9],[6,1],[8,0],[8,1],[2,4,0],[2,4,1]] (3*total n + 22*n + 56) (by decide +kernel) ?_ ?_
  · change _ ≤ 2 * ((n+2)+((n+2)+(1+(1+(1+(1+(1+(0)))))))) + (3*total n + 22*n + 56)
    unfold total; ring_nf; omega
  intro R h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- Reply YR
    apply terminal _ _ [([8,2,6],[]),([3],[]),([9,0,1],[]),([10,5],[]),([7],[])] (by decide +kernel)
    change _ ≤ ((total ((n+2)+(1+(1+(0)))) + 0)+((total (1+(0)) + 0)+((total ((n+1)+(1+(1+(0)))) + 0)+((total ((n+3)+(1+(0))) + 0)+((total (1+(0)) + 0)+(0))))))
    unfold total; ring_nf; omega
  · -- Reply XY
    have eq : reduce ![1,1,1,1,1,1,1,1,(n+2),(n+2),(n+3)] [8,9] = (![1,1,1,1,1,1,1,1,(n+1),(n+1),(n+3)] : Ty → ℕ) := by
      funext i; fin_cases i <;> rfl
    rw [eq]
    -- Mark ZS.
    refine @play _ _ [10,5] [[10],[5]] (3*total n + 20*n + 48) (by decide +kernel) ?_ ?_
    · change _ ≤ 2 * ((n+3)+(1+(0))) + (3*total n + 20*n + 48)
      unfold total; ring_nf; omega
    intro R h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · -- Reply Z
      refine transfer ih ?_ ?_
      · funext i; fin_cases i <;> rfl
      · unfold total; ring_nf; omega
    · -- Reply S
      apply terminal _ _ [([8,6,2],[]),([4],[]),([3],[]),([9,0,1],[]),([10,7],[])] (by decide +kernel)
      change _ ≤ ((total ((n+1)+(1+(1+(0)))) + 0)+((total (1+(0)) + 0)+((total (1+(0)) + 0)+((total ((n+1)+(1+(1+(0)))) + 0)+((total ((n+3)+(1+(0))) + 0)+(0))))))
      unfold total; ring_nf; omega
  · -- Reply Tb
    have eq : reduce ![1,1,1,1,1,1,1,1,(n+2),(n+2),(n+3)] [6,1] = (![1,0,1,1,1,1,0,1,(n+2),(n+2),(n+3)] : Ty → ℕ) := by
      funext i; fin_cases i <;> rfl
    rw [eq]
    -- Mark XYaPQ.
    refine @play _ _ [8,9,0,2,3] [[8,9],[8,0],[9,3],[2,3,0]] (3*total n + 18*n + 42) (by decide +kernel) ?_ ?_
    · change _ ≤ 2 * ((n+2)+((n+2)+(1+(1+(1+(0)))))) + (3*total n + 18*n + 42)
      unfold total; ring_nf; omega
    intro R h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · -- Reply XY
      refine transfer (twoPaths (n+1) (n+3)) ?_ ?_
      · funext i; fin_cases i <;> rfl
      · unfold total; ring_nf; omega
    · -- Reply Xa
      apply terminal _ _ [([8],[2,3,4]),([9,5],[]),([10,7],[])] (by decide +kernel)
      change _ ≤ ((total ((n+1)+(0)) + (4*((n+1)+(0))+6))+((total ((n+2)+(1+(0))) + 0)+((total ((n+3)+(1+(0))) + 0)+(0))))
      unfold total; ring_nf; omega
    · -- Reply YQ
      apply terminal _ _ [([8,2],[]),([4],[]),([9,0],[]),([5],[]),([10,7],[])] (by decide +kernel)
      change _ ≤ ((total ((n+2)+(1+(0))) + 0)+((total (1+(0)) + 0)+((total ((n+1)+(1+(0))) + 0)+((total (1+(0)) + 0)+((total ((n+3)+(1+(0))) + 0)+(0))))))
      unfold total; ring_nf; omega
    · -- Reply PQa
      apply terminal _ _ [([8,4],[]),([9,5],[]),([10,7],[])] (by decide +kernel)
      change _ ≤ ((total ((n+2)+(1+(0))) + 0)+((total ((n+2)+(1+(0))) + 0)+((total ((n+3)+(1+(0))) + 0)+(0))))
      unfold total; ring_nf; omega
  · -- Reply Xa
    have eq : reduce ![1,1,1,1,1,1,1,1,(n+2),(n+2),(n+3)] [8,0] = (![0,1,1,1,1,1,1,1,(n+1),(n+2),(n+3)] : Ty → ℕ) := by
      funext i; fin_cases i <;> rfl
    rw [eq]
    -- Mark XYPQRST.
    refine @play _ _ [8,9,2,3,4,5,6] [[6,5],[6,3],[2,3,4],[2,4,5],[8,5],[9,3,4],[8,9]] (3*total n + 18*n + 40) (by decide +kernel) ?_ ?_
    · change _ ≤ 2 * ((n+1)+((n+2)+(1+(1+(1+(1+(1+(0)))))))) + (3*total n + 18*n + 40)
      unfold total; ring_nf; omega
    intro R h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- Reply TS
      apply terminal _ _ [([8],[2,3,4]),([9,1],[]),([10,7],[])] (by decide +kernel)
      change _ ≤ ((total ((n+1)+(0)) + (4*((n+1)+(0))+6))+((total ((n+2)+(1+(0))) + 0)+((total ((n+3)+(1+(0))) + 0)+(0))))
      unfold total; ring_nf; omega
    · -- Reply TQ
      apply terminal _ _ [([8,2],[]),([4],[]),([9,1],[]),([5],[]),([10,7],[])] (by decide +kernel)
      change _ ≤ ((total ((n+1)+(1+(0))) + 0)+((total (1+(0)) + 0)+((total ((n+2)+(1+(0))) + 0)+((total (1+(0)) + 0)+((total ((n+3)+(1+(0))) + 0)+(0))))))
      unfold total; ring_nf; omega
    · -- Reply PQR
      apply terminal _ _ [([8,6],[]),([9,1],[]),([5],[]),([10,7],[])] (by decide +kernel)
      change _ ≤ ((total ((n+1)+(1+(0))) + 0)+((total ((n+2)+(1+(0))) + 0)+((total (1+(0)) + 0)+((total ((n+3)+(1+(0))) + 0)+(0)))))
      unfold total; ring_nf; omega
    · -- Reply PRS
      apply terminal _ _ [([8,3],[]),([9,1],[]),([10,6],[]),([7],[])] (by decide +kernel)
      change _ ≤ ((total ((n+1)+(1+(0))) + 0)+((total ((n+2)+(1+(0))) + 0)+((total ((n+3)+(1+(0))) + 0)+((total (1+(0)) + 0)+(0)))))
      unfold total; ring_nf; omega
    · -- Reply XS
      apply terminal _ _ [([8],[2,3,4]),([9,1],[]),([10,6],[]),([7],[])] (by decide +kernel)
      change _ ≤ ((total (n+(0)) + (4*(n+(0))+6))+((total ((n+2)+(1+(0))) + 0)+((total ((n+3)+(1+(0))) + 0)+((total (1+(0)) + 0)+(0)))))
      unfold total; ring_nf; omega
    · -- Reply YQR
      apply terminal _ _ [([8,2,6],[]),([9,1],[]),([10,5],[]),([7],[])] (by decide +kernel)
      change _ ≤ ((total ((n+1)+(1+(1+(0)))) + 0)+((total ((n+1)+(1+(0))) + 0)+((total ((n+3)+(1+(0))) + 0)+((total (1+(0)) + 0)+(0)))))
      unfold total; ring_nf; omega
    · -- Reply XY
      apply terminal _ _ [([8,4,6],[]),([3],[]),([9],[1,2,5]),([10,7],[])] (by decide +kernel)
      change _ ≤ ((total (n+(1+(1+(0)))) + 0)+((total (1+(0)) + 0)+((total ((n+1)+(0)) + (4*((n+1)+(0))+6))+((total ((n+3)+(1+(0))) + 0)+(0)))))
      unfold total; ring_nf; omega
  · -- Reply Xb
    have eq : reduce ![1,1,1,1,1,1,1,1,(n+2),(n+2),(n+3)] [8,1] = (![1,0,1,1,1,1,1,1,(n+1),(n+2),(n+3)] : Ty → ℕ) := by
      funext i; fin_cases i <;> rfl
    rw [eq]
    -- Mark XYPQRST.
    refine @play _ _ [8,9,2,3,4,5,6] [[6,5],[6,3],[2,3,4],[2,4,5],[8,5],[9,3,4],[8,9]] (3*total n + 18*n + 40) (by decide +kernel) ?_ ?_
    · change _ ≤ 2 * ((n+1)+((n+2)+(1+(1+(1+(1+(1+(0)))))))) + (3*total n + 18*n + 40)
      unfold total; ring_nf; omega
    intro R h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- Reply TS
      apply terminal _ _ [([8],[2,3,4]),([9,0],[]),([10,7],[])] (by decide +kernel)
      change _ ≤ ((total ((n+1)+(0)) + (4*((n+1)+(0))+6))+((total ((n+2)+(1+(0))) + 0)+((total ((n+3)+(1+(0))) + 0)+(0))))
      unfold total; ring_nf; omega
    · -- Reply TQ
      apply terminal _ _ [([8,2],[]),([4],[]),([9,0],[]),([5],[]),([10,7],[])] (by decide +kernel)
      change _ ≤ ((total ((n+1)+(1+(0))) + 0)+((total (1+(0)) + 0)+((total ((n+2)+(1+(0))) + 0)+((total (1+(0)) + 0)+((total ((n+3)+(1+(0))) + 0)+(0))))))
      unfold total; ring_nf; omega
    · -- Reply PQR
      apply terminal _ _ [([8,6],[]),([9,0],[]),([5],[]),([10,7],[])] (by decide +kernel)
      change _ ≤ ((total ((n+1)+(1+(0))) + 0)+((total ((n+2)+(1+(0))) + 0)+((total (1+(0)) + 0)+((total ((n+3)+(1+(0))) + 0)+(0)))))
      unfold total; ring_nf; omega
    · -- Reply PRS
      apply terminal _ _ [([8,3],[]),([9,0],[]),([10,6],[]),([7],[])] (by decide +kernel)
      change _ ≤ ((total ((n+1)+(1+(0))) + 0)+((total ((n+2)+(1+(0))) + 0)+((total ((n+3)+(1+(0))) + 0)+((total (1+(0)) + 0)+(0)))))
      unfold total; ring_nf; omega
    · -- Reply XS
      apply terminal _ _ [([8],[2,3,4]),([9,0],[]),([10,6],[]),([7],[])] (by decide +kernel)
      change _ ≤ ((total (n+(0)) + (4*(n+(0))+6))+((total ((n+2)+(1+(0))) + 0)+((total ((n+3)+(1+(0))) + 0)+((total (1+(0)) + 0)+(0)))))
      unfold total; ring_nf; omega
    · -- Reply YQR
      apply terminal _ _ [([8,2,6],[]),([9,0],[]),([10,5],[]),([7],[])] (by decide +kernel)
      change _ ≤ ((total ((n+1)+(1+(1+(0)))) + 0)+((total ((n+1)+(1+(0))) + 0)+((total ((n+3)+(1+(0))) + 0)+((total (1+(0)) + 0)+(0)))))
      unfold total; ring_nf; omega
    · -- Reply XY
      apply terminal _ _ [([8,4,6],[]),([3],[]),([9],[0,2,5]),([10,7],[])] (by decide +kernel)
      change _ ≤ ((total (n+(1+(1+(0)))) + 0)+((total (1+(0)) + 0)+((total ((n+1)+(0)) + (4*((n+1)+(0))+6))+((total ((n+3)+(1+(0))) + 0)+(0)))))
      unfold total; ring_nf; omega
  · -- Reply PRa
    have eq : reduce ![1,1,1,1,1,1,1,1,(n+2),(n+2),(n+3)] [2,4,0] = (![0,1,0,1,0,1,1,1,(n+2),(n+2),(n+3)] : Ty → ℕ) := by
      funext i; fin_cases i <;> rfl
    rw [eq]
    -- Mark XZQST.
    refine @play _ _ [8,10,3,5,6] [[6,5],[6,3],[8,5],[8,10],[3,10]] (3*total n + 18*n + 40) (by decide +kernel) ?_ ?_
    · change _ ≤ 2 * ((n+2)+((n+3)+(1+(1+(1+(0)))))) + (3*total n + 18*n + 40)
      unfold total; ring_nf; omega
    intro R h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · -- Reply TS
      apply terminal _ _ [([8,3],[]),([9,1],[]),([10,7],[])] (by decide +kernel)
      change _ ≤ ((total ((n+2)+(1+(0))) + 0)+((total ((n+2)+(1+(0))) + 0)+((total ((n+3)+(1+(0))) + 0)+(0))))
      unfold total; ring_nf; omega
    · -- Reply TQ
      apply terminal _ _ [([8],[]),([9,1],[]),([5],[]),([10,7],[])] (by decide +kernel)
      change _ ≤ ((total ((n+2)+(0)) + 0)+((total ((n+2)+(1+(0))) + 0)+((total (1+(0)) + 0)+((total ((n+3)+(1+(0))) + 0)+(0)))))
      unfold total; ring_nf; omega
    · -- Reply XS
      apply terminal _ _ [([8,3],[]),([9,1],[]),([10,6],[]),([7],[])] (by decide +kernel)
      change _ ≤ ((total ((n+1)+(1+(0))) + 0)+((total ((n+2)+(1+(0))) + 0)+((total ((n+3)+(1+(0))) + 0)+((total (1+(0)) + 0)+(0)))))
      unfold total; ring_nf; omega
    · -- Reply XZ
      have eq : reduce ![0,1,0,1,0,1,1,1,(n+2),(n+2),(n+3)] [8,10] = (![0,1,0,1,0,1,1,1,(n+1),(n+2),(n+2)] : Ty → ℕ) := by
        funext i; fin_cases i <;> rfl
      rw [eq]
      -- Mark XZQST.
      refine @play _ _ [8,10,3,5,6] [[6,5],[6,3],[8,5],[8,10],[3,10]] (3*total n + 14*n + 28) (by decide +kernel) ?_ ?_
      · change _ ≤ 2 * ((n+1)+((n+2)+(1+(1+(1+(0)))))) + (3*total n + 14*n + 28)
        unfold total; ring_nf; omega
      intro R h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · -- Reply TS
        apply terminal _ _ [([8,3],[]),([9,1],[]),([10,7],[])] (by decide +kernel)
        change _ ≤ ((total ((n+1)+(1+(0))) + 0)+((total ((n+2)+(1+(0))) + 0)+((total ((n+2)+(1+(0))) + 0)+(0))))
        unfold total; ring_nf; omega
      · -- Reply TQ
        apply terminal _ _ [([8],[]),([9,1],[]),([5],[]),([10,7],[])] (by decide +kernel)
        change _ ≤ ((total ((n+1)+(0)) + 0)+((total ((n+2)+(1+(0))) + 0)+((total (1+(0)) + 0)+((total ((n+2)+(1+(0))) + 0)+(0)))))
        unfold total; ring_nf; omega
      · -- Reply XS
        apply terminal _ _ [([8,3],[]),([9,1],[]),([10,6],[]),([7],[])] (by decide +kernel)
        change _ ≤ ((total (n+(1+(0))) + 0)+((total ((n+2)+(1+(0))) + 0)+((total ((n+2)+(1+(0))) + 0)+((total (1+(0)) + 0)+(0)))))
        unfold total; ring_nf; omega
      · -- Reply XZ
        apply terminal _ _ [([8,3],[]),([9],[1,5,6]),([10,7],[])] (by decide +kernel)
        change _ ≤ ((total (n+(1+(0))) + 0)+((total ((n+2)+(0)) + (4*((n+2)+(0))+6))+((total ((n+1)+(1+(0))) + 0)+(0))))
        unfold total; ring_nf; omega
      · -- Reply QZ
        apply terminal _ _ [([8],[]),([9],[1,5,6]),([10,7],[])] (by decide +kernel)
        change _ ≤ ((total ((n+1)+(0)) + 0)+((total ((n+2)+(0)) + (4*((n+2)+(0))+6))+((total ((n+1)+(1+(0))) + 0)+(0))))
        unfold total; ring_nf; omega
    · -- Reply QZ
      have eq : reduce ![0,1,0,1,0,1,1,1,(n+2),(n+2),(n+3)] [3,10] = (![0,1,0,0,0,1,1,1,(n+2),(n+2),(n+2)] : Ty → ℕ) := by
        funext i; fin_cases i <;> rfl
      rw [eq]
      -- Mark XZTr.
      refine @play _ _ [8,10,6,7] [[6,7],[8,7],[8,10]] (3*total n + 14*n + 28) (by decide +kernel) ?_ ?_
      · change _ ≤ 2 * ((n+2)+((n+2)+(1+(1+(0))))) + (3*total n + 14*n + 28)
        unfold total; ring_nf; omega
      intro R h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl
      · -- Reply Tr
        apply terminal _ _ [([8],[]),([9,1],[]),([10,5],[])] (by decide +kernel)
        change _ ≤ ((total ((n+2)+(0)) + 0)+((total ((n+2)+(1+(0))) + 0)+((total ((n+2)+(1+(0))) + 0)+(0))))
        unfold total; ring_nf; omega
      · -- Reply Xr
        apply terminal _ _ [([8,6],[]),([9,1],[]),([10,5],[])] (by decide +kernel)
        change _ ≤ ((total ((n+1)+(1+(0))) + 0)+((total ((n+2)+(1+(0))) + 0)+((total ((n+2)+(1+(0))) + 0)+(0))))
        unfold total; ring_nf; omega
      · -- Reply XZ
        apply terminal _ _ [([8],[]),([9],[1,5,6]),([10,7],[])] (by decide +kernel)
        change _ ≤ ((total ((n+1)+(0)) + 0)+((total ((n+2)+(0)) + (4*((n+2)+(0))+6))+((total ((n+1)+(1+(0))) + 0)+(0))))
        unfold total; ring_nf; omega
  · -- Reply PRb
    have eq : reduce ![1,1,1,1,1,1,1,1,(n+2),(n+2),(n+3)] [2,4,1] = (![1,0,0,1,0,1,1,1,(n+2),(n+2),(n+3)] : Ty → ℕ) := by
      funext i; fin_cases i <;> rfl
    rw [eq]
    -- Mark XZQST.
    refine @play _ _ [8,10,3,5,6] [[6,5],[6,3],[8,5],[8,10],[3,10]] (3*total n + 18*n + 40) (by decide +kernel) ?_ ?_
    · change _ ≤ 2 * ((n+2)+((n+3)+(1+(1+(1+(0)))))) + (3*total n + 18*n + 40)
      unfold total; ring_nf; omega
    intro R h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · -- Reply TS
      apply terminal _ _ [([8,3],[]),([9,0],[]),([10,7],[])] (by decide +kernel)
      change _ ≤ ((total ((n+2)+(1+(0))) + 0)+((total ((n+2)+(1+(0))) + 0)+((total ((n+3)+(1+(0))) + 0)+(0))))
      unfold total; ring_nf; omega
    · -- Reply TQ
      apply terminal _ _ [([8],[]),([9,0],[]),([5],[]),([10,7],[])] (by decide +kernel)
      change _ ≤ ((total ((n+2)+(0)) + 0)+((total ((n+2)+(1+(0))) + 0)+((total (1+(0)) + 0)+((total ((n+3)+(1+(0))) + 0)+(0)))))
      unfold total; ring_nf; omega
    · -- Reply XS
      apply terminal _ _ [([8,3],[]),([9,0],[]),([10,6],[]),([7],[])] (by decide +kernel)
      change _ ≤ ((total ((n+1)+(1+(0))) + 0)+((total ((n+2)+(1+(0))) + 0)+((total ((n+3)+(1+(0))) + 0)+((total (1+(0)) + 0)+(0)))))
      unfold total; ring_nf; omega
    · -- Reply XZ
      have eq : reduce ![1,0,0,1,0,1,1,1,(n+2),(n+2),(n+3)] [8,10] = (![1,0,0,1,0,1,1,1,(n+1),(n+2),(n+2)] : Ty → ℕ) := by
        funext i; fin_cases i <;> rfl
      rw [eq]
      -- Mark XZQST.
      refine @play _ _ [8,10,3,5,6] [[6,5],[6,3],[8,5],[8,10],[3,10]] (3*total n + 14*n + 28) (by decide +kernel) ?_ ?_
      · change _ ≤ 2 * ((n+1)+((n+2)+(1+(1+(1+(0)))))) + (3*total n + 14*n + 28)
        unfold total; ring_nf; omega
      intro R h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · -- Reply TS
        apply terminal _ _ [([8,3],[]),([9,0],[]),([10,7],[])] (by decide +kernel)
        change _ ≤ ((total ((n+1)+(1+(0))) + 0)+((total ((n+2)+(1+(0))) + 0)+((total ((n+2)+(1+(0))) + 0)+(0))))
        unfold total; ring_nf; omega
      · -- Reply TQ
        apply terminal _ _ [([8],[]),([9,0],[]),([5],[]),([10,7],[])] (by decide +kernel)
        change _ ≤ ((total ((n+1)+(0)) + 0)+((total ((n+2)+(1+(0))) + 0)+((total (1+(0)) + 0)+((total ((n+2)+(1+(0))) + 0)+(0)))))
        unfold total; ring_nf; omega
      · -- Reply XS
        apply terminal _ _ [([8,3],[]),([9,0],[]),([10,6],[]),([7],[])] (by decide +kernel)
        change _ ≤ ((total (n+(1+(0))) + 0)+((total ((n+2)+(1+(0))) + 0)+((total ((n+2)+(1+(0))) + 0)+((total (1+(0)) + 0)+(0)))))
        unfold total; ring_nf; omega
      · -- Reply XZ
        apply terminal _ _ [([8,3],[]),([9],[0,5,6]),([10,7],[])] (by decide +kernel)
        change _ ≤ ((total (n+(1+(0))) + 0)+((total ((n+2)+(0)) + (4*((n+2)+(0))+6))+((total ((n+1)+(1+(0))) + 0)+(0))))
        unfold total; ring_nf; omega
      · -- Reply QZ
        apply terminal _ _ [([8],[]),([9],[0,5,6]),([10,7],[])] (by decide +kernel)
        change _ ≤ ((total ((n+1)+(0)) + 0)+((total ((n+2)+(0)) + (4*((n+2)+(0))+6))+((total ((n+1)+(1+(0))) + 0)+(0))))
        unfold total; ring_nf; omega
    · -- Reply QZ
      have eq : reduce ![1,0,0,1,0,1,1,1,(n+2),(n+2),(n+3)] [3,10] = (![1,0,0,0,0,1,1,1,(n+2),(n+2),(n+2)] : Ty → ℕ) := by
        funext i; fin_cases i <;> rfl
      rw [eq]
      -- Mark XZTr.
      refine @play _ _ [8,10,6,7] [[6,7],[8,7],[8,10]] (3*total n + 14*n + 28) (by decide +kernel) ?_ ?_
      · change _ ≤ 2 * ((n+2)+((n+2)+(1+(1+(0))))) + (3*total n + 14*n + 28)
        unfold total; ring_nf; omega
      intro R h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl
      · -- Reply Tr
        apply terminal _ _ [([8],[]),([9,0],[]),([10,5],[])] (by decide +kernel)
        change _ ≤ ((total ((n+2)+(0)) + 0)+((total ((n+2)+(1+(0))) + 0)+((total ((n+2)+(1+(0))) + 0)+(0))))
        unfold total; ring_nf; omega
      · -- Reply Xr
        apply terminal _ _ [([8,6],[]),([9,0],[]),([10,5],[])] (by decide +kernel)
        change _ ≤ ((total ((n+1)+(1+(0))) + 0)+((total ((n+2)+(1+(0))) + 0)+((total ((n+2)+(1+(0))) + 0)+(0))))
        unfold total; ring_nf; omega
      · -- Reply XZ
        apply terminal _ _ [([8],[]),([9],[0,5,6]),([10,7],[])] (by decide +kernel)
        change _ ≤ ((total ((n+1)+(0)) + 0)+((total ((n+2)+(0)) + (4*((n+2)+(0))+6))+((total ((n+1)+(1+(0))) + 0)+(0))))
        unfold total; ring_nf; omega
end SCExpand

namespace SCExpand
open Finset

lemma winH (p : ℕ) : Win ![1,1,1,1,1,1,1,0,p,p,p+1] (3*total p + 14*p + 24) := by
  induction p with
  | succ n ih => exact stepH n ih
  | zero =>
    refine play _ _ [6,2,4] [[6],[2,4]] 18 (by decide +kernel) (by decide +kernel) ?_
    intro R h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · refine play _ _ [10,5,3] [[5],[10,3]] 12 (by decide +kernel) (by decide +kernel) ?_
      intro R h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl
      · apply terminal _ _ [([0,1],[]),([2],[]),([4],[]),([3],[])] <;> decide +kernel
      · apply terminal _ _ [([0,1],[]),([2],[]),([4],[]),([5],[])] <;> decide +kernel
    · apply terminal _ _ [([0,1],[]),([3,5],[]),([6,10],[])] <;> decide +kernel

set_option maxHeartbeats 1000000 in
lemma winB1 : Win (w 1) 48 := by
  intro V ft de G C S l sub en
  have nz (i : Ty) : 1 ≤ w 1 i := (show ∀ j : Ty, 1 ≤ w 1 j by decide +kernel) i
  choose x hx using fun i => card_pos.mp (lt_of_lt_of_le (nz i) (en i))
  have two : 2 ≤ (C 10).card := en 10
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((C 10).erase (x 10)).card by
    rw [card_erase_of_mem (hx 10)]; omega)
  have ⟨different,belongs⟩ := mem_erase.mp hy
  let f : Fin 12 → Ty := ![0,10,2,3,4,1,10,8,9,5,6,7]
  let e (i : Fin 12) := if i = 6 then y else x (f i)
  have own (i) : e i ∈ C (f i) := by
    unfold e
    split
    next h => subst i; exact belongs
    next => exact hx _
  have inj : Function.Injective e := by
    intro i j eq
    have same : f i = f j := by
      by_contra ne
      exact disjoint_left.mp (l.1 _ _ ne) (own i) (eq.symm ▸ own j)
    have cases : ∀ a b, f a = f b → a=b ∨ (a=1 ∧ b=6) ∨ (a=6 ∧ b=1) := by
      unfold f
      decide +kernel
    rcases cases i j same with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h
    · exact (different eq.symm).elim
    · exact (different eq).elim
  let N : Fin 12 → ℕ := ![1312,3648,1408,640,1152,257,3586,1052,1573,330,471,66]
  have map : ∀ i j, (N i).testBit j.val = true →
      i ≠ j ∧ (f i = f j ∨ edge (f i) (f j)) := by
    unfold N f
    decide +kernel
  have edges : ∀ i j, (N i).testBit j.val = true → G.Adj (e i) (e j) := by
    intro i j h
    exact l.2 _ _ (map i j h).2 _ (own i) _ (own j) (inj.ne (map i j h).1)
  have t := (slow_color_twelve_scores G e inj edges).2
  have su : univ.image e ⊆ S := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact sub _ (own i)
  exact Nat.mul_le_mul_left 2 (t.trans (slow_color_aux_mono G _ _ _ _ su le_rfl le_rfl))

lemma winB (n : ℕ) : Win (w (n+1)) (3*total (n+1) + 14*(n+1) + 28) := by
  induction n with
  | zero => exact winB1
  | succ n ih => exact stepB n ih
end SCExpand

theorem slow_color_expanded_block_scores (n : ℕ) :
    let p := n+1
    SCExpand.Win ![1,1,1,1,1,1,1,0,p,p,p+1] (3*SCExpand.total p + 14*p + 24) ∧
      SCExpand.Win (SCExpand.w p) (3*SCExpand.total p + 14*p + 28) := by
  exact ⟨SCExpand.winH (n+1), SCExpand.winB n⟩
