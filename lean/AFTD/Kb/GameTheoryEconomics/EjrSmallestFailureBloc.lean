import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrCampSubstitution
import AFTD.Kb.GameTheoryEconomics.EjrCampClock
import AFTD.Kb.GameTheoryEconomics.EjrCampSlots
import AFTD.Kb.GameTheoryEconomics.EjrRankingFromCores
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_smallest_failure_bloc

Topic: social_choice   Node: 907218b3142b

Provenance: helper lemma. IN-3637. OP-22, arXiv:2007.01795 §7.1 Question 2. All-prefix approval rankings by recursive voter partitions. The two adjacent sizes of arXiv:2302.01989 Proposition 8 and the single-size Droop-EJR+ guarantee in arXiv:2508.00811 Theorem 1 do not require one ranking at every size. The general question remains open in arXiv:2612.35194 pp. 2 and 19.

Fix positive n and any m. Suppose an approval profile has no ranking satisfying ordinary EJR at every prefix, and minimizes the number of missing approvals among such profiles at these dimensions. Consider any bloc containing two different ballots such that each candidate approved both inside and outside the bloc is approved by all its members. After deleting its unanimous candidates, the bloc has no nested plan meeting the strict quota condition at every prefix.
-/

namespace EJRCampHare
open Finset EJRCamp
def share (N a k : ℕ) := k*a/N

def represented {n m : ℕ} (A : Fin n → Finset (Fin m)) (S : Finset (Fin n))
    (N k : ℕ) (W : Finset (Fin m)) : Prop :=
  ∀ l : ℕ, 1 ≤ l → ∀ G ⊆ S, l*N ≤ k*G.card → l ≤ (common A G).card →
    ∃ i ∈ G, l ≤ (A i ∩ W).card

def plan {n m : ℕ} (A : Fin n → Finset (Fin m)) (S : Finset (Fin n)) : Prop :=
  ∃ U : ℕ → Finset (Fin m), Monotone U ∧ ∀ k, k ≤ m →
    (U k).card ≤ k ∧ represented A S S.card k (U k)

lemma growShare (N a : ℕ) : Monotone (share N a) :=
  fun _ _ h => Nat.div_le_div_right (Nat.mul_le_mul_right a h)

lemma leShare {N a k l : ℕ} (hn : 0 < N) (due : l*N ≤ k*a) :
    l ≤ share N a k := (Nat.le_div_iff_mul_le hn).mpr due

lemma fits {N a k : ℕ} (hn : 0 < N) (ha : a ≤ N) : share N a k ≤ k := by
  have e := Nat.mul_le_mul_left k ha
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hn).mpr (e.trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hn)))

lemma residual {N a k l b g : ℕ} (hn : 0 < N) (ga : g ≤ a)
    (due : l*N ≤ k*g) (lb : b < l) :
    (l-b)*a < (share N a k-b+1)*g := by
  have pos : 0 < g := Nat.pos_of_mul_pos_left
    ((Nat.mul_pos ((Nat.zero_le b).trans_lt lb) hn).trans_le due)
  have le := leShare hn (due.trans (Nat.mul_le_mul_left _ ga))
  have clock : k*a < (share N a k+1)*N :=
    (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)
  have h : l*a < (share N a k+1)*g := by
    by_contra! rev
    linarith only [Nat.mul_le_mul_right N rev, Nat.mul_le_mul_right a due,
      Nat.mul_lt_mul_of_pos_right clock pos]
  have g1 := Nat.sub_add_cancel lb.le
  have g2 := Nat.sub_add_cancel (lb.le.trans le)
  linarith only [h,congrArg (fun r => r*a) g1,congrArg (fun r => r*g) g2,Nat.mul_le_mul_left b ga]

lemma adjust {n m N : ℕ} {S : Finset (Fin n)} {A : Fin n → Finset (Fin m)}
    (hn : 0 < N) (ha : S.card ≤ N) (D : Finset (Fin m)) (allD : ∀ i ∈ S, D ⊆ A i)
    (inside : ready (fun i => A i \ D) S)
    (T : Finset (Fin m)) (dt : D ⊆ T) (cover : ∀ i ∈ S, A i ⊆ T)
    (q : ℕ → ℕ) (mq : Monotone q) (qq : ∀ k, k ≤ m → min (share N S.card k) T.card ≤ q k)
    (P : ℕ → Finset (Fin m)) (grow : Monotone P) :
    ∃ V : ℕ → Finset (Fin m), Monotone V ∧ ∀ k, k ≤ m →
      (V k \ P k).card ≤ q k - (D ∩ P k).card ∧
      min (q k) D.card ≤ (D ∩ V k).card ∧ represented A S N k (V k) := by
  classical
  obtain ⟨W,mw,ok⟩ := inside
  let r := fun k => share N S.card k - D.card
  have mr : Monotone r := fun _ _ lt => Nat.sub_le_sub_right (growShare N S.card lt) _
  obtain ⟨U,mu,us⟩ := ejr_camp_slots q mq P D grow
  let V := fun k => U k ∪ ((W (r k) ∩ T) \ D)
  refine ⟨V,fun _ _ h => union_subset_union (mu h)
    (sdiff_subset_sdiff (inter_subset_inter (mw (mr h)) Subset.rfl) Subset.rfl),?_⟩
  intro k km
  have small : r k ≤ m :=
    (Nat.sub_le _ _).trans ((fits hn ha).trans km)
  obtain ⟨cost,hit⟩ := ok _ small
  obtain ⟨sub,siz,extra⟩ := us k km
  have bound := qq k km
  have dtc := card_le_card dt
  refine ⟨?_,siz.trans (card_le_card (show U k ⊆ D ∩ V k from
    fun _ h => mem_inter.mpr ⟨sub h,mem_union_left _ h⟩)),?_⟩
  · by_cases low : q k < D.card
    · have z : W (r k) = ∅ := card_eq_zero.mp (by change (W (r k)).card ≤ share N S.card k - D.card at cost; omega)
      simpa [V,z] using extra
    have cover' : V k \ P k ⊆ (D \ P k) ∪ ((W (r k) ∩ T) \ D) := by
      intro c hc
      obtain ⟨cv,cp⟩ := mem_sdiff.mp hc
      rcases mem_union.mp cv with cu|cw
      · exact mem_union_left _ (mem_sdiff.mpr ⟨sub cu,cp⟩)
      exact mem_union_right _ cw
    apply (card_le_card cover').trans ((card_union_le _ _).trans ?_)
    have u := card_sdiff_add_card_inter D (P k)
    have w1 := card_le_card (show ((W (r k) ∩ T) \ D) ⊆ W (r k) from
      sdiff_subset.trans inter_subset_left)
    have w2 := card_le_card (show ((W (r k) ∩ T) \ D) ⊆ T \ D from
      sdiff_subset_sdiff inter_subset_right Subset.rfl)
    rw [card_sdiff_of_subset dt] at w2
    change (W (r k)).card ≤ share N S.card k - D.card at cost
    omega
  intro l hl G gs due many
  have le := card_le_card gs
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.mul_pos hl hn).trans_le due))
  have large : l ≤ q k := by
    have c : common A G ⊆ T := fun _ h => cover i (gs hi) ((mem_filter.mp h).2 i hi)
    exact (le_min (leShare hn (due.trans (Nat.mul_le_mul_left _ le)))
      (many.trans (card_le_card c))).trans bound
  by_cases lb : l ≤ D.card
  · refine ⟨i,hi,(le_min large lb).trans (siz.trans (card_le_card ?_))⟩
    exact fun c cu => mem_inter.mpr ⟨allD i (gs hi) (sub cu),mem_union_left _ cu⟩
  have rem : l-D.card ≤ (common (fun i => A i \ D) G).card := by
    have e : common A G \ D ⊆ common (fun i => A i \ D) G := by
      intro c h
      obtain ⟨u,v⟩ := mem_sdiff.mp h
      exact mem_filter.mpr ⟨mem_univ _,fun i gi => mem_sdiff.mpr ⟨(mem_filter.mp u).2 i gi,v⟩⟩
    exact le_trans (Nat.sub_le_sub_right many D.card)
      ((le_card_sdiff _ _).trans (card_le_card e))
  obtain ⟨i,hi,rep⟩ := hit (l-D.card) (by omega) G gs
    (residual hn le due (lt_of_not_ge lb)) rem
  have eq := eq_of_subset_of_card_le sub (by omega)
  let B := (A i \ D) ∩ W (r k)
  have sep : Disjoint D B :=
    disjoint_left.mpr fun _ dc bc => (mem_sdiff.mp (mem_inter.mp bc).1).2 dc
  have big : D ∪ B ⊆ A i ∩ V k := by
    intro c cc
    rcases mem_union.mp cc with dc|bc
    · exact mem_inter.mpr ⟨allD i (gs hi) dc,mem_union_left _ (eq.symm ▸ dc)⟩
    obtain ⟨s,t⟩ := mem_inter.mp bc
    exact mem_inter.mpr ⟨(mem_sdiff.mp s).1,mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨t,cover i (gs hi) (mem_sdiff.mp s).1⟩,(mem_sdiff.mp s).2⟩)⟩
  refine ⟨i,hi,le_trans ?_ (card_le_card big)⟩
  rw [card_union_of_disjoint sep]
  change l-D.card ≤ B.card at rep
  omega

lemma replaceBloc {n m : ℕ} {S B : Finset (Fin n)} {A : Fin n → Finset (Fin m)}
    (hs : 0 < S.card) (bs : B ⊆ S) (D T : Finset (Fin m)) (dt : D ⊆ T)
    (inc : ∀ i ∈ B, D ⊆ A i ∧ A i ⊆ T)
    (sep : ∀ i ∈ S, i ∉ B → A i ∩ T ⊆ D)
    (inside : ready (fun i => A i \ D) B)
    (outer : plan (fun i => if i ∈ B then T else A i) S) :
    plan A S := by
  classical
  by_cases empty : B = ∅
  · simpa [empty] using outer
  let A' := fun i => if i ∈ B then T else A i
  obtain ⟨U,mu,good⟩ := outer
  let q := fun k => (T ∩ U k).card
  have mq : Monotone q := fun _ _ lt => card_le_card (inter_subset_inter Subset.rfl (mu lt))
  have due (k) (km : k ≤ m) : min (share S.card B.card k) T.card ≤ q k := by
    let l := min (share S.card B.card k) T.card
    by_cases e : 1 ≤ l
    · have a : l*S.card ≤ k*B.card :=
        (Nat.le_div_iff_mul_le hs).mp
          (show l ≤ k*B.card/S.card from min_le_left _ _)
      have sub : T ⊆ common A' B := by
        intro c hc
        exact mem_filter.mpr ⟨mem_univ _,fun i ib => by simpa only [A',if_pos ib] using hc⟩
      obtain ⟨i,ib,z⟩ := (good k km).2 l e B bs a
        ((min_le_right _ _).trans (card_le_card sub))
      simp only [if_pos ib] at z
      exact z
    exact (show l = 0 by omega).le.trans (Nat.zero_le _)
  let P := fun k => U k \ (T \ D)
  have mp : Monotone P := fun _ _ lt => sdiff_subset_sdiff (mu lt) Subset.rfl
  obtain ⟨V,mv,ok⟩ := adjust hs (card_le_card bs) D
    (fun i hi => (inc i hi).1) inside T dt (fun i hi => (inc i hi).2) q mq due P mp
  refine ⟨fun k => P k ∪ V k,fun _ _ h => union_subset_union (mp h) (mv h),?_⟩
  intro k km
  obtain ⟨budget,out⟩ := good k km
  obtain ⟨cost,extra,sat⟩ := ok k km
  constructor
  · have diff : (T ∩ U k) \ (D ∩ P k) = U k ∩ (T \ D) := by
      ext c
      simp only [P,mem_sdiff,mem_inter]
      tauto
    have eq := card_sdiff_add_card_inter (U k) (T \ D)
    have room' := le_card_sdiff (D ∩ P k) (T ∩ U k)
    rw [diff] at room'
    have cv : P k ∪ V k ⊆ P k ∪ (V k \ P k) := by
      intro c h
      by_cases x : c ∈ P k
      · exact mem_union_left _ x
      exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_union.mp h).resolve_left x,x⟩)
    refine (card_le_card cv).trans ((card_union_le _ _).trans ?_)
    change (P k).card + _ ≤ k
    change (P k).card + _ = _ at eq
    unfold q at cost
    omega
  intro l hl G gs a many
  by_cases gb : G ⊆ B
  · obtain ⟨i,ig,rep⟩ := sat l hl G gb a many
    exact ⟨i,ig,rep.trans (card_le_card (inter_subset_inter Subset.rfl subset_union_right))⟩
  have sm : common A G ⊆ common A' G := by
    intro c h
    refine mem_filter.mpr ⟨mem_univ _,fun i gi => ?_⟩
    have x := (mem_filter.mp h).2 i gi
    by_cases ib : i ∈ B
    · simpa [A',ib] using (inc i ib).2 x
    simpa [A',ib] using x
  obtain ⟨i,gi,rep⟩ := out l hl G gs a (many.trans (card_le_card sm))
  refine ⟨i,gi,?_⟩
  by_cases ib : i ∈ B
  · simp only [if_pos ib] at rep
    obtain ⟨j,jg,jb⟩ := not_subset.mp gb
    have small : common A G ⊆ D := by
      intro c cc
      have p := (mem_filter.mp cc).2
      exact sep j (gs jg) jb (mem_inter.mpr ⟨p j jg,(inc i ib).2 (p i gi)⟩)
    exact ((le_min rep (many.trans (card_le_card small))).trans extra).trans
      (card_le_card (inter_subset_inter (inc i ib).1 subset_union_right))
  simp only [if_neg ib] at rep
  apply rep.trans
  apply card_le_card
  intro c h
  obtain ⟨ci,cu⟩ := mem_inter.mp h
  exact mem_inter.mpr ⟨ci,mem_union_left _ (mem_sdiff.mpr ⟨cu,fun z =>
    (mem_sdiff.mp z).2 (sep i (gs gi) ib (mem_inter.mpr ⟨ci,(mem_sdiff.mp z).1⟩))⟩)⟩
def fails {n m : ℕ} (A : Fin n → Finset (Fin m)) :=
  ¬ ∃ σ : Equiv.Perm (Fin m), ∀ k, k ≤ m →
      is_ejr_committee A k (univ.filter fun c => (σ c).val < k)

lemma equivalent {n m : ℕ} (A : Fin n → Finset (Fin m)) :
    fails A ↔ ¬plan A univ := by
  unfold fails
  apply not_congr
  constructor
  · rintro ⟨σ,h⟩
    refine ⟨fun k => univ.filter fun c => (σ c).val < k,?_,?_⟩
    · exact fun _ _ lt _ hc => mem_filter.mpr
        ⟨mem_univ _,((mem_filter.mp hc).2.trans_le lt)⟩
    intro k km
    refine ⟨(h k km).1.le,?_⟩
    intro l hl G _ due many
    apply (h k km).2 l hl G
    exact ⟨by simpa only [card_univ,Fintype.card_fin,mul_comm k] using due,many⟩
  rintro ⟨U,mu,v⟩
  obtain ⟨σ,h⟩ := ejr_ranking_from_cores A (fun _ => True) U mu
    (fun k km => (v k km).1) (fun k km _ l hl G cl =>
      (v k km).2 l hl G (subset_univ _) (by simpa only [card_univ,Fintype.card_fin,mul_comm k] using cl.1) cl.2)
  exact ⟨σ,fun k km => h k km trivial⟩

def missing {n m : ℕ} (A : Fin n → Finset (Fin m)) :=
  ∑ i, (m - (A i).card)

end EJRCampHare
open EJRCampHare Finset EJRCamp
set_option maxHeartbeats 900000

theorem ejr_smallest_failure_bloc {n m : ℕ} (hn : 0 < n) (A : Fin n → Finset (Fin m))
    (bad : fails A) (least : ∀ F : Fin n → Finset (Fin m), fails F → missing A ≤ missing F)
    (B : Finset (Fin n)) (diff : ∃ i ∈ B, ∃ j ∈ B, A i ≠ A j)
    (sep : ∀ i ∈ B, ∀ v ∉ B, ∀ c ∈ A i ∩ A v, ∀ j ∈ B, c ∈ A j) :
    ¬ready (fun i => A i \ common A B) B := by
  classical
  intro h
  let T := B.biUnion A
  let D := common A B
  obtain ⟨i,bi,j,bj,ne⟩ := diff
  have inc (v) (vb : v ∈ B) : D ⊆ A v ∧ A v ⊆ T :=
    ⟨fun _ hc => (mem_filter.mp hc).2 v vb,fun _ hc => mem_biUnion.mpr ⟨v,vb,hc⟩⟩
  have ext (v) (_ : v ∈ (univ : Finset (Fin n))) (nv : v ∉ B) : A v ∩ T ⊆ D := by
    intro c cc
    obtain ⟨cv,ct⟩ := mem_inter.mp cc
    obtain ⟨u,ub,cu⟩ := mem_biUnion.mp ct
    exact mem_filter.mpr ⟨mem_univ _,sep u ub v nv c (mem_inter.mpr ⟨cu,cv⟩)⟩
  let H := fun i => if i ∈ B then T else A i
  have cover (v) : A v ⊆ H v := by
    by_cases vb : v ∈ B
    · simpa only [H,if_pos vb] using (inc v vb).2
    simp [H,vb]
  have strict : ∃ v ∈ B, A v ⊂ H v := by
    by_contra! no
    have same (v) (vb : v ∈ B) : A v = T := by
      have eq := Subset.antisymm (cover v) (by by_contra u; exact no v vb ⟨cover v,u⟩)
      simpa only [H,if_pos vb] using eq
    exact ne ((same i bi).trans (same j bj).symm)
  have dec : missing H < missing A := by
    unfold missing
    apply Finset.sum_lt_sum
    · exact fun v _ => Nat.sub_le_sub_left (card_le_card (cover v)) m
    obtain ⟨v,_,lt⟩ := strict
    have sm : (H v).card ≤ m := by simpa using card_le_univ (H v)
    have l := card_lt_card lt
    exact ⟨v,mem_univ _,by omega⟩
  have pos : 0 < (univ : Finset (Fin n)).card := by simpa using hn
  have outer : plan H univ := by
    by_contra no
    exact dec.not_ge (least H ((equivalent H).mpr no))
  exact (equivalent A).mp bad (replaceBloc pos (subset_univ B) D T
    ((inc i bi).1.trans (inc i bi).2) inc ext h outer)
