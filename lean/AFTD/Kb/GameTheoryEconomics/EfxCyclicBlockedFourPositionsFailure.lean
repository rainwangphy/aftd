import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxMixedStockMatching
import AFTD.Kb.GameTheoryEconomics.EfxCyclicFragmentReturn
import AFTD.Kb.GameTheoryEconomics.EfxCyclicOfferDecomposition
import AFTD.Kb.GameTheoryEconomics.EfxPriorityDoubleInsertion
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_cyclic_blocked_four_positions_failure

Topic: fair_division   Node: 1f58c04d607d

Provenance: original. Related work: OP-7, IN-3689, line 3. Counterexample to extracting the four consecutive positions of efx_cyclic_three_exchanges from a blocked maximum plan. Compare arXiv:2102.10654, Sections 3 and 4.

There exist strictly positive additive real values u for agents Fin 5 on goods Fin 17, tables X,C,L,Y assigning finite sets of goods to agents, and a map f on the agents with all the following properties. Indices on agents are taken modulo five. Use EfxReach.Table and EfxReach.spare, and the EfxPriorityPool predicates own, win, gets and pass. For any table W, own(u,W,i) means the value of W(i) to i, win(u,W,i,A) means i strictly prefers A to W(i), and gets(u,W,i,A) means win together with the condition that every observer values every single deletion from A at most at her own utility in W. A table W passes (EfxPriorityPool.pass u W) if it is pairwise disjoint and satisfies EFX using its own utilities.
X is pairwise disjoint and envy-free. Its unused pool has exactly two goods and nobody strictly prefers the pool to her own X bundle. EfxRot.Parts u X C L holds. For every i we have X(i) = C(i+1) ∪ L(i), and L(1) has two goods while L(3) has one. For every i, every unused g, every subset T of X(i) augmented by g, and every j, gets(u,X,j,T) holds exactly when T is C(i+1) augmented by g and j=i+1.
The mixed stock plan EfxRot.Plan u X C L Y {0,2} f holds with f(0)=1 and f(2)=4. For every table Z, recipient set I and map p with EfxRot.Plan u X C L Z I p, I is contained in {0,2} and all own utilities in Z are at most their counterparts in Y. There are subsets A of C(1) and D of C(3) with gets(u,Y,3,A ∪ L(3)) but not win(u,Y,1,A ∪ L(3)), and gets(u,Y,1,D ∪ L(3)) but not win(u,Y,3,D ∪ L(3)).
For every agent a, A contained in C(a+1) and T contained in L(a+3), if a+3 strictly prefers A ∪ T to her own X bundle then some observer i distinct from a and a+3 fails EfxRot.covered u X i (A ∪ T), meaning some deletion is worth strictly more than her utility in X. For every W satisfying EfxPriorityPool.pass u W assume the literal disjunction ∀ i, W i = X i ∨ EfxPriorityPool.win u X i (W i). Thus a row receiving an equal-value but different set of goods is forbidden. Each unchanged row must have equality of the actual sets, and each changed row must gain strictly. For every a and b with a < b, if W a = X a and W b = X b, then W i = X i for every i. There exists a table Z satisfying EfxPriorityPool.pass u Z with literal set equality Z 0 = X 0 and EfxPriorityPool.win u X i (Z i) for every i distinct from 0.
-/

namespace EfxBlocked
open Finset EfxReach EfxPriorityPool EfxRot
abbrev B := Finset (Fin 17)
abbrev Tab := Table 5 17
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
def w : Fin 5 → Fin 17 → ℕ :=
  ![![861, 1710, 1, 1, 6827, 2100, 3665, 1, 3, 222, 603, 4, 1, 1, 80, 80, 48],
    ![3352, 6333, 5691, 561, 6554, 1482, 1721, 42, 157, 214, 228, 1, 1221, 56, 294, 294, 287],
    ![6168, 6718, 5465, 4640, 740, 1, 83, 587, 209, 1, 1, 796, 683, 3907, 251, 251, 63],
    ![159, 888, 6799, 6770, 1, 6654, 1, 38, 34, 1, 1, 4, 44, 1, 34, 34, 1],
    ![690, 1, 1, 5080, 5093, 1, 82, 764, 621, 466, 58, 326, 1, 1755, 1199, 1199, 287]]
def u (i : Fin 5) (g : Fin 17) : ℝ := w i g
def cost (i : Fin 5) (A : B) : ℕ := ∑ g ∈ A, w i g
def C : Tab := ![{4},{0,5,6},{1},{2,7},{3,8}]
def L : Tab := ![{9},{10,16},{11},{12},{13}]
def X (i : Fin 5) : B := C (i+1) ∪ L i
def G : B := {14,15}
def S : Finset (Fin 5) := {0,2}
def f : Fin 5 → Fin 5 := ![1,0,4,0,0]
def Y (i : Fin 5) := if i ∈ S then C i ∪ L (f i) else X i
lemma castV (i) (A : B) : val u i A = (cost i A : ℝ) := by
  simp [EfxPriorityPool.val,additive_valuation,cost,u]
lemma old (i) : own u X i = 6848 := by
  have eq : ∀ a, cost a (X a) = 6848 := by decide
  unfold own;rw [castV,eq];norm_num
lemma above (i) (A : B) : win u X i A ↔ 6848 < cost i A := by
  unfold win;rw [old,castV];norm_cast
lemma start (i j) : ¬win u X i (X j) := by
  rw [above]
  exact not_lt_of_ge ((by decide : ∀ a b, cost a (X b) ≤ 6848) i j)
lemma unused : spare X = G := by decide
lemma pool (i) : ¬win u X i (spare X) := by
  rw [above,unused];exact not_lt_of_ge ((by decide : ∀ a, cost a G ≤ 6848) i)
lemma pos (i g) : 0 < u i g :=
  Nat.cast_pos.mpr ((by decide : ∀ a b, 0 < w a b) i g)
lemma asWin (Z : Tab) (i) (A : B) : win u Z i A ↔ cost i (Z i) < cost i A := by
  unfold win own;rw [castV,castV];norm_cast
lemma asSafe (Z : Tab) (A : B) :
    EfxPriorityPool.safe u Z A ↔ ∀ i, ∀ g ∈ A, cost i (A.erase g) ≤ cost i (Z i) := by
  simp only [EfxPriorityPool.safe,own,castV,Nat.cast_le]
lemma cm (i : Fin 5) {A B : Finset (Fin 17)} (h : A ⊆ B) : cost i A ≤ cost i B :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)
lemma cycle (i) (g) (hg : g ∈ spare X) (T : B) (ht : T ⊆ insert g (X i)) (j) :
    gets u X j T ↔ T = insert g (C (i+1)) ∧ j = i + 1 := by
  have gg : g ∈ G := by rw [← unused];exact hg
  have low : ∀ a, ∀ b ∈ G, ∀ t ∈ insert b (C (a+1)), ∀ r,
      cost r ((insert b (X a)).erase t) ≤ 6848 := by decide
  have who : ∀ a, ∀ b ∈ G, ∀ r : Fin 5, 6848 < cost r (insert b (C (a+1))) ↔ r = a + 1 :=
    by decide
  have sub : insert g (C (i+1)) ⊆ insert g (X i) := insert_subset_insert _ subset_union_left
  have gain (r) : win u X r (insert g (C (i+1))) ↔ r = i + 1 := (above _ _).trans (who i g gg r)
  have bound (k t) (ht : t ∈ insert g (C (i+1))) :
      EfxPriorityPool.val u k ((insert g (X i)).erase t) ≤ own u X k := by
    rw [castV,old]
    exact_mod_cast low i g gg t ht k
  constructor
  · rintro ⟨del,want⟩
    have must : insert g (C (i+1)) ⊆ T := by
      intro t tt
      by_contra nt
      exact (not_lt_of_ge ((EfxRot.mono pos j (subset_erase.mpr ⟨ht,nt⟩)).trans
        (bound j t tt))) want
    have eq : T = insert g (C (i+1)) := by
      apply Subset.antisymm _ must
      intro x hx
      by_contra no
      have smaller : insert g (C (i+1)) ⊆ T.erase x := subset_erase.mpr ⟨must,no⟩
      exact (not_lt_of_ge ((EfxRot.mono pos _ smaller).trans (del (i+1) x hx)))
        ((gain _).mpr rfl)
    rw [eq] at want
    exact ⟨eq,(gain _).mp want⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨fun k t ht => (EfxRot.mono pos k (erase_subset_erase t sub)).trans (bound k t ht),
    (gain _).mpr rfl⟩
lemma parts : Parts u X C L := by
  refine ⟨pos,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold is_partial_allocation;decide
  · unfold is_partial_allocation;decide
  · decide
  · rw [unused];decide
  · rw [unused];decide
  · simp only [own,castV,Nat.cast_le];decide
  · simp only [castV,Nat.cast_le];decide
  · simp only [above];decide
  intro i g hg
  refine ⟨insert g (C i),Subset.refl _,?_⟩
  have e : i-1+1 = i := by simp
  have sub : C i ⊆ X (i-1) := by unfold X;rw [e];exact subset_union_left
  exact (cycle (i-1) g hg _ (insert_subset_insert _ sub) i).mpr ⟨by rw [e],e.symm⟩
lemma plan : Plan u X C L Y S f := by
  constructor
  · decide
  · decide
  · simp only [above];decide
  · decide
  · simp only [asSafe];decide

-- At most one seat may use stock j. A deletion which exceeds every
-- other stock option of its observer rules that seat out.
lemma maximum (Z : Tab) (I : Finset (Fin 5)) (p : Fin 5 → Fin 5)
    (q : Plan u X C L Z I p) (i : Fin 5) : own u Z i ≤ own u Y i := by
  have tight (a j : Fin 5) (A : B) (sub : A ⊆ C a ∪ L j)
      (large : cost a (Y a) < cost a A) : A = C a ∪ L j := by
    have del : ∀ r k, ∀ t ∈ C r ∪ L k, cost r ((C r ∪ L k).erase t) ≤ cost r (Y r) :=
      by decide
    refine Subset.antisymm sub ?_
    intro t ht
    by_contra nt
    exact (not_lt_of_ge ((cm a (subset_erase.mpr ⟨sub,nt⟩)).trans (del a j t ht))) large
  have wall : ∀ a : Fin 5, a ≠ 3 → ∀ j, let A := C a ∪ L j;
      cost a (Y a) < cost a A →
      ∃ r, r ≠ a ∧ ∃ g ∈ A, cost r (X r) < cost r (A.erase g) ∧
        ∀ k, k ≠ j → cost r (C r ∪ L k) < cost r (A.erase g) := by decide
  have first (a) (ne : a ≠ 3) : cost a (Z a) ≤ cost a (Y a) := by
    by_contra! big
    have mem : a ∈ I := by
      by_contra no
      rw [q.fixed a no] at big
      exact (not_lt_of_ge (plan.rise a)) ((asWin Y _ _).mpr big)
    have e := tight a _ _ (q.sub _ mem) big
    have w := wall a ne (p a)
    dsimp only at w
    rw [← e] at w
    obtain ⟨r,ra,g,hg,base,upper⟩ := w big
    have le := (asSafe Z _).mp (q.tests a mem) r g hg
    by_cases hr : r ∈ I
    · have diff : p r ≠ p a := fun e => ra (q.distinct _ hr _ mem e)
      exact (not_lt_of_ge (le.trans (cm _ (q.sub _ hr)))) (upper _ diff)
    rw [q.fixed r hr] at le
    exact (not_lt_of_ge le) base
  unfold own
  rw [castV,castV,Nat.cast_le]
  by_cases ne : i ≠ 3
  · exact first _ ne
  have e := not_not.mp ne
  subst i
  by_cases hi : (3 : Fin 5) ∈ I
  · have block : ∀ j, let A := C 3 ∪ L j;
        cost 3 (Y 3) < cost 3 A →
        ∃ r, r ≠ 3 ∧ ∃ g ∈ A, cost r (Y r) < cost r (A.erase g) := by decide
    by_contra! big
    have e := tight _ _ _ (q.sub _ hi) big
    have b := block (p 3)
    dsimp only at b
    rw [← e] at b
    obtain ⟨r,hr,g,hg,bad⟩ := b big
    exact (not_lt_of_ge (((asSafe Z _).mp (q.tests 3 hi) r g hg).trans (first r hr))) bad
  rw [q.fixed _ hi]
  exact le_rfl
lemma opposing :
    ∃ A ⊆ C 1, ∃ D ⊆ C 3,
      gets u Y 3 (A ∪ L 3) ∧ ¬win u Y 1 (A ∪ L 3) ∧
      gets u Y 1 (D ∪ L 3) ∧ ¬win u Y 3 (D ∪ L 3) := by
  refine ⟨{0,5},by decide,{2},by decide,?_⟩
  simp only [gets,asSafe,asWin]
  decide
-- The only possible fourth agent is 3 and the payment must contain
-- 0, 5 and 12. Observer 2 objects when 5 is removed.
lemma blocked (a : Fin 5) (A T : B) (sa : A ⊆ C (a+1)) (st : T ⊆ L (a+3))
    (gain : win u X (a+3) (A ∪ T)) :
    ∃ i, i ≠ a ∧ i ≠ a+3 ∧ ¬ covered u X i (A ∪ T) := by
  have sub := union_subset_union sa st
  have large := (above _ _).mp gain
  have bound : ∀ i : Fin 5, i ≠ 0 → cost (i+3) (C (i+1) ∪ L (i+3)) ≤ 6848 := by decide
  have e : a = 0 := by
    by_contra ne
    exact (not_lt_of_ge ((cm _ sub).trans (bound a ne))) large
  subst a
  have small : ∀ g ∈ ({0,5,12} : B), cost (0+3) ((C (0+1) ∪ L (0+3)).erase g) ≤ 6848 :=
    by decide
  have must : ({0,5,12} : B) ⊆ A ∪ T := by
    intro g hg
    by_contra miss
    exact (not_lt_of_ge ((cm _ (subset_erase.mpr ⟨sub,miss⟩)).trans (small g hg))) large
  refine ⟨2,by decide,by decide,fun test => ?_⟩
  have big : win u X 2 (({0,5,12} : B).erase 5) := (above _ _).mpr (by decide)
  exact (not_lt_of_ge ((EfxRot.mono pos 2 (erase_subset_erase 5 must)).trans
    (test 5 (must (by decide))))) big
def Z : Tab := ![X 0,{4,12},{1,11},{2,7,15},{3,8,14}]
lemma four : pass u Z ∧ Z 0 = X 0 ∧ ∀ i, i ≠ 0 → win u X i (Z i) := by
  refine ⟨⟨?_,?_⟩,rfl,?_⟩
  · unfold is_partial_allocation;decide
  · simp only [castV,Nat.cast_le];decide
  · simp only [above];decide

-- Branch on membership of one item at one seat. Each leaf excludes a
-- gain, exhibits a deletion objection or forces all five old seats.
def row (r : ℕ) : Fin 5 := ⟨r % 5, Nat.mod_lt _ (by decide)⟩
def item (r : ℕ) : Fin 17 := ⟨r % 17, Nat.mod_lt _ (by decide)⟩
def addLow (L : Tab) (i : Fin 5) (g : Fin 17) : Tab :=
  fun k => if k = i then insert g (L k) else L k
def press (H : Tab) (i : Fin 5) (g : Fin 17) : Tab :=
  fun k => if k = i then H k else (H k).erase g
def dropHigh (H : Tab) (i : Fin 5) (g : Fin 17) : Tab :=
  fun k => if k = i then (H k).erase g else H k

-- Ten-bit tags in preorder. Leaves record the old table, a missed gain, or
-- a deletion worth more than the largest possible bundle of its observer.
def leaf (t : ℕ) (L H : Tab) : Bool :=
  if t = 0 then decide (∀ i, L i = X i ∧ H i = X i)
  else if t < 6 then
    let i := row (t-1)
    decide (cost i (H i) ≤ 6848 ∧ ¬ X i ⊆ H i)
  else
    let i := row ((t-6)/85)
    let j := row ((t-6)/17)
    let g := item (t-6)
    decide (g ∈ L j ∧ cost i (H i) < cost i ((L j).erase g))

-- For a fork on (i,g), record the first subtree length only if neither
-- child is a leaf. The two recursive calls check opposite answers.
def yesCode (b t : ℕ) := if t < 516 then b >>> 10 else if t < 601 then b >>> 20 else b >>> 27
def noCode (b t : ℕ) := if t < 516 then b >>> 20 else if t < 601 then b >>> 10
  else b >>> (27 + ((b >>> 10) % 131072))
def check : ℕ → ℕ → Tab → Tab → Bool
  | 0, _, _, _ => false
  | d+1, b, L, H =>
    let t := b % 1024
    if t < 431 then leaf t L H
    else
      let i := row ((t-431)/17)
      let g := item (t-431)
      check d (yesCode b t) (addLow L i g) (press H i g) &&
        check d (noCode b t) L (dropHigh H i g)

lemma sound (Y : Tab) (ok : pass u Y) (h : ∀ i, Y i = X i ∨ win u X i (Y i))
    (d b : ℕ) (L H : Tab) (low : ∀ i, L i ⊆ Y i) (high : ∀ i, Y i ⊆ H i)
    (test : check d b L H = true) : ∀ i, Y i = X i := by
  induction d generalizing b L H with
  | zero => simp [check] at test
  | succ d ih =>
    rw [check] at test
    dsimp only at test
    split at test
    · unfold leaf at test
      split at test
      · intro i
        exact Subset.antisymm ((high i).trans (le_of_eq ((of_decide_eq_true test) i).2))
          ((le_of_eq ((of_decide_eq_true test) i).1.symm).trans (low i))
      split at test
      · have bad := of_decide_eq_true test
        let i := row (b % 1024 - 1)
        rcases h i with same|gain
        · exact (bad.2 (same ▸ high i)).elim
        · exact (not_lt_of_ge ((cm _ (high i)).trans bad.1) ((above _ _).mp gain)).elim
      have bad := of_decide_eq_true test
      let i := row ((b % 1024 - 6)/85)
      let j := row ((b % 1024 - 6)/17)
      let g := item (b % 1024 - 6)
      have le := ok.2 i j g (low j bad.1)
      rw [castV,castV] at le
      exact (not_lt_of_ge ((cm i (erase_subset_erase g (low j))).trans
        ((Nat.cast_le.mp le).trans (cm i (high i)))) bad.2).elim
    · let i := row ((b % 1024 - 431)/17)
      let g := item (b % 1024 - 431)
      obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp test
      by_cases gi : g ∈ Y i
      · refine ih _ _ _ ?_ ?_ yes
        · intro k
          change addLow L i g k ⊆ Y k
          unfold addLow;split
          · next e => subst k;exact insert_subset gi (low _)
          exact low _
        intro k
        change Y k ⊆ press H i g k
        unfold press;split
        · next e =>
          subst k
          exact high _
        next e => exact subset_erase.mpr ⟨high _,fun bad => disjoint_left.mp (ok.1 k i e) bad gi⟩
      refine ih _ _ _ low ?_ no
      intro k
      change Y k ⊆ dropHigh H i g k
      unfold dropHigh;split
      · next e => subst k;exact subset_erase.mpr ⟨high _,gi⟩
      exact high _
def lower (a b i : Fin 5) : B := if i = a ∨ i = b then X i else ∅
def upper (a b i : Fin 5) : B := if i = a ∨ i = b then X i else univ \ (X a ∪ X b)

lemma fixed (W : Tab) (ok : pass u W) (h : ∀ i, W i = X i ∨ win u X i (W i))
    (a b : Fin 5) (ha : W a = X a) (hb : W b = X b)
    (d t : ℕ) (test : check d t (lower a b) (upper a b) = true) : ∀ i, W i = X i := by
  refine sound W ok h d t _ _ ?_ ?_ test
  · intro i
    unfold lower
    split
    · next e => rcases e with e|e <;> subst i <;> simp [ha,hb]
    exact empty_subset _
  intro i
  unfold upper
  split
  · next e => rcases e with e|e <;> subst i <;> simp [ha,hb]
  next e =>
    obtain ⟨ia,ib⟩ := not_or.mp e
    intro x hx
    refine mem_sdiff.mpr ⟨mem_univ _,fun bad => ?_⟩
    rcases mem_union.mp bad with hxa|hxb
    · rw [← ha] at hxa
      exact disjoint_left.mp (ok.1 _ _ ia) hx hxa
    rw [← hb] at hxb
    exact disjoint_left.mp (ok.1 _ _ ib) hx hxb

def trace01 : ℕ := 0x3215d9211d800e3200d32780038d0038b804655f1012453adef0123f011997c40491405162020165600057808578040065553322bc0202caa0032a6d9915e020165500195340119a50ef7bc02f54c008ccbe20248a77bde02486005aa0d32665f0012433adef4ca3f002d51499332f8809219d6f7a651f8016a8901a7504443ba03c3a1805149fb145fa0165701458808567fc557f8527ec517e800dd5580a28c0402c9e028b1010acff8aaff0a2fd0016aab0053d06028a4fd8a2fd00b2b0011a8a014527ec517e80595c008d4480a2940402ca0028b1010acff8aaff0a4fd8016aab4d0057c00490c006541a6802bd4001ea2934015ea000f5120166a0805149fb145fa0165701458808567fc527ec517e800b55580a28c0402c9e028b1010acff8a2fd0011aab0049d06028a4fd8a2fd00b2b0011a8a014527ec517e80595c008d4480a2940402ca0028b1010acff8a4fd8011aab010057c00490c00654180802bd4001ea2804015ea000f5120152a08073143114ee81e6e8800e280164c0123a00c847742f7802f77c038b4038a8034c9e04c9df4c9d900e3200e3100e2d014527ec517e80595c0516202159ff155fe149fb145fa0037556028a30100b2780a2c4042b3fe2abfc28bf4005aaac014f4180a293f628bf402cac0046a2805149fb145fa016570023512028a50100b2800a2c4042b3fe2abfc293f6005aaac0515601612530019506c1bc0c1bbe011ca0805149fb145fa0165701458808557f8527ec517e800b55580a2c4042abfc28bf4c44ac005aa0d88155fe149fb622564d1d9002d504c43c0c43be01cda1c05149fb145fa0165701458808567fc527ec517e800b55580a2c4042b3fe28bf4c3cac005aa0d8714a0161e500019504028a3013112780a2c404293f628bf40046aad88146016224f0019506c40a500b1128268ec8011a8200a0d0ec3bc0c3bbe0301a18111d4400b26024fe7e00c05754917b891798008d47828a68e
lemma ok01 : check 20 trace01 (lower 0 1) (upper 0 1) = true := by decide +kernel

def trace02 : ℕ := 0x11957c404914eb7bc048fc0514a02149fd0165001458808587f4527ec008d5580465b9c0143e01008e51a2e71a2e40011a7a01246008cb73c0287c02011ca345cf345c800234f4ccbe200a7a6802001d000a1f008d1740cb72800653c80468ba067b9e65b9400469e00232dcf00a1f008cf73ccb72800653c001fe9c008d17400289002345d033dcf00194f00119ee780511800ca9c006652cccbe2ccbe00289a500232dce00a1f00804728d173800653d0092300465b9e0143e01008e51a2e7800ca7a665f10049d340141a945780c5780857804577f40b73551def781a3e9800a160164c0123a
lemma ok02 : check 21 trace02 (lower 0 2) (upper 0 2) = true := by decide +kernel

def trace03 : ℕ := 0x465b9a0143e0142e028b1010b0fe80b2b004003a00143e011a2e8196e5000ca79008d1740cf73ccb728008d3c0af018af010af008aefe804c2aa008d17400289002345d033dcf33dcd00234f00093a140232dcf00a1f008cf73ccb72800653c00467b9e014460032a14019945a64f0264ef807188071680a2abfc2cbfa28bf402cae028b1010aaff0b0fe8a2fd0016aab014518040593c028940289005155fe145fa0165700234f000bba1405146010164f00a2400a1f01451808517f40593c008d3c00402b9e014460032a1402114580a2abfc2c3fa28bf402cac005aa2805155fe165fd145fa016574d1e00037512028ab010aafe80b2980a2c4042abfc2c3fa0046aac05156020165301458808557f8006555801fe8501458808557f8587f40595800b545a68f0268ef8077a8201451808517f40593c0516202161fd145fa0023556028a30080b27805128051200a28c0402c9e00329e0014f4280a28c0202c9e014480143e028a3010a2fe80b278011a780080573c0288c006542804228b01451804517f40593c008d4500a28c0428bfa02c9e9a3c0005aa240516202161fd016564d1e04d1df003750403eba18138b4400714035aa6b0164c
lemma ok03 : check 20 trace03 (lower 0 3) (upper 0 3) = true := by decide +kernel

def trace04 : ℕ := 0x1240e7805118050f8050e808cabe20248a0247e02328f880922808cabe2cabe00032a5004651f101245011957c5957c000654a008ca3e20248a0232af8b2af8000ca94003fd0a02328f880922808cabe2cabe00032a5004651f101245011957c5957c000654a001fe85008cd1602328f880922800ca83011957c0048fc88784008d45008cabe20247e443c2443c0005aa2406e1430102a93011957c404914048fc04651f101245011957c5957c000654a001fe9300704ea0232af8809228091f8011a71011947c404914048f8008d39008cabe20248a0247e02328f880922808cabe2cabe00032a5004651f101245011957c5957c000654a008ca3e20248a0232af8b2af8000ca94003fd1602328f880922800ca83011957c0048fc006545008cabe20247e0032a2404014300a6a93011957c404914048fc04651f101245011957c5957c000654a001fe9300704ea02328f8996e5809228091f0016a72481c7023fce80232af8809228091f808ca3e20248a0232af8b2af8000ca94011947c40491404655f1655f0001952802328f880922808cabe2cabe00032a5000ff42808ca3e20248a0032a0c04655f00123f00195140232af88091f800ca89010050c029aa4c04655f1012450123f011947c40491404655f1655f0001952802328f880922808cabe2cabe00032a5004651f10124500195060232af80091f800ca8a011957c4048fc0065448059a86010052602619d004655f1012450123f344047800491404655f1655f00019528007fa4c04655f132e2d012450123f32c04780cb8b804914cb011e032e3400195280093a4c02113a0080e75011947c4d172c04914048f800b53924ce38207a7a011957c0048fc048f8008d3c808cabe20247e0247c00469e0277b3b007138050b80642bbe01c5c01908f0108ef8091f8011a8200e3200d32780038d0038b80232dce00a1f00804728d1738d1720008d3d0092300465b9e0143e01008e51a2e79a2e40011a7a665f10053d34024860232af880922800ccbe2ccbe00032a60028940287c02345d032dca00194f2011a2e819ee7996e50011a7800aad28011a2e80051200468ba067b9e64b9000469e001274280465b9e0143e0119ee7996e5192e40011a78008cf73c0288c006542803828b4c9997c5329140490c008d41a64ccbe0024869947e0046a2932665f1012434ca3f002351205b9a0888011cf012450123f011947c40491404655f1655f00019528007fa4c8833dcf22223001950a44196e71110f9110e8011a8b2200473c8887c04914048f8887848876c01054191002390001ea2888011c8000f512993b002b1a1c11cd43006023be01c5c0232af8809228091f8011a8200c04760003d39196023be65c5a00329d0d1011d93462d00194f46839e67b9c6438e01c6201b69d8038a0171b3580401b84001ea34048e8034c9df00e2e00d327813277d32764008d410071900718807148050b0038e8e
lemma ok04 : check 25 trace04 (lower 0 4) (upper 0 4) = true := by decide +kernel

def trace12 : ℕ := 0x10977c004900048f40540a01401ff3f5fc3e9f90165500375280212ef8009200091e80b280016a66010977c004900048f4686f000b5308d4dd803098084bbe2024800247a02a0701200ff9fafe1f4fc80b2a801ba94010977c404900048f40594000b5330084bbe2024800247a34378005a98404015eb0123f0123d1a1bc18db700374d034b76025699c053f1fb3e9f901655271e8012460124501502805007fcfa7e405954967a0049180540e02401ff3e9f9016553a1f1259e80041534011fa5004015f10124501650010057c4048fc0065558024e66014fa800059389c7a00491804914686f001053080a7d40002c9c4b3d00248a0247e3437831b6e00969a0053ea000164e259e8012460123f191be1a1bc18db700554ce323760491988053f5fc3f1fb01655012460124501502805007fcfd7f005954049180540e02401ff3f5fc016553a1f1003753400f7a506a6f8696f4686f0676ec646e0636dc03f12f80b259d0f79d0f70091e003040091b808cabe20248a75bde0247e02332f88092280a2c40402cac000af010af00800caaa664578040595400654db322bc0402caa0032a6802334a1def7805ea98011997c404914ef7bc0490c00b53096ade0c8df0c8de8c8dd8030680305003048030200b2600c628f
lemma ok12 : check 23 trace12 (lower 1 2) (upper 1 2) = true := by decide +kernel

def trace13 : ℕ := 0x516202016560005780857804006555264f0264ef807188071680a28c0402c9e028b1010aaff0a2fd0011aab014518040593c00654500a28c0402c9e9a3c00046a240516202155fe016564d1e04d1df0037504028a30100b2780a2c40428bf40032aac05146010164f0019514028a30100b27a68f00011a890145880805959347813477c00b5410068a8601c3d10028a30100b2780a2c40428bf40032aac05146010164f0019514028a30100b27a68f00011a890145880805959347813477c00b54100719806da6442db62d5bc00e28191be191bd191b10060d0060a00609006040164c
lemma ok13 : check 22 trace13 (lower 1 3) (upper 1 3) = true := by decide +kernel

def trace14 : ℕ := 0xc8576484760038c8034c9e000e3400e2e011957c404914048fc04665f101245001997c5997c000654a001fe98011997c4049140490c008d41a64ccbe0024860247e0046a2932665f1012430123f00235120203a088877404f143007140091d006993c0993be993b201c6401c6201c5a01c520096a3803211dd00e2d011997c4049140490c038b48877400dd43007140091d006023c00248a01c6401c6201c5a01c520082a3803013080642bba01c5c01808ef80717110ee8011a860123a00e28189b70067cc001908ee96b168091d007140ccdb801ba64191be191bd191bb191b2191b10060d0060a0060900604
lemma ok14 : check 26 trace14 (lower 1 4) (upper 1 4) = true := by decide +kernel

def trace23 : ℕ := 0xa2c4042c3fa02cac01000e80050f80468ba065b9400329e402345d033dcf32dca00234f02bc062bc042bc022bbfa0130aa80232dcf00a1f008cf73ccb72800653c001fe69008d1740cb7286488c577f405954646fc01053400468ba065b94324482bbfa02caa3237e3237c009699c0183402345d000a230165701651008d1740028900594402329cd00a1e00195580093aac02345d000a24008d1740cf73cca724008d3c00467b9e014460032ab402345d000a24008d1740cf73c00653c159018024ea6008d17400288c00655600468ba0014480032aac0451550046539a0143c0119ee7994e4800ca78003fcd2011a2e80051200468ba067b9e67b9a00469e0646fc014f3100402b9c02ca2011a2e800511800caaa195bf191b80053cd00100ae780b2880468ba0014480032aa8656fc656f8646e0017733818fe632d5bc006090060400a160060a0164c
lemma ok23 : check 21 trace23 (lower 2 3) (upper 2 3) = true := by decide +kernel

def trace24 : ℕ := 0x20136000c080247800804da003028050a808cabe20248a0247e01196e70050f8040239468b9c68b9000469e8049180232dcf00a1f00804728d173cd1720008d3d332f88029e9a008007400287c02345d032dca00194f2011a2e819ee7996e50011a78008cb73c0287c0233dcf32dca00194f0007fa7002345d000a24008d1740cf73c00653c00467b9e014460032a7001994b332f8b32f800a26940206d3001196e70050f8040239468b9c00329e8049180232dcf00a1f00804728d173c00653d332f88024e9a0124300aacc201196e78050f80467b9e65b9464b9000469e004655f1012450123f341cf33dce32dca325c8004b4ec31996e70c70f809218011a6100d2cd201196e50c90e8092280468ba065b94324460046a510b6dc646fc0490c01c73400465b943243a0248c011a2e8196e50c9120011a9442db7191bf191be01243007bcce00c1a0232af8809228091f804653920143a011a2e71a2e4000ca7a01246008ca7240287402345cf345c800194f4ccbe20093a680233dcf00a23008d173cd173800653d332f8b32f80029e940101d30011a2e8005118092300468ba0014480032a680490c014f30804653920143a0119ee7992e4000ca78011957c404914048fcd073ccf738ca724c9720012d3b0046539c31c3c02486004698403233480468ba001448011a2e819ee7992e40011a78011957c404914048fcd1740d073ccf738c9720012d3b00464b9c3243a0232af8809228091f9a0e799ee7192e40020a760067cd23199ee78c711809218011a610147cc401194e48050e8092280468ba0014460032a510b6dc656fc646e00490c01c734004653920143a0248c011a2e800512000ca9442db7195bf195be191b801243007bcce098c98cb56ec0182401810274b358501a8f0060a
lemma ok24 : check 23 trace24 (lower 2 4) (upper 2 4) = true := by decide +kernel

def trace34 : ℕ := 0x1185b000604004026e4028780285c02001d000a1f008d1740cb72800653c80468ba067b9e65b9400469e002345d000a24008d1740cf73c00653c001fe85008cb73c0287c0233dcf32dca00194f00119ee780511800ca8500664d2011a2e8196e50c8df8c9118016a68008d1740cb728646fc6489000b5338030680468ba001448011a2e819ee7994e48011a78008d17400289002345d033dcf00194f0007fa100233dcf00a2300194d2011a2e80051200468ba067b9e00329e0646fc01273100468ba00144600329a002345d000a2400194ce02c298c0232dcf00a1f008cf73ccb72800653c00465b9c0143e00329a00232dcf00a1f00194ce00c1a0119ee780511800ca63008cf73c0288c01834008d4280467b9e0144600c1c0046a10047945a64f0264ef807188071680714023de6b004026e4028780285c0389c00b532216db0c0d880302216d8028765e0060a
lemma ok34 : check 25 trace34 (lower 3 4) (upper 3 4) = true := by decide +kernel

lemma rigid (W : Tab) (ok : pass u W) (h : ∀ i, W i = X i ∨ win u X i (W i))
    (a b : Fin 5) (lt : a < b) (ha : W a = X a) (hb : W b = X b) :
    ∀ i, W i = X i := by
  have cert : ∀ a b : Fin 5, a < b → ∃ d t, check d t (lower a b) (upper a b) = true := by
    intro i j ij
    have sub : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 4) := by omega
    rcases sub with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨_,_,ok01⟩
    · exact ⟨_,_,ok02⟩
    · exact ⟨_,_,ok03⟩
    · exact ⟨_,_,ok04⟩
    · exact ⟨_,_,ok12⟩
    · exact ⟨_,_,ok13⟩
    · exact ⟨_,_,ok14⟩
    · exact ⟨_,_,ok23⟩
    · exact ⟨_,_,ok24⟩
    · exact ⟨_,_,ok34⟩
  obtain ⟨d,t,yes⟩ := cert a b lt
  exact fixed W ok h a b ha hb d t yes

end EfxBlocked
open Finset EfxReach EfxPriorityPool EfxRot
open EfxBlocked

theorem efx_cyclic_blocked_four_positions_failure :
    ∃ (u : Fin 5 → Fin 17 → ℝ) (X C L Y : Table 5 17) (f : Fin 5 → Fin 5),
      (∀ i g, 0 < u i g) ∧ is_partial_allocation X ∧ (∀ i j, ¬win u X i (X j)) ∧
      (spare X).card = 2 ∧ (∀ i, ¬win u X i (spare X)) ∧
      Parts u X C L ∧ (∀ i, X i = C (i+1) ∪ L i) ∧ (L 1).card = 2 ∧ (L 3).card = 1 ∧
      (∀ i, ∀ g ∈ spare X, ∀ T ⊆ insert g (X i), ∀ j,
        gets u X j T ↔ T = insert g (C (i+1)) ∧ j = i + 1) ∧
      Plan u X C L Y {0,2} f ∧ f 0 = 1 ∧ f 2 = 4 ∧
      (∀ Z I p, Plan u X C L Z I p → I ⊆ {0,2} ∧ ∀ i, own u Z i ≤ own u Y i) ∧
      (∃ A ⊆ C 1, ∃ D ⊆ C 3,
        gets u Y 3 (A ∪ L 3) ∧ ¬win u Y 1 (A ∪ L 3) ∧
        gets u Y 1 (D ∪ L 3) ∧ ¬win u Y 3 (D ∪ L 3)) ∧
      (∀ a, ∀ A ⊆ C (a+1), ∀ T ⊆ L (a+3), win u X (a+3) (A ∪ T) →
        ∃ i, i ≠ a ∧ i ≠ a+3 ∧ ¬ covered u X i (A ∪ T)) ∧
      (∀ W, pass u W → (∀ i, W i = X i ∨ win u X i (W i)) →
        ∀ a b, a < b → W a = X a → W b = X b → ∀ i, W i = X i) ∧
      ∃ Z, pass u Z ∧ Z 0 = X 0 ∧ ∀ i, i ≠ 0 → win u X i (Z i) := by
  refine ⟨u,X,C,L,Y,f,pos,?_,start,?_,pool,parts,fun _ => rfl,by decide,by decide,
    cycle,plan,rfl,rfl,?_,opposing,fun a A hA T hT => blocked a A T hA hT,rigid,Z,four⟩
  · unfold is_partial_allocation;decide
  · rw [unused];decide
  intro W I p q
  refine ⟨?_,maximum W I p q⟩
  intro i hi
  by_contra no
  have e := plan.fixed i no
  have le := maximum W I p q i
  unfold own at le
  rw [e] at le
  exact (not_lt_of_ge le) (q.gains _ hi)
