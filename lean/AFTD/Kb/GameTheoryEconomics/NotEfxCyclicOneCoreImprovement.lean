import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxMixedStockSink
import AFTD.Kb.GameTheoryEconomics.EfxPriorityDoubleInsertion
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxCyclicOfferDecomposition

/-!
# not_efx_cyclic_one_core_improvement

Topic: fair_division   Node: 4b91ad10b737

Provenance: original. Related work: OP-7, IN-3667, line 3. Test of the matching restriction suggested by efx_cyclic_offer_decomposition. Compare arXiv:2102.10654, Sections 3 and 4. Experiments 96070, 96076 and 96088.

The following universal assertion is false. For each natural m, use agents Fin 5 with indices modulo five, goods Fin m, real additive values v, two tables A and C assigning finite sets of goods to agents, and a good a(i) for every i. Write spare A for the goods not in any A(i). Here win v A i S means exactly that i's value for S exceeds i's value for A(i). The stronger predicate gets v A i S means win v A i S together with the requirement that every observer k values every one-good deletion from S at most as much as A(k). Write pass v W for pairwise disjoint seats W(i) satisfying partial EFX, where each observer k covers every one-good deletion from every W(i) at the value of W(k).
Assume every value of a single good is positive, A has pairwise disjoint seats, win v A i (A(j)) never holds for any i,j, spare A has two goods and win v A i (spare A) never holds. Each A(i) consists of C(i) and the additional good a(i) outside C(i). For every i, spare good g, subset T of A(i) augmented by g, and agent j, gets v A j T holds if and only if T consists of C(i) and g and j equals i+1. There exists a set J of exactly four agents such that for each j in J the condition EfxRot.orderly holds for the cores i ↦ C(i−1) and stocks i ↦ {a(i)}. This means that in every nonempty set of agents there is one i such that every other agent k in that set covers, at the value of A(k), every deletion of a good in C(i−1) from C(i−1) augmented by a(j). Finally assume there exists W with pass v W and win v A i (W(i)) for every i.
The assertion being negated concludes that some table Y satisfies pass v Y, each i either has Y(i) equal to A(i) or satisfies win v A i (Y(i)), some i satisfies win v A i (Y(i)), and for each i there exists a donor d with Y(i) contained in the union of C(d), spare A and all the goods a(k).
-/

namespace EfxRot16
open Finset EfxReach EfxPriorityPool
abbrev B := Finset (Fin 16)
def w : Fin 5 → Fin 16 → ℕ :=
  ![![807,738,661,661,847,26,11,1,1,12,93,1,65,1,11,11],
   ![510,830,781,678,678,168,168,48,51,3,26,1,98,6,22,22],
   ![761,854,844,819,766,1,1,6,6,2,1,6,18,54,6,6],
   ![590,591,600,660,591,175,1,217,69,3,35,1,127,7,46,46],
   ![244,702,684,663,710,171,137,12,60,11,4,1,45,146,134,134]]
def u (i : Fin 5) (g : Fin 16) : ℝ := w i g
def cost (i : Fin 5) (A : B) : ℕ := ∑ g ∈ A, w i g
def F : Table 5 16 := ![{0,5,6}, {1}, {2,7}, {3,8}, {4}]
def l : Fin 5 → Fin 16 := ![9,10,11,12,13]
def X (i : Fin 5) : B := insert (l i) (F i)
def Z : Table 5 16 := ![{4,5}, {2,12}, {1,11}, {3,7}, {0,6,8,9,13,14,15}]
def G : B := {14,15}
def E : B := {9,10,11,12,13,14,15}
lemma castV (i) (S : B) : val u i S = (cost i S : ℝ) := by
  simp [EfxPriorityPool.val,additive_valuation,cost,u]
lemma old (i) : own u X i = 856 := by
  have eq : ∀ a, cost a (X a) = 856 := by decide
  unfold own;rw [castV,eq];norm_num
lemma above (i) (A : B) : win u X i A ↔ 856 < cost i A := by
  unfold win;rw [old,castV];norm_cast
lemma start (i j) : ¬win u X i (X j) := by
  rw [above]
  exact not_lt_of_ge ((by decide : ∀ a b, cost a (X b) ≤ 856) i j)
lemma unused : spare X = G := by decide
lemma pool (i) : ¬win u X i (spare X) := by
  rw [above,unused];exact not_lt_of_ge ((by decide : ∀ a, cost a G ≤ 856) i)
lemma pos (i g) : 0 < u i g :=
  Nat.cast_pos.mpr ((by decide : ∀ a b, 0 < w a b) i g)
lemma opened : pass u Z ∧ ∀ i, win u X i (Z i) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · unfold is_partial_allocation;decide
  · have h : ∀ i j, ∀ g ∈ Z j, cost i ((Z j).erase g) ≤ cost i (Z i) := by decide
    intro i j g hg;rw [castV,castV];exact Nat.cast_le.mpr (h i j g hg)
  intro i;rw [above]
  exact (by decide : ∀ a, 856 < cost a (Z a)) i

set_option maxHeartbeats 3400000
set_option maxRecDepth 3500
lemma cycle (i) (g) (hg : g ∈ spare X) (T : B) (ht : T ⊆ insert g (X i)) (j) :
    gets u X j T ↔ T = insert g (F i) ∧ j = i + 1 := by
  have gg : g ∈ G := by rw [← unused];exact hg
  have low : ∀ a, ∀ b ∈ G, ∀ t ∈ insert b (F a), ∀ r,
      cost r ((insert b (X a)).erase t) ≤ 856 := by decide
  have who : ∀ a, ∀ b ∈ G, ∀ r : Fin 5, 856 < cost r (insert b (F a)) ↔ r = a + 1 :=
    by decide
  have sub : insert g (F i) ⊆ insert g (X i) := insert_subset_insert _ (subset_insert _ _)
  have gain (r) : win u X r (insert g (F i)) ↔ r = i + 1 := (above _ _).trans (who i g gg r)
  have bound (k t) (ht : t ∈ insert g (F i)) :
      EfxPriorityPool.val u k ((insert g (X i)).erase t) ≤ own u X k := by
    rw [castV,old]
    exact_mod_cast low i g gg t ht k
  constructor
  · rintro ⟨del,want⟩
    have must : insert g (F i) ⊆ T := by
      intro t tt
      by_contra nt
      exact (not_lt_of_ge ((EfxRot.mono pos j (subset_erase.mpr ⟨ht,nt⟩)).trans
        (bound j t tt))) want
    have eq : T = insert g (F i) := by
      apply Subset.antisymm _ must
      intro x hx
      by_contra no
      have smaller : insert g (F i) ⊆ T.erase x := subset_erase.mpr ⟨must,no⟩
      exact (not_lt_of_ge ((EfxRot.mono pos _ smaller).trans (del (i+1) x hx)))
        ((gain _).mpr rfl)
    rw [eq] at want
    exact ⟨eq,(gain _).mp want⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨fun k t ht => (EfxRot.mono pos k (erase_subset_erase t sub)).trans (bound k t ht),
    (gain _).mpr rfl⟩
-- Four stocks even have a common topological order for core-deletion objections.
def rank : Fin 5 → ℕ := ![1,0,1,0,0]
lemma four : ∃ J : Finset (Fin 5), J.card = 4 ∧ ∀ j ∈ J,
    EfxRot.orderly u X (fun i => F (i-1)) (fun i => {l i}) j := by
  let J : Finset (Fin 5) := {0,1,2,4}
  have test : ∀ j ∈ J, ∀ i k, k ≠ i → rank k ≤ rank i →
      ∀ g ∈ F (i-1), cost k ((F (i-1) ∪ {l j}).erase g) ≤ 856 := by decide
  refine ⟨J,by decide,?_⟩
  intro j hj D hd
  obtain ⟨i,hi,top⟩ := D.exists_max_image rank hd
  refine ⟨i,hi,?_⟩
  intro k hk ne g hg
  rw [old,castV]
  exact_mod_cast test j hj i k ne (top k hk) g hg

-- Lower and upper bounds on the five unknown bundles. A key determines
-- which of the five cores may supply this bundle, even if the core is split.
abbrev Tab := Table 5 16
def row (r : ℕ) : Fin 5 := ⟨r % 5, Nat.mod_lt _ (by decide)⟩
def item (r : ℕ) : Fin 16 := ⟨r % 16, Nat.mod_lt _ (by decide)⟩
def cap (g : Fin 16) : B := if g.val < 5 then F (row g.val) ∪ E else univ
def addLow (L : Tab) (i : Fin 5) (g : Fin 16) : Tab :=
  fun k => if k = i then insert g (L k) else L k
def press (H : Tab) (i : Fin 5) (g : Fin 16) : Tab :=
  fun k => if k = i then H k ∩ cap g else (H k).erase g
def dropHigh (H : Tab) (i : Fin 5) (g : Fin 16) : Tab :=
  fun k => if k = i then (H k).erase g else H k

-- Ten-bit tags in preorder. Leaves record the old table, a missed gain, or
-- a deletion worth more than the largest possible bundle of its observer.
def leaf (t : ℕ) (L H : Tab) : Bool :=
  if t = 0 then decide (∀ i, L i = X i ∧ H i = X i)
  else if t < 6 then
    let i := row (t-1)
    decide (cost i (H i) ≤ 856 ∧ ¬ X i ⊆ H i)
  else
    let i := row ((t-6)/80)
    let j := row ((t-6)/16)
    let g := item (t-6)
    decide (g ∈ L j ∧ cost i (H i) < cost i ((L j).erase g))

-- For a fork on (i,g), record the first subtree length only if neither
-- child is a leaf. The two recursive calls check opposite answers.
def yesCode (b t : ℕ) := if t < 486 then b >>> 10 else if t < 566 then b >>> 20 else b >>> 27
def noCode (b t : ℕ) := if t < 486 then b >>> 20 else if t < 566 then b >>> 10
  else b >>> (27 + ((b >>> 10) % 131072))
def check : ℕ → ℕ → Tab → Tab → Bool
  | 0, _, _, _ => false
  | d+1, b, L, H =>
    let t := b % 1024
    if t < 406 then leaf t L H
    else
      let i := row ((t-406)/16)
      let g := item (t-406)
      check d (yesCode b t) (addLow L i g) (press H i g) &&
        check d (noCode b t) L (dropHigh H i g)

lemma cm (i : Fin 5) {A B : Finset (Fin 16)} (h : A ⊆ B) : cost i A ≤ cost i B :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

lemma sound (Y : Tab) (ok : pass u Y) (h : ∀ i, Y i = X i ∨ win u X i (Y i))
    (shape : ∀ i, ∃ j, Y i ⊆ F j ∪ E)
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
      let i := row ((b % 1024 - 6)/80)
      let j := row ((b % 1024 - 6)/16)
      let g := item (b % 1024 - 6)
      have le := ok.2 i j g (low j bad.1)
      rw [castV,castV] at le
      exact (not_lt_of_ge ((cm i (erase_subset_erase g (low j))).trans
        ((Nat.cast_le.mp le).trans (cm i (high i)))) bad.2).elim
    · let i := row ((b % 1024 - 406)/16)
      let g := item (b % 1024 - 406)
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
          obtain ⟨j,sub⟩ := shape i
          have cut : ∀ j, ∀ g ∈ F j ∪ E, F j ∪ E ⊆ cap g := by decide
          exact subset_inter (high i) (sub.trans (cut j _ (sub gi)))
        next e => exact subset_erase.mpr ⟨high _,fun bad => disjoint_left.mp (ok.1 k i e) bad gi⟩
      refine ih _ _ _ low ?_ no
      intro k
      change Y k ⊆ dropHigh H i g k
      unfold dropHigh;split
      · next e => subst k;exact subset_erase.mpr ⟨high _,gi⟩
      exact high _
def trace16 : ℕ := 0x28a6f28a6ef80500004fe809110a6f000b1a00b1980b1600a29bc628bc2263b825bde024400243c25bc00096a08058ac058980381c036d8027e00514de514ddf00a000122214de001634016330162c0145378c517844c7704b7bc04880de74c048784b78001554100b1580b1300704006db006fe47008046d404890048800487802015b501634014f5794f4790f1784f0780ef77c00dd4180402b6a02c68029eaf29e8f21e2f09deef8016a83008056d4058d00065218048fb6801c2a01c1e01c1a01a3edf80706805028011a64008036d4058d00065218042241014ef78c058bc0487803844038340281001052280a77bc602c5e0243c01c2201c1a0140a008291002015b501634014f5794f4790f1784008d4180401b6a01c2801c1a004690402015b4000f48a0100ada8007a44008056d4058d0006521806ce3f028fc800100ada80b1a000ca63389d3032b4e40e008d10007a50431b2009fc009fb0162700e08008046d404890048800487802015b501634014f5794f4790f1784f0780ef77ced77401054180402b6a02c68003298c02015b501634014f5794f4790f1784ef77ced77400dd4180402b6a02c68003298c02015b501634001948601006da80b1a00a7abca7a3c877bbe76bba005aa0c02015b50163400194c601006da80b1a000ca4300a0c820100ada0007a45008056d4003d2200402b6a02c68029eaf29e8f21e2f09daee8016a83008056d4058d000653180402b6801c2a0100ada8007a64008056d4058d0006531802e241008056d0003d2280402b6a001e91002015b501634001948602868fc0b89201c402b887142200329cc0e913903802344001e9410c6c8027f0027ec058a0108d2b83f264601219014537945377c02800058d0058cc058b04b780058acdd74c04874be6cc02808027f8058980381c036d8027e40514de514ddf00a00016340121d14de000e12016330162c0093c6d04c7c0058b0048740384c4b78001054100b1580b1300704806db006ae4700d1f7100383c0383803485c500e0f00e0e008046d4003d32001fe6100d1f7100383c0383803485c500e0f00e0e008046d4003d32001fe61008036d4058d00065218068fb8801c1e01c1c00469040200db4000f48a01006da8007a4400d217100384403838008d1f8098640375d30121d00e12014a5794a1784a07809f77c058c805291e200a0500195080294af2942f0940f013eef80b1900a523c40140a0032a1001772f00402b680244a0100ada8007a74008056d00489402015b5000f4e8006b9788d015b4000f4e40243a013e98005295e5285e1281e001632008046d4003d4200402b680244a0100ada8007a740035cc00294af2942f0940f000b190040236a001ea1002015b401225008056d4003d3a001ae60008ccbc4680ada0007a720121d014d4be0100ada0007a65008056d4003d3200a52bca503c04fbbe02c6402948f100502800ca84008056d00489402015b5000f4e84680ada0007a720121d005c4c00294af2940f000b190040236a001ea1002015b401225008056d4003d3a001ae60234056d0003d390090e8054a5f014a5794a07809f77c058c805291e200a0500195080100ada0091280402b6a001e9d08d015b4000f4e40243a00b898005295e5281e001632008046d4003d420040236ab8c6800329808d015b4000f4e40243a011997c055d2f2e2e2ae2e20176261008046d4058d004874008d310319663070046941c7bc058d0048741c6d41c6d00384c1c6bc1c7c8017d2821802ba80243a01c260e3e0005a948027f0027ec0589c03824ee205c1201c03ba120162e3c9e201633005ef0122400a053b88170480700ee848058b8f2788058cc017bc0489401552a00a773c602c5c024480140a029dcf180b17009128011a54008046d0058d4058b802011b5000f508007f90c053b9e30162e00e1000e0f0122400a05014ee78c058b8038400383c0489400dd2a0040236aa8c68003290c02b12080402368001e91402011b5000f488029dcf180b1700708809120050280a773c602c5c01c220244a005a95003011c400a0500c04714003d2a001ae41008046d54f8d000652180402368001e91402011b5000f48802288fc0afb211dc40b823fb7e7742402c5c793c402c66014080244a77102e08fedf9dd0900b171e4f100b19805028025a74008056d00489402015b5000f4e8006b90c053b9e30162e1fdbf00e1200a0401225014ee78c058b87f6fc038480281400dd3a00402b680244a0100ada8007a740035c86019190402011b4000f48a01008da8007a443b881708ee844058cc058b80281004894ee205c23ba11016330162e00a0500374e8029dcf180b1700709005020091280a773c602c5c01c240140a005a9d001c72080402368001e91402011b5000f4880100ada0091280402b6a001e9d002015b401225008056d4003d3a001ae41541a5541a4008cc8603af8fc053b9e30162e00e1100a0401225014ee78c058b8038440281400b53a00401b680244a01006da8007a740035c82029dcf180b1700708805020091280a773c602c5c01c220140a005a9d00200db401225008036d4003d3a001ae4100b4c7e01008daaa11a000ca43008046d0003d228040236a001e91007592102e4240375d30121d014ee78c058b803844017c0dd83c91744907408f73c8d8148d81004874e274c957549475002453900846ba40243a0140802c6a0211ae90090e805028011a84008056d00489402015b5000f4e84680ada91b02000ca720121d00664c001008da00b1a80b170040236a001ea108d015b52360400194e40100ada0091280402b6a001e9d08d5c1b4000f4e400a498004874033f2f80402b68001e99402015b5000f4c80211ae90090e8050200b1a80846ba40243a0140a0046a1002015b401225008056d4003d3a11a02b6a46c0800329c8048740199300040236802c6a02c5c01008da8007a84234056d48d81000653900402b680244a0100ada8007a74235716d0003d3900292600121d00cfcbeb8b8ab8b880384984837080f03318380234a0e3e801808e2aa31a038f9838f8808a7ba8001e9140453dd5000f48800cc8fc21011a5085f4085ef00234a211a9ed2046f7800ca530715168c1c7c41c7bc008d2a838a8b460e3e20e3de0046950dd74c048741c6bc1c7c805b328218bebaa864486eba60243a0e3e0006e948027f0027ec058a43f012b8c546461a484d00238e00804cf809128050000912076e80090d97cd980501004ff00b138070400802baa01400024481dba0024365f36601404013fc02c5000be95c027e403015c30122501224008046d00384c027f43b7c800b5380760134002c68013fa01c261dba0006e9c80486c0589c0382401009a0009ff009fd3ba120162e3c9e20163301225012240103f73c02810bd6cc027f43b7c800dd38076a8b4a1dbe61dbe21d806d1876f8805028050017ad9804fe8020a440edef0095d6d402810bd6cc027f400b520004aeb6a014085eb66013fa1e3e0006e9b002575b500a042f5b3245cc009fd105f000414e2012bada8050217ad991ee6004fe87ef80020a6f008056d402810027f4437c000b5398045eb66013fa22be000469d4022f5b3009fd111f000234e81dba0047a9c80486c058a40c092b81e7e4800c0570c048940489002011b400e130edf200234e01d804d000b1a00709876e80016a720121b0162800e093b87d708ee834058b8f2788f1784058cc04894048903f009a50fdf40121f010447544374c41744447bc00b53a076f90033e700ed516943b7cc3b7c43b53da553da300194881dbde0118ada805018046236a6236660b62004695002311b500a0400194860118ada805018046236601c2a01c1e01c1a005a9500200db500a04001948600f490402311b400a03001948a0118ada80501800ca44008c56d40280c02311b5311b300e1100e0d002d4a801006da805018070a007068016a41008c46d00280c00652280462b6a01406003291002541b4000f48601ef8fc0927200760134002c6a02c5c1d804d00007a840ec02680058d4058b83b009a0000f508007f9743b009a40edef00194c00100ada80502076f80011a5f0ec02680003d3287601340001e9903b009a0016350162e0ec02680003d420760134002c6a02c5c1d804d00007a84003fcba1d804d2076f7800ca60008056d4028103b7c0008d2fae2e2ae2e2007be610221cc60118ada805018046236a6236660b62004695002015b500a0400194c601188da80502000ca43008c56d40280c02311b300e1500e0f00e0d002d4a80100ada80502000ca63008036d4028100065218050641008c46d00280c00652280462b6a01406003291002315b500a033100570c02814c46cc008d2a00401b6a014060100ada80709800ca54003fc8201188da00501800ca45008c56d40280c006522004a8368001e90c04011f878f80154a6c008c56d40280c02311b300e1500e0f00e0d002d4a80100ada80502000ca63008036d40281000652180401b680140600329140200db500a03001948801006da8050180402b6a01c2600329500200db3000f48a01006d98007a44008036d0003d21804aa3f245cc105f001a44e20118ada8050198802b860140a62366004695002311b500a04001948601006da8050180402b6a01c2600329500200db4000f48600b890402311b400a03001948a0118ada80501800ca44008036d40280c02015b500e1300194a801006da0007a43008036cc003d2280401b66001e91002553891ee607ef800eea6f008c46d402810437c0008d39804623680140622be000469d402315b500a03111f000234e81dba0178f9c80486c058a432cd2c06b66471240ccc00bd400b3200b3002008e50040135400806cf8c0d1002f800b1300705006db0020a480040367c60688027f01b6c8027ec017c0058a0038280117da4005ef181a2009fc06db2009fb005f00162a00554b0016f918048b348040135401006d9004ff002f800b1300705006db0020a490040367c60688027f01b6c8027ec017c0058a4038280117da4005ef181a2009fc06db2009fb005f00162a00554b2016f918048b340040135401006d9004ff002f800b14007050020134800bde01404013fc00be002c54008296002172480201b3e3034400be002c5201c1400aa0d2802fa002f78c0d1002f800b150020a590085c90026a9980ec71b8080239401004d50620234001c2401c2202c4e01c1402300ea80912009100090f00a27bc002c5e008c2d2802f9802f8802f6004ffa20da8090f0050017ad9804fe8a8f00a8ef803ea840095d6d4017bc0281001191a5005f4005ec009ff4418275004878c06c4017bc00b52aa20c13aa0243c6036a6036200bde006e95002b12800401b6a00bde00bd801408008c8d2802fa002f6004ff8068838800bde00bd8004695403441c5005ef005ec00234a8011c9400323408020134a00be800bd800469fc53009a4005ef14dec002350a29804d2802f78a6f60011a84009fd14de0025850600804d2802fa002f600b1780a2a3ca2a3c000bde0046a1002015b4000f4c00080ad2002f6000ca5f0040567c003d3280202b3e001e99001009a5005f4005ec0162f0145479454780017bc017b000b54200402b68001e98001015a4005ec00194beb8b8ab8b88017d984027f406bf31802f58048a36a014085eb66013fa005a90002015b038a1438a11009fd002d4e60a8a9c8058a816272b82e72480c4046800384803844058a00382804601d5381d301224012200121e0144f780058bc5400da1005ef005ec01635151e0151df004150801188da802f7805020023234a00be800bd801a48e28070a00706808c13aa0244800304eab04ea000ca6e485827500487800653280706a42c13aa01c1ab8b8a0243c005a9905f694017b0013fda517d9c001948801ca98404571f8023234a00be800bd8004693c03491c517da5005ef005ec302143020d00414a260242e2002f60070880706802f7801ba5530121714017b00384403834017bc00dd2a0127250008036c0017bc017b0038540383403491c500e0d17da500a00005ef005ec00414c8010ba0401191a5005f4005ec00234fe298bed2002f78a6f60011a8514c5f694017bc537b0008d420a6f001d6a8300464694017d0017b0058bc05151e5151e0005ef0023508008c8d2802fa002f600b1780a2a3ca2a3c000bde0046a1001772e80402b68001e98001015a4005ec00194be0080acf8007a650040567c003d320023234a00be800bd802c5e028a8f28a8f0002f7802f60016a8400464694017d0017b0058bc05151e5151e0005ef005ec002d50800cf97402015b4000f4c00080ad2002f6000ca5f5c5c55c5c40133cc2050b98c017ac02315b500a03008c46d4c46ccc16c4008d2a00402b68001e98c02315b500a03008c46d4c46ccc16c4008d2a00402b68001e98c01991e00462b6a0140601188da988d9982d88011a54008056d0003d3180462b6a0140601188da988d9982d88011a54008056d0003d31803323c00d9c760100ada0007a43008c56d40280c0347dc500e0f00e0d00234a80100ada0007a63008c56d40280c0347dc500e0f00e0d00234a80100ada0007a6300664780118ada805018068fb8a01c1e01c1a004695002015b4000f4c60180ae18c3028c3020011a3c0096c760100ada0007a43019a4820100ad98007a45008056cc003d2200462b6a014066200ae180502988d98011a54008c56d40280cc4015c300a05311b300234a800938f002315b500a033100570c02814c46cc008d2a18802b862fc0a2fc0800468f001e91d80402b68001e90c0200db500a0300c0570c003d2a00401b6a014060180ae18007a540035c7801006da8050180602b86001e9506100db418603001947800b88ec0200db4000f48601fd90402015b3000f48a0100ad98007a440289c7e0ca9900e274c34ad3900b1506bce580dbe48e276c9a402009aa008036c8027f80589c0382801445a4005ec00a01009ff441b5005eb00a00009106c00489400652a1bae98090e97cd980501004ff00b150056e5700e849201006da0070980707862f8007090070880b14807050068fb8801c1e01c1c008c8d2802fa002f6007078070700690b7c00bde0032990017730802f58068fb8801c1e01c1c01a42e2807078070700402b66001e99000ff308068fb8801c1e01c1c01a42e2807078070700402b66001e99000ff30803823c00d1f7100383c0383803485c500e0f00e0e008056cc003d32001fe6100d1f7100383c0383803485c500e0f00e0e008056cc003d32001fe61007047801db8ec02015b4000f48601a3ee200707807070011a41008056cc003d2280402b66001e91003485c400e1100e0e002347e053e900dd74c048740384855009a0016320121d155e00163515002680058c80489405151e5005ef005eb00a00002d4e40243a2a3c000e3a1055009a0016320121d155e00163515002680058c80489405151e5005ef005eb00a00002d4e40243a2a3c000e3a1002d92f0040236a01408028a8f2802f780b1a002f58016a52008046d40281005151e5005ef01634005eb002d4a400a79788d748048740323300020134002c6a293c002c6400804d000b19009128a8f00016a8400404694017d0017b0017ac02015b4000f484009398001009a001635149e00163200402680058c8048945478000b5420020234a00be800bd800bd60100ada0007a420049cc0017d97801015a4005ec005eb23600002d4e40243a039e97c04235d2151e0016340121d002d4ca0211ae90aaf000b1a8090e8016a6415402680058c80487455780058d454009a00163201225004026808d7fc0065390090e8a8f0002ee84008046d40281005151e5005ef005ec01634005eb00374a446ba40243a00e398001009a001635149e00163200402680547ac058c8048945478000dd42002013440244a00804d10007a740035cc00091ad2002f6002f591b000016a720121d00f94be2a804d000b1a8090e8a4f02e3190a80134002c640244a00804d011aff800ca720121d151e0005dd0801008da8050200a2a3ca00bde00bd802c6800bd6006e9488d7480487401c7300020134002c6a293c002c6400804d00a8f580b19009128a8f0001ba84004026880489401009a2000f4e8006b98001235a4005ec005eb23600002d4e40243a01f297c089f2f2e2e2ae2e202386610144f780058bc05151e5005ef005eb00a00151e000375080100ada002f5800ca6000402680058d000652f80a27bc002c5e028a8f2802f7802f6002f5805000a8f00020a84008056d0017ac0065300020134002c68003297c02d33080a2a3ca00bde00bd6014002a3c0b946800829797271572710048740765310582e630162a0e7fcb21dc491c3fd134008e391ef236
set_option maxHeartbeats 3600000 in
lemma checked : check 36 trace16 (fun _ => ∅) (fun _ => univ) = true := by decide +kernel

lemma rigid (Y : Tab) (ok : pass u Y) (h : ∀ i, Y i = X i ∨ win u X i (Y i))
    (shape : ∀ i, ∃ d, Y i ⊆ F d ∪ (spare X ∪ univ.image l)) :
    ∀ i, Y i = X i := by
  rw [show spare X ∪ univ.image l = E by decide] at shape
  exact sound Y ok h shape _ _ _ _ (fun _ => empty_subset _) (fun _ => subset_univ _) checked
end EfxRot16
open Finset EfxReach EfxPriorityPool EfxRot16

theorem not_efx_cyclic_one_core_improvement :
    ¬ (∀ (m : ℕ) (v : Fin 5 → Fin m → ℝ) (A C : Table 5 m) (a : Fin 5 → Fin m),
    (∀ i g, 0 < v i g) → is_partial_allocation A → (∀ i j, ¬win v A i (A j)) →
    (spare A).card = 2 → (∀ i, ¬win v A i (spare A)) →
    (∀ i, a i ∉ C i ∧ A i = insert (a i) (C i)) →
    (∀ i, ∀ g ∈ spare A, ∀ T ⊆ insert g (A i), ∀ j,
      gets v A j T ↔ T = insert g (C i) ∧ j = i + 1) →
    (∃ J : Finset (Fin 5), J.card = 4 ∧ ∀ j ∈ J,
      EfxRot.orderly v A (fun i => C (i-1)) (fun i => {a i}) j) →
    (∃ W, pass v W ∧ ∀ i, win v A i (W i)) →
    ∃ Y, pass v Y ∧ (∀ i, Y i = A i ∨ win v A i (Y i)) ∧ (∃ i, win v A i (Y i)) ∧
      ∀ i, ∃ d, Y i ⊆ C d ∪ (spare A ∪ univ.image a)) := by
  intro claim
  obtain ⟨Y,ok,h,⟨r,better⟩,shape⟩ := claim 16 u X F l pos
    (by unfold is_partial_allocation;decide) start (by decide) pool (by decide) cycle four ⟨Z,opened⟩
  have eq := rigid Y ok h shape r
  rw [eq] at better
  exact start r r better
