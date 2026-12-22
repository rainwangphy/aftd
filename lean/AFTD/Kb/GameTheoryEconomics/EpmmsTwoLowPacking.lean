import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitMixedPrices
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.Tcs.M

/-!
# epmms_two_low_packing

Topic: fair_division   Node: 91f978c55fbf

Provenance: helper lemma. Helper for OP-3130. Compare arXiv:2612.06515 Section 6 and arXiv:2612.28336 Section 3. Insertion by two alternative deletions.

Two nonnegative prices have the same weak order on H. In a common partition of H into two bundles each exceeds the respective threshold for both prices. For each price there are two disjoint bundles below its threshold, each meeting every subset of H whose price and complementary price both reach that threshold. Then H can be partitioned into three bundles strictly below threshold for both prices at once.
-/

set_option maxHeartbeats 3200000
open E3130 E3130.Spare E3130.Obstacle Finset
namespace E3130.SortedBins
variable {m : ℕ} {v w : Fin m → ℝ}
  {A B H P Q R D E F U V S T L X Y : Goods m} {g c d z : Fin m} {x y : ℝ}

def orderedOn (v : Fin m → ℝ) (H : Goods m) :=
  ∀ g ∈ H, ∀ j ∈ H, g ≤ j → v g ≤ v j

structure lowGap (v : Fin m → ℝ) (y : ℝ) (H U : Goods m) : Prop where
  low : worth v U < y
  jump : ∀ D ⊆ H, Disjoint D U → worth v D < y ∨ worth v H - y < worth v D

structure screen (v : Fin m → ℝ) (y : ℝ) (H A B : Goods m) : Prop where
  nn : ∀ g, 0 ≤ v g
  ord : orderedOn v H
  posA : y < worth v A
  posB : y < worth v B
  pair : ∃ U V, Disjoint U V ∧ lowGap v y H U ∧ lowGap v y H V

def big (v : Fin m → ℝ) (y : ℝ) (H : Goods m) (g : Fin m) :=
  worth v H - 2*y < v g

def bins (v w : Fin m → ℝ) (y x : ℝ) (H : Goods m) :=
  ∃ D E F, D ∪ E ∪ F = H ∧ Disjoint D E ∧ Disjoint D F ∧ Disjoint E F ∧
    worth v D < y ∧ worth v E < y ∧ worth v F < y ∧
    worth w D < x ∧ worth w E < x ∧ worth w F < x

lemma screen.rev (s : screen v y H A B) : screen v y H B A :=
  ⟨s.nn,s.ord,s.posB,s.posA,s.pair⟩

lemma bins.rev (s : bins v w y x H) : bins w v x y H := by
  obtain ⟨D,E,F,h,i,j,k,r,t,u,a,b,c⟩ := s
  exact ⟨D,E,F,h,i,j,k,a,b,c,r,t,u⟩

lemma priceRest (v : Fin m → ℝ) (sub : P ⊆ H) : worth v (H \ P) = worth v H - worth v P :=
  eq_sub_iff_add_eq.mpr (worth_diff _ sub)

lemma priceOne (v : Fin m → ℝ) (j : Fin m) : worth v {j} = v j := sum_singleton _ _

lemma priceTwo (v : Fin m → ℝ) (i : g ≠ c) : worth v {g,c} = v g + v c := by
  unfold worth additive_valuation
  simp [i]

lemma singleLow (s : screen v y H A B) (ab : Disjoint A B) (h : A ∪ B = H) (hg : g ∈ H) : v g < y := by
  obtain ⟨U,V,d,u,e⟩ := s.pair
  by_cases gu : g ∈ U
  · have h := worth_mon _ s.nn (singleton_subset_iff.mpr gu)
    rw [priceOne] at h
    exact h.trans_lt u.low
  have t := u.jump {g} (singleton_subset_iff.mpr hg) (disjoint_singleton_left.mpr gu)
  rw [priceOne] at t
  have lim : v g ≤ worth v H - y := by
    have total : worth v H = worth v A + worth v B := h ▸ worth_add _ ab
    rw [← h,mem_union] at hg
    have aux {D : Goods m} (a : g ∈ D) : v g ≤ worth v D := by
      simpa only [priceOne] using worth_mon _ s.nn (singleton_subset_iff.mpr a)
    rcases hg with q|q
    · linarith [aux q,s.posB]
    linarith [aux q,s.posA]
  exact t.resolve_right lim.not_gt

lemma attachTiny (k : lowGap v y H U) (ds : D ⊆ S) (s : S ⊆ H) (t : Disjoint S U)
    (low : worth v D < y) (b : ∀ g ∈ S \ D, ¬big v y H g) : worth v S < y := by
  have grow : ∀ T ⊆ S \ D, worth v (T ∪ D) < y := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using fun _ : (∅ : Goods m) ⊆ S \ D => low
    | @insert g T nt ih =>
      intro h
      obtain ⟨gd,sub⟩ := insert_subset_iff.mp h
      have prior := ih sub
      have small := not_lt.mp (b g gd)
      have inside : insert g T ∪ D ⊆ S := union_subset (h.trans sdiff_subset) ds
      apply (k.jump _ (inside.trans s) (t.mono_left inside)).resolve_right
      rw [insert_union]
      have ne : g ∉ T ∪ D := fun z => (mem_union.mp z).elim nt (mem_sdiff.mp gd).2
      have r : worth v (insert g (T ∪ D)) = v g + worth v (T ∪ D) := sum_insert ne
      linarith
  simpa [sdiff_union_of_subset ds] using grow _ Subset.rfl

lemma remLow (s : screen v y H A B) (ab : Disjoint A B) (h : A ∪ B = H)
    (k : lowGap v y H U) : worth v (A \ U) < y := by
  have le := worth_mon v s.nn (show A \ U ⊆ A from sdiff_subset)
  have sub : A ⊆ H := h ▸ subset_union_left
  apply (k.jump _ (sdiff_subset.trans sub) sdiff_disjoint).resolve_right
  rw [← h,worth_add v ab]
  linarith [s.posB]

lemma haveLarge (s : screen v y H A B) (ab : Disjoint A B) (h : A ∪ B = H)
    (k : lowGap v y H U) : ∃ g ∈ A \ U, big v y H g := by
  by_contra! no
  have b : B ⊆ H := h ▸ subset_union_right
  have sub : B \ U ⊆ H \ U := sdiff_subset_sdiff b Subset.rfl
  have z := attachTiny k sub sdiff_subset sdiff_disjoint (remLow s.rev ab.symm
    ((union_comm B A).trans h) k) (by
      intro g hg
      apply no g
      rw [← h] at hg
      simp only [mem_sdiff,mem_union] at *
      tauto)
  have le := worth_mon _ s.nn (show H ∩ U ⊆ U from inter_subset_right)
  have eq : worth v H = worth v (H \ U) + worth v (H ∩ U) := by
    rw [← worth_add _ (sdiff_disjoint.mono_right inter_subset_right),sdiff_union_inter]
  rw [← h,worth_add v ab] at eq
  rw [← h] at le z k
  linarith [k.low,s.posA,s.posB]

lemma noCrossPairs (s : screen v y H A B)
    {a b c d : Fin m} (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H) (hd : d ∈ H)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (i : y ≤ v a + v c) (j : y ≤ v a + v d) (k : y ≤ v b + v c)
    (l : y ≤ v b + v d) : False := by
  obtain ⟨U,V,dj,r,t⟩ := s.pair
  have need {a c b d : Fin m} (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H) (hd : d ∈ H)
      (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
      (i : y ≤ v a + v c) (l : y ≤ v b + v d)
      {S} (z : lowGap v y H S) : a ∈ S ∨ c ∈ S := by
    have p : Disjoint ({a,c} : Goods m) {b,d} := by simp [ab.symm,ad.symm,bc,cd.symm]
    have j := worth_mon _ s.nn (show ({a,c} : Goods m) ∪ {b,d} ⊆ H from by simp only [union_subset_iff,insert_subset_iff,singleton_subset_iff,ha,hb,hc,hd,and_self])
    rw [worth_add _ p,priceTwo _ ac,priceTwo _ bd] at j
    by_contra! bad
    have zz := z.jump {a,c} (by simp [insert_subset_iff,ha,hc]) (by simp [bad.1,bad.2])
    rw [priceTwo _ ac] at zz
    rcases zz with zz|zz <;> linarith
  have h1 := need ha hb hc hd ab ac ad bc bd cd i l r
  have h2 := need ha hb hc hd ab ac ad bc bd cd i l t
  have h3 := need hb ha hc hd ab.symm bc bd ac ad cd k j r
  have h4 := need hb ha hc hd ab.symm bc bd ac ad cd k j t
  have h5 := need ha hb hd hc ab ad ac bd bc cd.symm j k r
  have h6 := need ha hb hd hc ab ad ac bd bc cd.symm j k t
  have orient : (a ∈ U ∧ b ∈ U ∧ c ∈ V ∧ d ∈ V) ∨
      (a ∈ V ∧ b ∈ V ∧ c ∈ U ∧ d ∈ U) := by
    have o (g : Fin m) : g ∈ U → g ∉ V := fun m => disjoint_left.mp dj m
    grind
  have cost {S : Goods m} (p : lowGap v y H S) {g z : Fin m} (gz : g ≠ z)
      (g1 : g ∈ S) (z1 : z ∈ S) : v g + v z < y := by
    rw [← priceTwo _ gz]
    exact lt_of_le_of_lt (worth_mon _ s.nn (by simp [insert_subset_iff,g1,z1])) p.low
  rcases orient with ⟨a1,b1,c1,d1⟩|⟨a1,b1,c1,d1⟩
  · linarith [cost r ab a1 b1,cost t cd c1 d1]
  linarith [cost t ab a1 b1,cost r cd c1 d1]

lemma exchangeTwo (s : screen v y H A B)
    (ab : Disjoint A B) (h : A ∪ B = H)
    {a b c d : Fin m} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ B) (hd : d ∈ B)
    (ab' : a < b) (cd : c < d) : v a + v c < y := by
  have ra : A ⊆ H := h ▸ subset_union_left
  have rb : B ⊆ H := h ▸ subset_union_right
  have one := s.ord a (ra ha) b (ra hb) ab'.le
  have two := s.ord c (rb hc) d (rb hd) cd.le
  have ne {g k} (m : g ∈ A) (n : k ∈ B) : g ≠ k :=
    fun q => disjoint_left.mp ab m (q.symm ▸ n)
  by_contra! no
  exact noCrossPairs s (ra ha) (ra hb) (rb hc) (rb hd)
    ab'.ne (ne ha hc) (ne ha hd) (ne hb hc) (ne hb hd) cd.ne no
    (by linarith) (by linarith) (by linarith)

lemma packRemove (ab : Disjoint A B) (h : A ∪ B = H) (r : P ⊆ A) (cB : c ∈ B)
    (cp : big v y H c) (cq : big w x H c)
    (s : screen v y H A B) (t : screen w x H A B)
    (p : worth v A - y < worth v P) (q : worth w A - x < worth w P)
    (k : worth v P + v c < y) (l : worth w P + w c < x) : bins v w y x H := by
  have ca : c ∉ A := disjoint_left.mp ab.symm cB
  have eq : A \ P ∪ (B \ {c}) ∪ (P ∪ {c}) = H := by
    rw [← h]
    ext g
    have rp : g ∈ P → g ∈ A := fun p => r p
    simp only [mem_union,mem_sdiff,mem_singleton]
    grind
  have cb := singleton_subset_iff.mpr cB
  have cp' := ab.mono r cb
  have da := ab.mono_left (show A \ P ⊆ A from sdiff_subset)
  have db := ab.symm.mono_left (show B \ {c} ⊆ B from sdiff_subset)
  refine ⟨_,_,_,eq,da.mono_right sdiff_subset,
    disjoint_union_right.mpr ⟨sdiff_disjoint,da.mono_right cb⟩,
    disjoint_union_right.mpr ⟨db.mono_right r,sdiff_disjoint⟩,?_,?_,?_,?_,?_,?_⟩
  · rw [priceRest _ r]; linarith
  · rw [priceRest _ cb,priceOne]
    unfold big at cp
    rw [← h,worth_add _ ab] at cp
    linarith [s.posA]
  · rwa [worth_add _ cp',priceOne]
  · rw [priceRest _ r]; linarith
  · rw [priceRest _ cb,priceOne]
    unfold big at cq
    rw [← h,worth_add _ ab] at cq
    linarith [t.posA]
  rwa [worth_add _ cp',priceOne]

lemma alternate (A : Goods m) :
    ∃ P ⊆ A, (∀ g ∈ A, (∀ j ∈ A, j ≤ g) → g ∉ P) ∧
      ∀ v : Fin m → ℝ, (∀ j, 0 ≤ v j) → orderedOn v A →
        2 * worth v P ≤ worth v A ∧
          ∀ g ∈ A, (∀ j ∈ A, j ≤ g) →
          worth v A - v g ≤ 2 * worth v P ∧ ∀ j ∈ A, j ≠ g → v j ≤ worth v P := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|n
    · exact ⟨∅,Subset.rfl,by simp,by simp [worth,additive_valuation]⟩
    let g := A.max' n
    have ga : g ∈ A := max'_mem _ _
    have al (j) (hj : j ∈ A) : j ≤ g := le_max' _ _ hj
    obtain ⟨P,pr,np,pp⟩ := ih (A.erase g) (erase_ssubset ga)
    let Q := A.erase g \ P
    have qa : Q ⊆ A := sdiff_subset.trans (erase_subset _ _)
    refine ⟨Q,qa,?_,?_⟩
    · intro j ja jm jq
      have h := le_antisymm (al j ja) (jm g ga)
      exact (mem_erase.mp (mem_sdiff.mp jq).1).1 h
    intro v nn ord
    have o : orderedOn v (A.erase g) := fun _ i _ j le =>
      ord _ (mem_erase.mp i).2 _ (mem_erase.mp j).2 le
    obtain ⟨r,k⟩ := pp v nn o
    have price : worth v (A.erase g) + v g = worth v A := sum_erase_add _ _ ga
    have t : worth v Q = worth v (A.erase g) - worth v P := priceRest _ pr
    have cover (j) (ja : j ∈ A) (ne : j ≠ g) : v j ≤ worth v Q := by
      have m := mem_erase.mpr ⟨ne,ja⟩
      let h := (A.erase g).max' ⟨j,m⟩
      have mm : h ∈ A.erase g := max'_mem _ _
      have yes : h ∈ Q := mem_sdiff.mpr ⟨mm,np _ mm (fun _ hj => le_max' _ _ hj)⟩
      have zz := worth_mon v nn (singleton_subset_iff.mpr yes)
      rw [priceOne] at zz
      exact (o _ m h mm (le_max' _ _ m)).trans zz
    constructor
    · rcases (A.erase g).eq_empty_or_nonempty with e|n'
      · have z : worth v (A.erase g) = 0 := by rw [e]; simp [worth,additive_valuation]
        have pos : 0 ≤ worth v P := sum_nonneg fun _ _ => nn _
        linarith [nn g]
      let h := (A.erase g).max' n'
      have mm : h ∈ A.erase g := max'_mem _ _
      have l := k _ mm (fun _ j => le_max' _ _ j)
      have j := (mem_erase.mp mm).2
      linarith [l.1,ord _ j _ ga (al _ j)]
    intro j ja jm
    rw [le_antisymm (al j ja) (jm g ga)]
    exact ⟨by linarith,cover⟩

lemma halfEnough (s : screen v y H A B) (ab : Disjoint A B) (h : A ∪ B = H)
    (ga : g ∈ A) (la : ∀ j ∈ A, j ≤ g)
    (p : worth v A - v g ≤ 2 * worth v P)
    (z : ∀ j ∈ A, j ≠ g → v j ≤ worth v P) : worth v A - y < worth v P := by
  obtain ⟨U,V,dj,r,t⟩ := s.pair
  by_contra! sm
  have hide {T} (u : lowGap v y H T) : g ∉ T := by
    obtain ⟨j,ja,l⟩ := haveLarge s ab h u
    obtain ⟨ja,jt⟩ := mem_sdiff.mp ja
    intro m
    have d := z j ja (by rintro rfl; contradiction)
    unfold big at l
    rw [← h,worth_add _ ab] at l
    linarith [s.posB]
  have gu := hide r
  have gv := hide t
  have zu := remLow s ab h r
  have zv := remLow s ab h t
  have incl : (A ∩ U) ∪ (A ∩ V) ⊆ A.erase g := by
    intro j hj
    simp only [mem_union,mem_inter,mem_erase] at *
    grind
  have c := worth_mon _ s.nn incl
  rw [worth_add _ (dj.mono inter_subset_right inter_subset_right)] at c
  have split (S) : worth v (A \ S) + worth v (A ∩ S) = worth v A := by
    rw [← worth_add _ (sdiff_disjoint.mono_right inter_subset_right),sdiff_union_inter]
  have sum : worth v (A.erase g) + v g = worth v A := sum_erase_add _ _ ga
  linarith [split U,split V]

lemma cheapMiddle (s : screen v y H A B) (ab : Disjoint A B) (h : A ∪ B = H)
    (cb : c ∈ B) (db : d ∈ B) (zb : z ∈ B) (i : c < d) (j : d < z)
    (lz : big v y H z) (low : 2 * worth v P ≤ worth v A) :
    worth v P + v c < y := by
  have b : B ⊆ H := h ▸ subset_union_right
  have f := s.ord _ (b cb) _ (b db) i.le
  have cd := i.ne
  have cz := (i.trans j).ne
  have dz := j.ne
  have m := worth_mon _ s.nn (show ({c,d,z} : Goods m) ⊆ B from by simp [insert_subset_iff,cb,db,zb])
  have e : worth v {c,d,z} = v c + (v d + v z) := by
    unfold worth additive_valuation; simp [cd,cz,dz]
  unfold big at lz
  rw [← h,worth_add _ ab] at lz
  linarith

lemma packThree (s : screen v y H A B) (t : screen w x H A B)
    (ab : Disjoint A B) (h : A ∪ B = H)
    (cb : c ∈ B) (db : d ∈ B) (zb : z ∈ B) (i : c < d) (j : d < z)
    (cv : big v y H c) (cw : big w x H c) : bins v w y x H := by
  have ra : A ⊆ H := h ▸ subset_union_left
  have rb : B ⊆ H := h ▸ subset_union_right
  obtain ⟨U,V,_,r,t'⟩ := s.pair
  obtain ⟨g,ga,_⟩ := haveLarge s ab h r
  have n : A.Nonempty := ⟨g,(mem_sdiff.mp ga).1⟩
  let k := A.max' n
  have ka : k ∈ A := max'_mem _ _
  have all : ∀ j ∈ A, j ≤ k := fun _ jj => le_max' _ _ jj
  obtain ⟨P,p,_,q⟩ := alternate A
  have a := q v s.nn (fun _ i _ j l => s.ord _ (ra i) _ (ra j) l)
  have b := q w t.nn (fun _ i _ j l => t.ord _ (ra i) _ (ra j) l)
  have m1 := a.2 k ka all
  have m2 := b.2 k ka all
  exact packRemove ab h p cb cv cw s t (halfEnough s ab h ka all m1.1 m1.2)
    (halfEnough t ab h ka all m2.1 m2.2)
    (cheapMiddle s ab h cb db zb i j (lt_of_lt_of_le cv (s.ord _ (rb cb) _ (rb zb) (i.trans j).le)) a.1)
    (cheapMiddle t ab h cb db zb i j (lt_of_lt_of_le cw (t.ord _ (rb cb) _ (rb zb) (i.trans j).le)) b.1)

lemma avoidsLone (s : screen v y H A B) (ab : Disjoint A B) (h : A ∪ B = H)
    (one : ∀ j ∈ A, big v y H j → j = g) (u : lowGap v y H U) : g ∉ U := by
  obtain ⟨j,m,l⟩ := haveLarge s ab h u
  exact one j (mem_sdiff.mp m).1 l ▸ (mem_sdiff.mp m).2

lemma singletonPlus (s : screen v y H A B) (ab : Disjoint A B) (h : A ∪ B = H)
    (u : lowGap v y H U) (j : g ∈ H) (gu : g ∉ U) (inc : S ⊆ H)
    (su : Disjoint S U) (b : ∀ i ∈ S, big v y H i → i = g) : worth v S < y := by
  by_cases d : g ∈ S
  · apply attachTiny u (singleton_subset_iff.mpr d) inc su
    · rw [priceOne]
      exact singleLow s ab h j
    intro i m k
    exact (mem_sdiff.mp m).2 (mem_singleton.mpr (b _ (mem_sdiff.mp m).1 k))
  apply attachTiny u (empty_subset S) inc su
  · have low := lt_of_le_of_lt (s.nn g) (singleLow s ab h j)
    simpa [worth,additive_valuation] using low
  intro i m k
  exact d (b _ (mem_sdiff.mp m).1 k ▸ (mem_sdiff.mp m).1)

lemma needSecond (s : screen v y H A B) (ab : Disjoint A B) (h : A ∪ B = H)
    (one : ∀ j ∈ A, big v y H j → j = g) (ga : g ∈ A)
    (dj : Disjoint U V) (u : lowGap v y H U) (t : lowGap v y H V) :
    ∃ k ∈ B ∩ U, big v y H k := by
  by_contra! no
  have low := remLow s.rev ab.symm ((union_comm B A).trans h) u
  let D := B ∩ U ∪ (A \ V)
  let E := B \ U ∪ (A ∩ V)
  have ha : A ⊆ H := h ▸ subset_union_left
  have hb : B ⊆ H := h ▸ subset_union_right
  have a : worth v D < y := by
    apply singletonPlus s ab h t (ha ga) (avoidsLone s ab h one t)
      (union_subset (inter_subset_left.trans hb) (sdiff_subset.trans ha))
      (disjoint_union_left.mpr ⟨dj.mono_left inter_subset_right,sdiff_disjoint⟩)
    intro k mk b
    rcases mem_union.mp mk with m|m
    · exact (no k m b).elim
    exact one k (mem_sdiff.mp m).1 b
  have b : worth v E < y := by
    apply attachTiny u subset_union_left (union_subset (sdiff_subset.trans hb) (inter_subset_left.trans ha))
      (disjoint_union_left.mpr ⟨sdiff_disjoint,dj.symm.mono_left inter_subset_right⟩) low
    intro j m k
    have l := mem_inter.mp ((mem_union.mp (mem_sdiff.mp m).1).resolve_left (mem_sdiff.mp m).2)
    exact avoidsLone s ab h one t (one _ l.1 k ▸ l.2)
  rw [worth_add _ (ab.symm.mono inter_subset_left sdiff_subset)] at a
  rw [worth_add _ (ab.symm.mono sdiff_subset inter_subset_left)] at b
  have split (S T : Goods m) : worth v (S \ T) + worth v (S ∩ T) = worth v S := by
    rw [← worth_add _ (sdiff_disjoint.mono_right inter_subset_right),sdiff_union_inter]
  linarith [split A V,split B U,s.posA,s.posB]

lemma leaveOne (s : screen v y H A B) (ab : Disjoint A B) (h : A ∪ B = H)
    (dj : Disjoint U V) (u : lowGap v y H U) (t : lowGap v y H V)
    (gu : g ∉ U) (gh : g ∈ H) (ch : c ∈ H) (cu : c ∉ U) (dh : d ∈ H)
    (du : d ∈ U) (ne : g ≠ c)
    (few : ∀ k ∈ H, big v y H k → k = g ∨ k = c ∨ k = d) :
    worth v H - (v g + v c) < y := by
  have small := singletonPlus s ab h t dh (disjoint_left.mp dj du) (show H ∩ U ⊆ H from inter_subset_left)
    (dj.mono_left inter_subset_right) (by
      intro k m l
      have z := (mem_inter.mp m).2
      rcases few k (mem_inter.mp m).1 l with rfl|rfl|w
      · contradiction
      · contradiction
      exact w)
  have eq : worth v H = worth v (H \ U) + worth v (H ∩ U) := by
    rw [← worth_add _ (sdiff_disjoint.mono_right inter_subset_right),sdiff_union_inter]
  have total : worth v H = worth v A + worth v B := h ▸ worth_add _ ab
  have sub : ({g,c} : Goods m) ⊆ H \ U := by simp [insert_subset_iff,gh,ch,gu,cu]
  have e := u.jump _ (sub.trans sdiff_subset) (sdiff_disjoint.mono_left sub)
  have hi : ¬worth v {g,c} < y := by
    intro low
    have z := attachTiny u sub sdiff_subset sdiff_disjoint low (by
      intro k km b
      obtain ⟨⟨kh,ku⟩,kg⟩ := (show (k ∈ H ∧ k ∉ U) ∧ k ∉ ({g,c} : Goods m) by
        simpa only [mem_sdiff] using km)
      have w := few k kh b
      simp only [mem_insert,mem_singleton] at kg
      grind)
    linarith [s.posA,s.posB]
  have large := e.resolve_left hi
  rw [priceTwo _ ne] at large
  linarith

lemma placeRare (s : screen v y H A B)
    (ab : Disjoint A B) (h : A ∪ B = H)
    (gh : g ∈ H) (ch : c ∈ H) (dh : d ∈ H)
    (gc : g ≠ c) (gd : g ≠ d) (cd : c ≠ d)
    (rc : worth v H - (v g + v d) < y) (rd : worth v H - (v g + v c) < y)
    (part : four P Q R (Hᶜ)) (gp : g ∈ P) (cq : c ∈ Q) (dr : d ∈ R)
    (vp : worth v P < y) (wp : worth w P < x) (wq : worth w Q < x) (wr : worth w R < x) :
    bins v w y x H := by
  have complete : P ∪ Q ∪ R = H := by
    ext j
    have q := part j
    simp only [mem_union,mem_compl] at q ⊢
    grind
  have qs : Q ⊆ H \ {g,d} := by
    have n : g ∉ Q := disjoint_left.mp part.dj gp
    have k : d ∉ Q := disjoint_left.mp part.ab.bc.dj.symm dr
    rw [← complete]
    intro j m
    simp only [mem_sdiff,mem_union,mem_insert,mem_singleton]
    grind
  have rs : R ⊆ H \ {g,c} := by
    have n : g ∉ R := disjoint_left.mp part.bc.dj gp
    have k : c ∉ R := disjoint_left.mp part.ab.bc.dj cq
    rw [← complete]
    intro j m
    simp only [mem_sdiff,mem_union,mem_insert,mem_singleton]
    grind
  have mq := worth_mon v s.nn qs
  have mr := worth_mon v s.nn rs
  rw [priceRest _ (show ({g,d} : Goods m) ⊆ H by simp [insert_subset_iff,gh,dh]),priceTwo _ gd] at mq
  rw [priceRest _ (show ({g,c} : Goods m) ⊆ H by simp [insert_subset_iff,gh,ch]),priceTwo _ gc] at mr
  exact ⟨_,_,_,complete,part.dj,part.bc.dj,part.ab.bc.dj,vp,mq.trans_lt rc,mr.trans_lt rd,wp,wq,wr⟩

lemma splitRest (s : screen w x H A B) (ab : Disjoint A B) (h : A ∪ B = H)
    (gh : g ∈ H) (ch : c ∈ H) (dh : d ∈ H) (zh : z ∈ H)
    (bg : big w x H g) (eq : worth w H = w g + w c + w d + w z + worth w L)
    (sm : ∀ j ∈ L, w j ≤ w z) :
    ∃ T ⊆ L, w c + worth w T < x ∧ w d + worth w (L \ T) < x := by
  have a := singleLow s ab h ch
  have b := singleLow s ab h dh
  have z0 := s.nn z
  unfold big at bg
  obtain ⟨r,r1,r2⟩ := exists_between (show max (max (w c) (w d))
    ((w c + w d + worth w L + w z)/2) < x from
      max_lt (max_lt a b) (by linarith))
  obtain ⟨j,k⟩ := max_lt_iff.mp r1
  let δ := 2*r - w c - w d - worth w L
  have dz : w z < δ := by unfold δ; linarith
  obtain ⟨t,q,u,_,l,_⟩ := E3130.Fill.smallCut s.nn (z0.trans_lt dz)
    (fun i m => (sm i m).trans dz.le)
    (sub_nonneg.mpr (le_max_left _ _ |>.trans j.le : w c ≤ r))
    (sub_nonneg.mpr (le_max_right _ _ |>.trans j.le : w d ≤ r))
    (Or.inr (by unfold δ; linarith))
  exact ⟨t,q,by linarith,by linarith⟩

lemma rare (s : screen v y H A B) (t : screen w x H A B)
    (ab : Disjoint A B) (h : A ∪ B = H)
    (one : ∀ j ∈ A, big v y H j → j = g) (ga : g ∈ A)
    (bg : big v y H g) (cb : c ∈ B) (db : d ∈ B) (cd : d < c)
    (bc : big v y H c) (bd : big v y H d)
    (few : ∀ k ∈ H, big v y H k → k = g ∨ k = c ∨ k = d)
    (sw : ∀ k ∈ H, big v y H k → big w x H k)
    (dj : Disjoint U V) (u : lowGap v y H U) (r : lowGap v y H V)
    (cu : c ∈ U) (dv : d ∈ V) : bins v w y x H := by
  have ah : A ⊆ H := h ▸ subset_union_left
  have bh : B ⊆ H := h ▸ subset_union_right
  have gh := ah ga
  have ch := bh cb
  have dh := bh db
  have gc : g ≠ c := fun e => disjoint_left.mp ab ga (e.symm ▸ cb)
  have gd : g ≠ d := fun e => disjoint_left.mp ab ga (e.symm ▸ db)
  have gu := avoidsLone s ab h one u
  have gv := avoidsLone s ab h one r
  have rc := leaveOne s ab h dj u r gu gh dh (disjoint_left.mp dj.symm dv) ch cu gd (by
    intro i m k
    exact (few _ m k).imp_right Or.symm)
  have rd := leaveOne s ab h dj.symm r u gv gh ch (disjoint_left.mp dj cu) dh dv gc few
  let M := H \ {g,c,d}
  have hn : M.Nonempty := by
    by_contra! no
    have am : A ⊆ {g} := by
      intro j m
      have z : j ∉ M := by simp [no]
      have jc : j ≠ c := fun e => disjoint_left.mp ab m (e.symm ▸ cb)
      have jd : j ≠ d := fun e => disjoint_left.mp ab m (e.symm ▸ db)
      simpa [M,ah m,jc,jd] using z
    have aa := worth_mon v s.nn am
    rw [priceOne] at aa
    linarith [s.posA,singleLow s ab h gh]
  let z := M.max' hn
  have zm : z ∈ M := max'_mem _ _
  have zh := (mem_sdiff.mp zm).1
  have zne := (mem_sdiff.mp zm).2
  simp only [mem_insert,mem_singleton,not_or] at zne
  have small : ¬big v y H z := fun q => by have := few _ zh q; tauto
  have rank (k : Fin m) (m : k ∈ H) (l : big v y H k) : z < k := by
    by_contra! no
    exact small (lt_of_lt_of_le l (s.ord _ m _ zh no))
  let L := M.erase z
  have calcH : worth w H = w g + w c + w d + w z + worth w L := by
    have calcM : worth w M = worth w H - worth w {g,c,d} :=
      priceRest _ (by simp [insert_subset_iff,gh,ch,dh])
    have q : worth w {g,c,d} = w g + (w c + w d) := by
      unfold worth additive_valuation
      simp [gc,gd,cd.ne']
    have e : worth w L + w z = worth w M := sum_erase_add _ _ zm
    linarith
  
  by_cases p : w g + w z < x
  · have vz : worth v {g,z} < y := by
      rcases em (z ∈ U) with zu|zu
      · exact singletonPlus s ab h r gh gv (by simp [insert_subset_iff,gh,zh])
          (by simp [gv,disjoint_left.mp dj zu]) (by
            intro i im z1
            rcases mem_insert.mp im with e|e
            · exact e
            exact (small ((mem_singleton.mp e) ▸ z1)).elim)
      exact singletonPlus s ab h u gh gu (by simp [insert_subset_iff,gh,zh]) (by simp [gu,zu]) (by
        intro i im z1
        rcases mem_insert.mp im with e|e
        · exact e
        exact (small ((mem_singleton.mp e) ▸ z1)).elim)
    obtain ⟨T,tl,qt,rt⟩ := splitRest t ab h gh ch dh zh (sw _ gh bg) calcH
      (fun j m => t.ord _ (mem_sdiff.mp (mem_erase.mp m).2).1 _ zh
        (le_max' _ _ (mem_erase.mp m).2))
    have cm : c ∉ M := by simp [M]
    have dm : d ∉ M := by simp [M]
    have cl : c ∉ L := fun n => cm (mem_erase.mp n).2
    have dl : d ∉ L := fun n => dm (mem_erase.mp n).2
    have wc : worth w (insert c T) = w c + worth w T := sum_insert (fun k => cl (tl k))
    have wd : worth w (insert d (L \ T)) = w d + worth w (L \ T) :=
      sum_insert (fun k => dl (mem_sdiff.mp k).1)
    refine placeRare (w:=w) (x:=x) s ab h gh ch dh gc gd cd.ne' rc rd (P:={g,z}) (Q:=insert c T) (R:=insert d (L \ T)) ?_
      (by simp) (by simp) (by simp) vz (by rwa [priceTwo w (Ne.symm zne.1)])
      (by rwa [wc]) (by rwa [wd])
    intro j
    have m : j ∈ T → j ∈ L := fun k => tl k
    simp only [mem_compl,L,M,mem_erase,mem_insert,mem_singleton,mem_sdiff] at m ⊢
    grind
  have wdz : w d + w z < x := by
    by_contra! n
    have gg := t.ord _ zh _ gh (rank _ gh bg).le
    have cc := t.ord _ dh _ ch cd.le
    exact noCrossPairs t gh zh ch dh (Ne.symm zne.1) gc gd zne.2.1 zne.2.2 cd.ne'
      (by linarith) (by linarith) (by linarith) (by linarith)
  have qc : worth w (insert c L) < x := by
    have ne : c ∉ L := by simp [L,M]
    have e : worth w (insert c L) = w c + worth w L := sum_insert ne
    have l := sw _ dh bd
    unfold big at l
    linarith
  refine placeRare (w:=w) (x:=x) s ab h gh ch dh gc gd cd.ne' rc rd (P:={g}) (Q:=insert c L) (R:={d,z}) ?_
    (by simp) (by simp) (by simp) (by rw [priceOne];exact singleLow s ab h gh)
    (by rw [priceOne];exact singleLow t ab h gh) qc (by rwa [priceTwo _ (Ne.symm zne.2.2)])
  intro j
  simp only [mem_compl,L,M,mem_erase,mem_insert,mem_singleton,mem_sdiff]
  grind

lemma outnumber (s : screen v y H A B) (t : screen w x H A B)
    (ab : Disjoint A B) (h : A ∪ B = H)
    (sw : ∀ k ∈ H, big v y H k → big w x H k)
    (ga : g ∈ A) (bg : big v y H g) (one : ∀ j ∈ A, big v y H j → j = g) :
    bins v w y x H := by
  obtain ⟨U,V,j,u,r⟩ := s.pair
  obtain ⟨c,k,l⟩ := needSecond s ab h one ga j u r
  obtain ⟨d,n,m'⟩ := needSecond s ab h one ga j.symm r u
  obtain ⟨cb,cu⟩ := mem_inter.mp k
  obtain ⟨db,dv⟩ := mem_inter.mp n
  have ne : c ≠ d := fun e => disjoint_left.mp j cu (e.symm ▸ dv)
  have hb : B ⊆ H := h ▸ subset_union_right
  by_cases extra : ∃ z ∈ B, big v y H z ∧ z ≠ c ∧ z ≠ d
  · obtain ⟨z,zb,bz,zc,zd⟩ := extra
    have f {i j k : Fin m} (bi : i ∈ B) (bj : j ∈ B) (bk : k ∈ B)
        (ij : i < j) (jk : j < k) (li : big v y H i) : bins v w y x H :=
      packThree s t ab h bi bj bk ij jk li (sw _ (hb bi) li)
    rcases lt_or_gt_of_ne ne with e|e
    · rcases lt_or_gt_of_ne zc with p|p
      · exact f zb cb db p e bz
      rcases lt_or_gt_of_ne zd with q|q
      · exact f cb zb db p q l
      exact f cb db zb e q l
    rcases lt_or_gt_of_ne zd with p|p
    · exact f zb db cb p e bz
    rcases lt_or_gt_of_ne zc with q|q
    · exact f db zb cb p q m'
    exact f db cb zb e q m'
  have few : ∀ k ∈ H, big v y H k → k = g ∨ k = c ∨ k = d := by
    intro z zh q
    rw [← h,mem_union] at zh
    rcases zh with a|b
    · exact .inl (one _ a q)
    exact .inr (or_iff_not_imp_left.mpr fun nc => by
      by_contra nd
      exact extra ⟨z,b,q,nc,nd⟩)
  rcases lt_or_gt_of_ne ne with e|e
  · exact rare s t ab h one ga bg db cb e m' l
      (fun _ i a => (few _ i a).imp_right Or.symm) sw j.symm r u dv cu
  exact rare s t ab h one ga bg cb db e l m' few sw j u r cu dv

lemma dich (s : screen v y H A B) (ab : Disjoint A B) (h : A ∪ B = H) :
    (∃ g ∈ A, big v y H g ∧ ∀ k ∈ A, big v y H k → k = g) ∨
    ∃ g ∈ A, ∃ j ∈ A, g < j ∧ big v y H g := by
  obtain ⟨U,V,_,u,_⟩ := s.pair
  obtain ⟨g,m,q⟩ := haveLarge s ab h u
  have ga := (mem_sdiff.mp m).1
  by_cases r : ∀ k ∈ A, big v y H k → k = g
  · exact .inl ⟨_,ga,q,r⟩
  push Not at r
  obtain ⟨j,ja,b,ne⟩ := r
  rcases lt_or_gt_of_ne ne with e|e
  · exact .inr ⟨j,ja,g,ga,e,b⟩
  exact .inr ⟨g,ga,j,ja,e,q⟩

lemma packOriented (s : screen v y H A B) (t : screen w x H A B)
    (ab : Disjoint A B) (h : A ∪ B = H)
    (sw : ∀ k ∈ H, big v y H k → big w x H k) : bins v w y x H := by
  rcases dich s ab h with ⟨g,a,b,o⟩|⟨g,a,j,ja,i,gv⟩
  · exact outnumber s t ab h sw a b o
  rcases dich s.rev ab.symm ((union_comm B A).trans h) with ⟨k,r,b,o⟩|⟨c,r,d,db,l,cv⟩
  · exact outnumber s.rev t.rev ab.symm ((union_comm B A).trans h) sw r b o
  have ra : A ⊆ H := h ▸ subset_union_left
  have rb : B ⊆ H := h ▸ subset_union_right
  have gw := sw g (ra a) gv
  refine packRemove ab h (singleton_subset_iff.mpr a) r cv (sw c (rb r) cv) s t ?_ ?_ ?_ ?_
  · rw [priceOne]
    unfold big at gv
    rw [← h,worth_add _ ab] at gv
    linarith [s.posB]
  · rw [priceOne]
    unfold big at gw
    rw [← h,worth_add _ ab] at gw
    linarith [t.posB]
  · rw [priceOne]
    exact exchangeTwo s ab h a ja r db i l
  rw [priceOne]
  exact exchangeTwo t ab h a ja r db i l
end E3130.SortedBins
open E3130.SortedBins

theorem epmms_two_low_packing {m : ℕ} (v w : Fin m → ℝ) (y x : ℝ)
    (A B H : Goods m) (ab : Disjoint A B) (h : A ∪ B = H)
    (s : E3130.SortedBins.screen v y H A B) (t : E3130.SortedBins.screen w x H A B) :
    E3130.SortedBins.bins v w y x H := by
  by_cases sw : ∀ k ∈ H, E3130.SortedBins.big v y H k → E3130.SortedBins.big w x H k
  · exact E3130.SortedBins.packOriented s t ab h sw
  push Not at sw
  obtain ⟨g,gh,b,no⟩ := sw
  apply E3130.SortedBins.bins.rev
  apply E3130.SortedBins.packOriented t s ab h
  intro k kh l
  rcases le_total k g with q|q
  · exact False.elim (no (lt_of_lt_of_le l (t.ord _ kh _ gh q)))
  exact lt_of_lt_of_le b (s.ord _ gh _ kh q)
