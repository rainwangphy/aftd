import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivatePairs
import AFTD.Kb.GameTheoryEconomics.EfxTwinSharedDeletions
import AFTD.Kb.GameTheoryEconomics.EfxSharedSeatReturn
import AFTD.Kb.GameTheoryEconomics.EfxSparePairReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxTwinVotesOfCompletion
import AFTD.Kb.GameTheoryEconomics.EfxThreeHalfFloorReduction

/-!
# efx_twin_exterior_size

Topic: fair_division   Node: bcd6b45f7ac9

Provenance: helper lemma. OP-7, IN-3967. Continuation of efx_twin_private_pairs. Apply ordinary three-agent additive EFX after setting aside personal singletons, and use the private seats in a disjoint pair for every other choice.

There are three positive additive rows on a finite ground set, an exterior R and a disjoint reserve T. For each row i, the floor F_i is at least her value of T and no subset of R has value F_i. The higher threshold M_i is at least F_i. Every mutual EFX division of R by two helpers strictly above F has a deletion of an occupied seat worth more than M to the missing helper. For every mutual EFX allocation to two helpers on disjoint parts of R at F, each spare good g of R makes one holder fail a deletion test against T+g. At the floors F on R with T returned, assume there is neither a complete EFX allocation nor a partial EFX witness. A witness requires a holder to weakly prefer her seat to another seat at which she would still meet her floor and cover deletions of the third. Each helper has a reserve disjoint from R, worth at least M to her and at most F to the others in their respective rows, whose return to R also allows neither a complete EFX allocation nor a witness at F. In addition, any prescribed pair can divide R in mutual EFX strictly above M. Then R has at least five goods and T has at least two. At most one helper can afford her F with any singleton in R. If one can, R has exactly five goods.
-/

set_option maxHeartbeats 1200000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {F M : I → ℝ} {R T D X Y Z : Bag m}
  {i j k : I} {p q r : Fin m} {f : Row m}

def Favorite (f : Row m) (D : Bag m) (p : Fin m) :=
  p ∈ D ∧ ∀ x ∈ D, f x ≤ f p

lemma vOne (f : Row m) (x : Fin m) : EfxTwin.V f {x} = f x := by
  simp [EfxTwin.V,additive_valuation]

lemma incOne {x : Fin m} (fp : Pos f) (s : x ∈ X) : f x ≤ EfxTwin.V f X :=
  (vOne f x).ge.trans ((sm fp).monotone (singleton_subset_iff.mpr s))

lemma residual (hu : ∀ a, Pos (u a)) (D : Bag m) :
    ∃ seats : I → Bag m, (∀ a, seats a ⊆ D) ∧
    (∀ a b, a ≠ b → Disjoint (seats a) (seats b)) ∧
    (∀ a b, a ≠ b → Pass (u a) (seats a) (seats b)) ∧
    ∀ x ∈ D, ∃ a, x ∈ seats a := by
  classical
  let v := fun (a : I) (x : Fin m) => if x ∈ D then u a x else (0:ℝ)
  have pos (a x) : 0 ≤ v a x := by
    dsimp [v]
    split
    · exact (hu a x).le
    exact le_rfl
  obtain ⟨σ,ef⟩ := efx_three_agents_additive_exists m v pos
  let seats := fun a => (bundle_of σ a).filter (· ∈ D)
  have val (a : I) (X : Bag m) : EfxTwin.V (v a) X = EfxTwin.V (u a) (X.filter (· ∈ D)) := by
    simp only [EfxTwin.V,additive_valuation,sum_filter,v]
  refine ⟨seats,fun _ _ hx => (mem_filter.mp hx).2,?_,?_,?_⟩
  · intro a b ab
    simp only [seats,bundle_of,disjoint_left,mem_filter,mem_univ,true_and]
    grind
  · intro a b ab x hx
    have cmp := ef a b ab x (mem_filter.mp hx).1
    change EfxTwin.V (v a) _ ≤ EfxTwin.V (v a) _ at cmp
    rw [val,val] at cmp
    have eq : ((bundle_of σ b).erase x).filter (· ∈ D) = (seats b).erase x := by
      ext y
      simp [seats,and_assoc]
    rw [eq] at cmp
    exact cmp
  exact fun x hx => ⟨σ x,by simp [seats,bundle_of,hx]⟩

lemma addFavorite (fp : Pos f) (fav : Favorite f D p) (qd : q ∈ D)
    (px : p ∉ X) (qy : q ∉ Y) (yd : Y ⊆ D) (pass : Pass f X Y) :
    Pass f (insert p X) (insert q Y) := by
  have put : EfxTwin.V f (insert p X) = f p + EfxTwin.V f X := sum_insert px
  intro g gg
  rw [put]
  rcases mem_insert.mp gg with eq|gy
  · subst g
    rw [erase_insert qy]
    by_cases em : Y = ∅
    · rw [em]
      exact ((sm fp).monotone (empty_subset X)).trans (le_add_of_nonneg_left (fp p).le)
    obtain ⟨z,zy⟩ := nonempty_iff_ne_empty.mpr em
    have val : EfxTwin.V f Y = f z + EfxTwin.V f (Y.erase z) := by
      conv => lhs; rw [← insert_erase zy]
      exact sum_insert (notMem_erase _ _)
    rw [val]
    exact add_le_add (fav.2 z (yd zy)) (pass z zy)
  have ne : g ≠ q := fun e => qy (e ▸ gy)
  rw [erase_insert_of_ne ne.symm]
  have qe : q ∉ Y.erase g := fun e => qy (mem_erase.mp e).2
  have val : EfxTwin.V f (insert q (Y.erase g)) = f q + EfxTwin.V f (Y.erase g) := sum_insert qe
  rw [val]
  exact add_le_add (fav.2 q qd) (pass g gy)

lemma favoritesComplete (hu : ∀ a, Pos (u a)) (places : I → Fin m) (dis : Function.Injective places)
    (fav : ∀ a, Favorite (u a) D (places a)) (paid : ∀ a, F a ≤ u a (places a)) :
    Complete u F D := by
  let A := univ.image places
  obtain ⟨s,sub,separate,pass,whole⟩ := residual hu (D \ A)
  let X := fun a => insert (places a) (s a)
  have out (a b : I) : places a ∉ s b := fun h =>
    (mem_sdiff.mp (sub b h)).2 (mem_image.mpr ⟨a,mem_univ _,rfl⟩)
  have apart (a b : I) (ne : a ≠ b) : Disjoint (X a) (X b) :=
    disjoint_insert_left.mpr ⟨fun h => (mem_insert.mp h).elim (fun e => ne (dis e)) (out a b),
      disjoint_insert_right.mpr ⟨out b a,separate a b ne⟩⟩
  have ok (a b : I) (ne : a ≠ b) : Take u F a (X a) (X b) :=
    ⟨(paid a).trans (incOne (hu a) (mem_insert_self _ _)),
      addFavorite (hu a) (fav a) (fav b).1 (out a a) (out b b) ((sub b).trans sdiff_subset) (pass a b ne)⟩
  have inside (a : I) : X a ⊆ D := insert_subset (fav a).1 ((sub a).trans sdiff_subset)
  have total : X 0 ∪ X 1 ∪ X 2 = D := by
    refine Subset.antisymm (union_subset (union_subset (inside 0) (inside 1)) (inside 2)) ?_
    intro x xd
    have present : ∃ a, x ∈ X a := by
      by_cases xa : x ∈ A
      · obtain ⟨a,_,rfl⟩ := mem_image.mp xa
        exact ⟨a,mem_insert_self _ _⟩
      obtain ⟨a,ha⟩ := whole x (mem_sdiff.mpr ⟨xd,xa⟩)
      exact ⟨a,mem_insert_of_mem ha⟩
    obtain ⟨a,ha⟩ := present
    simp only [mem_union]
    rcases EfxThird.all3 (show (0:I) ≠ 1 by decide) (show (0:I) ≠ 2 by decide)
      (show (1:I) ≠ 2 by decide) a with rfl|rfl|rfl
    · exact .inl (.inl ha)
    · exact .inl (.inr ha)
    exact .inr ha
  exact ⟨0,1,2,X 0,X 1,X 2,by unfold Apart; decide,apart _ _ (by decide),apart _ _ (by decide),
    apart _ _ (by decide),total,ok _ _ (by decide),(ok _ _ (by decide)).2,
    ok _ _ (by decide),(ok _ _ (by decide)).2,ok _ _ (by decide),(ok _ _ (by decide)).2⟩

def Atom (u : Rows m) (F : I → ℝ) (R : Bag m) (i : I) :=
  ∃ p ∈ R, F i ≤ u i p

def Prescribed (u : Rows m) (M : I → ℝ) (R : Bag m) :=
  ∀ i j : I, i ≠ j → ∃ P Q, Support u R M i j P Q

lemma Returns.zero (h : Returns u F M R T) (a : I) : EfxTwin.V (u a) ∅ ≤ F a :=
  ((sm (h.pos a)).monotone (empty_subset T)).trans (h.below a)

lemma Returns.relax (h : Returns u F M R T) : Returns u F F R T := by
  refine ⟨h.pos,h.dt,h.below,h.miss,fun _ => le_rfl,
    fun _ _ _ _ _ d s => (h.cap _).trans_lt (h.block _ _ _ _ _ d s),h.omission,h.nw,h.nc,?_⟩
  intro a
  obtain ⟨S,ds,high,t⟩ := h.own a
  exact ⟨S,ds,(h.cap a).trans high,t⟩

lemma Atom.best (a : Atom u F R i) :
    ∃ p, Favorite (u i) R p ∧ F i ≤ u i p := by
  obtain ⟨g,gr,h⟩ := a
  obtain ⟨p,pr,top⟩ := R.exists_max_image (u i) ⟨g,gr⟩
  exact ⟨p,⟨pr,top⟩,h.trans (top g gr)⟩

lemma Returns.tooSmall (h : Returns u F M R T) (low : ¬ Atom u F R i) (sub : X ⊆ R)
    (hi : M i < EfxTwin.V (u i) X) : 2 ≤ X.card := by
  have big := (h.cap i).trans_lt hi
  have ne : X.Nonempty := by
    by_contra bad
    rw [not_nonempty_iff_eq_empty.mp bad] at big
    exact big.not_ge (h.zero i)
  by_contra! small
  obtain ⟨p,hp⟩ := ne
  have eq : X = {p} := Subset.antisymm
    (fun _ ht => mem_singleton.mpr (card_le_one_iff.mp (by omega : X.card ≤ 1) ht hp))
    (singleton_subset_iff.mpr hp)
  rw [eq,vOne] at big
  exact low ⟨p,sub hp,big.le⟩

lemma Returns.besideAtom (h : Returns u F M R T) (ne : i ≠ j)
    (sp : p ∈ R) (paid : F i ≤ u i p)
    (jp : u j p < F j) (yr : Y ⊆ R) (jy : M j < EfxTwin.V (u j) Y) (iy : EfxTwin.V (u i) Y < F i) :
    R.card ≤ Y.card + 3 := by
  have py : p ∉ Y := fun hp => iy.not_ge (paid.trans (incOne (h.pos i) hp))
  have d : Disjoint ({p} : Bag m) Y := disjoint_singleton_left.mpr py
  have mem := singleton_subset_iff.mpr sp
  have ip : F i < EfxTwin.V (u i) {p} :=
    (paid.trans (vOne _ _).ge).lt_of_ne (h.miss i _ mem).symm
  have e : Duo u F R {p} Y i j :=
    ⟨d,union_subset mem yr,ip,(h.cap j).trans_lt jy,pass_le (h.pos i) (iy.le.trans ip.le),
     pass_le (h.pos j) ((vOne _ _).le.trans (jp.le.trans ((h.cap j).trans jy.le)))⟩
  have bd := h.relax.atMostTwo ne e iy ((vOne _ _).trans_lt jp)
  rw [card_sdiff_of_subset e.sub,card_union_of_disjoint d,card_singleton] at bd
  omega

lemma apartThird (ne : i ≠ j) : ∃ k, Apart i j k := by
  unfold Apart
  fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | decide

lemma Returns.exclusive (h : Returns u F M R T) (pr : Prescribed u M R) (ne : i ≠ j)
    (r : p ∈ R) (ip : F i ≤ u i p) : u j p < F j := by
  obtain ⟨k,d⟩ := apartThird ne
  obtain ⟨X,Y,s,sp,-,-,-,iy,-,-,jy⟩ := h.pair
    (show Apart i k j from ⟨d.2.1,d.1,d.2.2.symm⟩) (pr i k d.2.1)
  have py : p ∉ Y := fun hp => iy.not_ge (ip.trans (incOne (h.pos i) hp))
  have xr : X ⊆ R := subset_union_left.trans s.1.sub
  have yr : Y ⊆ R := subset_union_right.trans s.1.sub
  have xn : X.Nonempty := by
    by_contra bad
    have hi := (h.cap i).trans_lt s.1.ix
    rw [not_nonempty_iff_eq_empty.mp bad] at hi
    exact hi.not_ge (h.zero i)
  have spare : (R \ ({p} ∪ Y)).Nonempty := by
    obtain ⟨g,gg⟩ := sp
    obtain ⟨gr,out⟩ := mem_sdiff.mp gg
    by_cases eq : g = p
    · obtain ⟨x,hx⟩ := xn
      exact ⟨x,mem_sdiff.mpr ⟨xr hx,fun e => (mem_union.mp e).elim
        (fun t => out (mem_union_left _ ((eq.trans (mem_singleton.mp t).symm).symm ▸ hx)))
        (disjoint_left.mp s.1.xy hx)⟩⟩
    exact ⟨g,mem_sdiff.mpr ⟨gr,fun e => (mem_union.mp e).elim
      (fun t => eq (mem_singleton.mp t)) (fun t => out (mem_union_right _ t))⟩⟩
  by_contra! jp
  have ix := ip.trans (vOne (u i) p).ge
  have jx := jp.trans (vOne (u j) p).ge
  have ky := (h.cap k).trans s.1.jy.le
  have sh : Shared u F R {p} Y i j k := ⟨d,disjoint_singleton_left.mpr py,
    union_subset (singleton_subset_iff.mpr r) yr,spare,⟨ix,pass_le (h.pos i) (iy.le.trans ix)⟩,
    ⟨jx,pass_le (h.pos j) (jy.le.trans jx)⟩,
    ky,fun t ht => by
      rw [mem_singleton.mp ht,erase_singleton]
      exact (h.zero k).trans ky⟩
  have zero := (h.zero i).trans (h.cap i)
  exact (h.above sh).not_ge (priceLe zero (fun t ht => by
    rw [mem_singleton.mp ht,erase_singleton]
    exact zero))

lemma Returns.atMostFour (h : Returns u F M R T) (pr : Prescribed u M R)
    (ne : i ≠ j) (a : Atom u F R i) (b : Atom u F R j) : R.card ≤ 4 := by
  obtain ⟨p,r,ip⟩ := a
  obtain ⟨q,s,jq⟩ := b
  have jp := h.exclusive pr ne r ip
  have iq := h.exclusive pr ne.symm s jq
  have qr := singleton_subset_iff.mpr s
  have bill := (jq.trans (vOne (u j) q).ge).lt_of_ne (h.miss j _ qr).symm
  have bound := h.relax.besideAtom ne r ip jp qr bill ((vOne (u i) q).trans_lt iq)
  simpa using bound

lemma Returns.atMostFive (h : Returns u F M R T) (pr : Prescribed u M R)
    (d : Apart i j k) (a : Atom u F R i) : R.card ≤ 5 := by
  obtain ⟨X,Y,s,sp,-,-,-,-,-,ix,iy⟩ := h.pair
    (show Apart j k i from ⟨d.2.2,d.1.symm,d.2.1.symm⟩) (pr j k d.2.2)
  obtain ⟨p,r,ip⟩ := a
  have xx := h.besideAtom d.1 r ip (h.exclusive pr d.1 r ip)
    (subset_union_left.trans s.1.sub) s.1.ix ix
  have yy := h.besideAtom d.2.1 r ip (h.exclusive pr d.2.1 r ip)
    (subset_union_right.trans s.1.sub) s.1.jy iy
  have total := card_pos.mpr sp
  rw [card_sdiff_of_subset s.1.sub,card_union_of_disjoint s.1.xy] at total
  omega

lemma twoSmall (h : Returns u F M R T) {a : I} {B : Bag m} (s : X ⊆ B)
    (n : X.card ≤ 2) (t : ℝ) (zero : F a ≤ t) (small : ∀ x ∈ B, u a x ≤ t) :
    price (u a) ∅ X ≤ t := by
  have z := (h.zero a).trans zero
  refine priceLe z ?_
  intro g gx
  by_cases ne : (X.erase g).Nonempty
  · obtain ⟨x,hx⟩ := ne
    have bd : (X.erase g).card ≤ 1 := by rw [card_erase_of_mem gx]; omega
    have eq : X.erase g = {x} := Subset.antisymm
      (fun _ ht => mem_singleton.mpr (card_le_one_iff.mp bd ht hx)) (singleton_subset_iff.mpr hx)
    rw [eq,vOne]
    exact small x (s (mem_erase.mp hx).2)
  rwa [not_nonempty_iff_eq_empty.mp ne]

lemma Returns.thirdAtom (h : Returns u F M R T) (pr : Prescribed u M R)
    (d : Apart i j k) (a : Atom u F R i) (b : Atom u F R j) : Atom u F R k := by
  have bound := h.atMostFour pr d.1 a b
  obtain ⟨p,fp,ip⟩ := a.best
  obtain ⟨q,fq,jq⟩ := b.best
  have ne : p ≠ q := fun eq => (h.exclusive pr d.1 fp.1 ip).not_ge (eq.symm ▸ jq)
  have more : ∃ t ∈ R, t ≠ p ∧ t ≠ q := by
    obtain ⟨X,Y,s,sp,-⟩ := h.pair d (pr i j d.1)
    have xp : 0 < X.card := by
      by_contra! bad
      have pay := (h.cap i).trans_lt s.1.ix
      rw [card_eq_zero.mp (by omega : X.card = 0)] at pay
      exact pay.not_ge (h.zero i)
    have yp : 0 < Y.card := by
      by_contra! bad
      have pay := (h.cap j).trans_lt s.1.jy
      rw [card_eq_zero.mp (by omega : Y.card = 0)] at pay
      exact pay.not_ge (h.zero j)
    have total := card_pos.mpr sp
    rw [card_sdiff_of_subset s.1.sub,card_union_of_disjoint s.1.xy] at total
    have ex : 0 < (R \ {p,q}).card := by
      rw [card_sdiff_of_subset (insert_subset fp.1 (singleton_subset_iff.mpr fq.1))]
      have c : ({p,q} : Bag m).card ≤ 2 := card_le_two
      omega
    obtain ⟨t,ht⟩ := card_pos.mp ex
    simpa only [mem_sdiff,mem_insert,mem_singleton,not_or] using
      (show ∃ t, t ∈ R \ {p,q} from ⟨t,ht⟩)
  obtain ⟨t,tr,tp,tq⟩ := more
  let X := ({p,t} : Bag m)
  let Y := R \ X
  have xr : X ⊆ R := insert_subset fp.1 (singleton_subset_iff.mpr tr)
  have yr : Y ⊆ R := sdiff_subset
  have px : p ∈ X := mem_insert_self _ _
  have qy : q ∈ Y := mem_sdiff.mpr ⟨fq.1,by simp [X,ne.symm,tq.symm]⟩
  have nx : X.card = 2 := by simp [X,tp.symm]
  have ny : Y.card ≤ 2 := by
    dsimp [Y]
    rw [card_sdiff_of_subset xr]
    omega
  have pi := incOne (h.pos i) px
  have pj := incOne (h.pos j) qy
  have sup : Support u R F i j X Y := ⟨⟨disjoint_sdiff_self_right,union_sdiff_of_subset xr⟩,
    (ip.trans pi).lt_of_ne (h.miss i X xr).symm,(jq.trans pj).lt_of_ne (h.miss j Y yr).symm,
    fun _ hy => (erasePrice hy).trans ((twoSmall h yr ny _ ip fp.2).trans pi),
    fun _ hx => (erasePrice hx).trans ((twoSmall h xr nx.le _ jq fq.2).trans pj)⟩
  by_contra no
  have smk (x) (hx : x ∈ R) : u k x ≤ M k :=
    (le_of_not_ge fun pay => no ⟨x,hx,pay⟩).trans (h.cap k)
  exact (h.block _ _ _ _ _ d sup).not_ge (max_le (twoSmall h xr nx.le _ (h.cap k) smk)
    (twoSmall h yr ny _ (h.cap k) smk))

lemma aroundIndex (a : I) : ∃ i j, Apart i j a := by
  unfold Apart
  fin_cases a <;> decide

lemma Returns.many (h : Returns u F M R T) (pr : Prescribed u M R)
    (bd : R.card ≤ 4) (d : Apart i j k) (low : ¬ Atom u F R k) : Atom u F R i := by
  by_contra no
  obtain ⟨X,Y,s,sp,-⟩ := h.pair (show Apart i k j from ⟨d.2.1,d.1,d.2.2.symm⟩) (pr i k d.2.1)
  have xy := card_pos.mpr sp
  rw [card_sdiff_of_subset s.1.sub,card_union_of_disjoint s.1.xy] at xy
  have one := h.tooSmall no (subset_union_left.trans s.1.sub) s.1.ix
  have two := h.tooSmall low (subset_union_right.trans s.1.sub) s.1.jy
  omega

lemma Returns.five (h : Returns u F M R T) (pr : Prescribed u M R) : 5 ≤ R.card := by
  by_contra! bad
  have all (a : I) : ∃ g, Favorite (u a) R g ∧ F a ≤ u a g := by
    apply Atom.best
    by_contra low
    obtain ⟨i,j,d⟩ := aroundIndex a
    have small : R.card ≤ 4 := by omega
    exact low (h.thirdAtom pr d (h.many pr small d low)
      (h.many pr small ⟨d.1.symm,d.2.2,d.2.1⟩ low))
  choose g fav paid using all
  have diff : Function.Injective g := by
    intro i j eq
    by_contra ne
    have l := h.exclusive pr ne (fav i).1 (paid i)
    rw [eq] at l
    exact l.not_ge (paid j)
  apply h.nc
  apply favoritesComplete h.pos g diff _ paid
  intro a
  refine ⟨mem_union_left T (fav a).1,?_⟩
  intro x hx
  rcases mem_union.mp hx with r|t
  · exact (fav a).2 _ r
  exact (incOne (h.pos a) t).trans ((h.below a).trans (paid a))

lemma pairNoAtom (h : Returns u F M R T) (pr : Prescribed u M R) :
    ∃ i j k, Apart i j k ∧ ¬ Atom u F R i ∧ ¬ Atom u F R j := by
  by_cases a : ∃ i, Atom u F R i
  · obtain ⟨k,z⟩ := a
    obtain ⟨i,j,d⟩ := aroundIndex k
    have big := h.five pr
    refine ⟨i,j,k,d,?_,?_⟩
    · intro l
      have := h.atMostFour pr d.2.1 l z
      omega
    intro l
    have := h.atMostFour pr d.2.2 l z
    omega
  exact ⟨0,1,2,by unfold Apart; decide,fun z => a ⟨_,z⟩,fun z => a ⟨_,z⟩⟩

lemma Returns.reserveSize (h : Returns u F M R T) (pr : Prescribed u M R) :
    2 ≤ T.card := by
  obtain ⟨i,j,k,d,ni,nj⟩ := pairNoAtom h pr
  obtain ⟨X,Y,s,⟨g,gg⟩,-⟩ := h.pair d (pr i j d.1)
  by_contra! bd
  have r := (mem_sdiff.mp gg).1
  have small : (insert g T).card ≤ 2 := (card_insert_le _ _).trans (by omega)
  have pass {a : I} (no : ¬Atom u F R a) {P : Bag m} (pay : F a ≤ EfxTwin.V (u a) P) :
      Pass (u a) P (insert g T) := by
    have light (x) (hx : x ∈ insert g T) : u a x ≤ F a := by
      rcases mem_insert.mp hx with rfl|xt
      · exact le_of_not_ge fun t => no ⟨_,r,t⟩
      exact (incOne (h.pos a) xt).trans (h.below a)
    intro x hx
    exact (erasePrice hx).trans ((twoSmall h Subset.rfl small (F a) le_rfl light).trans pay)
  exact h.omission i j X Y g d.1 s.1.xy s.1.sub gg (s.1.first h) (s.1.flip.first h)
    (pass ni (s.1.first h).1) (pass nj (s.1.flip.first h).1)

end EfxSpare

open EfxSpare EfxTwin EfxThreeFree Finset

theorem efx_twin_exterior_size {m : ℕ} {u : Rows m} {F M : I → ℝ} {R T : Bag m}
    (h : Returns u F M R T) (pr : Prescribed u M R) :
    5 ≤ R.card ∧ 2 ≤ T.card ∧
    (∀ i j, i ≠ j → Atom u F R i → ¬ Atom u F R j) ∧
    (∀ i, Atom u F R i → R.card = 5) := by
  have big := h.five pr
  refine ⟨big,h.reserveSize pr,fun _ _ ne a b => ?_,?_⟩
  · have four := h.atMostFour pr ne a b
    omega
  intro i a
  obtain ⟨j,k,d⟩ := aroundIndex i
  exact le_antisymm (h.atMostFive pr ⟨d.2.1.symm,d.2.2.symm,d.1⟩ a) big
