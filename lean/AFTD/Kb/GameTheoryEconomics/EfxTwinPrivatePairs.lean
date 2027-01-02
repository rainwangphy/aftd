import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinSharedDeletions
import AFTD.Kb.GameTheoryEconomics.EfxSharedSeatReturn
import AFTD.Kb.GameTheoryEconomics.EfxOneActiveMinimalPair
import AFTD.Kb.GameTheoryEconomics.EfxSparePairReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinExclusiveReserves
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists

/-!
# efx_twin_private_pairs

Topic: fair_division   Node: 39165f85d344

Provenance: helper lemma. OP-7, IN-3967. Three-return application of efx_twin_shared_deletions. The three-spare bound is from arXiv:2612.45371 Lemma C.9 via efx_spare_pair_reduction.

There are three positive additive rows on a finite ground set, an exterior R and a disjoint reserve T. For each row i, the floor F_i is at least her value of T and no subset of R has value F_i. The higher threshold M_i is at least F_i. Every mutual EFX division of R by two helpers strictly above F has a deletion of an occupied seat worth more than M to the missing helper. For every mutual EFX allocation to two helpers on disjoint parts of R at F, each spare good g of R makes one holder fail a deletion test against T+g. At the floors F on R with T returned, assume there is neither a complete EFX allocation nor a partial EFX witness. A witness requires a holder to weakly prefer her seat to another seat at which she would still meet her floor and cover deletions of the third. Each helper has a reserve disjoint from R, worth at least M to her and at most F to the others in their respective rows, whose return to R also allows neither a complete EFX allocation nor a witness at F. Fix two different helpers who can divide R in mutual EFX strictly above M. Among disjoint seats in R that pay them strictly above M in mutual EFX there is a pair of minimum total cardinality leaving one or two goods of R unused. Each seat falls to at most M for its holder upon any deletion, and in full is worth less than F to each of the other two helpers.
-/

set_option maxHeartbeats 1100000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree EfxTwoSpare
variable {m : ℕ} {u : Rows m} {F M : I → ℝ} {R T X Y Z P Q H : Bag m} {i j k : I} {g : Fin m}

/-- Paying the peak, with mutual deletion comparisons. -/
structure Duo (u : Rows m) (M : I → ℝ) (R X Y : Bag m) (i j : I) : Prop where
  xy : Disjoint X Y
  sub : X ∪ Y ⊆ R
  ix : M i < EfxTwin.V (u i) X
  jy : M j < EfxTwin.V (u j) Y
  ip : Pass (u i) X Y
  jp : Pass (u j) Y X

lemma Duo.flip (p : Duo u M R X Y i j) : Duo u M R Y X j i :=
  ⟨p.xy.symm,by rw [union_comm]; exact p.sub,p.jy,p.ix,p.jp,p.ip⟩
lemma Duo.first (p : Duo u M R X Y i j) (h : Returns u F M R T) : Take u F i X Y :=
  ⟨(h.cap i).trans p.ix.le,p.ip⟩

def Shortest (u : Rows m) (M : I → ℝ) (R X Y : Bag m) (i j : I) :=
  Duo u M R X Y i j ∧ ∀ P Q, Duo u M R P Q i j → X.card + Y.card ≤ P.card + Q.card

lemma Shortest.flip (s : Shortest u M R X Y i j) : Shortest u M R Y X j i :=
  ⟨s.1.flip,fun P Q k => by rw [add_comm,add_comm P.card]; exact s.2 Q P k.flip⟩

lemma Shortest.drop (s : Shortest u M R X Y i j) (h : Returns u F M R T) (gx : g ∈ X)
    (pay : M i < EfxTwin.V (u i) (X.erase g)) (ok : Pass (u i) (X.erase g) Y) : False := by
  have small := s.2 (X.erase g) Y ⟨s.1.xy.mono_left (erase_subset g X),
    (union_subset_union (erase_subset _ _) Subset.rfl).trans s.1.sub,pay,s.1.jy,ok,
    pass_shrink (h.pos j) s.1.jp Subset.rfl (erase_subset _ _)⟩
  have lt := card_erase_lt_of_mem gx
  omega

def ClaimSeat (u : Rows m) (M : I → ℝ) (P Q : Bag m) (k : I) :=
  M k < EfxTwin.V (u k) P ∧ Pass (u k) P Q ∧
    ∃ g ∈ P, M k < EfxTwin.V (u k) (P.erase g) ∧ Pass (u k) (P.erase g) Q

lemma Returns.claim (h : Returns u F M R T) (k : I)
    (win : M k < price (u k) ∅ P) (best : price (u k) ∅ Q ≤ price (u k) ∅ P) :
    ClaimSeat u M P Q k := by
  have zero := (((sm (h.pos k)).monotone (empty_subset T)).trans (h.below k)).trans (h.cap k)
  obtain ⟨g,gp,big⟩ := lt_price zero win
  obtain ⟨x,xp,top⟩ := P.exists_max_image (fun z => EfxTwin.V (u k) (P.erase z)) ⟨g,gp⟩
  have low := big.trans_le (top g gp)
  have dom := best.trans (priceLe (zero.trans low.le) top)
  exact ⟨win.trans_le (h.priceBound k _),fun _ hz =>
    (erasePrice hz).trans (best.trans (h.priceBound k _)),x,xp,low,fun _ hz => (erasePrice hz).trans dom⟩

lemma Returns.charge (h : Returns u F M R T) (d : Apart i j k)
    (p : Duo u M R X Y i j) (eq : X ∪ Y = R) :
    ClaimSeat u M X Y k ∨ ClaimSeat u M Y X k := by
  have w := h.block i j k X Y d ⟨⟨p.xy,eq⟩,(h.cap i).trans_lt p.ix,
    (h.cap j).trans_lt p.jy,p.ip,p.jp⟩
  rcases le_total (price (u k) ∅ Y) (price (u k) ∅ X) with l|l
  · rw [score,max_eq_left l] at w
    exact .inl (h.claim _ w l)
  rw [score,max_eq_right l] at w
  exact .inr (h.claim _ w l)

lemma Shortest.fullLeft (s : Shortest u M R X Y i j) (h : Returns u F M R T)
    (d : Apart i j k) (eq : X ∪ Y = R) (kx : ClaimSeat u M X Y k) : False := by
  have kj : Duo u M R X Y k j := ⟨s.1.xy,s.1.sub,kx.1,s.1.jy,kx.2.1,s.1.jp⟩
  rcases h.charge (show Apart k j i from ⟨d.2.2.symm,d.2.1.symm,d.1.symm⟩) kj eq with ix|iy
  · obtain ⟨g,gx,pay,ok⟩ := ix.2.2
    exact s.drop h gx pay ok
  have ki : Duo u M R X Y k i := ⟨s.1.xy,s.1.sub,kx.1,iy.1,kx.2.1,iy.2.1⟩
  rcases h.charge (show Apart k i j from ⟨d.2.1.symm,d.2.2.symm,d.1⟩) ki eq with jx|jy
  · obtain ⟨g,gx,pay,ok⟩ := jx.2.2
    have smaller := s.flip.2 (X.erase g) Y ⟨s.1.xy.mono_left (erase_subset g X),
      (union_subset_union (erase_subset _ _) Subset.rfl).trans s.1.sub,pay,iy.1,ok,
      pass_shrink (h.pos i) iy.2.1 Subset.rfl (erase_subset _ _)⟩
    have lt := card_erase_lt_of_mem gx
    omega
  obtain ⟨g,gy,pay,ok⟩ := jy.2.2
  exact s.flip.drop h gy pay ok

lemma Shortest.spare (s : Shortest u M R X Y i j) (h : Returns u F M R T)
    (d : Apart i j k) : (R \ (X ∪ Y)).Nonempty := by
  by_contra bad
  have eq := Subset.antisymm s.1.sub (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp bad))
  rcases h.charge d s.1 eq with l|l
  · exact s.fullLeft h d eq l
  exact s.flip.fullLeft h ⟨d.1.symm,d.2.2,d.2.1⟩ ((union_comm _ _).trans eq) l

lemma Shortest.noShare (s : Shortest u M R X Y i j) (h : Returns u F M R T)
    (d : Apart i j k) (kx : Take u F k X Y) : False := by
  have sh : Shared u F R X Y i k j := ⟨⟨d.2.1,d.1,d.2.2.symm⟩,s.1.xy,s.1.sub,s.spare h d,
    s.1.first h,kx,s.1.flip.first h⟩
  have high := h.above sh
  have cheap : EfxTwin.V (u i) Y < rate u F i X := by
    by_contra! win
    obtain ⟨g,gg⟩ := sh.spare
    exact EfxOneSpare.oneSpare h.pos h.dt h.nw h.omission d s.1.xy s.1.sub gg sh.left sh.lone
      (.inl kx) (.inr kx) (.inl ((canPay h.pos).mpr win))
  rw [rate,max_eq_right ((h.cap i).trans high.le)] at cheap
  obtain ⟨g,gx,win⟩ := lt_price
    ((((sm (h.pos i)).monotone (empty_subset T)).trans (h.below i)).trans
      ((h.cap i).trans (le_max_left _ _))) (max_lt_iff.mpr ⟨high,cheap⟩)
  exact s.drop h gx (max_lt_iff.mp win).1 (pass_le (h.pos i) (max_lt_iff.mp win).2.le)

lemma Shortest.missing (s : Shortest u M R X Y i j) (h : Returns u F M R T)
    (d : Apart i j k) : EfxTwin.V (u k) X < F k ∧ EfxTwin.V (u k) Y < F k := by
  have low : max (EfxTwin.V (u k) X) (EfxTwin.V (u k) Y) < F k := by
    by_contra! afford
    rcases le_total (EfxTwin.V (u k) Y) (EfxTwin.V (u k) X) with l|l
    · rw [max_eq_left l] at afford
      exact s.noShare h d ⟨afford,pass_le (h.pos k) l⟩
    rw [max_eq_right l] at afford
    exact s.flip.noShare h ⟨d.1.symm,d.2.2,d.2.1⟩ ⟨afford,pass_le (h.pos k) l⟩
  exact max_lt_iff.mp low

lemma Returns.makeShared (h : Returns u F M R T) (d : Apart i j k)
    (xy : Disjoint X Y) (sub : X ∪ Y ⊆ R) (ix : Take u F i X Y) (jy : Take u F j Y X)
    (jx : F j ≤ EfxTwin.V (u j) X) (kx : EfxTwin.V (u k) X ≤ F k) :
    ∃ Z, Shared u F R X Z i j k := by
  have xr : X ⊆ R := subset_union_left.trans sub
  have yq : Y ⊆ R \ X := subset_sdiff.mpr ⟨subset_union_right.trans sub,xy.symm⟩
  have small := (h.priceBound k X).trans (kx.trans (h.cap k))
  have build (p : Fin m) (hp : p ∈ R \ X) (H : Bag m) (hs : H ⊆ (R \ X).erase p)
      (light : Light u i j X H) (rich : M k < EfxTwin.V (u k) H) : ∃ Z, Shared u F R X Z i j k := by
    have hq := subset_sdiff.mp (hs.trans (erase_subset _ _))
    have sp : p ∈ R \ (X ∪ H) := by
      obtain ⟨pr,px⟩ := mem_sdiff.mp hp
      exact mem_sdiff.mpr ⟨pr,fun e => (mem_union.mp e).elim px
        (fun t => (mem_erase.mp (hs t)).1 rfl)⟩
    have paid := (h.cap k).trans rich.le
    exact ⟨H,d,hq.2.symm,union_subset xr hq.1,⟨p,sp⟩,⟨ix.1,light.1⟩,⟨jx,light.2⟩,
      paid,pass_le (h.pos k) (kx.trans paid)⟩
  by_cases dark : ∃ p ∈ R \ X, EfxTwin.V (u i) X ≤ EfxTwin.V (u i) ((R \ X).erase p) ∨
      EfxTwin.V (u j) X ≤ EfxTwin.V (u j) ((R \ X).erase p)
  · obtain ⟨p,hp,win⟩ := dark
    obtain ⟨H,hs,hit,light,-⟩ := firstChoice h.pos win
    apply build p hp H hs light
    by_contra! poor
    have smH := (h.priceBound k H).trans poor
    have hq := subset_sdiff.mp (hs.trans (erase_subset _ _))
    have loc := union_subset xr hq.1
    rcases hit with v|v
    · exact (h.noTarget (show Apart j i k from ⟨d.1.symm,d.2.2,d.2.1⟩) hq.2.symm loc
        ⟨jx,light.2⟩ (ix.1.trans v) v small smH).not_ge ix.1
    exact (h.noTarget d hq.2.symm loc ⟨ix.1,light.1⟩ (jx.trans v) v small smH).not_ge jx
  push Not at dark
  have supported : Support u R F i j X (R \ X) :=
    ⟨⟨disjoint_sdiff_self_right,union_sdiff_of_subset xr⟩,
      ix.1.lt_of_ne (h.miss i X xr).symm,
      (jy.1.lt_of_ne (h.miss j Y (subset_union_right.trans sub)).symm).trans_le
        ((sm (h.pos j)).monotone yq),
      fun _ t => (dark _ t).1.le,pass_shrink (h.pos j) jy.2 yq Subset.rfl⟩
  have exceeds := h.block _ _ _ _ _ d supported
  have high : M k < price (u k) ∅ (R \ X) := by
    by_contra! no
    exact exceeds.not_ge (max_le small no)
  obtain ⟨p,hp,paid⟩ := lt_price (((sm (h.pos k)).monotone (empty_subset X)).trans
    (kx.trans (h.cap k))) high
  exact build p hp _ Subset.rfl
    ⟨pass_le (h.pos i) (dark p hp).1.le,pass_le (h.pos j) (dark p hp).2.le⟩ paid

lemma Shortest.cross (s : Shortest u M R X Y i j) (h : Returns u F M R T)
    (d : Apart i j k) : EfxTwin.V (u j) X < F j := by
  obtain ⟨kx,ky⟩ := s.missing h d
  have small := (h.priceBound k X).trans (kx.le.trans (h.cap k))
  have poor := (h.priceBound k Y).trans (ky.le.trans (h.cap k))
  have ix := s.1.first h
  have jy := s.1.flip.first h
  by_contra! paid
  have jenv : EfxTwin.V (u j) Y < EfxTwin.V (u j) X :=
    lt_of_not_ge fun t => (h.noTarget d s.1.xy s.1.sub ix jy.1 t small poor).not_ge paid
  have iy : EfxTwin.V (u i) Y < F i := by
    rcases le_total (EfxTwin.V (u i) Y) (EfxTwin.V (u i) X) with l|l
    · exact h.noTarget (show Apart j i k from ⟨d.1.symm,d.2.2,d.2.1⟩)
        s.1.xy.symm s.1.flip.sub jy ix.1 l poor small
    exact ((h.noTarget d s.1.xy.symm s.1.flip.sub
      ⟨ix.1.trans l,pass_le (h.pos i) l⟩ paid jenv.le poor small).not_ge jy.1).elim
  obtain ⟨Z,sh⟩ := h.makeShared d s.1.xy s.1.sub ix jy paid kx.le
  obtain ⟨g,gx,win⟩ := lt_price
    ((((sm (h.pos i)).monotone (empty_subset T)).trans (h.below i)).trans (h.cap i)) (h.above sh)
  exact s.drop h gx win (pass_le (h.pos i) (iy.le.trans ((h.cap i).trans win.le)))

lemma Returns.atMostTwo (h : Returns u F M R T) (ne : i ≠ j) (p : Duo u M R X Y i j)
    (ay : EfxTwin.V (u i) Y < F i) (bx : EfxTwin.V (u j) X < F j) :
    (R \ (X ∪ Y)).card ≤ 2 := by
  by_contra! bad
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := two_lt_card_iff.mp bad
  have ix := (p.first h).1
  have jy := (p.flip.first h).1
  obtain ⟨g,gr,U,W,dis,sub,ip,jp,ia,ja⟩ := threeSpare h.pos p.xy p.sub xy xz yz hx hy hz
    (ay.le.trans ix) (bx.le.trans jy)
  have tg := disjoint_left.mp h.dt gr
  have step (a : I) (A B : Bag m) (first : F a ≤ EfxTwin.V (u a) A)
      (gain : EfxTwin.V (u a) A + u a g ≤ EfxTwin.V (u a) B) :
      F a ≤ EfxTwin.V (u a) B ∧ Pass (u a) B (insert g T) := by
    have inc : EfxTwin.V (u a) (insert g T) ≤ EfxTwin.V (u a) B := by
      apply le_trans _ gain
      have q : EfxTwin.V (u a) (insert g T) = u a g + EfxTwin.V (u a) T := sum_insert tg
      rw [q,add_comm (u a g)]
      exact add_le_add ((h.below a).trans first) le_rfl
    exact ⟨first.trans ((le_add_of_nonneg_right (h.pos a g).le).trans gain),pass_le (h.pos a) inc⟩
  obtain ⟨fi,pi⟩ := step i X U ix ia
  obtain ⟨fj,pj⟩ := step j Y W jy ja
  exact h.omission i j U W g ne dis (sub.trans (erase_subset _ _))
    (mem_sdiff.mpr ⟨gr,fun t => (mem_erase.mp (sub t)).1 rfl⟩) ⟨fi,ip⟩ ⟨fj,jp⟩ pi pj

lemma Shortest.price (s : Shortest u M R X Y i j) (h : Returns u F M R T)
    (d : Apart i j k) : EfxThreeFree.price (u i) ∅ X ≤ M i := by
  have low := (s.flip.cross h (show Apart j i k from ⟨d.1.symm,d.2.2,d.2.1⟩)).le.trans (h.cap i)
  apply priceLe (((sm (h.pos i)).monotone (empty_subset Y)).trans low)
  intro g gx
  exact le_of_not_gt fun high => s.drop h gx high (pass_le (h.pos i) (low.trans high.le))

def PrivatePair (u : Rows m) (F M : I → ℝ) (R : Bag m) (i j k : I) :=
  ∃ X Y, Shortest u M R X Y i j ∧ (R \ (X ∪ Y)).Nonempty ∧ (R \ (X ∪ Y)).card ≤ 2 ∧
    price (u i) ∅ X ≤ M i ∧ price (u j) ∅ Y ≤ M j ∧
    EfxTwin.V (u i) Y < F i ∧ EfxTwin.V (u j) X < F j ∧
    EfxTwin.V (u k) X < F k ∧ EfxTwin.V (u k) Y < F k

lemma Returns.pair (h : Returns u F M R T) (d : Apart i j k)
    (sup : ∃ P Q, Support u R M i j P Q) : PrivatePair u F M R i j k := by
  classical
  obtain ⟨P,Q,e⟩ := sup
  let seats := fun v : Bag m × Bag m => Duo u M R v.1 v.2 i j
  have ex : seats (P,Q) := ⟨e.1.1,e.1.2.subset,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2⟩
  obtain ⟨⟨X,Y⟩,hp,minimal⟩ := (univ.filter seats).exists_min_image
    (fun v => v.1.card + v.2.card) ⟨(P,Q),mem_filter.mpr ⟨mem_univ _,ex⟩⟩
  have s : Shortest u M R X Y i j := ⟨(mem_filter.mp hp).2,fun P Q p =>
    minimal (P,Q) (mem_filter.mpr ⟨mem_univ _,p⟩)⟩
  have d' : Apart j i k := ⟨d.1.symm,d.2.2,d.2.1⟩
  have ay := s.flip.cross h d'
  have bx := s.cross h d
  exact ⟨X,Y,s,s.spare h d,h.atMostTwo d.1 s.1 ay bx,s.price h d,s.flip.price h d',
    ay,bx,s.missing h d⟩

end EfxSpare
open EfxSpare EfxThreeFree EfxTwin Finset

theorem efx_twin_private_pairs {m : ℕ} {u : Rows m} {F M : I → ℝ}
    {R T : Bag m} {i j k : I} (h : Returns u F M R T) (d : Apart i j k)
    (sup : ∃ P Q, Support u R M i j P Q) :
    PrivatePair u F M R i j k := h.pair d sup
