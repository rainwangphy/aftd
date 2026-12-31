import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFrequencyEncoding
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_gap_alignment

Topic: combinatorics   Node: 8a8e530da250

Provenance: helper lemma. IN-3659, OP-4544. Conjecture 1 of arXiv:2403.02276. Theorems 1.1 and 1.2 and Section 6 of arXiv:2612.40620 give an exponential sufficient threshold and ask to improve it. Second-round displacement estimate for ulam_quadratic_anticode. The retained symbols may include members of R.

Let 2^128≤d, 2^1024 d²<n≤2^601 d³ and m=floor(√d). Suppose G has diameter at most d and size at least n^d/4. Assume t^6≤d and d−t≤|R|≤d in the sense d≤|R|+t and |R|≤d. Every member is at distance at most t from one order off R. For every i in G there is a subfamily L missing at most |G|/128 rows such that each j in L admits an aligning deletion with i of size at most d, and each retained symbol has its number of predecessors outside R changed by at most 2m.
-/

section
namespace UBound
open Finset
variable {n : ℕ}

-- Inserting a symbol into gap r splits only that gap.
private def gapInsert (r : ℕ) (T : Finset ℕ) : Finset ℕ :=
  insert (r+1) (T.image fun z => if z ≤ r then z else z+1)

private lemma gapInsert_card (r : ℕ) (T : Finset ℕ) :
    (gapInsert r T).card ≤ T.card+1 := by
  unfold gapInsert
  exact (card_insert_le _ _).trans (Nat.add_le_add card_image_le (le_refl 1))

private lemma gapInsert_mem (i : Word n) (Y : Pool n) (x y : Fin n) (hx : x ∉ Y)
    (r : ℕ) (hr : rk i Y x = r) (T : Finset ℕ) (hy : rk i Y y ∈ T) :
    rk i (insert x Y) y ∈ gapInsert r T := by
  have base : (if rk i Y y ≤ r then rk i Y y else rk i Y y+1) ∈ gapInsert r T :=
    mem_insert_of_mem (mem_image_of_mem _ hy)
  by_cases lt : pos i x < pos i y
  · have le : r ≤ rk i Y y := by
      rw [← hr]
      unfold rk
      exact card_le_card fun z hz => mem_filter.mpr
        ⟨(mem_filter.mp hz).1, lt_trans (mem_filter.mp hz).2 lt⟩
    have er : rk i (insert x Y) y = rk i Y y+1 := by
      unfold rk
      rw [filter_insert, if_pos lt, card_insert_of_notMem]
      exact fun h => hx (mem_filter.mp h).1
    rw [er]
    rcases le.eq_or_lt with h|h
    · rw [← h]
      exact mem_insert_self _ _
    rw [if_neg (not_le.mpr h)] at base
    exact base
  have le : rk i Y y ≤ r := by
    rw [← hr]
    unfold rk
    exact card_le_card fun z hz => mem_filter.mpr
      ⟨(mem_filter.mp hz).1, lt_of_lt_of_le (mem_filter.mp hz).2 (le_of_not_gt lt)⟩
  rw [if_pos le] at base
  simpa only [rk, filter_insert, if_neg lt] using base

private lemma gapPin {K : ℕ} (F : Fam n) (Y X : Pool n) (O : Fin n → Finset ℕ)
    (fn : F.Nonempty) (dis : Disjoint X Y)
    (same : ∀ i ∈ F, ∀ j ∈ F, Same i j Y)
    (inside : ∀ i ∈ F, ∀ x ∈ X, rk i Y x ∈ O x)
    (cap : ∀ x ∈ X, (O x).card + X.card ≤ K) :
    ∃ L ⊆ F, L.Nonempty ∧ F.card ≤ K^X.card * L.card ∧
      ∀ i ∈ L, ∀ j ∈ L, Same i j (Y ∪ X) := by
  classical
  induction X using Finset.induction_on generalizing F Y O with
  | empty =>
    refine ⟨F,Subset.rfl,fn,by simp,?_⟩
    simpa using same
  | @insert x X hx ih =>
    have xY : x ∉ Y := disjoint_left.mp dis (mem_insert_self x X)
    have sx := cap x (mem_insert_self x X)
    have bd : (O x).card ≤ K := by omega
    obtain ⟨r,_,L,lf,ln,ls,val⟩ := pin F fn (fun i => rk i Y x) (O x)
      (fun i hi => inside i hi x (mem_insert_self x X)) bd
    have sl (i : Word n) (hi : i ∈ L) (j : Word n) (hj : j ∈ L) :
        Same i j (insert x Y) := by
      refine fillRank i j (insert x Y) {x} ((same i (lf hi) j (lf hj)).mono ?_) ?_
      · intro z hz
        obtain ⟨hz₁,hz₂⟩ := mem_sdiff.mp hz
        exact (mem_insert.mp hz₁).resolve_left fun e => hz₂ (mem_singleton.mpr e)
      intro z hz
      have zx := mem_singleton.mp (mem_inter.mp hz).2
      subst z
      have idr (a : Word n) : rk a (insert x Y) x = rk a Y x := by
        simp [rk,filter_insert]
      rw [idr,idr,val i hi,val j hj]
    have nextDis : Disjoint X (insert x Y) := by
      refine disjoint_left.mpr ?_
      intro z hz he
      rcases mem_insert.mp he with rfl|zy
      · exact hx hz
      exact disjoint_left.mp dis (mem_insert_of_mem hz) zy
    have nextIn (i : Word n) (hi : i ∈ L) (z : Fin n) (hz : z ∈ X) :
        rk i (insert x Y) z ∈ gapInsert r (O z) :=
      gapInsert_mem i Y x z xY r (val i hi) _ (inside i (lf hi) z (mem_insert_of_mem hz))
    have nextCap (z : Fin n) (hz : z ∈ X) : (gapInsert r (O z)).card + X.card ≤ K := by
      have h := cap z (mem_insert_of_mem hz)
      rw [card_insert_of_notMem hx] at h
      have := gapInsert_card r (O z)
      omega
    obtain ⟨I,il,inn,isz,ico⟩ := ih L (insert x Y) (fun z => gapInsert r (O z))
      ln nextDis sl nextIn nextCap
    refine ⟨I,il.trans lf,inn,?_,?_⟩
    · rw [card_insert_of_notMem hx,pow_succ',mul_assoc]
      exact ls.trans (Nat.mul_le_mul_left _ isz)
    intro i hi j hj
    exact (ico i hi j hj).mono (by intro z hz; simp at hz ⊢; tauto)

private lemma gapBack {t : ℕ} (F : Fam n) (Y : Pool n) (b : Word n)
    (hn : 0 < n) (fn : F.Nonempty) (close : ∀ i ∈ F, dist i b Y ≤ t) :
    ∃ L ⊆ F, L.Nonempty ∧ F.card ≤ (2*n)^t * (n^t * L.card) ∧
      ∀ i ∈ L, ∀ j ∈ L, Same i j Y := by
  classical
  choose D sub de same using fun i : Word n => deletion i b Y
  have yn : Y.card ≤ n := by
    simpa using card_le_card (subset_univ Y)
  have mem (i : Word n) (hi : i ∈ F) : D i ∈ atMost Y t :=
    atMost_mem (sub i) ((de i).le.trans (close i hi))
  obtain ⟨Z,_,A,af,an,asz,fixD⟩ := pin F fn D _ mem (atMost_bound Y t n hn yn)
  obtain ⟨c,hc⟩ := id an
  have zt : Z.card ≤ t := by
    rw [← fixD c hc,de c]
    exact close c (af hc)
  have ranks (i : Word n) (_ : i ∈ A) (x : Fin n) (_ : x ∈ Z) :
      rk i Y x ∈ range n := by
    have sub' : (Y.filter fun z => pos i z < pos i x) ⊆
        (univ.filter fun z => pos i z < pos i x) :=
      fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
    have h := card_le_card sub'
    rw [count_preceding] at h
    exact mem_range.mpr (h.trans_lt (i.symm x).isLt)
  obtain ⟨L,la,ln,ls,lv⟩ := pinVals A an Z (fun i => rk i Y) (fun _ => range n) n
    ranks (fun _ _ => (card_range _).le)
  refine ⟨L,la.trans af,ln,?_,?_⟩
  · exact asz.trans (Nat.mul_le_mul_left _
      (ls.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hn zt))))
  have co (i : Word n) (hi : i ∈ L) : Same i b (Y \ Z) := by
    rw [← fixD i (la hi)]
    exact same i
  intro i hi j hj
  exact fillRank i j Y Z ((co i hi).trans (co j hj).symm) fun x hx =>
    lv i hi j hj x (mem_inter.mp hx).2

private lemma gapSquare {d m : ℕ} (hm : m = Nat.sqrt d) (pm : 0 < m) :
    d ≤ 4*m^2 := by
  calc
    d ≤ (m+1)^2 := (Nat.eq_sqrt'.mp hm).2.le
    _ ≤ (2*m)^2 := Nat.pow_le_pow_left (by omega) _
    _ = 4*m^2 := by ring

private lemma gapLarge {d m : ℕ} (hm : m = Nat.sqrt d) (hd : 2^128 ≤ d) :
    4 ≤ m := by
  rw [hm]
  exact Nat.le_sqrt'.mpr ((show (4:ℕ)^2 ≤ 2^128 by decide).trans hd)

private lemma gapChoose {d m : ℕ} (R : Pool n) (sz : R.card ≤ d)
    (hm : m = Nat.sqrt d) (hd : 2^128 ≤ d) :
    (R.powersetCard m).card ≤ (16*m)^m := by
  have large := gapLarge hm hd
  have pm : 0 < m := by omega
  have bd : R.card ≤ (4*m)*m := by
    rw [mul_assoc,← pow_two]
    exact sz.trans (gapSquare hm pm)
  rw [card_powersetCard]
  calc
    _ ≤ ((4*m)*m).choose m := Nat.choose_le_choose _ bd
    _ ≤ 2^(2*m) * (4*m)^m := option_choose (4*m) m m (by omega)
    _ = (16*m)^m := by
      rw [pow_mul,← mul_pow]
      congr 1
      ring

private lemma gapOverhead {d t m : ℕ} (ht : t^6 ≤ d) (hm : m = Nat.sqrt d)
    (hd : 2^128 ≤ d) (nh : n ≤ 2^601*d^3) :
    4*d * ((2*n)^t * n^t) ≤ 2^(1004*m) := by
  let r := Nat.sqrt m
  have ml := gapLarge hm hd
  have rl : 2 ≤ r := Nat.le_sqrt'.mpr ml
  have rm : r*r ≤ m := Nat.sqrt_le m
  have tr : t ≤ r := by
    have tm : t^3 ≤ m := by
      rw [hm,Nat.le_sqrt',← pow_mul]
      exact ht
    apply Nat.le_sqrt'.mpr
    by_cases h : t = 0
    · simp [h]
    exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (show 2 ≤ 3 by decide)).trans tm
  have de : d ≤ 2^(6+4*r) := by
    calc
      d ≤ 4*m^2 := gapSquare hm (by omega)
      _ ≤ 4*(4*r^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (gapSquare (d := m) (m := r) rfl (by omega)) _)
      _ = 2^6 * r^4 := by ring
      _ ≤ 2^6 * (2^r)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left r.lt_two_pow_self.le _)
      _ = _ := by rw [← pow_mul, mul_comm r 4, ← pow_add]
  have fd : 4*d ≤ 2^(8+4*r) := by
    calc
      4*d ≤ 2^2 * 2^(6+4*r) := Nat.mul_le_mul_left 4 de
      _ = _ := by rw [← pow_add]; congr 1; omega
  have ne : 2*n ≤ 2^(620+12*r) := by
    calc
      2*n ≤ 2 * (2^601 * (2^(6+4*r))^3) :=
        Nat.mul_le_mul_left _ (nh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left de _)))
      _ = 2^1 * (2^601 * (2^(6+4*r))^3) := by rw [pow_one]
      _ = _ := by rw [← pow_mul,← pow_add,← pow_add]; congr 1; omega
  have ne' : n ≤ 2^(620+12*r) := by omega
  have step : 8+4*r+((620+12*r)*t+(620+12*r)*t) ≤ 1004*m := by
    have twice := (Nat.mul_le_mul_right r rl).trans rm
    have cross := (Nat.mul_le_mul_left r tr).trans rm
    rw [add_mul,mul_assoc 12 r t]
    omega
  calc
    _ ≤ 2^(8+4*r) * ((2^(620+12*r))^t * (2^(620+12*r))^t) :=
      Nat.mul_le_mul fd (Nat.mul_le_mul (Nat.pow_le_pow_left ne _)
        (Nat.pow_le_pow_left ne' _))
    _ = 2^(8+4*r+((620+12*r)*t+(620+12*r)*t)) := by
      rw [← pow_mul,← pow_add,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) step

private lemma gapBudget {d t m : ℕ} (ht : t^6 ≤ d) (hm : m = Nat.sqrt d)
    (hd : 2^128 ≤ d) (room : 2^1024*d^2 < n) (nh : n ≤ 2^601*d^3) :
    4*d * ((16*m)^m * ((2*n)^t * (n^t * ((65536*d*m)^m * n^(d-m))))) ≤ n^d := by
  have md : m ≤ d := hm.le.trans (Nat.sqrt_le_self d)
  have cap : 16*m * (65536*d*m) ≤ 2^20*d^2 := by
    calc
      _ = 2^20*d*m^2 := by ring
      _ ≤ 2^20*d*d := Nat.mul_le_mul_left _ (Nat.eq_sqrt'.mp hm).1
      _ = _ := by ring
  calc
    _ = (4*d * ((2*n)^t * n^t)) * ((16*m * (65536*d*m))^m * n^(d-m)) := by
      rw [mul_pow (16*m) (65536*d*m)]
      ac_rfl
    _ ≤ 2^(1004*m) * ((2^20*d^2)^m * n^(d-m)) := Nat.mul_le_mul
      (gapOverhead ht hm hd nh) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cap _))
    _ = (2^1024*d^2)^m * n^(d-m) := by
      rw [pow_mul 2 1004 m,← mul_assoc,← mul_pow,← mul_assoc,← pow_add]
    _ ≤ n^m * n^(d-m) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left room.le _)
    _ = n^d := by rw [← pow_add,Nat.add_sub_of_le md]

lemma gapCount {n d t m : ℕ} (G : Fam n) (R : Pool n) (b : Word n)
    (O : Fin n → Finset ℕ) (ht : t^6 ≤ d) (hm : m = Nat.sqrt d) (hd : 2^128 ≤ d)
    (room : 2^1024*d^2 < n) (nh : n ≤ 2^601*d^3) (big : n^d ≤ 4*G.card)
    (sz : R.card ≤ d) (lo : d ≤ R.card+t)
    (close : ∀ i ∈ G, dist i b (univ \ R) ≤ t)
    (opt : ∀ x, (O x).card ≤ 32768*d*m) :
    d*(G.filter fun i => m ≤ (R.filter fun x => rk i (univ \ R) x ∈ O x).card).card ≤ G.card := by
  classical
  let Y : Pool n := univ \ R
  let hit (i : Word n) := R.filter fun x => rk i Y x ∈ O x
  let F := G.filter fun i => m ≤ (hit i).card
  change d * F.card ≤ G.card
  by_cases fn : F.Nonempty
  · have hn : 0 < n := Nat.zero_lt_of_lt room
    have sel (i : Word n) : ∃ X : Pool n, i ∈ F → X ⊆ hit i ∧ X.card = m := by
      by_cases hi : i ∈ F
      · obtain ⟨X,hX,xc⟩ := exists_subset_card_eq
          (show m ≤ (hit i).card from (mem_filter.mp hi).2)
        exact ⟨X,fun _ => ⟨hX,xc⟩⟩
      exact ⟨∅,fun hi' => (hi hi').elim⟩
    choose U hu using sel
    have mem (i : Word n) (hi : i ∈ F) : U i ∈ R.powersetCard m :=
      mem_powersetCard.mpr ⟨(hu i hi).1.trans (filter_subset _ _),(hu i hi).2⟩
    obtain ⟨X,hX,L,lf,ln,ls,lx⟩ := pin F fn U _ mem (gapChoose R sz hm hd)
    obtain ⟨xr,xm⟩ := mem_powersetCard.mp hX
    have closeL (i : Word n) (hi : i ∈ L) : dist i b Y ≤ t :=
      close i (mem_filter.mp (lf hi)).1
    obtain ⟨A,al,an,asz,same⟩ := gapBack L Y b hn ln closeL
    have dis : Disjoint X Y :=
      disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 (xr hx)
    have inside (i : Word n) (hi : i ∈ A) (x : Fin n) (hx : x ∈ X) :
        rk i Y x ∈ O x := by
      have xu : x ∈ U i := by rw [lx i (al hi)]; exact hx
      exact (mem_filter.mp ((hu i (lf (al hi))).1 xu)).2
    have cap (x : Fin n) (_ : x ∈ X) : (O x).card + X.card ≤ 65536*d*m := by
      have pd : 1 ≤ 32768*d := by omega
      have dm := Nat.mul_le_mul_right m pd
      rw [one_mul] at dm
      rw [xm,show 65536*d*m = 32768*d*m + 32768*d*m by ring]
      exact Nat.add_le_add (opt x) dm
    obtain ⟨B,_,bn,bsz,co⟩ := gapPin A Y X O an dis same inside cap
    rw [xm] at bsz
    obtain ⟨I,ib,_,isz,ip⟩ := pinVals B bn (R \ X) pos (fun _ => range n) n
      (fun i _ x _ => mem_range.mpr (i.symm x).isLt) (fun _ _ => (card_range _).le)
    have one : I.card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      refine fill i j (R \ X) ((co i (ib hi) j (ib hj)).mono ?_) (ip i hi j hj)
      intro x hx
      by_cases hr : x ∈ R
      · exact mem_union_right _ (by
          by_contra nx
          exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨hr,nx⟩))
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,hr⟩)
    have left : (R \ X).card ≤ d-m := by
      rw [card_sdiff_of_subset xr,xm]
      omega
    have bc := isz.trans (Nat.mul_le_mul (Nat.pow_le_pow_right hn left) one)
    rw [mul_one] at bc
    have count := ls.trans (Nat.mul_le_mul_left _
      (asz.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (bsz.trans (Nat.mul_le_mul_left _ bc))))))
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
    calc
      4 * (d * F.card) = 4*d * F.card := (mul_assoc _ _ _).symm
      _ ≤ n^d := (Nat.mul_le_mul_left _ count).trans (gapBudget ht hm hd room nh)
      _ ≤ 4 * G.card := big
  rw [not_nonempty_iff_eq_empty.mp fn,card_empty,mul_zero]
  exact Nat.zero_le _

end UBound
end

namespace UBound
open Finset

private lemma gap_rank_le {n : ℕ} {i j : Word n} {A B E : Pool n} {x : Fin n}
    (h : ∀ y ∈ A, pos i y < pos i x → y ∉ E → y ∈ B ∧ pos j y < pos j x) :
    rk i A x ≤ rk j B x + E.card := by
  have sub : (A.filter fun y => pos i y < pos i x) ⊆
      (B.filter fun y => pos j y < pos j x) ∪ E := by
    intro y hy
    by_cases bad : y ∈ E
    · exact mem_union_right _ bad
    obtain ⟨ya,yp⟩ := mem_filter.mp hy
    exact mem_union_left _ (mem_filter.mpr (h y ya yp bad))
  exact (card_le_card sub).trans (card_union_le _ _)

private lemma gap_shift_le {n : ℕ} (i : Word n) (D R : Pool n) (x : Fin n) :
    rk i (univ \ D) x ≤ rk i (univ \ R) x + (R \ D).card := by
  apply gap_rank_le
  intro y hy yp yn
  have yr : y ∉ R := fun yr => yn (mem_sdiff.mpr ⟨yr,(mem_sdiff.mp hy).2⟩)
  exact ⟨mem_sdiff.mpr ⟨mem_univ _,yr⟩,yp⟩

lemma gapShift {n m : ℕ} (i : Word n) (D R : Pool n) (x : Fin n)
    (a : (D \ R).card ≤ m) (b : (R \ D).card ≤ m) :
    Nat.dist (rk i (univ \ D) x) (rk i (univ \ R) x) ≤ m := by
  have dr := gap_shift_le i D R x
  have rd := gap_shift_le i R D x
  unfold Nat.dist
  omega

private lemma gap_same_le {n : ℕ} {i j : Word n} {D : Pool n} {x : Fin n}
    (R : Pool n) (same : Same i j (univ \ D)) (hx : x ∉ D) :
    rk i (univ \ R) x ≤ rk j (univ \ R) x + (D \ R).card := by
  apply gap_rank_le
  intro y hy yp yn
  have yd : y ∉ D := fun yd => yn (mem_sdiff.mpr ⟨yd,(mem_sdiff.mp hy).2⟩)
  exact ⟨hy, (same y (mem_sdiff.mpr ⟨mem_univ _,yd⟩) x
    (mem_sdiff.mpr ⟨mem_univ _,hx⟩)).mp yp⟩

-- Only deleted labels outside R can change this rank on an aligned symbol.
private lemma gap_same {n : ℕ} {i j : Word n} {D : Pool n} {x : Fin n}
    (R : Pool n) (same : Same i j (univ \ D)) (hx : x ∉ D) :
    Nat.dist (rk i (univ \ R) x) (rk j (univ \ R) x) ≤ (D \ R).card := by
  have ij := gap_same_le R same hx
  have ji := gap_same_le R same.symm hx
  unfold Nat.dist
  omega

end UBound

open Finset UBound

theorem ulam_gap_alignment {n d t m : ℕ} (G : Fam n) (R : Pool n) (b : Word n)
    (ht : t^6 ≤ d) (hm : m = Nat.sqrt d) (hd : 2^128 ≤ d)
    (room : 2^1024*d^2 < n) (nh : n ≤ 2^601*d^3) (big : n^d ≤ 4*G.card)
    (sz : R.card ≤ d) (lo : d ≤ R.card+t)
    (close : ∀ i ∈ G, UBound.dist i b (univ \ R) ≤ t) (anti : Anti G d) :
    ∀ i ∈ G, ∃ L ⊆ G, 128*(G.card-L.card) ≤ G.card ∧
      ∀ j ∈ L, ∃ D : Pool n, D.card ≤ d ∧ Same i j (univ \ D) ∧
        ∀ x ∉ D, Nat.dist (rk i (univ \ R) x) (rk j (univ \ R) x) ≤ 2*m := by
  classical
  intro i hi
  have dmin : 128 ≤ d := (Nat.lt_two_pow_self (n := 128)).le.trans hd
  have mpos : 1 ≤ m := by
    rw [hm]
    exact Nat.sqrt_pos.mpr (lt_of_lt_of_le (by decide : 0 < 128) dmin)
  have tm : t ≤ m := by
    rw [hm, Nat.le_sqrt']
    by_cases hz : t = 0
    · simp [hz]
    exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hz) (by decide : 2 ≤ 6)).trans ht
  let O (x : Fin n) := Icc (rk i (univ \ R) x - d) (rk i (univ \ R) x + d)
  have opt (x : Fin n) : (O x).card ≤ 32768*d*m := by
    calc
      (O x).card ≤ 2*d+1 := by unfold O; rw [Nat.card_Icc]; omega
      _ ≤ 32768*d*1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ mpos
  let A (j : Word n) := R.filter fun x => rk j (univ \ R) x ∈ O x
  let B := G.filter fun j => m ≤ (A j).card
  have few : d*B.card ≤ G.card :=
    gapCount G R b O ht hm hd room nh big sz lo close opt
  clear room nh big close ht hm hd
  refine ⟨G \ B, sdiff_subset, ?_, ?_⟩
  · have split := card_sdiff_add_card_eq_card (show B ⊆ G from filter_subset _ _)
    rw [show G.card - (G \ B).card = B.card by omega]
    exact (Nat.mul_le_mul_right _ dmin).trans few
  intro j hj
  obtain ⟨jg,notbad⟩ := mem_sdiff.mp hj
  have sparse : (A j).card < m :=
    lt_of_not_ge fun h => notbad (mem_filter.mpr ⟨jg,h⟩)
  obtain ⟨D,_,eq,same⟩ := deletion i j univ
  have dd : D.card ≤ d := eq.le.trans (dist_of_lcs (anti i hi j jg))
  have sub : R \ D ⊆ A j := by
    intro x hx
    obtain ⟨xr,xd⟩ := mem_sdiff.mp hx
    have distd := (gap_same R same xd).trans ((card_le_card sdiff_subset).trans dd)
    unfold Nat.dist at distd
    refine mem_filter.mpr ⟨xr, ?_⟩
    change rk j (univ \ R) x ∈ Icc (rk i (univ \ R) x - d) (rk i (univ \ R) x + d)
    exact mem_Icc.mpr (by omega)
  have kept : (R \ D).card < m := (card_le_card sub).trans_lt sparse
  have deleted : (D \ R).card ≤ 2*m := by
    have dr := card_sdiff_add_card_inter D R
    have rd := card_sdiff_add_card_inter R D
    rw [inter_comm R D] at rd
    omega
  exact ⟨D,dd,same,fun x hx => (gap_same R same hx).trans deleted⟩
