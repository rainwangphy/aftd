import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFixedRatioAnticode
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamAmbientExpansion
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.UlamTransitiveChartCount

/-!
# ulam_ambient_fibre

Topic: combinatorics   Node: 7c7ffa75c219

Provenance: original. Related work: IN-3823, OP-4544. arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. Proposed extension to t ≥ n^ε, state/campaigns/ulam_anticode_conjecture/coupling.md, Section 8. This controls even an arbitrarily sparse outsider order by comparison with missing rows of the pure cylinder. Compare ulam_interval_exclusion and ulam_packet_pair.

Write n=d+t, d>0, N≥n, D>0, B≤t, L≤N, all natural numbers. Take real 0<b≤1/20000 and 1<s<2 such that 12N<exp(Db²/1024), 800b≤(s−1)N^(2(s−2)), 4D+1≤bB and (4D+1)L≤Nb. Let F be a nonempty family of permutations and G another family on n labels, each fixing an order on the same t-set V, with the two orders different. Suppose every pair across F and G has a common subsequence of length at least t. Put A=max(0,binom(N+t−B,t−B)−(t+1)binom(N−L+t−B,t−B)). Then A N^d (|F| binom(N,n)/(binom(N,t) N^d))^(s−1) ≤ (n!/t!−|G|)binom(N+n,n).
-/

set_option maxHeartbeats 1200000
section

namespace UFibre
open Finset

/-- Enumerate monotone maps as a subtype of the finite space of all maps. -/
noncomputable scoped instance monoFintype (N k : ℕ) : Fintype (Fin N →o Fin k) :=
  Fintype.ofInjective (fun f : Fin N →o Fin k => (f : Fin N → Fin k))
    (fun _ _ h => DFunLike.coe_injective h)

private def bag {N t : ℕ} (f : Fin N →o Fin (t+1)) : Sym (Fin (t+1)) N :=
  Sym.mk (List.ofFn (fun i => f i)) (by rw [Multiset.coe_card,List.length_ofFn])

private lemma bag_injective {N t : ℕ} :
    Function.Injective (bag (N := N) (t := t)) := by
  intro f g h
  have same : (List.ofFn (fun i => f i) : Multiset (Fin (t+1))) =
      (List.ofFn (fun i => g i) : Multiset (Fin (t+1))) :=
    congrArg (fun s : Sym (Fin (t+1)) N => (s : Multiset (Fin (t+1)))) h
  have lists : List.ofFn (fun i => f i) = List.ofFn (fun i => g i) :=
    List.Perm.eq_of_sortedLE (List.sortedLE_ofFn_iff.mpr f.monotone)
      (List.sortedLE_ofFn_iff.mpr g.monotone) (Multiset.coe_eq_coe.mp same)
  exact DFunLike.coe_injective (List.ofFn_injective lists)

private lemma read_sorted {N t : ℕ} (l : List (Fin (t+1)))
    (len : l.length = N) (sorted : l.SortedLE) :
    ∃ f : Fin N →o Fin (t+1), List.ofFn (fun i => f i) = l := by
  subst N
  exact ⟨⟨l.get,sorted.monotone_get⟩,List.ofFn_get l⟩

private lemma bag_surjective {N t : ℕ} :
    Function.Surjective (bag (N := N) (t := t)) := by
  intro a
  let m : Multiset (Fin (t+1)) := a
  let l := m.sort (· ≤ ·)
  have len : l.length = N := (Multiset.length_sort (s := m) (· ≤ ·)).trans a.prop
  have sorted : l.SortedLE := List.sortedLE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)
  obtain ⟨f,hf⟩ := read_sorted l len sorted
  refine ⟨f,Sym.ext ?_⟩
  change (List.ofFn (fun i => f i) : Multiset (Fin (t+1))) = m
  rw [hf]
  exact Multiset.sort_eq _ _

private lemma sym_count (N t : ℕ) :
    Fintype.card (Sym (Fin (t+1)) N) = (N+t).choose t := by
  rw [Sym.card_sym_eq_choose, Fintype.card_fin, show t+1+N-1 = N+t by omega]
  exact Nat.choose_symm_add

lemma mono_card (N t : ℕ) :
    Fintype.card (Fin N →o Fin (t+1)) = (N+t).choose t := by
  let e := Equiv.ofBijective (bag (N := N) (t := t)) ⟨bag_injective,bag_surjective⟩
  exact (Fintype.card_congr e).trans (sym_count N t)

private lemma count_bag {N t : ℕ} (f : Fin N →o Fin (t+1)) (j : Fin (t+1)) :
    (bag f : Multiset (Fin (t+1))).count j = (univ.filter fun i => f i = j).card := by
  change (List.ofFn (fun i => f i) : Multiset (Fin (t+1))).count j = _
  rw [← Fin.univ_val_map, Multiset.count_map, ← Finset.filter_val]
  change (univ.filter (fun i => j = f i)).card = _
  congr 1
  ext i
  simp [eq_comm]

/-- Remove L copies of a fixed symbol. Adding them back recheavys the map. -/
private lemma one_gap {N t L : ℕ} (j : Fin (t+1)) (Z : Finset (Fin N →o Fin (t+1)))
    (big : ∀ f ∈ Z, L ≤ (univ.filter fun i => f i = j).card) :
    Z.card ≤ (N-L+t).choose t := by
  let R := Multiset.replicate L j
  have sub (f : ↥Z) : R ≤ (bag f.val : Multiset (Fin (t+1))) := by
    apply Multiset.le_count_iff_replicate_le.mp
    rw [count_bag]
    exact big _ f.property
  let remove (f : ↥Z) : Sym (Fin (t+1)) (N-L) :=
    Sym.mk ((bag f.val : Multiset (Fin (t+1))) - R) (by
      rw [Multiset.card_sub (sub f),Sym.card_coe,show R.card = L from Multiset.card_replicate L j])
  have restore (f : ↥Z) :
      (remove f : Multiset (Fin (t+1))) + R = (bag f.val : Multiset (Fin (t+1))) :=
    Multiset.sub_add_cancel (sub f)
  have inj : Function.Injective remove := by
    intro f g eq
    apply Subtype.ext
    apply bag_injective
    apply Sym.ext
    rw [← restore f,← restore g,eq]
  have lim := Fintype.card_le_of_injective remove inj
  rwa [Fintype.card_coe,sym_count] at lim

lemma many (N t B L : ℕ) (bt : B ≤ t) (ln : L ≤ N)
    (bad : Finset (Fin (t+1))) (bs : bad.card ≤ B) :
    ∃ S : Finset (Fin N →o Fin (t+1)),
      (N+(t-B)).choose (t-B) ≤ S.card + (t+1)*((N-L+(t-B)).choose (t-B)) ∧
      ∀ f ∈ S, (∀ x, f x ∉ bad) ∧ ∀ j, (univ.filter (fun x => f x = j)).card ≤ L := by
  classical
  let k := t-B
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (show k+1 ≤ (badᶜ).card by
    rw [card_compl,Fintype.card_fin]
    unfold k
    omega)
  let e : Fin (k+1) ↪o Fin (t+1) := T.orderEmbOfFin sz
  let embed (f : Fin N →o Fin (k+1)) : Fin N →o Fin (t+1) :=
    ⟨fun i => e (f i),e.monotone.comp f.monotone⟩
  have inj : Function.Injective embed := by
    intro f g eq
    apply DFunLike.ext
    intro i
    exact e.injective (DFunLike.congr_fun eq i)
  let heavy (j : Fin (k+1)) := (univ : Finset (Fin N →o Fin (k+1))).filter
    fun f => L < (univ.filter fun i => f i = j).card
  let excluded := univ.biUnion heavy
  let kept := univ \ excluded
  have cost : excluded.card ≤ (t+1)*((N-L+k).choose k) := by
    calc
      _ ≤ ∑ j, (heavy j).card := card_biUnion_le
      _ ≤ ∑ _j : Fin (k+1), (N-L+k).choose k := by
        refine sum_le_sum fun j _ => one_gap (L := L) j (heavy j) ?_
        exact fun _ hf => (mem_filter.mp hf).2.le
      _ = (k+1)*((N-L+k).choose k) := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold k; omega)
  refine ⟨kept.image embed,?_,?_⟩
  · have total : kept.card + excluded.card = (N+k).choose k := by
      unfold kept
      rw [card_sdiff_of_subset (subset_univ _),Nat.sub_add_cancel (card_le_card (subset_univ _)),
        card_univ,mono_card]
    rw [card_image_of_injective _ inj]
    exact total.symm.le.trans (Nat.add_le_add le_rfl cost)
  intro f hf
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
  constructor
  · intro x
    exact mem_compl.mp (sub (T.orderEmbOfFin_mem sz (g x)))
  intro j
  by_contra! high
  obtain ⟨x,hx⟩ := card_pos.mp ((Nat.zero_le L).trans_lt high)
  have jx : embed g x = j := (mem_filter.mp hx).2
  have inc : (univ.filter fun y => embed g y = j) ⊆ (univ.filter fun y => g y = g x) := by
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,e.injective ((mem_filter.mp hy).2.trans jx.symm)⟩
  have hit : g ∈ heavy (g x) := mem_filter.mpr ⟨mem_univ _,high.trans_le (card_le_card inc)⟩
  exact (mem_sdiff.mp hg).2 (mem_biUnion.mpr ⟨g x,mem_univ _,hit⟩)

end UFibre

end

section

namespace UFibre
open Finset UBound

private abbrev CellSet (N n : ℕ) :=
  {S : Pool N // S ∈ (univ : Pool N).powersetCard n}

section
variable {N n : ℕ}

private noncomputable def strictCell (a : Word n) (S : CellSet N n) (i : Fin n) : Fin N :=
  S.val.orderEmbOfFin (mem_powersetCard.mp S.property).2 (a.symm i)

private lemma priority_inj (a : Word n) (S : CellSet N n) :
    Function.Injective (strictCell a S) := by
  intro i j h
  exact a.symm.injective ((S.val.orderEmbOfFin (mem_powersetCard.mp S.property).2).injective h)

private lemma priority_lt (a : Word n) (S : CellSet N n) (i j : Fin n) :
    (strictCell a S i).val < (strictCell a S j).val ↔ pos a i < pos a j := by
  change strictCell a S i < strictCell a S j ↔ a.symm i < a.symm j
  exact (S.val.orderEmbOfFin (mem_powersetCard.mp S.property).2).lt_iff_lt

private lemma priority_all (a : Word n) (S : CellSet N n) :
    univ.image (strictCell a S) = S.val := by
  apply eq_of_subset_of_card_le
  · intro c hc
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    exact S.val.orderEmbOfFin_mem (mem_powersetCard.mp S.property).2 (a.symm i)
  · rw [card_image_of_injective _ (priority_inj a S), card_univ, Fintype.card_fin]
    exact (mem_powersetCard.mp S.property).2.le

private lemma priority_rank (a : Word n) (S : CellSet N n) (V : Pool n) (i : Fin n) :
    rk a V i =
      ((V.image (strictCell a S)).filter fun c => c.val < (strictCell a S i).val).card := by
  unfold rk
  rw [← card_image_of_injective (V.filter fun j => pos a j < pos a i) (priority_inj a S)]
  apply congrArg Finset.card
  ext c
  constructor
  · intro hc
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hc
    obtain ⟨jv, lt⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_image.mpr ⟨j, jv, rfl⟩, (priority_lt a S j i).mpr lt⟩
  · intro hc
    obtain ⟨hm, lt⟩ := mem_filter.mp hc
    obtain ⟨j, jv, rfl⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨j, mem_filter.mpr ⟨jv, (priority_lt a S j i).mp lt⟩, rfl⟩

private lemma priority_recover (a b : Word n) (S T : CellSet N n) (V : Pool n)
    (same : Same a b V) (fixed : V.image (strictCell a S) = V.image (strictCell b T))
    (outside : ∀ i ∉ V, strictCell a S i = strictCell b T i) :
    a = b ∧ S = T := by
  have st : S = T := by
    apply Subtype.ext
    have all : V ∪ (univ \ V) = univ := union_sdiff_of_subset (subset_univ V)
    have other : (univ \ V).image (strictCell a S) = (univ \ V).image (strictCell b T) := by
      apply image_congr
      intro i hi
      exact outside i (mem_sdiff.mp hi).2
    rw [← priority_all a S, ← priority_all b T, ← all, image_union, image_union,
      fixed, other]
  subst T
  refine ⟨fill a b (univ \ V) (same.mono ?_) ?_, rfl⟩
  · intro i hi
    by_contra hv
    exact (mem_sdiff.mp hi).2 (mem_sdiff.mpr ⟨mem_univ _, hv⟩)
  · intro i hi
    have h := outside i (mem_sdiff.mp hi).2
    have e : a.symm i = b.symm i :=
      (S.val.orderEmbOfFin (mem_powersetCard.mp S.property).2).injective h
    exact congrArg Fin.val e

end

lemma strict {N n t d : ℕ} [NeZero N] (dn : n = d+t) (nn : n ≤ N)
    (V : Pool n) (vt : V.card = t) (idx : Fin n → Fin d)
    (surj : ∀ j, ∃ i ∉ V, idx i = j)
    (inj : ∀ i ∉ V, ∀ j ∉ V, idx i = idx j → i = j)
    (u : Word n) (F : Fam n) (fn : F.Nonempty) (common : ∀ a ∈ F, Same a u V) :
    ∃ (U : ZMod N → ℕ) (E : Finset (Fin d → ZMod N)) (A : (Fin d → ZMod N) → Word n),
      F.card * N.choose n ≤ N.choose t * E.card ∧
      ∀ x ∈ E, A x ∈ F ∧ (∀ i ∉ V, rk (A x) V i = U (x (idx i))) ∧
        (∀ i ∉ V, ∀ j ∉ V, pos (A x) i < pos (A x) j →
          (x (idx i)).val < (x (idx j)).val) := by
  classical
  clear dn
  let B : Finset (Word n × CellSet N n) := F ×ˢ ((univ : Pool N).powersetCard n).attach
  have bc : B.card = F.card * N.choose n := by
    unfold B
    rw [card_product, card_attach, card_powersetCard, card_univ, Fintype.card_fin]
  have bn : B.Nonempty := by
    apply card_pos.mp
    rw [bc]
    exact Nat.mul_pos (card_pos.mpr fn) (Nat.choose_pos nn)
  let mark (y : Word n × CellSet N n) := V.image (strictCell y.1 y.2)
  have inside (y : Word n × CellSet N n) (_ : y ∈ B) : mark y ∈ (univ : Pool N).powersetCard t := by
    refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
    exact (card_image_of_injective V (priority_inj y.1 y.2)).trans vt
  have small : ((univ : Pool N).powersetCard t).card ≤ N.choose t := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  obtain ⟨T, _, G, gb, _, bound, tag⟩ :=
    UBound.pin B bn mark ((univ : Pool N).powersetCard t) inside small
  have memF (y : Word n × CellSet N n) (hy : y ∈ G) : y.1 ∈ F := (mem_product.mp (gb hy)).1
  choose label out right using surj
  let draw (y : Word n × CellSet N n) (j : Fin d) : ZMod N :=
    ((strictCell y.1 y.2 (label j)).val : ZMod N)
  have drawn (y : Word n × CellSet N n) (i : Fin n) (hi : i ∉ V) :
      (draw y (idx i)).val = (strictCell y.1 y.2 i).val := by
    have ei : label (idx i) = i := inj _ (out (idx i)) i hi (right (idx i))
    dsimp only [draw]
    rw [ei, ZMod.val_natCast_of_lt (strictCell y.1 y.2 i).isLt]
  have recover : Set.InjOn draw (G : Set (Word n × CellSet N n)) := by
    intro y hy z hz eq
    have same := (common y.1 (memF y hy)).trans (common z.1 (memF z hz)).symm
    have fixed : V.image (strictCell y.1 y.2) = V.image (strictCell z.1 z.2) :=
      (tag y hy).trans (tag z hz).symm
    have other (i : Fin n) (hi : i ∉ V) : strictCell y.1 y.2 i = strictCell z.1 z.2 i := by
      apply Fin.ext
      rw [← drawn y i hi, ← drawn z i hi, eq]
    obtain ⟨a, s⟩ := priority_recover y.1 z.1 y.2 z.2 V same fixed other
    exact Prod.ext a s
  let U (c : ZMod N) := (T.filter fun j => j.val < c.val).card
  let E := G.image draw
  have pick (x : Fin d → ZMod N) : ∃ a : Word n, x ∈ E →
      a ∈ F ∧ (∀ i ∉ V, rk a V i = U (x (idx i))) ∧
        (∀ i ∉ V, ∀ j ∉ V, pos a i < pos a j → (x (idx i)).val < (x (idx j)).val) := by
    by_cases hx : x ∈ E
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      refine ⟨y.1, fun _ => ⟨memF y hy, ?_, ?_⟩⟩
      · intro i hi
        have fixed : V.image (strictCell y.1 y.2) = T := tag y hy
        dsimp only [U]
        rw [priority_rank y.1 y.2 V i, fixed, drawn y i hi]
      · intro i hi j hj lt
        rw [drawn y i hi, drawn y j hj]
        exact (priority_lt y.1 y.2 i j).mpr lt
    · exact ⟨u, fun he => (hx he).elim⟩
  choose A good using pick
  refine ⟨U, E, A, ?_, good⟩
  have ec : E.card = G.card := card_image_of_injOn recover
  rw [ec, ← bc]
  exact bound

end UFibre

end

section

namespace UFibre
open Finset UBound

-- The anchor ranks in V exhaust the first V.card natural numbers.
private lemma prefix_card {n : ℕ} (v : Word n) (V : Pool n) (k : ℕ) (hk : k ≤ V.card) :
    (V.filter fun i => rk v V i < k).card = k := by
  have inj : Set.InjOn (rk v V) (V : Set (Fin n)) := by
    intro i hi j hj eq
    rcases lt_trichotomy (pos v i) (pos v j) with lt|same|gt
    · exact (((rk_lt (a := v) hi hj).mpr lt).ne eq).elim
    · exact pos_inj v same
    exact (((rk_lt (a := v) hj hi).mpr gt).ne eq.symm).elim
  have all : V.image (rk v V) = range V.card := by
    apply eq_of_subset_of_card_le
    · refine image_subset_iff.mpr fun i hi => mem_range.mpr ?_
      have sub := filter_subset (fun j => pos v j < pos v i) V
      exact card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨i,hi,by simp⟩)
    rw [card_range, card_image_of_injOn inj]
  refine Eq.trans ?_ (card_range k)
  refine Finset.card_bij (fun i _ => rk v V i) ?_ ?_ ?_
  · exact fun i hi => mem_range.mpr (mem_filter.mp hi).2
  · exact fun i hi j hj eq => inj (mem_filter.mp hi).1 (mem_filter.mp hj).1 eq
  intro a ha
  have lt := mem_range.mp ha
  have mem : a ∈ V.image (rk v V) := by
    rw [all]
    exact mem_range.mpr (lt.trans_le hk)
  obtain ⟨i,hi,eq⟩ := mem_image.mp mem
  exact ⟨i,mem_filter.mpr ⟨hi,eq.trans_lt lt⟩,eq⟩

-- An anchor of rank a follows exactly this many cells of f.
private def cellCut {N t : ℕ} (f : Fin N →o Fin (t+1)) (a : ℕ) : ℕ :=
  (univ.filter fun x => (f x).val ≤ a).card

private lemma cellCut_mono {N t : ℕ} (f : Fin N →o Fin (t+1)) {a b : ℕ} (ab : a ≤ b) :
    cellCut f a ≤ cellCut f b := by
  unfold cellCut
  apply card_le_card
  exact fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans ab⟩

private lemma cellCut_le {N t : ℕ} (f : Fin N →o Fin (t+1)) (a : ℕ) (x : Fin N) :
    cellCut f a ≤ x.val ↔ a < (f x).val := by
  constructor
  · intro small
    by_contra! ge
    have sub : Iic x ⊆ univ.filter fun y => (f y).val ≤ a := by
      intro y hy
      have le : (f y).val ≤ (f x).val := f.monotone (mem_Iic.mp hy)
      exact mem_filter.mpr ⟨mem_univ _, le.trans ge⟩
    have bad := (card_le_card sub).trans small
    rw [Fin.card_Iic] at bad
    exact Nat.not_succ_le_self _ bad
  intro lt
  have sub : (univ.filter fun y => (f y).val ≤ a) ⊆ Iio x := by
    intro y hy
    apply mem_Iio.mpr
    by_contra! ge
    have le : (f x).val ≤ (f y).val := f.monotone ge
    exact lt.not_ge (le.trans (mem_filter.mp hy).2)
  exact (card_le_card sub).trans_eq (Fin.card_Iio x)

-- Sort by priority, placing anchors first at a tie and using v for the final order.
private lemma sort_code {n N : ℕ} (v : Word n) (V : Pool n) (z : Fin n → ℕ)
    (cap : ∀ i, z i ≤ N)
    (anchors : ∀ i ∈ V, ∀ j ∈ V, pos v i < pos v j → z i ≤ z j) :
    ∃ c : Word n, ∃ h : Fin n →o Fin (N+1),
      Same c v V ∧ (∀ i, (h (c.symm i)).val = z i) ∧
      (∀ i j, pos c i < pos c j → z i ≤ z j) ∧
      (∀ i ∈ V, ∀ j ∉ V, pos c i < pos c j ↔ z i ≤ z j) := by
  let band (i : Fin n) := if i ∈ V then 2*z i else 2*z i+1
  let key (i : Fin n) := band i * n + pos v i
  obtain ⟨c, ord⟩ := UChart.realizing key
  have earlier (i j : Fin n) (lt : band i < band j) : pos c i < pos c j := by
    have low : pos v i < n := (v.symm i).isLt
    have step := Nat.mul_le_mul_right n (show Nat.succ (band i) ≤ band j from lt)
    rw [Nat.succ_mul] at step
    apply ord i j
    unfold key
    omega
  have forward (i : Fin n) (hi : i ∈ V) (j : Fin n) (hj : j ∈ V)
      (lt : pos v i < pos v j) : pos c i < pos c j := by
    apply ord i j
    have le : band i ≤ band j := by
      simp only [band, if_pos hi, if_pos hj]
      exact Nat.mul_le_mul_left _ (anchors i hi j hj lt)
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ le) lt
  have keep : Same c v V := by
    intro i hi j hj
    refine ⟨?_, forward i hi j hj⟩
    intro lt
    by_contra! ge
    have ne : pos v j ≠ pos v i :=
      fun eq => lt.ne (congrArg (pos c) (pos_inj v eq).symm)
    exact lt.asymm (forward j hj i hi (lt_of_le_of_ne ge ne))
  have sorted (i j : Fin n) (lt : pos c i < pos c j) : z i ≤ z j := by
    by_contra! bad
    apply lt.asymm
    apply earlier
    unfold band
    split <;> split <;> omega
  have inc : Monotone (fun k => z (c k)) := by
    intro i j le
    rcases le.eq_or_lt with rfl | lt
    · exact le_rfl
    apply sorted
    simpa only [pos, Equiv.symm_apply_apply] using (show i.val < j.val from lt)
  let h : Fin n →o Fin (N+1) :=
    ⟨fun k => ⟨z (c k), Nat.lt_succ_of_le (cap _)⟩, by intro i j le; exact inc le⟩
  refine ⟨c, h, keep, ?_, sorted, ?_⟩
  · intro i
    change z (c (c.symm i)) = z i
    rw [Equiv.apply_symm_apply]
  intro i hi j hj
  refine ⟨sorted i j, fun le => earlier i j ?_⟩
  simp only [band, if_pos hi, if_neg hj]
  omega

lemma weak {N n t d : ℕ} [NeZero N] (dn : n=d+t) (V : Pool n) (vt : V.card=t)
    (idx : Fin n → Fin d) (surj : ∀ j, ∃ i ∉ V, idx i = j) (v : Word n) :
    ∃ (C : (Fin N →o Fin (t+1)) → (Fin d → ZMod N) → Word n)
      (T : (Fin N →o Fin (t+1)) → (Fin d → ZMod N) → (Fin n →o Fin (N+1))),
      (∀ f y, Same (C f y) v V ∧
        (∀ i ∉ V, rk (C f y) V i = (f ⟨(y (idx i)).val, ZMod.val_lt _⟩).val) ∧
        (∀ i ∉ V, ∀ j ∉ V, pos (C f y) i < pos (C f y) j →
          (y (idx i)).val ≤ (y (idx j)).val)) ∧
      ∀ f y g z, C f y = C g z → T f y = T g z → f = g ∧ y = z := by
  classical
  clear dn
  let code (f : Fin N →o Fin (t+1)) (y : Fin d → ZMod N) (i : Fin n) :=
    if i ∈ V then cellCut f (rk v V i) else (y (idx i)).val
  have cap (f : Fin N →o Fin (t+1)) (y : Fin d → ZMod N) (i : Fin n) :
      code f y i ≤ N := by
    unfold code
    split
    · unfold cellCut
      exact (card_le_univ _).trans_eq (Fintype.card_fin N)
    exact (ZMod.val_lt (y (idx i))).le
  have anchors (f : Fin N →o Fin (t+1)) (y : Fin d → ZMod N) :
      ∀ i ∈ V, ∀ j ∈ V, pos v i < pos v j → code f y i ≤ code f y j := by
    intro i hi j hj lt
    simp only [code, if_pos hi, if_pos hj]
    exact cellCut_mono f ((rk_lt (a := v) hi hj).mpr lt).le
  have decode (f : Fin N →o Fin (t+1)) (y : Fin d → ZMod N) (x : Fin N) :
      (V.filter fun i => code f y i ≤ x.val).card = (f x).val := by
    refine Eq.trans ?_ (prefix_card v V (f x).val ?_)
    · apply congrArg Finset.card
      refine filter_congr fun i hi => ?_
      simp only [code, if_pos hi]
      exact cellCut_le f _ x
    rw [vt]
    exact Nat.le_of_lt_succ (f x).isLt
  have pick := fun f y => sort_code v V (code f y) (cap f y) (anchors f y)
  choose C T spec using pick
  refine ⟨C, T, ?_, ?_⟩
  · intro f y
    obtain ⟨keep, _, sorted, cross⟩ := spec f y
    refine ⟨keep, ?_, ?_⟩
    · intro i hi
      let x : Fin N := ⟨(y (idx i)).val, ZMod.val_lt _⟩
      refine Eq.trans ?_ (decode f y x)
      unfold rk
      apply congrArg Finset.card
      refine filter_congr fun j hj => ?_
      rw [cross j hj i hi]
      have eq : code f y i = x.val := by simp only [code, x, if_neg hi]
      rw [eq]
    intro i hi j hj lt
    simpa only [code, if_neg hi, if_neg hj] using sorted i j lt
  intro f y g z hc ht
  have eq (i : Fin n) : code f y i = code g z i := by
    rw [← (spec f y).2.1 i, ← (spec g z).2.1 i, hc, ht]
  constructor
  · apply OrderHom.ext f g
    funext x
    apply Fin.ext
    change (f x).val = (g x).val
    rw [← decode f y x, ← decode g z x]
    apply congrArg Finset.card
    exact filter_congr fun i _ => by rw [eq i]
  funext j
  obtain ⟨i, hi, ji⟩ := surj j
  apply ZMod.val_injective N
  simpa only [code, if_neg hi, ji] using eq i

end UFibre

end

section

namespace UFibre
open Finset
variable {N D t B L : ℕ} [NeZero N] {b : ℝ}

abbrev near (D i j : ℕ) := i ≤ j+2*D ∧ j ≤ i+2*D

private lemma interval (a : ℕ) (D t : ℕ) :
    (univ.filter fun i : Fin (t+1) => near D a i.val).card ≤ 4*D+1 := by
  rw [← card_range (4*D+1)]
  apply card_le_card_of_injOn (fun i : Fin (t+1) => i.val + 2*D - a)
  · intro i hi
    obtain ⟨_,h,k⟩ := mem_filter.mp hi
    exact mem_range.mpr (by dsimp only; omega)
  intro i hi j hj eq
  obtain ⟨_,h,k⟩ := mem_filter.mp hi
  obtain ⟨_,h',k'⟩ := mem_filter.mp hj
  apply Fin.ext
  dsimp only at eq
  omega

private lemma rare (U : ZMod N → ℕ) (bp : 0 < b) (exclude : 4*(D:ℝ)+1 ≤ b*B) (t : ℕ) :
    ∃ bad : Finset (Fin (t+1)), bad.card ≤ B ∧ ∀ j ∉ bad,
      (∑ i, if near D (U i) j.val then (1:ℝ) else 0) ≤ N*b := by
  let g := fun (j : Fin (t+1)) (i : ZMod N) => if near D (U i) j.val then (1:ℝ) else 0
  let bad := univ.filter fun j => (N:ℝ)*b < ∑ i, g j i
  refine ⟨bad,?_,?_⟩
  · have nn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    have each (i : ZMod N) : ∑ j, g j i ≤ b*B := by
      unfold g
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact le_trans (by exact_mod_cast interval (U i) D t) exclude
    have bound : (bad.card:ℝ)*(N*b) ≤ B*(N*b) := calc
      _ = ∑ _ ∈ bad, N*b := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ j ∈ bad, ∑ i, g j i := sum_le_sum fun j hj => (mem_filter.mp hj).2.le
      _ ≤ ∑ j, ∑ i, g j i := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun j _ _ => sum_nonneg fun i _ => by dsimp [g]; split <;> norm_num
      _ ≤ _ := by
        rw [sum_comm]
        refine le_trans (sum_le_sum fun i _ => each i) ?_
        rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
        exact le_of_eq (by ring)
    exact_mod_cast (le_of_mul_le_mul_right bound (mul_pos nn bp))
  intro j hj
  exact le_of_not_gt fun a => hj (mem_filter.mpr ⟨mem_univ _,a⟩)

def cell (i : ZMod N) : Fin N := ⟨i.val,ZMod.val_lt _⟩

private lemma narrow (f : Fin N →o Fin (t+1)) (a : ℕ)
    (thin : ∀ j, (univ.filter (fun x => f x = j)).card ≤ L)
    (budget : (4*(D:ℝ)+1)*L ≤ N*b) :
    (∑ i : ZMod N, if near D a (f (cell i)).val then (1:ℝ) else 0) ≤ N*b := by
  let S := univ.filter fun j : Fin (t+1) => near D a j.val
  let C := fun j => univ.filter (fun x => f x = j)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have h : (univ.filter fun i : ZMod N => near D a (f (cell i)).val).card ≤
      (4*D+1)*L := calc
    _ ≤ (S.biUnion C).card := by
      refine card_le_card_of_injOn cell ?_ ?_
      · intro i hi
        exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩,
          mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
      · intro i _ j _ eq
        exact ZMod.val_injective N (congrArg Fin.val eq)
    _ ≤ ∑ j ∈ S, (C j).card := card_biUnion_le
    _ ≤ ∑ _ ∈ S, L := sum_le_sum (fun j _ => thin j)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (interval a D t)
  exact le_trans (by exact_mod_cast h) budget

end UFibre

end

section

namespace UFibre
open Finset UBound

lemma index {n d t : ℕ} (dn : n=d+t) (dp : 0 < d) (V : Pool n) (vt : V.card=t) :
    ∃ idx : Fin n → Fin d, (∀ j, ∃ i ∉ V, idx i = j) ∧
      (∀ i ∉ V, ∀ j ∉ V, idx i = idx j → i = j) := by
  classical
  have count : (univ \ V).card = d := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  let e := (univ \ V).equivFinOfCardEq count
  let idx : Fin n → Fin d := fun i =>
    if hi : i ∈ univ \ V then e ⟨i,hi⟩ else ⟨0,dp⟩
  refine ⟨idx,?_,?_⟩
  · intro j
    exact ⟨_,(mem_sdiff.mp (e.symm j).property).2,
      by simp only [idx,dif_pos (e.symm j).property,Subtype.coe_eta,Equiv.apply_symm_apply]⟩
  intro i hi j hj he
  have a := mem_sdiff.mpr ⟨mem_univ i,hi⟩
  have b := mem_sdiff.mpr ⟨mem_univ j,hj⟩
  simp only [idx,dif_pos a,dif_pos b] at he
  exact congrArg Subtype.val (e.injective he)

lemma bill {N n t d : ℕ} [NeZero N] (dn : n=d+t) (V : Pool n) (vt : V.card=t)
    (v : Word n) (G : Fam n) (pure : ∀ c ∈ G, Same c v V)
    (S : Finset (Fin N →o Fin (t+1)))
    (Z : (Fin N →o Fin (t+1)) → Finset (Fin d → ZMod N))
    (C : (Fin N →o Fin (t+1)) → (Fin d → ZMod N) → Word n)
    (T : (Fin N →o Fin (t+1)) → (Fin d → ZMod N) → (Fin n →o Fin (N+1)))
    (key : ∀ f y g z, C f y = C g z → T f y = T g z → f = g ∧ y = z)
    (same : ∀ f y, Same (C f y) v V)
    (absent : ∀ f y, y ∈ Z f → C f y ∉ G) :
    (∑ f ∈ S, (Z f).card) ≤ (n.descFactorial d - G.card)*(N+n).choose n := by
  classical
  let Q := (univ : Pool n) \ V
  have undo : univ \ Q = V := by ext; simp [Q]
  have size : Q.card = d := by
    unfold Q
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have sub : G ⊆ cylinder v Q := fun c hc =>
    mem_cylinder.mpr (by rw [undo]; exact pure c hc)
  let code := fun a : (Σ _ : Fin N →o Fin (t+1), Fin d → ZMod N) => (C a.1 a.2,T a.1 a.2)
  calc
    _ = (S.sigma Z).card := by rw [card_sigma]
    _ ≤ ((cylinder v Q \ G) ×ˢ (univ : Finset (Fin n →o Fin (N+1)))).card := by
      apply card_le_card_of_injOn code
      · intro a ha
        exact mem_product.mpr ⟨mem_sdiff.mpr
          ⟨mem_cylinder.mpr (by rw [undo]; exact same _ _),
            absent _ _ (mem_sigma.mp ha).2⟩,mem_univ _⟩
      · rintro ⟨f,y⟩ _ ⟨g,z⟩ _ eq
        obtain ⟨a,b⟩ := Prod.mk.inj eq
        obtain ⟨rfl,rfl⟩ := key f y g z a b
        rfl
    _ = _ := by
      rw [card_product,card_sdiff_of_subset sub,card_cylinder,size,card_univ,mono_card,
        add_comm n N,Nat.choose_symm_add]

lemma budget {N n t d B L : ℕ} [NeZero N] {s : ℝ}
    (dn : n=d+t) (nn : n ≤ N) (lo : 1 < s)
    (a c m : ℕ) (S : Finset (Fin N →o Fin (t+1)))
    (Z : (Fin N →o Fin (t+1)) → Finset (Fin d → ZMod N))
    (supply : (N+(t-B)).choose (t-B) ≤ S.card + (t+1)*((N-L+(t-B)).choose (t-B)))
    (fee : a * N.choose n ≤ N.choose t * m)
    (estimate : ∀ f ∈ S, ((m:ℝ)/(N:ℝ)^d)^(s-1) ≤ ((Z f).card:ℝ)/(N:ℝ)^d)
    (spent : (∑ f ∈ S, (Z f).card) ≤ c*(N+n).choose n) :
    ((N+(t-B)).choose (t-B) - (t+1)*((N-L+(t-B)).choose (t-B)) : ℕ) * (N:ℝ)^d *
      (((a:ℝ) * N.choose n)/(N.choose t * (N:ℝ)^d))^(s-1) ≤
        (c:ℝ) * (N+n).choose n := by
  let H := (N+(t-B)).choose (t-B) - (t+1)*((N-L+(t-B)).choose (t-B))
  have sh : (H:ℝ) ≤ S.card := by exact_mod_cast (show H ≤ S.card by unfold H; omega)
  have np : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have cp : (0:ℝ) < N.choose t := by exact_mod_cast Nat.choose_pos (show t ≤ N by omega)
  let h := (((a:ℝ)*N.choose n)/(N.choose t*(N:ℝ)^d))^(s-1)
  have le : h ≤ ((m:ℝ)/(N:ℝ)^d)^(s-1) := by
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (div_le_iff₀ cp).mpr
    rw [mul_comm (m:ℝ)]
    exact_mod_cast fee
  have val : 0 ≤ h := by unfold h; positivity
  calc
    _ = (H:ℝ)*(h*(N:ℝ)^d) := by change (H:ℝ)*_ * h = _; ring
    _ ≤ (S.card:ℝ)*(h*(N:ℝ)^d) := mul_le_mul_of_nonneg_right sh (by positivity)
    _ = ∑ _ ∈ S, h*(N:ℝ)^d := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ f ∈ S, ((Z f).card:ℝ) := sum_le_sum fun f hf =>
      (le_div_iff₀ (by positivity : (0:ℝ)<(N:ℝ)^d)).mp (le.trans (estimate f hf))
    _ ≤ _ := by exact_mod_cast spent

end UFibre

end

open Finset UBound

theorem ulam_ambient_fibre {N n d t D B L : ℕ} [NeZero N] {b s : ℝ}
    (dn : n=d+t) (ext : 0 < d) (nn : n ≤ N)
    (dp : 0 < D) (bp : 0 < b) (bs : b ≤ 1/20000)
    (cost : 12*(N : ℝ) < Real.exp (D*b^2/1024))
    (lo : 1 < s) (hi : s < 2) (gain : 800*b ≤ (s-1)*(N:ℝ)^(2*(s-2)))
    (bt : B ≤ t) (ln : L ≤ N)
    (exclude : 4*(D:ℝ)+1 ≤ b*B) (small : (4*(D:ℝ)+1)*L ≤ N*b)
    (V : Pool n) (vt : V.card=t) (u v : Word n) (diff : ¬ Same u v V)
    (F G : Fam n) (fn : F.Nonempty)
    (outsider : ∀ a ∈ F, Same a u V) (pure : ∀ c ∈ G, Same c v V)
    (cross : ∀ a ∈ F, ∀ c ∈ G, t ≤ ulam_lcs n a c) :
    ((N+(t-B)).choose (t-B) - (t+1)*((N-L+(t-B)).choose (t-B)) : ℕ) * (N:ℝ)^d *
      (((F.card:ℝ) * N.choose n)/(N.choose t * (N:ℝ)^d))^(s-1) ≤
        ((n.descFactorial d - G.card : ℕ):ℝ) * (N+n).choose n := by
  classical
  obtain ⟨idx,surj,inj⟩ := UFibre.index dn ext V vt
  obtain ⟨U,E,A,fee,hd⟩ := UFibre.strict dn nn V vt idx surj inj u F fn outsider
  obtain ⟨bad,bsz,rare⟩ := UFibre.rare U bp exclude t
  obtain ⟨S,supply,hg⟩ := UFibre.many N t B L bt ln bad bsz
  obtain ⟨C,T,hc,key⟩ := UFibre.weak (N := N) dn V vt idx surj v
  let Z := fun f => univ.filter fun y => C f y ∉ G
  have spent := UFibre.bill dn V vt v G pure S Z C T key (fun f y => (hc f y).1)
    (fun _ _ hy => (mem_filter.mp hy).2)
  refine UFibre.budget dn nn lo F.card _ E.card S Z supply fee ?_ spent
  intro f hf
  let W := fun i : ZMod N => (f (UFibre.cell i)).val
  let m := fun i j => if UFibre.near D (U i) (W j) then (1:ℝ) else 0
  have cg (y) (yz : y ∉ Z f) : C f y ∈ G := by simpa [Z] using yz
  refine ulam_ambient_expansion dp bp bs cost lo hi gain V idx U W m
    ?_ ?_ ?_ ?_ E (Z f) A (C f) ?_ ?_ ?_ ?_ ?_
  · intro i j
    unfold m
    split <;> norm_num
  · intro i
    exact UFibre.narrow f (U i) (hg f hf).2 small
  · intro j
    exact rare _ ((hg f hf).1 (UFibre.cell j))
  · intro i j a c
    exact if_pos ⟨a,c⟩
  · exact fun x hx => (hd x hx).2.2
  · exact fun y _ => (hc f y).2.2
  · exact fun x hx => (hd x hx).2.1
  · exact fun y _ => (hc f y).2.1
  intro x xe y yz
  have af := (hd x xe).1
  exact ⟨vt.trans_le (cross _ af _ (cg y yz)),
    fun eq => diff (((outsider _ af).symm.trans eq).trans (hc f y).1)⟩
