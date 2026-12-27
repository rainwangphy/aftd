import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceTrackLabels
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceForestDecomposition

/-!
# half_bundle_price_components

Topic: fair_division   Node: 4278560ab109

Provenance: helper lemma. Helper in the OP-4146 campaign on sharp conditional half-bundle lotteries, IN-2954.

For a matrix of zeroes, ones and twos on finite index sets with row sums three and column sums two, assume every nonempty subset of positive entries has a leaf. For any real column prices there is a list of tracks of lengths one to three respecting the positive incidences and using all row and column labels exactly once. The sum over tracks of five minus the track length times the cheapest price on it is bounded by the sum of all column prices.
-/

namespace HalfParts
open Finset HalfForest
open scoped Classical
set_option maxHeartbeats 2000000

variable {I G : Type} [DecidableEq I] [DecidableEq G] {y : I → G → ℝ}
  {R : Finset I} {S : Finset G} {f : G → ℝ}

structure Rules (y : I → G → ℝ) : Prop where
  wei : ∀ i j, y i j = 0 ∨ y i j = 1 ∨ y i j = 2
  peel : ∀ E : Finset (I × G), E.Nonempty → (∀ e ∈ E, 0 < y e.1 e.2) →
    ∃ e ∈ E, (∀ z ∈ E, z.1 = e.1 → z = e) ∨ (∀ z ∈ E, z.2 = e.2 → z = e)

lemma Rules.nn (h : Rules y) (i : I) (j : G) : 0 ≤ y i j := by
  rcases h.wei i j with e|e|e <;> rw [e] <;> norm_num

section Weights
variable {A : Type} [DecidableEq A] {s : Finset A} {v : A → ℝ}

lemma lone (hn : ∀ x, 0 ≤ v x) {a : A} (ha : a ∈ s)
    (hs : (∑ x ∈ s, v x) = v a) : ∀ x ∈ s.erase a, v x = 0 := by
  have hz : (∑ x ∈ s.erase a, v x) = 0 := by
    have h := sum_erase_add s v ha
    linarith only [h,hs]
  exact (sum_eq_zero_iff_of_nonneg (fun x _ => hn x)).mp hz

lemma weight_one (hw : ∀ x, v x = 0 ∨ v x = 1 ∨ v x = 2)
    (hs : (∑ x ∈ s, v x) = 1) : ∃ x ∈ s, v x = 1 := by
  obtain ⟨x,hx,hne⟩ := exists_ne_zero_of_sum_ne_zero (ne_of_eq_of_ne hs one_ne_zero)
  have hn (a : A) : 0 ≤ v a := by
    rcases hw a with e|e|e <;> rw [e] <;> norm_num
  have hle : v x ≤ 1 := (single_le_sum (f := v) (fun a _ => hn a) hx).trans hs.le
  refine ⟨x,hx,?_⟩
  rcases (hw x).resolve_left hne with e | e
  · exact e
  · linarith only [e,hle]

lemma weight_three (hw : ∀ x, v x = 0 ∨ v x = 1 ∨ v x = 2)
    (hs : (∑ x ∈ s, v x) = 3) : ∃ x ∈ s, v x = 1 := by
  obtain ⟨x,hx,hne⟩ := exists_ne_zero_of_sum_ne_zero (ne_of_eq_of_ne hs (by norm_num))
  rcases (hw x).resolve_left hne with e | e
  · exact ⟨x,hx,e⟩
  have ht : (∑ a ∈ s.erase x, v a) = 1 := by
    linarith only [sum_erase_add s v hx,hs,e]
  obtain ⟨a,ha,ea⟩ := weight_one hw ht
  exact ⟨a,(mem_erase.mp ha).2,ea⟩

lemma weight_two (hw : ∀ x, v x = 0 ∨ v x = 1 ∨ v x = 2)
    (hs : (∑ x ∈ s, v x) = 2) :
    (∃ a ∈ s, v a = 2) ∨
    ∃ x ∈ s, ∃ z ∈ s, z ≠ x ∧ v x = 1 ∧ v z = 1 ∧
      ∀ a ∈ s, a ≠ x → a ≠ z → v a = 0 := by
  obtain ⟨x,hx,hne⟩ := exists_ne_zero_of_sum_ne_zero (ne_of_eq_of_ne hs (by norm_num))
  rcases (hw x).resolve_left hne with ex|ex
  · have ht : (∑ a ∈ s.erase x, v a) = 1 := by
      linarith only [sum_erase_add s v hx,hs,ex]
    obtain ⟨z,hz,ez⟩ := weight_one hw ht
    have hn (a : A) : 0 ≤ v a := by
      rcases hw a with e|e|e <;> rw [e] <;> norm_num
    refine Or.inr ⟨x,hx,z,(mem_erase.mp hz).2,(mem_erase.mp hz).1,ex,ez,?_⟩
    intro a ha hax haz
    exact lone hn hz (ht.trans ez.symm) a
      (mem_erase.mpr ⟨haz,mem_erase.mpr ⟨hax,ha⟩⟩)
  · exact Or.inl ⟨x,hx,ex⟩

lemma restore_val {a : A} (ha : a ∈ s) :
    ({a} : Multiset A) + (s.erase a).val = s.val := by
  rw [erase_val,Multiset.singleton_add,Multiset.cons_erase (show a ∈ s.val from ha)]

end Weights

/-- Peeling permits any prescribed pattern of agreements on the incidences. -/
lemma colour (h : Rules y) (p : I × G → Prop) (E : Finset (I × G))
    (hp : ∀ e ∈ E, 0 < y e.1 e.2) :
    ∃ u : I → Prop, ∃ v : G → Prop, ∀ e ∈ E, u e.1 ↔ (v e.2 ↔ p e) := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with he | he
    · subst E
      exact ⟨fun _ => False,fun _ => False,by simp⟩
    obtain ⟨a,ha,leaf⟩ := h.peel E he hp
    obtain ⟨u,v,huv⟩ := ih (E.erase a) (erase_ssubset ha)
      (fun e h' => hp e (mem_erase.mp h').2)
    rcases leaf with hl | hl
    · refine ⟨fun i => if i = a.1 then (v a.2 ↔ p a) else u i,v,?_⟩
      intro e h'
      by_cases eq : e = a
      · subst e
        simp only [↓reduceIte]
      · simp only [if_neg (fun z => eq (hl e h' z))]
        exact huv e (mem_erase.mpr ⟨eq,h'⟩)
    · refine ⟨u,fun j => if j = a.2 then (u a.1 ↔ p a) else v j,?_⟩
      intro e h'
      by_cases eq : e = a
      · subst e
        simp only [↓reduceIte]
        tauto
      · simp only [if_neg (fun z => eq (hl e h' z))]
        exact huv e (mem_erase.mpr ⟨eq,h'⟩)

/-- Cut a single incidence of the removed row to separate the two outlets. -/
lemma separate (h : Rules y) (R : Finset I) (S : Finset G) {i : I} (hi : i ∈ R)
    {x z : G} (hx : x ∈ S) (hz : z ∈ S) (hne : z ≠ x)
    (ex : y i x = 1) (ez : y i z = 1) :
    ∃ u : I → Prop, ∃ v : G → Prop, v x ∧ ¬ v z ∧
      ∀ k ∈ R.erase i, ∀ a ∈ S, y k a ≠ 0 → (u k ↔ v a) := by
  let E := (R ×ˢ S).filter fun e => 0 < y e.1 e.2
  have mem (k : I) (a : G) (hk : k ∈ R) (ha : a ∈ S) (hh : y k a ≠ 0) :
      (k,a) ∈ E :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hk,ha⟩,lt_of_le_of_ne (h.nn k a) (Ne.symm hh)⟩
  obtain ⟨u,v,huv⟩ := colour h (fun e => e ≠ (i,x)) E
    (fun _ he => (mem_filter.mp he).2)
  have a : u i ↔ ¬v x := by
    simpa using huv (i,x) (mem i x hi hx (ne_of_eq_of_ne ex one_ne_zero))
  have b : u i ↔ v z := by
    simpa [hne] using huv (i,z) (mem i z hi hz (ne_of_eq_of_ne ez one_ne_zero))
  refine ⟨fun k => u k ↔ v x,fun j => v j ↔ v x,Iff.rfl,?_,?_⟩
  · change ¬ (v z ↔ v x)
    tauto
  · intro k hk j hj hne'
    have kk := (mem_erase.mp hk).1
    have hh : u k ↔ v j := by
      simpa [kk] using huv (k,j) (mem k j (mem_erase.mp hk).2 hj hne')
    exact iff_congr hh Iff.rfl

def rows (y : I → G → ℝ) (R : Finset I) (S : Finset G) :=
  ∀ i ∈ R, (∑ a ∈ S, y i a) = 3

def full (y : I → G → ℝ) (R : Finset I) (S : Finset G) :=
  ∀ a ∈ S, (∑ i ∈ R, y i a) = 2

def inlet (y : I → G → ℝ) (R : Finset I) (S : Finset G) (x : G) :=
  x ∈ S ∧ (∑ i ∈ R, y i x) = 1 ∧ ∀ a ∈ S, a ≠ x → (∑ i ∈ R, y i a) = 2

/-- Peeling the unit incidences exposes a row with a private good. -/
lemma exterior (h : Rules y) (hR : R.Nonempty) (hr : rows y R S) (hc : full y R S) :
    ∃ i ∈ R, ∃ a ∈ S, ∃ x ∈ S, y i a = 2 ∧ y i x = 1 := by
  let E := (R ×ˢ S).filter fun e => y e.1 e.2 = 1
  have mem (i : I) (a : G) (hi : i ∈ R) (ha : a ∈ S) (e : y i a = 1) :
      (i,a) ∈ E := mem_filter.mpr ⟨mem_product.mpr ⟨hi,ha⟩,e⟩
  have hn : E.Nonempty := by
    obtain ⟨k,hk⟩ := hR
    obtain ⟨x,hx,e⟩ := weight_three (h.wei k) (hr k hk)
    exact ⟨(k,x),mem k x hk hx e⟩
  have hp (e : I × G) (he : e ∈ E) : 0 < y e.1 e.2 := by
    rw [show y e.1 e.2 = 1 from (mem_filter.mp he).2]
    norm_num
  obtain ⟨⟨i,x⟩,he,hleaf⟩ := h.peel E hn hp
  obtain ⟨hi,hx⟩ := mem_product.mp (mem_filter.mp he).1
  have ex : y i x = 1 := (mem_filter.mp he).2
  rcases hleaf with hrow | hcol
  · have hs : (∑ a ∈ S.erase x, y i a) = 2 := by
      linarith only [sum_erase_add S (y i) hx,hr i hi,ex]
    rcases weight_two (h.wei i) hs with ⟨a,ha,ea⟩ | ⟨a,ha,z,_,_,ea,_,_⟩
    · exact ⟨i,hi,a,(mem_erase.mp ha).2,x,hx,ea,ex⟩
    · exact ((mem_erase.mp ha).1 (congrArg Prod.snd
        (hrow (i,a) (mem i a hi (mem_erase.mp ha).2 ea) rfl))).elim
  · have hs : (∑ k ∈ R.erase i, y k x) = 1 := by
      linarith only [sum_erase_add R (fun k => y k x) hi,hc x hx,ex]
    obtain ⟨k,hk,ek⟩ := weight_one (v := fun k => y k x) (fun k => h.wei k x) hs
    exact ((mem_erase.mp hk).1 (congrArg Prod.fst
      (hcol (k,x) (mem k x (mem_erase.mp hk).2 hx ek) rfl))).elim

/-- A collection of already finished paths. -/
def Packed (y : I → G → ℝ) (f : G → ℝ) (q : Multiset I × Multiset G) :=
  ∃ L : List (Track I G), (L.map items).sum = q ∧
    (∀ p ∈ L, legal (fun i j => 0 < y i j) p) ∧ bill f L ≤ (q.2.map f).sum

/-- The branch containing the inlet, with all other components finished. -/
def Attached (y : I → G → ℝ) (f : G → ℝ) (x : G) (q : Multiset I × Multiset G) :=
  ∃ (T : Branch I G) (w : Multiset I × Multiset G),
    linked (fun i j => 0 < y i j) x T ∧ Packed y f w ∧
    q = ((0,{x}) : Multiset I × Multiset G) + contents T + w

lemma Packed.add {q r : Multiset I × Multiset G} (a : Packed y f q) (b : Packed y f r) :
    Packed y f (q + r) := by
  obtain ⟨L,hl,vl,cl⟩ := a
  obtain ⟨M,hm,vm,cm⟩ := b
  refine ⟨L ++ M,?_,?_,?_⟩
  · rw [List.map_append,List.sum_append,hl,hm]
  · intro p hp
    exact (List.mem_append.mp hp).elim (vl p) (vm p)
  · rw [bill_append,Prod.snd_add,Multiset.map_add,Multiset.sum_add]
    exact add_le_add cl cm

lemma Attached.close {i : I} {a x : G} {q : Multiset I × Multiset G}
    (ha : 0 < y i a) (hx : 0 < y i x) (h : Attached y f x q) :
    Packed y f ((({i},{a}) : Multiset I × Multiset G) + q) := by
  obtain ⟨T,w,ht,hw,rfl⟩ := h
  obtain ⟨L,hl,hb⟩ := half_bundle_price_forest_decomposition f i a x T
  obtain ⟨hs,hv⟩ := half_bundle_price_track_labels (fun k j => 0 < y k j)
    i a x T L hl ha hx ht
  have pack : Packed y f ((({i},{a,x}) : Multiset I × Multiset G) + contents T) := by
    refine ⟨L,hs,hv,?_⟩
    rw [Prod.snd_add,Multiset.map_add,Multiset.sum_add,contents_budget]
    simpa [Multiset.insert_eq_cons] using hb
  have hpair : (({i},{a,x}) : Multiset I × Multiset G) =
      (({i},{a}) : Multiset I × Multiset G) + (0,{x}) := by
    apply Prod.ext <;> simp [Multiset.insert_eq_cons,Multiset.singleton_add]
  rw [hpair] at pack
  simpa only [add_assoc] using pack.add hw

lemma Attached.combine {i : I} {a x z : G} {q r : Multiset I × Multiset G}
    (ha : 0 < y i a) (hx : 0 < y i x) (hz : 0 < y i z)
    (hl : Attached y f x q) (hr : Attached y f z r) :
    Attached y f a ((({i},{a}) : Multiset I × Multiset G) + (q + r)) := by
  obtain ⟨T,v,ht,hv,rfl⟩ := hl
  obtain ⟨U,w,hu,hw,rfl⟩ := hr
  refine ⟨.node i x z T U,v+w,⟨ha,hx,hz,ht,hu⟩,hv.add hw,?_⟩
  apply Prod.ext <;>
    simp only [contents,Prod.fst_add,Prod.snd_add,zero_add,add_zero,
      Multiset.insert_eq_cons,← Multiset.singleton_add] <;> ac_rfl

/-- An induction hypothesis giving both kinds of output. -/
def Ready (y : I → G → ℝ) (f : G → ℝ) (R : Finset I) :=
  ∀ S : Finset G, rows y R S →
    (full y R S → Packed y f (R.val,S.val)) ∧
    ∀ a : G, inlet y R S a → Attached y f a (R.val,S.val)

lemma restore_pair {i : I} {a : G} (hi : i ∈ R) (ha : a ∈ S) :
    (({i},{a}) : Multiset I × Multiset G) + ((R.erase i).val,(S.erase a).val) =
    (R.val,S.val) := by
  apply Prod.ext
  · exact restore_val hi
  · exact restore_val ha

/-- Deleting a fully used column and its owning row leaves every other
row total unchanged. -/
lemma shrink (h : Rules y) (hr : rows y R S) {i : I} {a : G}
    (hi : i ∈ R) (ha : a ∈ S) (hc : (∑ k ∈ R, y k a) = y i a) :
    rows y (R.erase i) (S.erase a) := by
  intro k hk
  have hz := lone (v := fun t => y t a) (fun t => h.nn t a) hi hc k hk
  have he := sum_erase_add S (y k) ha
  rw [hz,add_zero] at he
  exact he.trans (hr k (mem_erase.mp hk).2)

lemma close_all (h : Rules y) (hr : rows y R S) (hc : full y R S)
    (ih : ∀ r ⊂ R, Ready y f r) : Packed y f (R.val,S.val) := by
  rcases R.eq_empty_or_nonempty with he|he
  · subst R
    have es : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      have hh := hc a ha
      simp at hh
    subst S
    exact ⟨[],by simp; rfl,by simp,by simp [bill]⟩
  obtain ⟨i,hi,a,ha,x,hx,ea,ex⟩ := exterior h he hr hc
  have hxa : x ≠ a := by
    intro eq
    subst x
    linarith only [ex,ea]
  have hr' := shrink h hr hi ha ((hc a ha).trans ea.symm)
  have hx' : x ∈ S.erase a := mem_erase.mpr ⟨hxa,hx⟩
  have hsum : (∑ j ∈ S.erase a, y i j) = y i x := by
    linarith only [sum_erase_add S (y i) ha,hr i hi,ea,ex]
  have hin : inlet y (R.erase i) (S.erase a) x := by
    refine ⟨hx',?_,?_⟩
    · linarith only [sum_erase_add R (fun t => y t x) hi,hc x hx,ex]
    · intro j hj jx
      have hz := lone (h.nn i) hx' hsum j (mem_erase.mpr ⟨jx,hj⟩)
      linarith only [sum_erase_add R (fun t => y t j) hi,hc j (mem_erase.mp hj).2,hz]
  have one := (ih _ (erase_ssubset hi) _ hr').2 x hin
  have whole := Attached.close (y := y) (i := i) (a := a) (x := x) (by rw [ea]; norm_num)
    (by rw [ex]; norm_num) one
  rw [restore_pair hi ha] at whole
  exact whole

/-- Restrict rows and columns to the same side of the cut. -/
lemma slice (hr : rows y R S) (ih : ∀ r ⊆ R, Ready y f r) {x z : G}
    (hx : x ∈ S) (cx : (∑ i ∈ R, y i x) = 1)
    (hc : ∀ j ∈ S, j ≠ x → j ≠ z → (∑ i ∈ R, y i j) = 2)
    (u : I → Prop) (v : G → Prop) (px : v x) (pz : ¬v z)
    (agree : ∀ i ∈ R, ∀ j ∈ S, y i j ≠ 0 → (u i ↔ v j)) :
    Attached y f x ((R.filter u).val,(S.filter v).val) := by
  have hrs : rows y (R.filter u) (S.filter v) := by
    intro i hi
    obtain ⟨hi,hu⟩ := mem_filter.mp hi
    refine Eq.trans (sum_filter_of_ne ?_) (hr i hi)
    exact fun j hj ne => (agree i hi j hj ne).mp hu
  have cols (j : G) (hj : j ∈ S.filter v) :
      (∑ i ∈ R.filter u, y i j) = ∑ i ∈ R, y i j := by
    obtain ⟨hj,hv⟩ := mem_filter.mp hj
    exact sum_filter_of_ne fun i hi ne => (agree i hi j hj ne).mpr hv
  apply (ih _ (filter_subset u R) _ hrs).2 x
  have hx' : x ∈ S.filter v := mem_filter.mpr ⟨hx,px⟩
  refine ⟨hx',(cols x hx').trans cx,?_⟩
  intro j hj jne
  refine (cols j hj).trans (hc j (mem_filter.mp hj).1 jne ?_)
  intro he
  subst j
  exact pz (mem_filter.mp hj).2

lemma split_two (hr : rows y R S) (ih : ∀ r ⊆ R, Ready y f r) {x z : G}
    (hx : x ∈ S) (hz : z ∈ S)
    (cx : (∑ i ∈ R, y i x) = 1) (cz : (∑ i ∈ R, y i z) = 1)
    (hc : ∀ j ∈ S, j ≠ x → j ≠ z → (∑ i ∈ R, y i j) = 2)
    (u : I → Prop) (v : G → Prop) (px : v x) (pz : ¬v z)
    (agree : ∀ i ∈ R, ∀ j ∈ S, y i j ≠ 0 → (u i ↔ v j)) :
    ∃ q r, Attached y f x q ∧ Attached y f z r ∧ (R.val,S.val) = q + r := by
  have hl := slice hr ih hx cx hc u v px pz agree
  have hright := slice (z := x) hr ih hz cz (fun j hj hz' hx' => hc j hj hx' hz')
    (fun i => ¬ u i) (fun j => ¬ v j) pz (not_not.mpr px)
    (fun i hi j hj ne => not_congr (agree i hi j hj ne))
  refine ⟨_,_,hl,hright,?_⟩
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,filter_val]
  · apply Multiset.ext.mpr; intro i; by_cases hu : u i <;> simp [Multiset.count_filter,hu]
  · apply Multiset.ext.mpr; intro j; by_cases hv : v j <;> simp [Multiset.count_filter,hv]

lemma open_all (h : Rules y) (hr : rows y R S) {a : G} (hc : inlet y R S a)
    (ih : ∀ r ⊂ R, Ready y f r) : Attached y f a (R.val,S.val) := by
  obtain ⟨ha,hca,hcol⟩ := hc
  obtain ⟨i,hi,ea⟩ := weight_one (v := fun t => y t a) (fun t => h.wei t a) hca
  have hr' := shrink h hr hi ha (hca.trans ea.symm)
  have hi' : 0 < y i a := by rw [ea]; norm_num
  have hs : (∑ j ∈ S.erase a, y i j) = 2 := by
    linarith only [sum_erase_add S (y i) ha,hr i hi,ea]
  have col (j : G) (hj : j ∈ S.erase a) : (∑ t ∈ R.erase i, y t j) + y i j = 2 :=
    (sum_erase_add R (fun t => y t j) hi).trans
      (hcol j (mem_erase.mp hj).2 (mem_erase.mp hj).1)
  rcases weight_two (h.wei i) hs with ⟨x,hx,ex⟩ | ⟨x,hx,z,hz,hne,ex,ez,hzero⟩
  · have other : rows y (R.erase i) ((S.erase a).erase x) := by
      intro k hk
      have hzero' : y k x = 0 := by
        have e : (∑ t ∈ R.erase i, y t x) = 0 := by linarith only [col x hx,ex]
        exact (sum_eq_zero_iff_of_nonneg (f := fun t => y t x)
          (fun t _ => h.nn t x)).mp e k hk
      have e := sum_erase_add (S.erase a) (y k) hx
      rw [hzero',add_zero] at e
      exact e.trans (hr' k hk)
    have othercol : full y (R.erase i) ((S.erase a).erase x) := by
      intro j hj
      have hz := lone (h.nn i) hx (hs.trans ex.symm) j hj
      linarith only [col j (mem_erase.mp hj).2,hz]
    have pack := (ih _ (erase_ssubset hi) _ other).1 othercol
    refine ⟨.leaf i x,_,⟨hi',by change 0 < y i x; rw [ex]; norm_num⟩,pack,?_⟩
    apply Prod.ext
    · change R.val = (0 : Multiset I) + {i} + (R.erase i).val
      rw [zero_add,restore_val hi]
    · change S.val = ({a} : Multiset G) + {x} + ((S.erase a).erase x).val
      rw [add_assoc,restore_val hx,restore_val ha]
  · obtain ⟨u,v,px,pz,hsep⟩ := separate h R (S.erase a) hi hx hz hne ex ez
    have ix : (∑ t ∈ R.erase i, y t x) = 1 := by linarith only [col x hx,ex]
    have iz : (∑ t ∈ R.erase i, y t z) = 1 := by linarith only [col z hz,ez]
    have cols (j : G) (hj : j ∈ S.erase a) (ax : j ≠ x) (az : j ≠ z) :
        (∑ t ∈ R.erase i, y t j) = 2 := by
      linarith only [col j hj,hzero j hj ax az]
    have ih' (r : Finset I) (hsub : r ⊆ R.erase i) : Ready y f r :=
      ih r (Finset.ssubset_of_subset_of_ssubset hsub (erase_ssubset hi))
    obtain ⟨q,r,hq,hright,eq⟩ := split_two hr' ih' hx hz ix iz cols u v px pz hsep
    have hx' : 0 < y i x := by rw [ex]; norm_num
    have hz' : 0 < y i z := by rw [ez]; norm_num
    have join := Attached.combine hi' hx' hz' hq hright
    rw [← eq,restore_pair hi ha] at join
    exact join

lemma build (h : Rules y) (f : G → ℝ) (R : Finset I) : Ready y f R := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    intro S hr
    exact ⟨fun hc => close_all h hr hc ih,fun _ hc => open_all h hr hc ih⟩

end HalfParts

open Finset HalfForest

theorem half_bundle_price_components
    {I G : Type} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
    (y : I → G → ℝ) (hr : ∀ i, (∑ j, y i j) = 3) (hc : ∀ j, (∑ i, y i j) = 2)
    (hw : ∀ i j, y i j = 0 ∨ y i j = 1 ∨ y i j = 2)
    (peel : ∀ E : Finset (I × G), E.Nonempty → (∀ e ∈ E, 0 < y e.1 e.2) →
      ∃ e ∈ E, (∀ z ∈ E, z.1 = e.1 → z = e) ∨ (∀ z ∈ E, z.2 = e.2 → z = e))
    (f : G → ℝ) :
    ∃ L : List (HalfForest.Track I G),
      (L.map HalfForest.items).sum = ((univ : Finset I).val, (univ : Finset G).val) ∧
      (∀ p ∈ L, HalfForest.legal (fun i j => 0 < y i j) p) ∧
      HalfForest.bill f L ≤ ∑ j, f j := by
  have h : HalfParts.Rules y := ⟨hw,peel⟩
  exact (HalfParts.build h f univ univ (fun i _ => hr i)).1 (fun j _ => hc j)
