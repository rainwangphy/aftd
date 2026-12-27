import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceComplementaryPaths
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceComponents
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceBandReserve

/-!
# half_bundle_price_mixed_pay

Topic: fair_division   Node: c49d7cca377f

Provenance: helper lemma. OP-4146, two exceptional request menus. Rounding a positive support forest in the middle interval.

For finite row and good sets and costs C, let Y be a nonnegative integer matrix with entries at most two, supported on allowed incidences, with acyclic support and column sums two. Suppose the budget B on each row covers its ticket. For a three-incidence row the ticket is its nonroot penalty plus A times the total price of its incidences. For a four-incidence row the ticket is E times its total incidence price plus (3A−E) times the price of some two units dominated by the row. Then the entire forest has a closed Grove derivation with budget the sum of B.
-/

section
noncomputable section
namespace HalfMix
open Finset HalfTwin HalfParts
open scoped Classical
set_option maxHeartbeats 2400000
variable {n m : ℕ} {C : Cost n m} {Y : Fin n → Fin m → ℝ} {B : Fin n → ℝ}
  {R : Finset (Fin n)} {S : Finset (Fin m)} {i : Fin n} {a x z w : Fin m}
  {P Q T : Bag n m}

def fuel (B : Fin n → ℝ) (P : Bag n m) := (P.1.map B).sum

def Finished (C : Cost n m) (B : Fin n → ℝ) (P : Bag n m) :=
  Grove C none P (fuel B P)
def Opened (C : Cost n m) (B : Fin n → ℝ) (x : Fin m) (P : Bag n m) :=
  ∃ Q, P = good x+Q ∧ Grove C (some x) Q (fuel B P)

def localFour (C : Cost n m) (a x z w : Fin m) (t : ℝ) :=
  C.V a x+C.V z w ≤ t ∨ C.V a z+C.V x w ≤ t ∨ C.V a w+C.V x z ≤ t

structure Charges (C : Cost n m) (Y : Fin n → Fin m → ℝ) (B : Fin n → ℝ) : Prop where
  rule : Rules Y
  allowed : ∀ i j, 0 < Y i j → C.ok i j
  sums : ∀ i, (∑ j, Y i j) = 3 ∨ (∑ j, Y i j) = 4
  end3 : ∀ i a x, (∑ j, Y i j) = 3 → Y i a = 1 → Y i x = 2 →
    C.U a x x+C.N i ≤ B i
  three : ∀ i a x z, (∑ j, Y i j) = 3 → a ≠ x → a ≠ z → z ≠ x →
    Y i a = 1 → Y i x = 1 → Y i z = 1 → C.U a x z+C.N i ≤ B i
  iso : ∀ i x z, x ≠ z → Y i x = 2 → Y i z = 2 → 2*C.V x z ≤ B i
  middle : ∀ i a x z, (∑ j, Y i j) = 4 → a ≠ x → Y i a = 1 → Y i x = 1 →
    Y i z = 2 → C.V a z+C.V x z ≤ B i
  four : ∀ i a x z w, (∑ j, Y i j) = 4 → a ≠ x → a ≠ z → a ≠ w → x ≠ z →
    x ≠ w → z ≠ w → Y i a = 1 → Y i x = 1 → Y i z = 1 → Y i w = 1 →
    localFour C a x z w (B i)

lemma Charges.ok1 (h : Charges C Y B) (e : Y i x = 1) : C.ok i x :=
  h.allowed _ _ (by rw [e]; norm_num)
lemma Charges.ok2 (h : Charges C Y B) (e : Y i x = 2) : C.ok i x :=
  h.allowed _ _ (by rw [e]; norm_num)

lemma fuel_sum (B : Fin n → ℝ) (P Q : Bag n m) : fuel B (P+Q) = fuel B P+fuel B Q := by
  simp [fuel]
lemma fuel_row (B : Fin n → ℝ) (i : Fin n) : fuel (m:=m) B (row i) = B i := by
  simp [fuel,row]
lemma fuel_good (B : Fin n → ℝ) (x : Fin m) : fuel B (good x) = 0 := by
  simp [fuel,good]

lemma Finished.add (h : Finished C B P) (g : Finished C B Q) : Finished C B (P+Q) := by
  unfold Finished
  rw [fuel_sum]
  exact Grove.add h g

lemma Opened.endcap (ha : C.ok i a) (hx : C.ok i x) (lt : C.U a x x+C.N i ≤ B i)
    (h : Opened C B a P) : Finished C B (row i + good x + P) := by
  obtain ⟨Q,rfl,h⟩ := h
  have hj := Grove.endcap ha hx h
  rw [show Q+row i+good a+good x=row i+good x+(good a+Q) by ac_rfl] at hj
  apply Grove.relax hj
  simp only [fuel_sum,fuel_good,fuel_row]
  linarith

lemma Opened.fork (ha : C.ok i a) (hx : C.ok i x) (hz : C.ok i z)
    (lt : C.U a x z+C.N i ≤ B i) (h : Opened C B x P) (g : Opened C B z Q) :
    Opened C B a (row i+good a+(P+Q)) := by
  obtain ⟨T,rfl,h⟩ := h
  obtain ⟨U,rfl,g⟩ := g
  refine ⟨_,?_,Grove.relax (Grove.fork ha hx hz h g) ?_⟩
  · ac_rfl
  simp only [fuel_sum,fuel_good,fuel_row]
  linarith

lemma Opened.short (ha : C.ok i a) (hx : C.ok i x) (hz : C.ok i z)
    (lt : C.V a z+C.V x z ≤ B i) (h : Opened C B x P) :
    Opened C B a (row i+good a+(good z+P)) := by
  obtain ⟨T,rfl,h⟩ := h
  refine ⟨_,?_,Grove.relax (Grove.short ha hx hz h) ?_⟩
  · ac_rfl
  simp only [fuel_sum,fuel_good,fuel_row]
  linarith

lemma Opened.four (ha : C.ok i a) (hx : C.ok i x) (hz : C.ok i z) (hw : C.ok i w)
    (lt : localFour C a x z w (B i)) (h : Opened C B x P) (g : Opened C B z Q)
    (l : Opened C B w T) : Opened C B a (row i+good a+(P+Q+T)) := by
  obtain ⟨U,rfl,h⟩ := h
  obtain ⟨V,rfl,g⟩ := g
  obtain ⟨W,rfl,l⟩ := l
  rcases lt with lt|lt|lt
  · refine ⟨_,?_,Grove.relax (Grove.four ha hx hz hw h g l) ?_⟩
    · ac_rfl
    simp only [fuel_sum,fuel_good,fuel_row]
    linarith
  · refine ⟨_,?_,Grove.relax (Grove.four ha hz hx hw g h l) ?_⟩
    · ac_rfl
    simp only [fuel_sum,fuel_good,fuel_row]
    linarith
  · refine ⟨_,?_,Grove.relax (Grove.four ha hw hx hz l h g) ?_⟩
    · ac_rfl
    simp only [fuel_sum,fuel_good,fuel_row]
    linarith

def rows (Y : Fin n → Fin m → ℝ) (R : Finset (Fin n)) (S : Finset (Fin m)) :=
  ∀ i ∈ R, (∑ j ∈ S, Y i j) = ∑ j, Y i j

def Plan (C : Cost n m) (Y : Fin n → Fin m → ℝ) (B : Fin n → ℝ) (R : Finset (Fin n)) :=
  ∀ S, rows Y R S →
    (full Y R S → Finished C B (R.val,S.val)) ∧
    ∀ x, inlet Y R S x → Opened C B x (R.val,S.val)

lemma delete_row (h : Rules Y) (hr : rows Y R S) (hi : i ∈ R) (ha : a ∈ S)
    (hc : (∑ k ∈ R, Y k a) = Y i a) :
    rows Y (R.erase i) (S.erase a) := by
  intro k hk
  have hz := lone (v := fun t => Y t a) (fun t => h.nn t a) hi hc k hk
  have he := sum_erase_add S (Y k) ha
  rw [hz,add_zero] at he
  exact he.trans (hr k (mem_erase.mp hk).2)

lemma delete_blank (h : Rules Y) (hr : rows Y R S) (ha : a ∈ S)
    (hc : (∑ k ∈ R, Y k a) = 0) : rows Y R (S.erase a) := by
  intro k hk
  have hz := (sum_eq_zero_iff_of_nonneg (f := fun t => Y t a)
    (fun t _ => h.nn t a)).mp hc k hk
  have he := sum_erase_add S (Y k) ha
  rw [hz,add_zero] at he
  exact he.trans (hr k hk)

lemma restore (hi : i ∈ R) (ha : a ∈ S) :
    row i + good a + ((R.erase i).val,(S.erase a).val) = (R.val,S.val) := by
  simpa [row,good,Prod.mk_add_mk] using HalfParts.restore_pair hi ha

lemma good_back (R : Finset (Fin n)) (ha : a ∈ S) :
    good a + (R.val,(S.erase a).val) = (R.val,S.val) := by
  apply Prod.ext
  · simp [good]
  exact HalfParts.restore_val ha

lemma slice (hr : rows Y R S) (ih : ∀ r ⊆ R, Plan C Y B r) {x z : Fin m}
    (hx : x ∈ S) (cx : (∑ i ∈ R, Y i x) = 1)
    (hc : ∀ j ∈ S, j ≠ x → j ≠ z → (∑ i ∈ R, Y i j) = 2)
    (u : Fin n → Prop) (v : Fin m → Prop) (px : v x) (pz : ¬v z)
    (agree : ∀ i ∈ R, ∀ j ∈ S, Y i j ≠ 0 → (u i ↔ v j)) :
    Opened C B x ((R.filter u).val,(S.filter v).val) := by
  have hrs : rows Y (R.filter u) (S.filter v) := by
    intro i hi
    obtain ⟨hi,hu⟩ := mem_filter.mp hi
    refine Eq.trans (sum_filter_of_ne ?_) (hr i hi)
    exact fun j hj ne => (agree i hi j hj ne).mp hu
  have cols (j : Fin m) (hj : j ∈ S.filter v) :
      (∑ i ∈ R.filter u, Y i j) = ∑ i ∈ R, Y i j := by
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

lemma split_two (hr : rows Y R S) (ih : ∀ r ⊆ R, Plan C Y B r) {x z : Fin m}
    (hx : x ∈ S) (hz : z ∈ S)
    (cx : (∑ i ∈ R, Y i x) = 1) (cz : (∑ i ∈ R, Y i z) = 1)
    (hc : ∀ j ∈ S, j ≠ x → j ≠ z → (∑ i ∈ R, Y i j) = 2)
    (u : Fin n → Prop) (v : Fin m → Prop) (px : v x) (pz : ¬v z)
    (agree : ∀ i ∈ R, ∀ j ∈ S, Y i j ≠ 0 → (u i ↔ v j)) :
    ∃ q r, Opened C B x q ∧ Opened C B z r ∧ (R.val,S.val) = q + r := by
  have hl := slice hr ih hx cx hc u v px pz agree
  have hright := slice (z := x) hr ih hz cz (fun j hj hz' hx' => hc j hj hx' hz')
    (fun i => ¬ u i) (fun j => ¬ v j) pz (not_not.mpr px)
    (fun i hi j hj ne => not_congr (agree i hi j hj ne))
  refine ⟨_,_,hl,hright,?_⟩
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,filter_val]
  · apply Multiset.ext.mpr; intro i; by_cases hu : u i <;> simp [Multiset.count_filter,hu]
  · apply Multiset.ext.mpr; intro j; by_cases hv : v j <;> simp [Multiset.count_filter,hv]

lemma cut_one (h : Rules Y) (R : Finset (Fin n)) (S : Finset (Fin m)) {i : Fin n} (hi : i ∈ R)
    {x : Fin m} (hx : x ∈ S)
    (ex : Y i x = 1) :
    ∃ u : Fin n → Prop, ∃ v : Fin m → Prop, v x ∧ (∀ z ∈ S, z ≠ x → Y i z = 1 → ¬v z) ∧
      ∀ k ∈ R.erase i, ∀ a ∈ S, Y k a ≠ 0 → (u k ↔ v a) := by
  let E := (R ×ˢ S).filter fun e => 0 < Y e.1 e.2
  have mem (k : Fin n) (a : Fin m) (hk : k ∈ R) (ha : a ∈ S) (hh : Y k a ≠ 0) :
      (k,a) ∈ E :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hk,ha⟩,lt_of_le_of_ne (h.nn k a) (Ne.symm hh)⟩
  obtain ⟨u,v,huv⟩ := colour h (fun e => e ≠ (i,x)) E
    (fun _ he => (mem_filter.mp he).2)
  have a : u i ↔ ¬v x := by
    simpa using huv (i,x) (mem i x hi hx (ne_of_eq_of_ne ex one_ne_zero))
  refine ⟨fun k => u k ↔ v x,fun j => v j ↔ v x,Iff.rfl,?_,?_⟩
  · intro z hz hne ez
    have b : u i ↔ v z := by
      simpa [hne] using huv (i,z) (mem i z hi hz (ne_of_eq_of_ne ez one_ne_zero))
    change ¬ (v z ↔ v x)
    tauto
  · intro k hk j hj hne'
    have kk := (mem_erase.mp hk).1
    have hh : u k ↔ v j := by
      simpa [kk] using huv (k,j) (mem k j (mem_erase.mp hk).2 hj hne')
    exact iff_congr hh Iff.rfl


lemma split_three (h : Rules Y) (hi : i ∈ R) (hr : rows Y (R.erase i) S)
    (ih : ∀ r ⊆ R.erase i, Plan C Y B r)
    (hx : x ∈ S) (hz : z ∈ S) (hw : w ∈ S) (nx : z ≠ x) (nw : w ≠ x) (nz : w ≠ z)
    (ex : Y i x = 1) (ez : Y i z = 1) (ew : Y i w = 1)
    (col : ∀ j ∈ S, (∑ k ∈ R.erase i, Y k j) + Y i j = 2)
    (zero : ∀ j ∈ S, j ≠ x → j ≠ z → j ≠ w → Y i j = 0) :
    ∃ p q r, Opened C B x p ∧ Opened C B z q ∧ Opened C B w r ∧
      ((R.erase i).val,S.val) = p+q+r := by
  obtain ⟨u,v,vx,no,agree⟩ := cut_one h R S hi hx ex
  have vz := no _ hz nx ez
  have vw := no _ hw nw ew
  let L := R.erase i
  let U := L.filter fun k => ¬ u k
  let V := S.filter fun j => ¬ v j
  have hl : rows Y (L.filter u) (S.filter v) := by
    intro k hk
    obtain ⟨hk,uk⟩ := mem_filter.mp hk
    exact (sum_filter_of_ne fun j hj e => (agree k hk j hj e).mp uk).trans (hr k hk)
  have hr' : rows Y U V := by
    intro k hk
    obtain ⟨hk,uk⟩ := mem_filter.mp hk
    exact (sum_filter_of_ne fun j hj e => mt (agree k hk j hj e).mpr uk).trans (hr k hk)
  have cp (j) (hj : j ∈ S.filter v) : (∑ k ∈ L.filter u, Y k j) = ∑ k ∈ L, Y k j := by
    obtain ⟨hj,vj⟩ := mem_filter.mp hj
    exact sum_filter_of_ne fun k hk e => (agree k hk j hj e).mpr vj
  have cn (j) (hj : j ∈ V) : (∑ k ∈ U, Y k j) = ∑ k ∈ L, Y k j := by
    obtain ⟨hj,vj⟩ := mem_filter.mp hj
    exact sum_filter_of_ne fun k hk e => mt (agree k hk j hj e).mp vj
  have plus : inlet Y (L.filter u) (S.filter v) x := by
    have xi := mem_filter.mpr ⟨hx,vx⟩
    refine ⟨xi,(cp _ xi).trans ?_,?_⟩
    · unfold L; linarith only [col _ hx,ex]
    intro j hj ne
    rw [cp j hj]
    obtain ⟨hj,vj⟩ := mem_filter.mp hj
    have e := zero j hj ne (fun e => vz (e ▸ vj)) (fun e => vw (e ▸ vj))
    unfold L; linarith only [col _ hj,e]
  have left := (ih _ (filter_subset u L) _ hl).2 x plus
  obtain ⟨u',v',pz,pw,aa⟩ := separate h R S hi hz hw nz ez ew
  have hz' : z ∈ V := mem_filter.mpr ⟨hz,vz⟩
  have hw' : w ∈ V := mem_filter.mpr ⟨hw,vw⟩
  have col' (j) (hj : j ∈ V) : (∑ k ∈ U, Y k j)+Y i j = 2 := by
    rw [cn j hj]
    exact col _ (mem_filter.mp hj).1
  have hh (j) (hj : j ∈ V) (nj : j ≠ z) (nj' : j ≠ w) : (∑ k ∈ U, Y k j) = 2 := by
    have e := zero j (mem_filter.mp hj).1 (fun e => (mem_filter.mp hj).2 (e.symm ▸ vx)) nj nj'
    linarith only [col' j hj,e]
  obtain ⟨q,r,hq,ht,eq⟩ := split_two hr' (fun _ hsub => ih _ (hsub.trans (filter_subset _ L)))
    hz' hw' (by linarith only [col' _ hz',ez]) (by linarith only [col' _ hw',ew]) hh u' v' pz pw
    (fun k hk j hj => aa k (mem_filter.mp hk).1 j (mem_filter.mp hj).1)
  refine ⟨_,q,r,left,hq,ht,?_⟩
  rw [add_assoc,← eq]
  change (L.val,S.val) = _
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,U,V,filter_val]
  · apply Multiset.ext.mpr; intro k; by_cases hu : u k <;> simp [Multiset.count_filter,hu]
  · apply Multiset.ext.mpr; intro j; by_cases hv : v j <;> simp [Multiset.count_filter,hv]

lemma open_mix (H : Charges C Y B) (hr : rows Y R S) (hc : inlet Y R S a)
    (ih : ∀ r ⊂ R, Plan C Y B r) : Opened C B a (R.val,S.val) := by
  have h := H.rule
  obtain ⟨ha,hca,hcol⟩ := hc
  obtain ⟨i,hi,ea⟩ := weight_one (v := fun t => Y t a) (fun t => h.wei t a) hca
  have hr' := delete_row h hr hi ha (hca.trans ea.symm)
  have col (j : Fin m) (hj : j ∈ S.erase a) : (∑ t ∈ R.erase i, Y t j) + Y i j = 2 :=
    (sum_erase_add R (fun t => Y t j) hi).trans
      (hcol j (mem_erase.mp hj).2 (mem_erase.mp hj).1)
  have ih' (r : Finset (Fin n)) (hsub : r ⊆ R.erase i) : Plan C Y B r :=
    ih r (Finset.ssubset_of_subset_of_ssubset hsub (erase_ssubset hi))
  rw [← restore hi ha]
  rcases H.sums i with hi3|hi4
  · have hs : (∑ j ∈ S.erase a, Y i j) = 2 := by
      linarith only [sum_erase_add S (Y i) ha,hr i hi,hi3,ea]
    rcases weight_two (h.wei i) hs with ⟨x,hx,ex⟩ | ⟨x,hx,z,hz,hne,ex,ez,hzero⟩
    · have other := delete_blank h hr' hx (by linarith only [col x hx,ex])
      have othercol : full Y (R.erase i) ((S.erase a).erase x) := by
        intro j hj
        have hz := lone (h.nn i) hx (hs.trans ex.symm) j hj
        linarith only [col j (mem_erase.mp hj).2,hz]
      have pack := (ih _ (erase_ssubset hi) _ other).1 othercol
      rw [← good_back (R.erase i) hx]
      refine ⟨_,?_,Grove.relax (Grove.add (Grove.leaf (H.ok1 ea) (H.ok2 ex)) pack) ?_⟩
      · ac_rfl
      simp only [fuel_sum,fuel_good,fuel_row]
      linarith only [H.end3 i a x hi3 ea ex]
    obtain ⟨u,v,px,pz,hsep⟩ := separate h R (S.erase a) hi hx hz hne ex ez
    have cols (j : Fin m) (hj : j ∈ S.erase a) (ax : j ≠ x) (az : j ≠ z) :
        (∑ t ∈ R.erase i, Y t j) = 2 := by
      linarith only [col j hj,hzero j hj ax az]
    obtain ⟨q,r,hq,ht,eq⟩ := split_two hr' ih' hx hz (by linarith only [col _ hx,ex])
      (by linarith only [col _ hz,ez]) cols u v px pz hsep
    rw [eq]
    exact Opened.fork (H.ok1 ea) (H.ok1 ex) (H.ok1 ez)
      (H.three i a x z hi3 (mem_erase.mp hx).1.symm (mem_erase.mp hz).1.symm hne ea ex ez) hq ht
  have hs : (∑ j ∈ S.erase a, Y i j) = 3 := by
    linarith only [sum_erase_add S (Y i) ha,hr i hi,hi4,ea]
  obtain ⟨x,hx,ex⟩ := weight_three (h.wei i) hs
  have hs' : (∑ j ∈ (S.erase a).erase x, Y i j) = 2 := by
    linarith only [sum_erase_add (S.erase a) (Y i) hx,hs,ex]
  rcases weight_two (h.wei i) hs' with ⟨z,hz,ez⟩|⟨z,hz,w,hw,nw,ez,ew,zero⟩
  · obtain ⟨nz,hz'⟩ := mem_erase.mp hz
    have other := delete_blank h hr' hz' (by linarith only [col z hz',ez])
    have hin : inlet Y (R.erase i) ((S.erase a).erase z) x := by
      refine ⟨mem_erase.mpr ⟨nz.symm,hx⟩,by linarith only [col _ hx,ex],?_⟩
      intro j hj nj
      obtain ⟨ne,hj⟩ := mem_erase.mp hj
      have ej := lone (h.nn i) hz (hs'.trans ez.symm) j
        (mem_erase.mpr ⟨ne,mem_erase.mpr ⟨nj,hj⟩⟩)
      linarith only [col _ hj,ej]
    rw [← good_back (R.erase i) hz']
    exact Opened.short (H.ok1 ea) (H.ok1 ex) (H.ok2 ez)
      (H.middle _ _ _ _ hi4 (mem_erase.mp hx).1.symm ea ex ez)
      ((ih _ (erase_ssubset hi) _ other).2 _ hin)
  obtain ⟨nz,hz'⟩ := mem_erase.mp hz
  obtain ⟨nx,hw'⟩ := mem_erase.mp hw
  obtain ⟨p,q,r,hp,hq,ht,eq⟩ := split_three h hi hr' ih' hx hz' hw' nz nx nw ex ez ew col
    (fun j hj nj => zero _ (mem_erase.mpr ⟨nj,hj⟩))
  rw [eq]
  exact Opened.four (H.ok1 ea) (H.ok1 ex) (H.ok1 ez) (H.ok1 ew)
    (H.four _ _ _ _ _ hi4 (mem_erase.mp hx).1.symm (mem_erase.mp hz').1.symm
      (mem_erase.mp hw').1.symm nz.symm nx.symm nw.symm ea ex ez ew) hp hq ht

lemma outer (H : Charges C Y B) (hR : R.Nonempty) (hr : rows Y R S) (hc : full Y R S) :
    ∃ i ∈ R, ∃ x ∈ S, Y i x = 2 ∧ (((∑ j, Y i j) = 3 ∧ ∃ a ∈ S, Y i a = 1) ∨
      ∃ z ∈ S.erase x, Y i z = 2) := by
  have h := H.rule
  let E := (R ×ˢ S).filter fun e => Y e.1 e.2 = 1
  have mem (k : Fin n) (a : Fin m) (hi : k ∈ R) (ha : a ∈ S) (e : Y k a = 1) :
      (k,a) ∈ E := mem_filter.mpr ⟨mem_product.mpr ⟨hi,ha⟩,e⟩
  rcases E.eq_empty_or_nonempty with he|he
  · have no (k) (hk : k ∈ R) (a) (ha : a ∈ S) (ea : Y k a = 1) : False := by
      have ht := mem k a hk ha ea
      rw [he] at ht
      simp at ht
    obtain ⟨k,hk⟩ := hR
    rcases H.sums k with h3|h4
    · obtain ⟨a,ha,ea⟩ := weight_three (h.wei k) ((hr k hk).trans h3)
      exact (no k hk a ha ea).elim
    obtain ⟨x,hx,nx⟩ := exists_ne_zero_of_sum_ne_zero
      (ne_of_eq_of_ne ((hr k hk).trans h4) (by norm_num))
    have ex := ((h.wei k x).resolve_left nx).resolve_left (no k hk x hx)
    have sub : (∑ j ∈ S.erase x, Y k j) = 2 := by
      linarith only [sum_erase_add S (Y k) hx,hr k hk,h4,ex]
    rcases weight_two (h.wei k) sub with h2|⟨z,hz,t,_,_,ez,_,_⟩
    · exact ⟨k,hk,x,hx,ex,Or.inr h2⟩
    exact (no k hk z (mem_erase.mp hz).2 ez).elim
  obtain ⟨⟨i,a⟩,ha,leaf⟩ := h.peel E he (fun e he' => by
    rw [show Y e.1 e.2 = 1 from (mem_filter.mp he').2]; norm_num)
  obtain ⟨hi,hS⟩ := mem_product.mp (mem_filter.mp ha).1
  have ea : Y i a = 1 := (mem_filter.mp ha).2
  rcases leaf with hl|hl
  · have no (x) (hx : x ∈ S.erase a) (ex : Y i x = 1) : False :=
      (mem_erase.mp hx).1 (congrArg Prod.snd
        (hl (i,x) (mem i x hi (mem_erase.mp hx).2 ex) rfl))
    rcases H.sums i with e3|e4
    · have sub : (∑ j ∈ S.erase a, Y i j) = 2 := by
        linarith only [sum_erase_add S (Y i) hS,hr i hi,e3,ea]
      rcases weight_two (h.wei i) sub with ⟨x,hx,ex⟩|⟨x,hx,z,_,_,ex,_,_⟩
      · exact ⟨i,hi,x,(mem_erase.mp hx).2,ex,Or.inl ⟨e3,a,hS,ea⟩⟩
      exact (no x hx ex).elim
    have sub : (∑ j ∈ S.erase a, Y i j) = 3 := by
      linarith only [sum_erase_add S (Y i) hS,hr i hi,e4,ea]
    obtain ⟨x,hx,ex⟩ := weight_three (h.wei i) sub
    exact (no x hx ex).elim
  have sub : (∑ k ∈ R.erase i, Y k a) = 1 := by
    linarith only [sum_erase_add R (fun k => Y k a) hi,hc a hS,ea]
  obtain ⟨k,hk,ek⟩ := weight_one (v:=fun k => Y k a) (fun k => h.wei k a) sub
  exact ((mem_erase.mp hk).1 (congrArg Prod.fst
    (hl (k,a) (mem k a (mem_erase.mp hk).2 hS ek) rfl))).elim

lemma close_mix (H : Charges C Y B) (hr : rows Y R S) (hc : full Y R S)
    (ih : ∀ r ⊂ R, Plan C Y B r) : Finished C B (R.val,S.val) := by
  rcases R.eq_empty_or_nonempty with he|he
  · subst R
    have es : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      have hh := hc a ha
      simp at hh
    subst S
    simp only [Finished,fuel,empty_val,Multiset.map_zero,Multiset.sum_zero]
    exact Grove.nil
  obtain ⟨i,hi,x,hx,ex,hx'⟩ := outer H he hr hc
  have h := H.rule
  have hr' := delete_row h hr hi hx ((hc x hx).trans ex.symm)
  have col (j) (hj : j ∈ S) : (∑ t ∈ R.erase i, Y t j) + Y i j = 2 :=
    (sum_erase_add R (fun t => Y t j) hi).trans (hc _ hj)
  rw [← restore hi hx]
  rcases hx' with ⟨h3,a,ha,ea⟩|⟨z,hz,ez⟩
  · have hax : a ≠ x := by intro e; subst a; linarith
    have ha' := mem_erase.mpr ⟨hax,ha⟩
    have hs : (∑ j ∈ S.erase x, Y i j) = Y i a := by
      linarith only [sum_erase_add S (Y i) hx,hr i hi,ea,ex,h3]
    have hin : inlet Y (R.erase i) (S.erase x) a := by
      refine ⟨ha',by linarith only [col _ ha,ea],?_⟩
      intro j hj nj
      have hz := lone (h.nn i) ha' hs j (mem_erase.mpr ⟨nj,hj⟩)
      linarith only [col j (mem_erase.mp hj).2,hz]
    exact Opened.endcap (H.ok1 ea) (H.ok2 ex) (H.end3 _ _ _ h3 ea ex)
      ((ih _ (erase_ssubset hi) _ hr').2 _ hin)
  have other := delete_blank h hr' hz (by linarith only [col _ (mem_erase.mp hz).2,ez])
  have hz' : (∑ j ∈ S.erase x, Y i j) = Y i z := by
    have hle := single_le_sum (f:=Y i) (fun j _ => h.nn _ j) hz
    rcases H.sums i with e|e <;> linarith only [sum_erase_add S (Y i) hx,hr i hi,ez,ex,e,hle]
  have othercol : full Y (R.erase i) ((S.erase x).erase z) := by
    intro j hj
    have hj' := (mem_erase.mp (mem_erase.mp hj).2).2
    linarith only [col j hj',lone (h.nn i) hz hz' j hj]
  have one : Finished C B (row i+good x+good z) := by
    apply Grove.relax (Grove.isolated (H.ok2 ex) (H.ok2 ez))
    simp only [fuel_sum,fuel_row,fuel_good,add_zero]
    exact H.iso _ _ _ (mem_erase.mp hz).1.symm ex ez
  rw [← good_back (R.erase i) hz,← add_assoc]
  exact one.add ((ih _ (erase_ssubset hi) _ other).1 othercol)

lemma mixed (H : Charges C Y B) (R : Finset (Fin n)) : Plan C Y B R := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    intro S hr
    exact ⟨fun hc => close_mix H hr hc ih,fun _ hc => open_mix H hr hc ih⟩
end HalfMix
end

open Finset HalfMix HalfTwin
theorem half_bundle_price_mixed_parts
    {n m : ℕ} (C : Cost n m) (Y : Fin n → Fin m → ℝ) (B : Fin n → ℝ)
    (H : Charges C Y B) (hc : ∀ j, ∑ i, Y i j = 2) :
    Grove C none ((univ : Finset (Fin n)).val,(univ : Finset (Fin m)).val) (∑ i, B i) := by
  exact (HalfMix.mixed H univ univ (fun _ _ => rfl)).1 (fun j _ => hc j)
end

noncomputable section
namespace HalfMix
open Finset HalfTwin HalfBand
set_option maxHeartbeats 2200000
variable {n m : ℕ} {C : Cost n m} {Y : Fin n → Fin m → ℝ} {B : Fin n → ℝ}
  {i : Fin n} {a x z w : Fin m}

def trace (v : Fin m → ℝ) (a x z w : Fin m) :=
  ∀ f : Fin m → ℝ, (∀ j, 0 ≤ f j) →
    f a+f x+f z+f w ≤ ∑ j, v j * f j

lemma four_test (v : Fin m → ℝ) (a x z w : Fin m)
    (h : ∀ j, (if j=a then (1:ℝ) else 0) + (if j=x then 1 else 0) +
      (if j=z then 1 else 0) + (if j=w then 1 else 0) ≤ v j) : trace v a x z w := by
  intro f hf
  simpa [add_mul,sum_add_distrib,ite_mul] using sum_le_sum
    (s:=univ) (fun j _ => mul_le_mul_of_nonneg_right (h j) (hf j))

lemma three_test (v f : Fin m → ℝ) (hf : ∀ j, 0 ≤ f j) (a x z : Fin m)
    (h : ∀ j, (if j=a then (1:ℝ) else 0) + (if j=x then 1 else 0) +
      (if j=z then 1 else 0) ≤ v j) :
    f a+f x+f z ≤ ∑ j, v j * f j := by
  simpa [add_mul,sum_add_distrib,ite_mul] using sum_le_sum
    (s:=univ) (fun j _ => mul_le_mul_of_nonneg_right (h j) (hf j))

def gap (t x : ℝ) := max (t-x) 0

lemma cuts (a x z w : ℝ) :
    (∃ t, min a x+min z w ≤ 2*t-(gap t a+gap t x+gap t z+gap t w)) ∨
    (∃ t, min a z+min x w ≤ 2*t-(gap t a+gap t x+gap t z+gap t w)) := by
  have cut (a b t : ℝ) (l : min a b ≤ t) (u : t ≤ max a b) :
      gap t a+gap t b = t-min a b := by
    unfold gap
    rcases le_total a b with h|h
    · rw [min_eq_left h] at l ⊢
      rw [max_eq_right h] at u
      rw [max_eq_left (sub_nonneg.mpr l),max_eq_right (sub_nonpos.mpr u),add_zero]
    rw [min_eq_right h] at l ⊢
    rw [max_eq_left h] at u
    rw [max_eq_right (sub_nonpos.mpr u),max_eq_left (sub_nonneg.mpr l),zero_add]
  by_cases l : min a x ≤ max z w
  · by_cases r : min z w ≤ max a x
    · let t := max (min a x) (min z w)
      have h := cut a x t (le_max_left _ _) (max_le min_le_max r)
      have g := cut z w t (le_max_right _ _) (max_le l min_le_max)
      exact Or.inl ⟨t,by linarith⟩
    push Not at r
    have h := cut a z (max a x) ((min_le_left _ _).trans (le_max_left _ _))
      ((r.le.trans (min_le_left _ _)).trans (le_max_right _ _))
    have g := cut x w (max a x) ((min_le_left _ _).trans (le_max_right _ _))
      ((r.le.trans (min_le_right _ _)).trans (le_max_right _ _))
    exact Or.inr ⟨max a x,by linarith only [h,g]⟩
  push Not at l
  have h := cut a z (max z w) ((min_le_right _ _).trans (le_max_left _ _))
    ((l.le.trans (min_le_left _ _)).trans (le_max_left _ _))
  have g := cut x w (max z w) ((min_le_right _ _).trans (le_max_right _ _))
    ((l.le.trans (min_le_right _ _)).trans (le_max_left _ _))
  exact Or.inr ⟨max z w,by linarith only [h,g]⟩

lemma twin_price {v d : Fin m → ℝ} {l : ℝ}
    (h4 : (∑ j, v j) = 4) (tr : trace v a x z w) (hd : ∀ j, 0 ≤ d j) (hle : ∀ j, d j ≤ v j)
    (hs : (∑ j, d j) = 2)
    (hw : C.E*(∑ j, v j*C.b j) + (3*C.A-C.E)*(∑ j, d j*C.b j) ≤ l)
    (t : ℝ) (hcut : min (C.b a) (C.b x)+min (C.b z) (C.b w) ≤ 2*t -
      (gap t (C.b a)+gap t (C.b x)+gap t (C.b z)+gap t (C.b w))) :
    C.V a x+C.V z w ≤ l := by
  have hp := tr C.b C.pos
  let k := max t 0
  have hgap (j : Fin m) : gap t (C.b j) ≤ k :=
    max_le_max (sub_le_self _ (C.pos j)) le_rfl
  have hg := tr (fun j => k-gap t (C.b j)) (fun j => sub_nonneg.mpr (hgap j))
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at hg
  rw [h4] at hg
  have he : 2*t-(∑ j, d j*C.b j) ≤ ∑ j, v j*gap t (C.b j) := by
    rw [← hs,sum_mul,← sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_sub]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (hd j)).trans
      (mul_le_mul_of_nonneg_right (hle j) (le_max_right _ _))
  have hh : min (C.b a) (C.b x)+min (C.b z) (C.b w) ≤ ∑ j, d j * C.b j := by
    linarith only [hg,he,hcut]
  unfold Cost.V
  linarith only [hw,mul_le_mul_of_nonneg_left hp C.nn,
    mul_le_mul_of_nonneg_left hh (show 0 ≤ 3*C.A-C.E by linarith only [C.le,C.an])]

lemma low_two {v : Fin m → ℝ} {l : ℝ} (C : Cost n m)
    (d : Fin m → ℝ) (hd : ∀ j, 0 ≤ d j) (hle : ∀ j, d j ≤ v j)
    (hs : (∑ j, d j) = 2)
    (hw : C.E*(∑ j, v j*C.b j) + (3*C.A-C.E)*(∑ j, d j*C.b j) ≤ l)
    (h4 : (∑ j, v j) = 4) (tr : trace v a x z w) : localFour C a x z w l := by
  rcases cuts (C.b a) (C.b x) (C.b z) (C.b w) with ⟨t,ht⟩|⟨t,ht⟩
  · exact Or.inl (twin_price h4 tr hd hle hs hw t ht)
  have tr' : trace v a z x w := fun f hf => by linarith only [tr f hf]
  exact Or.inr (Or.inl (twin_price h4 tr' hd hle hs hw t (by linarith only [ht])))

lemma midcut (a x z : ℝ) :
    min a z+min x z ≤ 2*z-(gap z a+gap z z+gap z x+gap z z) := by
  have eq (x) : gap z x = z-min x z := by
    unfold gap
    rcases le_total z x with l|l
    · rw [max_eq_right (sub_nonpos.mpr l),min_eq_right l,sub_self]
    rw [max_eq_left (sub_nonneg.mpr l),min_eq_left l]
  rw [eq,eq,eq,min_self]
  linarith

def Ticket (C : Cost n m) (Y : Fin n → Fin m → ℝ) (B : Fin n → ℝ) (i : Fin n) :=
  ((∑ j, Y i j) = 3 ∧ C.A*(∑ j, Y i j*C.b j)+C.N i ≤ B i) ∨
  ((∑ j, Y i j) = 4 ∧ ∃ d : Fin m → ℝ, (∀ j, 0 ≤ d j) ∧ (∀ j, d j ≤ Y i j) ∧
    (∑ j, d j) = 2 ∧
    C.E*(∑ j, Y i j*C.b j)+(3*C.A-C.E)*(∑ j, d j*C.b j) ≤ B i)

lemma ticket3 (h : Ticket C Y B i) (h3 : (∑ j, Y i j) = 3) :
    C.A*(∑ j, Y i j*C.b j)+C.N i ≤ B i := by
  rcases h with ⟨_,h⟩|⟨e,_⟩
  · exact h
  linarith

lemma ticket4 (h : Ticket C Y B i) (h4 : (∑ j, Y i j) = 4) :
    ∃ d : Fin m → ℝ, (∀ j, 0 ≤ d j) ∧ (∀ j, d j ≤ Y i j) ∧
    (∑ j, d j) = 2 ∧
    C.E*(∑ j, Y i j*C.b j)+(3*C.A-C.E)*(∑ j, d j*C.b j) ≤ B i := by
  rcases h with ⟨e,_⟩|⟨_,h⟩
  · linarith
  exact h

lemma ticket_charges (r : HalfParts.Rules Y) (o : ∀ i j, 0 < Y i j → C.ok i j)
    (h : ∀ i, Ticket C Y B i) : Charges C Y B := by
  have sums (i) : (∑ j, Y i j) = 3 ∨ (∑ j, Y i j) = 4 :=
    (h i).imp And.left And.left
  refine ⟨r,o,sums,?_,?_,?_,?_,?_⟩
  · intro i a x e ea ex
    have neq : a ≠ x := by intro eq; subst a; linarith
    have le := three_test (Y i) C.b C.pos a x x (by
      intro j
      by_cases ha : j = a
      · subst j; simp [neq,ea]
      by_cases hx : j = x
      · subst j; norm_num [ha,ex]
      simp [ha,hx,r.nn])
    unfold Cost.U
    linarith only [mul_le_mul_of_nonneg_left le C.an,ticket3 (h i) e]
  · intro i a x z e ax az zx ea ex ez
    have le := three_test (Y i) C.b C.pos a x z (by
      intro j
      by_cases ha : j = a
      · subst j; simp [ax,az,ea]
      by_cases hx : j = x
      · subst j; simp [ha,zx.symm,ex]
      by_cases hz : j = z
      · subst j; simp [ha,hx,ez]
      simp [ha,hx,hz,r.nn])
    unfold Cost.U
    linarith only [mul_le_mul_of_nonneg_left le C.an,ticket3 (h i) e]
  · intro i x z neq ex ez
    have tr := four_test (Y i) x z x z (by
      intro j
      by_cases hx : j = x
      · subst j; norm_num [neq,ex]
      by_cases hz : j = z
      · subst j; norm_num [hx,ez]
      simp [hx,hz,r.nn])
    have h4 := tr (fun _ => 1) (by simp)
    simp only [mul_one] at h4
    have eq : (∑ j, Y i j) = 4 := by rcases sums i with e|e <;> linarith
    obtain ⟨d,hd,hh,hs,hb⟩ := ticket4 (h i) eq
    have l := twin_price eq tr hd hh hs hb (C.b z) (midcut (C.b x) (C.b x) (C.b z))
    linarith
  · intro i a x z eq ax ea ex ez
    have az : a ≠ z := by intro e; subst z; linarith
    have xz : x ≠ z := by intro e; subst z; linarith
    have tr := four_test (Y i) a z x z (by
      intro j
      by_cases ha : j = a
      · subst j; simp [ax,az,ea]
      by_cases hx : j = x
      · subst j; simp [ha,xz,ex]
      by_cases hz : j = z
      · subst j; norm_num [ha,hx,ez]
      simp [ha,hx,hz,r.nn])
    obtain ⟨d,hd,hh,hs,hb⟩ := ticket4 (h i) eq
    exact twin_price eq tr hd hh hs hb (C.b z) (midcut _ _ _)
  intro i a x z w eq ax az aw xz xw zw ea ex ez ew
  obtain ⟨d,hd,hh,hs,hb⟩ := ticket4 (h i) eq
  apply low_two C d hd hh hs hb eq
  apply four_test
  intro j
  by_cases ha : j = a
  · subst j; simp [ax,az,aw,ea]
  by_cases hx : j = x
  · subst j; simp [ha,xz,xw,ex]
  by_cases hz : j = z
  · subst j; simp [ha,hx,zw,ez]
  by_cases hw : j = w
  · subst j; simp [ha,hx,hz,ew]
  simp [ha,hx,hz,hw,r.nn]
end HalfMix
end

open Finset HalfMix HalfTwin

theorem half_bundle_price_mixed_pay
    {n m : ℕ} (C : Cost n m) (Y : Fin n → Fin m → ℝ) (B : Fin n → ℝ)
    (r : HalfParts.Rules Y) (o : ∀ i j, 0 < Y i j → C.ok i j)
    (h : ∀ i, Ticket C Y B i) (hc : ∀ j, ∑ i, Y i j = 2) :
    Grove C none ((univ : Finset (Fin n)).val,(univ : Finset (Fin m)).val) (∑ i, B i) := by
  exact half_bundle_price_mixed_parts C Y B (ticket_charges r o h) hc
