import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergHalfspaceWitness
import AFTD.Kb.Tcs.AlternatingTverbergPacketIff
import AFTD.Kb.Tcs.AlternatingTverbergThresholdMem
import AFTD.Kb.Tcs.AlternatingTverbergSeparateShifts
import AFTD.Kb.Tcs.OrderTypeHomogeneousSmoothing
import AFTD.Kb.Tcs.IsOrderTypeHomogeneousPullback
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.Tcs.AlternatingTverbergAssignment
import AFTD.Kb.Tcs.AlternatingTverbergInsertionWitness
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# alternating_tverberg_blocked_origin

Topic: combinatorics   Node: 0d983469380f

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Geometric reduction to the radial contact lemma at the first occupied row.

Suppose r≥3 and the largest zero-tolerance failing length n is at least r(d+1), with no insertion witness. Some homogeneous sequence on n rows has a separated nondecreasing assignment minimizing the sum of the chosen row indices. Each color occurs on at least d+1 distinct rows. Its first occupied row receives the labels before some c with 0<c<r−1. For either of the two colors c and r−1, adjoining that first occupied point just to this color makes all the assigned convex hulls intersect.
-/

set_option maxHeartbeats 3200000
open scoped Fin.CommRing

private theorem alternating_tverberg_origin_failure {d r m n : ℕ} (hm : d+1 ≤ m)
    (p : Fin m → Fin d → ℝ) (hp : is_order_type_homogeneous d m p)
    (a : Fin n → Fin m) (ha : alternating_tverberg_assignment r p a) :
    ¬ alternating_tverberg_tolerant d r 0 n := by
  obtain ⟨ha,L,b,he,hg⟩ := ha
  classical
  let N := m*(n+1)
  have pos : 0 < n+1 := by omega
  let π (x : Fin N) : Fin m :=
    ⟨x.val/(n+1),(Nat.div_lt_iff_lt_mul pos).mpr x.isLt⟩
  have hπ : Monotone π := fun _ _ h => Nat.div_le_div_right h
  have bound (j : Fin m) : j.val*(n+1)+(n+1) ≤ N := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ j.isLt
  have sur : Function.Surjective π := by
    intro j
    refine ⟨⟨j.val*(n+1),by have := bound j; omega⟩,Fin.ext ?_⟩
    exact Nat.mul_div_cancel _ pos
  let g (j : Fin n) : Fin N :=
    ⟨(a j).val*(n+1)+j.val,by have := bound (a j); omega⟩
  have hmono : StrictMono g := by
    intro i j hij
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (ha hij.le)) hij
  have back (j : Fin n) : π (g j) = a j := by
    apply Fin.ext
    change ((a j).val*(n+1)+j.val)/(n+1) = (a j).val
    rw [Nat.mul_comm (a j).val, Nat.mul_add_div pos,Nat.div_eq_of_lt (by omega : j.val < n+1),add_zero]
  let H (i : Fin r) := {x : Fin d → ℝ | b i < L i x}
  let U (l : Fin N) := ⋂ i : Fin r, if p (π l) ∈ H i then H i else Set.univ
  have ho : ∀ l, IsOpen (U l) := by
    intro l
    apply isOpen_iInter_of_finite
    intro i
    split
    · exact isOpen_lt continuous_const (L i).continuous
    · exact isOpen_univ
  have hu (l) : p (π l) ∈ U l := by
    apply Set.mem_iInter.mpr
    intro i
    split
    · assumption
    · trivial
  obtain ⟨q,hq,hU⟩ := order_type_homogeneous_smoothing hm p hp π hπ sur U ho hu
  have lift (l) (i) (h : p (π l) ∈ H i) : b i < L i (q l) := by
    have hv := Set.mem_iInter.mp (hU l) i
    rwa [if_pos h] at hv
  intro ht
  let f := OrderEmbedding.ofStrictMono g hmono
  obtain ⟨x,hx⟩ := ht _ (is_order_type_homogeneous_pullback _ _ _ q hq f) ∅ (by simp)
  obtain ⟨i,hi⟩ := he x
  apply not_lt.mpr hi
  have cv : Convex ℝ (H i) := convex_halfSpace_gt (L i).toLinearMap.isLinear _
  refine convexHull_min ?_ cv (Set.mem_iInter.mp hx i)
  rintro _ ⟨k,⟨hk,_⟩,rfl⟩
  apply lift (g k)
  rw [back]
  exact hg k i hk

private theorem alternating_tverberg_origin_block {d n r : ℕ} (hr : 2 ≤ r)
    (p : Fin n → Fin d → ℝ) (P : Fin n → Fin r → Prop)
    (hne : ∀ i, ∃ j, P j i) (s : Fin n) (i : Fin r)
    (hbad : ∀ (L : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (b : Fin r → ℝ),
      (∀ x, ∃ i, L i x ≤ b i) → (∀ j l, P j l → b l < L l (p j)) →
      b i < L i (p s) → False) :
    ∃ u ∈ convexHull ℝ (insert (p s) (p '' {j | P j i})),
      ∀ l, l ≠ i → u ∈ convexHull ℝ (p '' {j | P j l}) := by
  classical
  by_contra h
  let A (l) := if l=i then insert (p s) (p '' {j | P j l}) else p '' {j | P j l}
  let K (l) := convexHull ℝ (A l)
  have mem (j l) (hj : P j l) : p j ∈ K l := by
    apply subset_convexHull ℝ
    have hm : p j ∈ p '' {k | P k l} := ⟨j,hj,rfl⟩
    unfold A
    split
    · exact Set.mem_insert_of_mem _ hm
    · exact hm
  have comp (l) : IsCompact (K l) := by
    have fin : (A l).Finite := by
      unfold A
      split
      · exact ((Set.toFinite _).image p).insert _
      · exact (Set.toFinite _).image p
    exact fin.isCompact_convexHull ℝ
  have ne (l) : (K l).Nonempty := by
    obtain ⟨j,hj⟩ := hne l
    exact ⟨_,mem j l hj⟩
  obtain ⟨G,hG,hpos⟩ := alternating_tverberg_separate_shifts hr K (fun _ => 0)
    (fun _ => 0) 1 (fun l => convex_convexHull ℝ _) comp (by
      rintro ⟨z,hz⟩
      have hz' (l) : z ∈ K l := by
        obtain ⟨y,hy,he⟩ := hz l
        rw [← he]
        simpa using hy
      exact h ⟨z,by simpa [K,A] using hz' i,fun l hl => by simpa [K,A,hl] using hz' l⟩)
  choose x hx hmin using fun l => (comp l).exists_isMinOn (ne l) (G l).continuous.continuousOn
  let t := ∑ l, G l (x l)
  have ht : 0 < t := by simpa [t] using hpos x hx
  have hp : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  let b (l) := G l (x l) - t / r
  have lt (l) (y) (hy : y ∈ K l) : b l < G l y :=
    (sub_lt_self _ (div_pos ht hp)).trans_le (hmin l hy)
  refine hbad G b ?_ (fun j l hj => lt l _ (mem j l hj)) (lt i _ ?_)
  · intro y
    by_contra! hlt
    have hsum : ∑ l, b l < ∑ l, G l y := Finset.sum_lt_sum_of_nonempty
      (show (Finset.univ : Finset (Fin r)).Nonempty from ⟨i,Finset.mem_univ _⟩)
      (fun l _ => hlt l)
    rw [hG] at hsum
    unfold b at hsum
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_div_cancel₀ _ hp.ne'] at hsum
    have ht' : t - t < 0 := hsum
    exact (lt_irrefl (0:ℝ)) ((sub_self t) ▸ ht')
  · apply subset_convexHull ℝ
    simp [A]

/-- Suppose r≥3 and the largest zero-tolerance failing length n is at least r(d+1), with no insertion witness. Some homogeneous sequence on n rows has a separated nondecreasing assignment minimizing the sum of the chosen row indices. Each color occurs on at least d+1 distinct rows. Its first occupied row receives the labels before some c with 0<c<r−1. For either of the two colors c and r−1, adjoining that first occupied point just to this color makes all the assigned convex hulls intersect. -/
theorem alternating_tverberg_blocked_origin {d r n : ℕ} (hr : 3 ≤ r)
    (hsize : r*(d+1) ≤ n) (hF : n+1 = alternating_tverberg_number d r 0)
    (hno : ¬ alternating_tverberg_insertion_witness d r n) :
    ∃ (p : Fin n → Fin d → ℝ) (a : Fin n → Fin n) (P : Fin n → Fin r → Prop)
      (j : Fin n) (c t : Fin r),
      is_order_type_homogeneous d n p ∧ alternating_tverberg_assignment r p a ∧
      (∀ a' : Fin n → Fin n, alternating_tverberg_assignment r p a' → (∑ l, (a l).val) ≤ ∑ l, (a' l).val) ∧
      (∀ s i, P s i ↔ ∃ k : Fin n, a k = s ∧ k.val%r = i.val) ∧
      (∀ i, ∃ f : Fin (d+1) ↪o Fin n, ∀ l, P (f l) i) ∧
      t.val = r-1 ∧ 0 < c.val ∧ c.val < t.val ∧ (∀ k, a k = j ↔ k.val < c.val) ∧
      ∀ i ∈ ({c,t} : Finset (Fin r)), ∃ u ∈ convexHull ℝ (insert (p j) (p '' {l | P l i})),
        ∀ l, l ≠ i → u ∈ convexHull ℝ (p '' {k | P k l}) := by
  classical
  have h2 : 2 ≤ r := by omega
  have hrn : r ≤ n := by rw [Nat.mul_succ] at hsize; omega
  have hn : d+1 ≤ n := by
    have := Nat.mul_le_mul_right (d+1) (show 1 ≤ r by omega)
    omega
  haveI : NeZero r := ⟨by omega⟩
  haveI : NeZero n := ⟨by omega⟩
  have bad : ¬ alternating_tverberg_tolerant d r 0 n := by
    intro ht
    have : alternating_tverberg_number d r 0 ≤ n :=
      Nat.sInf_le (s := {m | alternating_tverberg_tolerant d r 0 m}) ht
    omega
  obtain ⟨p,Y,L,b,hp,hY,he,hg⟩ := alternating_tverberg_halfspace_witness h2 bad
  let S := Finset.univ.filter (alternating_tverberg_assignment r p (n := n))
  have hi : (id : Fin n → Fin n) ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,monotone_id,L,b,he,?_⟩
    intro k i h
    exact hg k i h (by simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hY)])
  obtain ⟨a,ha,hmin⟩ := S.exists_min_image (fun a => ∑ j, (a j).val) ⟨id,hi⟩
  have hA := (Finset.mem_filter.mp ha).2
  have hm (a') (ha' : alternating_tverberg_assignment r p a') :
      (∑ l, (a l).val) ≤ ∑ l, (a' l).val :=
    hmin a' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha'⟩)
  let P (s : Fin n) (i : Fin r) := ∃ k : Fin n, a k = s ∧ k.val%r = i.val
  have spread (x y : Fin n) (hxy : x.val+(r-2) ≤ y.val) : a x < a y := by
    by_contra! h
    apply hno
    apply (alternating_tverberg_packet_iff h2 (by omega)).mpr
    refine ⟨n,p,a,x.val,a x,hn,hp,hA,by omega,?_⟩
    intro k hk hk'
    exact le_antisymm ((hA.1 (show k ≤ y by omega)).trans h)
      (hA.1 (show x ≤ k by omega))
  have hq (i : Fin r) : ∃ f : Fin (d+1) ↪o Fin n, ∀ l, P (f l) i := by
    let z (l : Fin (d+1)) : Fin n := ⟨i.val+r*l.val,by
      have ht := Nat.mul_le_mul_left r (show l.val+1 ≤ d+1 by omega)
      rw [Nat.mul_succ] at ht
      omega⟩
    have hmono : StrictMono (a ∘ z) := by
      intro l k hl
      apply spread
      have ht := Nat.mul_le_mul_left r (show l.val+1 ≤ k.val from hl)
      rw [Nat.mul_succ] at ht
      dsimp [z]; omega
    refine ⟨OrderEmbedding.ofStrictMono _ hmono,fun l => ⟨z l,rfl,?_⟩⟩
    change (i.val+r*l.val)%r = i.val
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt]
  let j := a 0
  let R := Finset.univ.filter (fun k => j < a k)
  let w : Fin n := ⟨r-2,by omega⟩
  have hw : w ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,spread 0 w (by simp [w])⟩
  let k := R.min' ⟨w,hw⟩
  have hk : j < a k := (Finset.mem_filter.mp (R.min'_mem ⟨w,hw⟩)).2
  have hkw : k ≤ w := R.min'_le w hw
  have ht : 0 < k.val := by
    by_contra! h
    have kz : k = 0 := Fin.ext (show k.val = 0 from Nat.eq_zero_of_le_zero h)
    rw [kz] at hk
    exact (lt_irrefl j) hk
  have hk' : k.val < r-1 := by change k.val ≤ r-2 at hkw; omega
  have first (l : Fin n) : a l = j ↔ l.val < k.val := by
    constructor
    · intro hl
      by_contra! h
      have le := hA.1 (show k ≤ l from h)
      exact hk.not_ge (le.trans hl.le)
    · intro hl
      refine le_antisymm ?_ (hA.1 (Fin.zero_le _))
      by_contra! hh
      have : k ≤ l := R.min'_le l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
      omega
  let c : Fin r := ⟨k.val,by omega⟩
  let t : Fin r := ⟨r-1,by omega⟩
  refine ⟨p,a,P,j,c,t,hp,hA,hm,fun _ _ => Iff.rfl,hq,rfl,ht,hk',first,?_⟩
  intro i hi
  apply alternating_tverberg_origin_block h2 p P (by
    intro l
    obtain ⟨f,hf⟩ := hq l
    exact ⟨_,hf 0⟩)
  intro F b' he' hg' pass
  rcases Finset.mem_insert.mp hi with hic|hi
  · subst i
    let s := j
    have hs : s < a k := hk
    have hb (l) (hl : l < k) : a l ≤ s := ((first l).mpr hl).le
    let a' (l) := if l=k then s else a l
    have hmono : Monotone a' := by
      intro l j h
      unfold a'
      split_ifs with hl hj hj
      · exact le_rfl
      · subst l
        exact hs.le.trans (hA.1 h)
      · subst j
        exact hb _ (lt_of_le_of_ne h hl)
      · exact hA.1 h
    have smaller : (∑ j, (a' j).val) < ∑ j, (a j).val := by
      apply Finset.sum_lt_sum
      · intro j _
        unfold a'
        split
        · subst j
          exact hs.le
        · exact le_rfl
      · exact ⟨k,Finset.mem_univ _,by simpa [a'] using (show s.val < (a k).val from hs)⟩
    apply smaller.not_ge
    refine hm a' ⟨hmono,F,b',he',?_⟩
    intro l i hi
    unfold a'
    split
    · subst l
      have : i=c := Fin.ext (hi.symm.trans (Nat.mod_eq_of_lt (by omega)))
      rw [this]
      exact pass
    · exact hg' _ _ ⟨l,rfl,hi⟩
  · have hi' : i=t := Finset.mem_singleton.mp hi
    subst i
    have ht' : t+1 = 0 := by
      have hcast : ((r-1 : ℕ) : Fin r) = t := Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [← hcast, show ((r-1:ℕ):Fin r)+1 = ((r-1+1:ℕ):Fin r) by simp]
      exact Fin.ext (Nat.mod_eq_zero_of_dvd (by rw [Nat.sub_add_cancel (by omega)]))
    let a' : Fin (n+1) → Fin n := Fin.cons j (fun l => a l)
    have hmono : Monotone a' := by
      intro l q h
      cases l using Fin.cases with
      | zero =>
        cases q using Fin.cases with
        | zero => exact le_rfl
        | succ q => exact hA.1 (Fin.zero_le q)
      | succ l =>
        cases q using Fin.cases with
        | zero => exact False.elim ((Fin.succ_pos l).not_ge h)
        | succ q => exact hA.1 (Fin.succ_le_succ_iff.mp h)
    have hbad : ¬ alternating_tverberg_tolerant d r 0 (n+1) := by
      apply alternating_tverberg_origin_failure hn p hp a'
      refine ⟨hmono,fun i => F (i-1),fun i => b' (i-1),?_,?_⟩
      · intro x
        obtain ⟨l,hl⟩ := he' x
        exact ⟨l+1,by simpa only [add_sub_cancel_right] using hl⟩
      · intro l i hli
        have hcast : (l.val:Fin r) = i := Fin.ext hli
        cases l using Fin.cases with
        | zero =>
          have heq : t = i-1 := eq_sub_iff_add_eq.mpr (ht'.trans (by simpa using hcast))
          change b' (i-1) < F (i-1) (p j)
          rw [← heq]; exact pass
        | succ l =>
          have heq : (l.val:Fin r) = i-1 := eq_sub_iff_add_eq.mpr (by simpa using hcast)
          exact hg' _ _ ⟨l,rfl,congrArg Fin.val heq⟩
    rw [hF] at hbad
    exact hbad (alternating_tverberg_threshold_mem h2 0)
