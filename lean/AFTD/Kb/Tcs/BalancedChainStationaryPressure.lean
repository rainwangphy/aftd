import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# balanced_chain_stationary_pressure

Topic: combinatorics   Node: 1bd4e273c7d9

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the size gap in §7 of arXiv:2612.39219. Study the central even states on all balanced chains using biased independent signs.

Consider a finite measure invariant under integer time translations and a projected system of states V at each time and nonnegative deficit. Assume every finite edit admits a nested path with the deficit equal to the count of edited labels present, the deficit starting at zero and increasing by at most one per step, and each step adding a fresh unedited negative label. Label x records the reference time of a negative site. Assume entering labels are given by translating finite incidence lists I of label zero. Both the expected width and the expected incidence list length on events of small measure are uniformly small over all deficits. For fixed K the following measurable good event has measure zero. Whenever the translated observation is good, every state at deficit zero misses at most K past labels and, for each m≥K, at most a quarter of the next m labels already occur on edges entering deficit one.
-/

open Finset in
theorem balanced_chain_late_steps (s : ℤ) (K L : ℕ) (big : 4*K ≤ L)
    (U X : Set ℤ) (thin : 4 * (Set.Ioc s (s+L) ∩ U).ncard ≤ L)
    (missing : (Set.Iic s \ X).Finite) (few : (Set.Iic s \ X).ncard ≤ K)
    (a : ℤ → ℤ) (inj : Function.Injective a)
    (used : ∀ t ∈ Ioc s (s+(L:ℤ)), a t ∈ U ∧ a t ∉ X) :
    L ≤ 2 * ((Ioc s (s+(L:ℤ))).filter (fun t => s+(L:ℤ) < a t)).card := by
  classical
  let b := s + (L : ℤ)
  let T := Ioc s b
  let P := T.filter fun t => a t ≤ s
  let Q := T.filter fun t => s < a t ∧ a t ≤ b
  let R := T.filter fun t => b < a t
  have smallP : P.card ≤ K := by
    have sub : (↑(P.image a) : Set ℤ) ⊆ Set.Iic s \ X := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
      obtain ⟨tT, le⟩ := mem_filter.mp ht
      exact ⟨le, (used t tT).2⟩
    have h := Set.ncard_le_ncard sub missing
    rw [Set.ncard_coe_finset, card_image_of_injective _ inj] at h
    exact h.trans few
  have smallQ : 4 * Q.card ≤ L := by
    have sub : (↑(Q.image a) : Set ℤ) ⊆ Set.Ioc s b ∩ U := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
      obtain ⟨tT, bet⟩ := mem_filter.mp ht
      exact ⟨bet, (used t tT).1⟩
    have fin : (Set.Ioc s b ∩ U).Finite :=
      (Set.finite_Ioc s b).subset Set.inter_subset_left
    have h := Set.ncard_le_ncard sub fin
    rw [Set.ncard_coe_finset, card_image_of_injective _ inj] at h
    exact (Nat.mul_le_mul_left 4 h).trans thin
  have cover : T ⊆ (P ∪ Q) ∪ R := by
    intro t ht
    rcases le_or_gt (a t) s with h|h
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr ⟨ht,h⟩))))
    rcases le_or_gt (a t) b with j|j
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨ht,h,j⟩))))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨ht,j⟩))
  have cnt : T.card ≤ P.card + Q.card + R.card :=
    (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le P Q) R.card))
  have len : T.card = L := by
    unfold T b
    rw [Int.card_Ioc]
    omega
  change L ≤ 2 * R.card
  omega

open Finset in
set_option maxHeartbeats 3400000 in
theorem balanced_chain_escape_window (V : ℤ → ℕ → Finset (Set ℤ)) (E : ℤ → ℕ → Set ℤ)
    (finite : ∀ t k, ∀ T ∈ V t k, ∀ b : ℤ, (T \ Set.Iic b).Finite)
    (recover : ∀ B : Set ℤ, B.Finite →
      ∃ (Y : ℤ → Set ℤ) (k : ℤ → ℕ) (a : ℤ → ℤ),
        Monotone Y ∧ Function.Injective a ∧
        (∀ t, Y t ∈ V t (k t)) ∧ (∀ t, k t = (B ∩ Y t).ncard) ∧
        (∃ b : ℤ, B ∩ Y b = ∅) ∧ (∀ t, k t ≤ k (t-1) + 1) ∧
        (∀ t, Y t \ Y (t-1) ⊆ E t (k t)) ∧
        ∀ t, a t ∈ Y t \ Y (t-1) ∧ a t ∉ B)
    (s : ℤ) (K L : ℕ) (big : 4*K ≤ L)
    (miss : ∀ X ∈ V s 0, (Set.Iic s \ X).Finite ∧ (Set.Iic s \ X).ncard ≤ K)
    (U : Set ℤ) (defU : ∀ x, x ∈ U ↔ x ≤ s ∨ ∃ r ≤ s, x ∈ E r 1)
    (thin : 4*(Set.Ioc s (s+L) ∩ U).ncard ≤ L) :
    L ≤ 2 * {t : ℤ | s < t ∧ t ≤ s+L ∧
      ∃ k ≤ L, (∃ T ∈ V t k, (T \ U).ncard = k ∧ ∃ X ∈ V s 0, X ⊆ T) ∧
        ∃ x ∈ E t k, ∃ r : ℤ, r + L ≤ x ∧ x ∈ E r 1}.ncard := by
  classical
  let B : Set ℤ := ⋃ t ∈ Set.Icc s (s+L), ⋃ k ∈ Set.Iic L,
     ⋃ T ∈ (V t k : Set (Set ℤ)), T \ U
  have past : Set.Iic s ⊆ U := fun x hx => (defU x).mpr (.inl hx)
  have bf : B.Finite := by
    apply (Set.finite_Icc _ _).biUnion
    intro t _
    apply (Set.finite_Iic L).biUnion
    intro k _
    apply (V t k).finite_toSet.biUnion
    intro T hT
    exact (finite t k T hT s).subset fun _ ha => ⟨ha.1,fun h => ha.2 (past h)⟩
  have out : ∀ x ∈ B, x ∉ U := by
    intro x hx
    simp only [B,Set.mem_iUnion,Set.mem_sdiff] at hx
    obtain ⟨t,_,k,_,T,_,_,hn⟩ := hx
    exact hn
  obtain ⟨Y,k,a,mono,inj,v,hk,⟨b,hb⟩,step,edges,used⟩ := recover B bf
  have empty : ∀ t : ℤ, t ≤ s → B ∩ Y t = ∅ := by
    have onward (m : ℕ) (lt : b+(m:ℤ) ≤ s) : B ∩ Y (b+m) = ∅ := by
      induction m with
      | zero => simpa using hb
      | succ m ih =>
        let t := b + (↑(m+1:ℕ) : ℤ)
        have eq : t - 1 = b + m := by dsimp [t]; omega
        have old : B ∩ Y (t-1) = ∅ := by rw [eq]; exact ih (by omega)
        have prev : k (t-1) = 0 := by rw [hk,old,Set.ncard_empty]
        have up : k t ≤ 1 := by simpa [prev] using step t
        change B ∩ Y t = ∅
        apply Set.eq_empty_of_forall_notMem
        intro x hx
        have notold : x ∉ Y (t-1) := by
          intro hx'
          have h : x ∈ B ∩ Y (t-1) := ⟨hx.1,hx'⟩
          rw [old] at h
          exact h
        have pos : 0 < k t := by
          rw [hk]
          exact (Set.ncard_pos (bf.inter_of_left _)).mpr ⟨x,hx⟩
        have edge := edges t (show x ∈ Y t \ Y (t-1) from ⟨hx.2,notold⟩)
        rw [show k t = 1 by omega] at edge
        exact out x hx.1 ((defU x).mpr (.inr ⟨t,lt,edge⟩))
    intro t ht
    by_cases early : t ≤ b
    · apply Set.eq_empty_of_forall_notMem
      intro x hx
      have hx' : x ∈ B ∩ Y b := ⟨hx.1,mono early hx.2⟩
      rw [hb] at hx'
      exact hx'
    have d : b + ((t-b).toNat : ℤ) = t := by omega
    simpa only [d] using onward (t-b).toNat (by omega)
  have start : k s = 0 := by rw [hk,empty s le_rfl,Set.ncard_empty]
  have atS : Y s ∈ V s 0 := by simpa only [start] using v s
  have bound (t : ℤ) (lo : s ≤ t) (hi : t ≤ s+L) : k t ≤ L := by
    have aux (m : ℕ) : k (s+m) ≤ m := by
      induction m with
      | zero => simp [start]
      | succ m ih =>
        have bnd := step (s+(↑(m+1:ℕ):ℤ))
        rw [show s+(↑(m+1:ℕ):ℤ)-1 = s+m by omega] at bnd
        exact bnd.trans (Nat.succ_le_succ ih)
    have le := aux (t-s).toNat
    rw [show s+((t-s).toNat:ℤ) = t by omega] at le
    omega
  have ident (t : ℤ) (lo : s ≤ t) (hi : t ≤ s+L) : Y t \ U = B ∩ Y t := by
    ext x
    constructor
    · intro hx
      refine ⟨?_,hx.1⟩
      simp only [B,Set.mem_iUnion]
      exact ⟨t,⟨lo,hi⟩,k t,bound t lo hi,Y t,v t,hx⟩
    intro hx
    exact ⟨hx.2,out x hx.1⟩
  have info (t : ℤ) (ht : t ∈ Ioc s (s+(L:ℤ))) : a t ∈ U ∧ a t ∉ Y s := by
    obtain ⟨lo,hi⟩ := mem_Ioc.mp ht
    obtain ⟨⟨ht',hprev⟩,hn⟩ := used t
    constructor
    · by_contra h
      have bad : a t ∈ Y t \ U := ⟨ht',h⟩
      rw [ident t lo.le hi] at bad
      exact hn bad.1
    exact fun h => hprev (mono (show s ≤ t-1 by omega) h)
  have late := balanced_chain_late_steps s K L big U (Y s) thin
    (miss _ atS).1 (miss _ atS).2 a inj info
  refine late.trans (Nat.mul_le_mul_left _ ?_)
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ ((Set.finite_Ioc s (s+L)).subset (fun t ht => ⟨ht.1,ht.2.1⟩))
  intro t ht
  obtain ⟨int,high⟩ := mem_filter.mp ht
  obtain ⟨lo,hi⟩ := mem_Ioc.mp int
  obtain ⟨r,hr,early⟩ := ((defU (a t)).mp (info t int).1).resolve_left (by omega)
  refine ⟨lo,hi,k t,bound t lo.le hi,⟨Y t,v t,?_,Y s,atS,mono lo.le⟩,
    a t,edges t (used t).1,r,by omega,early⟩
  rw [ident t lo.le hi,← hk]

open Finset in
theorem balanced_chain_target_spacing (U : ℤ → Set ℤ) (mono : Monotone U)
    (past : ∀ s, Set.Iic s ⊆ U s) (s r : ℤ) (sr : s < r) (K : ℕ)
    (thin : ∀ m : ℕ, K ≤ m → 4 * (Set.Ioc s (s+m) ∩ U s).ncard ≤ m)
    (T : Set ℤ) (finite : (T \ U s).Finite)
    (count : (T \ U s).ncard = (T \ U r).ncard)
    (miss : (Set.Iic r \ T).Finite) (few : (Set.Iic r \ T).ncard ≤ K) :
    r ≤ s + 2*(K:ℤ) := by
  have incl : T \ U r ⊆ T \ U s := by
    intro i hi
    exact ⟨hi.1, fun hu => hi.2 (mono sr.le hu)⟩
  have eq : T \ U r = T \ U s :=
    Set.eq_of_subset_of_ncard_le incl count.le finite
  have cover : Set.Ioc s r ⊆ (Set.Ioc s r ∩ U s) ∪ (Set.Iic r \ T) := by
    intro i hi
    have ir : i ∈ Set.Iic r := (Set.mem_Ioc.mp hi).2
    by_cases ht : i ∈ T
    · refine Or.inl ⟨hi, ?_⟩
      by_contra hu
      have h : i ∈ T \ U r := by
        rw [eq]
        exact ⟨ht, hu⟩
      exact h.2 (past r ir)
    · exact Or.inr ⟨ir, ht⟩
  have fin : (Set.Ioc s r).Finite := by
    rw [← Finset.coe_Ioc]
    exact (Finset.Ioc s r).finite_toSet
  have size : (Set.Ioc s r).ncard = (r-s).toNat := by
    rw [← Finset.coe_Ioc, Set.ncard_coe_finset, Int.card_Ioc]
  have bound : (Set.Ioc s r).ncard ≤
      (Set.Ioc s r ∩ U s).ncard + (Set.Iic r \ T).ncard :=
    (Set.ncard_le_ncard cover ((fin.inter_of_left _).union miss)).trans
      (Set.ncard_union_le _ _)
  by_cases big : K ≤ (r-s).toNat
  · have small := thin (r-s).toNat big
    rw [show s + ((r-s).toNat : ℤ) = r by omega] at small
    omega
  · omega

open scoped Classical in
open Finset in
set_option maxHeartbeats 3900000 in
theorem balanced_chain_escape_charge (V : ℤ → ℕ → Finset (Set ℤ)) (E : ℤ → ℕ → Set ℤ)
    (finite : ∀ t k, ∀ T ∈ V t k, ∀ b : ℤ, (T \ Set.Iic b).Finite)
    (recover : ∀ B : Set ℤ, B.Finite →
      ∃ (Y : ℤ → Set ℤ) (k : ℤ → ℕ) (a : ℤ → ℤ),
        Monotone Y ∧ Function.Injective a ∧
        (∀ t, Y t ∈ V t (k t)) ∧ (∀ t, k t = (B ∩ Y t).ncard) ∧
        (∃ b : ℤ, B ∩ Y b = ∅) ∧ (∀ t, k t ≤ k (t-1) + 1) ∧
        (∀ t, Y t \ Y (t-1) ⊆ E t (k t)) ∧
        ∀ t, a t ∈ Y t \ Y (t-1) ∧ a t ∉ B)
    (K L : ℕ) (big : 4*K ≤ L) (G : Finset ℤ) (window : G ⊆ Ioc 0 (L:ℤ))
    (miss : ∀ s ∈ G, ∀ X ∈ V s 0, (Set.Iic s \ X).Finite ∧ (Set.Iic s \ X).ncard ≤ K)
    (U : ℤ → Set ℤ) (defU : ∀ s x, x ∈ U s ↔ x ≤ s ∨ ∃ r ≤ s, x ∈ E r 1)
    (thin : ∀ s ∈ G, ∀ m : ℕ, K ≤ m → 4*(Set.Ioc s (s+m) ∩ U s).ncard ≤ m) :
    G.card * L ≤ 2*(2*K+1) *
      ∑ t ∈ Ioc 0 (2*(L:ℤ)), ∑ k ∈ range (L+1),
        if ∃ x ∈ E t k, ∃ r : ℤ, r + L ≤ x ∧ x ∈ E r 1 then (V t k).card else 0 := by
  classical
  let D := Ioc 0 (2*(L:ℤ))
  let P (t : ℤ) (k : ℕ) := ∃ x ∈ E t k, ∃ r : ℤ, r + L ≤ x ∧ x ∈ E r 1
  let H (k : ℕ) (T : Set ℤ) := G.filter (fun s => (T \ U s).ncard = k ∧ ∃ X ∈ V s 0, X ⊆ T)
  have mono : Monotone U := by
    intro s r h x hx
    rw [defU] at hx ⊢
    rcases hx with l|⟨u,hu,z⟩
    · exact .inl (l.trans h)
    exact .inr ⟨u,hu.trans h,z⟩
  have past (s) : Set.Iic s ⊆ U s := fun x hx => (defU s x).mpr (.inl hx)
  have bound (t) (k) (T : Set ℤ) (ht : T ∈ V t k) : (H k T).card ≤ 2*K+1 := by
    by_cases ne : (H k T).Nonempty
    · obtain ⟨s,hs,lo⟩ := exists_min_image _ id ne
      obtain ⟨gs,cs,_⟩ := mem_filter.mp hs
      have rangeH : H k T ⊆ Icc s (s+2*(K:ℤ)) := by
        intro r hr
        have sr : s ≤ r := lo r hr
        refine mem_Icc.mpr ⟨sr,?_⟩
        rcases sr.eq_or_lt with heq|lt
        · omega
        obtain ⟨gr,cr,X,hx,sub⟩ := mem_filter.mp hr
        have sub1 : Set.Iic r \ T ⊆ Set.Iic r \ X :=
          fun _ hi => ⟨hi.1,fun h => hi.2 (sub h)⟩
        obtain ⟨mf,mc⟩ := miss r gr X hx
        have tf : (T \ U s).Finite := (finite t k T ht s).subset fun _ hi =>
          ⟨hi.1,fun h => hi.2 (past s h)⟩
        exact balanced_chain_target_spacing U mono past s r lt K (thin s gs) T tf
          (cs.trans cr.symm) (mf.subset sub1) ((Set.ncard_le_ncard sub1 mf).trans mc)
      have := card_le_card rangeH
      rw [Int.card_Icc] at this
      omega
    simp [not_nonempty_iff_eq_empty.mp ne]
  let A (t : ℤ) (k : ℕ) :=
    if P t k then (V t k).biUnion (H k) else ∅
  let B (t : ℤ) := (range (L+1)).biUnion (A t)
  have upper (t : ℤ) : (B t).card ≤ (2*K+1) * ∑ k ∈ range (L+1),
      if P t k then (V t k).card else 0 := by
    unfold B
    rw [mul_sum]
    refine card_biUnion_le.trans (sum_le_sum ?_)
    intro k _
    by_cases h : P t k
    · simp only [A,if_pos h]
      refine card_biUnion_le.trans ?_
      simpa only [sum_const,smul_eq_mul,mul_comm] using
        sum_le_sum (s := V t k) (f := fun T => (H k T).card) (g := fun _ => 2*K+1)
          (bound t k)
    simp [A,h]
  have lower (s : ℤ) (hs : s ∈ G) : L ≤ 2 * (D.filter (fun t => s ∈ B t)).card := by
    have raw := balanced_chain_escape_window V E finite recover s K L big (miss s hs)
      (U s) (defU s) (thin s hs L (by omega))
    refine raw.trans (Nat.mul_le_mul_left _ ?_)
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (finite_toSet _)
    intro t ht
    obtain ⟨l,r,k,hk,⟨T,ht,card,hx⟩,p⟩ := ht
    have room := mem_Ioc.mp (window hs)
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,
      mem_biUnion.mpr ⟨k,mem_range.mpr (by omega),?_⟩⟩
    rw [show A t k = (V t k).biUnion (H k) from if_pos p]
    exact mem_biUnion.mpr ⟨T,ht,mem_filter.mpr ⟨hs,card,hx⟩⟩
  calc
    _ = ∑ _s ∈ G, L := by simp
    _ ≤ ∑ s ∈ G, 2 * (D.filter (fun t => s ∈ B t)).card := sum_le_sum lower
    _ = 2 * ∑ t ∈ D, (G.filter (fun s => s ∈ B t)).card := by
      rw [← mul_sum]
      congr 1
      have eq : (∑ s ∈ G, ∑ t ∈ D, if s ∈ B t then (1:ℕ) else 0) =
          ∑ t ∈ D, ∑ s ∈ G, if s ∈ B t then (1:ℕ) else 0 := sum_comm
      simpa only [sum_boole,Nat.cast_id] using eq
    _ ≤ 2 * ∑ t ∈ D, (2*K+1) * ∑ k ∈ range (L+1),
        if P t k then (V t k).card else 0 := by
      apply Nat.mul_le_mul_left
      refine sum_le_sum ?_
      intro t _
      apply le_trans _ (upper t)
      exact card_le_card fun s h => (mem_filter.mp h).2
    _ = _ := by rw [← mul_sum,← mul_assoc]

open MeasureTheory Filter Topology in
open scoped ENNReal in
set_option maxHeartbeats 2500000 in
theorem balanced_chain_rare_transport {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (σ : ℤ → Ω → Ω) (inv : ∀ x, MeasurePreserving (σ x) μ μ)
    (I : ℕ → Ω → Finset ℤ) (N : ℕ → Ω → ℕ)
    (meas : ∀ k u, MeasurableSet {w | u ∈ I k w})
    (ui : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ k (B : Set Ω), MeasurableSet B → μ B ≤ δ →
        (∫⁻ w in B, ((I k w).card : ℝ≥0∞) ∂μ) ≤ ε)
    (un : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ k (B : Set Ω), MeasurableSet B → μ B ≤ δ →
        (∫⁻ w in B, (N k w : ℝ≥0∞) ∂μ) ≤ ε) :
    let R := fun L : ℕ => {w | ∃ r ∈ I 1 w, r + (L:ℤ) ≤ 0}
    let B := fun (L k : ℕ) => ⋃ u : ℤ, σ (-u) ⁻¹' ({w | u ∈ I k w} ∩ R L)
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ k,
      (∫⁻ w in B L k, (N k w : ℝ≥0∞) ∂μ) ≤ ε := by
  classical
  intro R B ε he
  have mr (L : ℕ) : MeasurableSet (R L) := by
    have eq : R L = ⋃ r : ℤ, ⋃ _ : r + (L:ℤ) ≤ 0, {w | r ∈ I 1 w} := by
      ext w
      simp only [R,Set.mem_ofPred_eq,Set.mem_iUnion]
      exact exists_congr fun _ => ⟨fun h => ⟨h.2,h.1⟩,fun ⟨a,b⟩ => ⟨b,a⟩⟩
    rw [eq]
    exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ => meas 1 r
  have anti : Antitone R := by
    intro i j hij w hw
    obtain ⟨r,hr,le⟩ := hw
    exact ⟨r,hr,by omega⟩
  have empty : (⋂ L, R L) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro w hw
    obtain ⟨r,hr,_⟩ := Set.mem_iInter.mp hw 0
    let a := (I 1 w).min' ⟨r,hr⟩
    obtain ⟨u,hu,bad⟩ := Set.mem_iInter.mp hw ((-a).toNat+1)
    have lo : a ≤ u := Finset.min'_le _ _ hu
    omega
  have vanish := tendsto_measure_iInter_atTop (μ := μ)
    (fun L => (mr L).nullMeasurableSet) anti ⟨0,measure_ne_top _ _⟩
  rw [empty,measure_empty] at vanish
  obtain ⟨δ,dp,control⟩ := un ε he
  obtain ⟨η,ep,small⟩ := ui δ dp
  obtain ⟨L₀,late⟩ := eventually_atTop.1 (vanish.eventually (gt_mem_nhds ep))
  refine ⟨L₀,?_⟩
  intro L hl k
  let A := fun u : ℤ => {w | u ∈ I k w} ∩ R L
  have ma (u) : MeasurableSet (A u) := (meas k u).inter (mr L)
  have mb : MeasurableSet (B L k) := MeasurableSet.iUnion fun u =>
    (ma u).preimage (inv (-u)).measurable
  apply control k _ mb
  refine le_trans (measure_iUnion_le (μ := μ) (fun u : ℤ => σ (-u) ⁻¹' A u)) ?_
  have same (u : ℤ) : μ (σ (-u) ⁻¹' A u) = μ (A u) :=
    (inv (-u)).measure_preimage (ma u).nullMeasurableSet
  simp_rw [same]
  let f := fun (u : ℤ) => (A u).indicator (1 : Ω → ℝ≥0∞)
  have formula (w : Ω) : (∑' u, f u w) =
      (R L).indicator (fun z => ((I k z).card : ℝ≥0∞)) w := by
    rw [tsum_eq_sum (s := I k w) (fun u hu => by simp [f,A,hu])]
    by_cases hw : w ∈ R L
    · rw [Set.indicator_of_mem hw]
      calc
        _ = ∑ _u ∈ I k w, (1:ℝ≥0∞) := by
          refine Finset.sum_congr rfl ?_
          intro u hu
          exact Set.indicator_of_mem (show w ∈ A u from ⟨hu,hw⟩) _
        _ = _ := by simp
    simp [f,A,hw]
  have integrate (u : ℤ) : μ (A u) = ∫⁻ w, f u w ∂μ :=
    (lintegral_indicator_one (ma u)).symm
  simp_rw [integrate]
  rw [← lintegral_tsum (f := f)
    (fun u => (measurable_one.indicator (ma u)).aemeasurable)]
  simp_rw [formula]
  rw [lintegral_indicator (mr L)]
  exact small k _ (mr L) (le_of_lt (late L hl))

open MeasureTheory Finset in
open scoped ENNReal in
set_option maxHeartbeats 4200000 in
theorem balanced_chain_stationary_pressure {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (σ : ℤ → Ω → Ω) (inv : ∀ x, MeasurePreserving (σ x) μ μ)
    (add : ∀ x y ω, σ x (σ y ω) = σ (x+y) ω)
    (V : Ω → ℤ → ℕ → Finset (Set ℤ)) (E : Ω → ℤ → ℕ → Set ℤ)
    (I : ℕ → Ω → Finset ℤ) (N : ℕ → Ω → ℕ)
    (inc : ∀ ω t k x, x ∈ E ω t k ↔ t-x ∈ I k (σ x ω))
    (width : ∀ ω t k, (V ω t k).card = N k (σ t ω))
    (meas : ∀ k u, MeasurableSet {w | u ∈ I k w})
    (mn : ∀ k, Measurable (fun ω => (N k ω : ℝ≥0∞)))
    (ui : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ k (B : Set Ω), MeasurableSet B → μ B ≤ δ →
        (∫⁻ w in B, ((I k w).card : ℝ≥0∞) ∂μ) ≤ ε)
    (un : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ k (B : Set Ω), MeasurableSet B → μ B ≤ δ →
        (∫⁻ w in B, (N k w : ℝ≥0∞) ∂μ) ≤ ε)
    (finite : ∀ ω t k, ∀ T ∈ V ω t k, ∀ b : ℤ, (T \ Set.Iic b).Finite)
    (recover : ∀ ω, ∀ B : Set ℤ, B.Finite →
      ∃ (Y : ℤ → Set ℤ) (k : ℤ → ℕ) (a : ℤ → ℤ),
        Monotone Y ∧ Function.Injective a ∧
        (∀ t, Y t ∈ V ω t (k t)) ∧ (∀ t, k t = (B ∩ Y t).ncard) ∧
        (∃ b : ℤ, B ∩ Y b = ∅) ∧ (∀ t, k t ≤ k (t-1) + 1) ∧
        (∀ t, Y t \ Y (t-1) ⊆ E ω t (k t)) ∧
        ∀ t, a t ∈ Y t \ Y (t-1) ∧ a t ∉ B)
    (K : ℕ) (G : Set Ω) (mg : MeasurableSet G)
    (miss : ∀ ω s, σ s ω ∈ G → ∀ X ∈ V ω s 0,
      (Set.Iic s \ X).Finite ∧ (Set.Iic s \ X).ncard ≤ K)
    (U : Ω → ℤ → Set ℤ) (defU : ∀ ω s x, x ∈ U ω s ↔ x ≤ s ∨ ∃ r ≤ s, x ∈ E ω r 1)
    (thin : ∀ ω s, σ s ω ∈ G → ∀ m : ℕ, K ≤ m →
      4*(Set.Ioc s (s+m) ∩ U ω s).ncard ≤ m) :
    μ G = 0 := by
  classical
  by_contra hn
  obtain ⟨δ,dp,ds⟩ := exists_between (pos_iff_ne_zero.mpr hn)
  let D := 2*(2*K+1)
  have d0 : 0 < D := by dsimp [D]; omega
  let ε := δ / (4*D:ℕ)
  have dpos : ((4*D:ℕ):ℝ≥0∞) ≠ 0 := by positivity
  have dfin : ((4*D:ℕ):ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have ep : 0 < ε := ENNReal.div_pos dp.ne' dfin
  have low : ((4*D:ℕ):ℝ≥0∞)*ε < μ G := by
    unfold ε
    rwa [ENNReal.mul_div_cancel dpos dfin]
  obtain ⟨L₀,hL⟩ := balanced_chain_rare_transport μ σ inv I N meas ui un ε ep
  let L := L₀+4*K+1
  have lp : 0 < L := by unfold L; omega
  have big : 4*K ≤ L := by unfold L; omega
  let R := {w | ∃ r ∈ I 1 w, r+(L:ℤ) ≤ 0}
  let B := fun k => ⋃ u : ℤ, σ (-u) ⁻¹' ({w | u ∈ I k w} ∩ R)
  have mr : MeasurableSet R := by
    have eq : R = ⋃ r : ℤ, ⋃ _ : r + (L:ℤ) ≤ 0, {w | r ∈ I 1 w} := by
      ext w
      simp only [R,Set.mem_ofPred_eq,Set.mem_iUnion]
      exact exists_congr fun _ => ⟨fun h => ⟨h.2,h.1⟩,fun ⟨a,b⟩ => ⟨b,a⟩⟩
    rw [eq]
    exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ => meas 1 r
  have mb (k) : MeasurableSet (B k) := MeasurableSet.iUnion fun u =>
    ((meas k u).inter mr).preimage (inv (-u)).measurable
  let f (k : ℕ) := (B k).indicator (fun w => (N k w : ℝ≥0∞))
  have mf (k) : Measurable (f k) := (mn k).indicator (mb k)
  have cheap (t : ℤ) (k : ℕ) : (∫⁻ ω, f k (σ t ω) ∂μ) ≤ ε := by
    rw [(inv t).lintegral_comp (mf k)]
    unfold f
    rw [lintegral_indicator (mb k)]
    exact hL L (by unfold L; omega) k
  let A := Ioc 0 (L:ℤ)
  let T := Ioc 0 (2*(L:ℤ))
  let g (s : ℤ) := (σ s ⁻¹' G).indicator (1 : Ω → ℝ≥0∞)
  have mg' (s : ℤ) : Measurable (g s) := measurable_one.indicator (mg.preimage (inv s).measurable)
  have gc (s : ℤ) : (∫⁻ ω, g s ω ∂μ) = μ G := by
    unfold g
    rw [lintegral_indicator_one (mg.preimage (inv s).measurable),
      (inv s).measure_preimage mg.nullMeasurableSet]
  have point (ω : Ω) :
      (L:ℝ≥0∞) * (∑ s ∈ A, g s ω) ≤
      (D:ℝ≥0∞) * ∑ t ∈ T, ∑ k ∈ range (L+1), f k (σ t ω) := by
    let H := A.filter fun s => σ s ω ∈ G
    have glob := balanced_chain_escape_charge (V ω) (E ω) (finite ω) (recover ω) K L big H
      (filter_subset _ _) (fun s hs => miss ω s (mem_filter.mp hs).2)
      (U ω) (defU ω) (fun s hs => thin ω s (mem_filter.mp hs).2)
    have count : ∑ s ∈ A, g s ω = (H.card : ℝ≥0∞) := by
      simp only [g,Set.indicator,Set.mem_preimage,Pi.one_apply]
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [count,mul_comm (L:ℝ≥0∞)]
    rw [← Nat.cast_mul]
    refine le_trans (Nat.cast_le.mpr glob) ?_
    rw [Nat.cast_mul,Nat.cast_sum]
    apply mul_le_mul_right
    refine sum_le_sum ?_
    intro t _
    rw [Nat.cast_sum]
    refine sum_le_sum ?_
    intro k _
    split
    · rename_i h
      obtain ⟨x,he,r,early,hr⟩ := h
      have marked : σ t ω ∈ B k := by
        refine Set.mem_iUnion.mpr ⟨t-x,?_⟩
        rw [Set.mem_preimage,add,show -(t-x)+t = x by omega]
        exact ⟨(inc ω t k x).mp he,r-x,(inc ω r 1 x).mp hr,by omega⟩
      rw [width]
      exact le_of_eq (Set.indicator_of_mem marked (fun w => (N k w : ℝ≥0∞))).symm
    rw [Nat.cast_zero]
    exact bot_le
  have key := lintegral_mono (μ := μ) point
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top L),
      lintegral_const_mul' _ _ (ENNReal.natCast_ne_top D),
      lintegral_finsetSum A (fun s _ => mg' s)] at key
  have sizeA : A.card = L := by dsimp [A]; rw [Int.card_Ioc]; omega
  have sizeT : T.card = 2*L := by dsimp [T]; rw [Int.card_Ioc]; omega
  simp only [gc,sum_const,nsmul_eq_mul,sizeA] at key
  have lin : (∫⁻ ω, ∑ t ∈ T, ∑ k ∈ range (L+1), f k (σ t ω) ∂μ) ≤
      ((2*L:ℕ):ℝ≥0∞)*(((L+1:ℕ):ℝ≥0∞)*ε) := by
    rw [lintegral_finsetSum T (f := fun t ω => ∑ k ∈ range (L+1), f k (σ t ω)) (fun t _ =>
      Finset.measurable_fun_sum (range (L+1)) (f := fun k ω => f k (σ t ω)) (fun k _ => (mf k).comp (inv t).measurable))]
    calc
      _ ≤ ∑ _t ∈ T, ∑ _k ∈ range (L+1), ε := by
        refine sum_le_sum ?_
        intro t _
        rw [lintegral_finsetSum (range (L+1)) (f := fun k ω => f k (σ t ω)) (fun k _ => (mf k).comp (inv t).measurable)]
        exact sum_le_sum (fun k _ => cheap t k)
      _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul,sizeT]
  have size : ((L+1:ℕ):ℝ≥0∞) ≤ ((2*L:ℕ):ℝ≥0∞) := by exact_mod_cast (show L+1 ≤ 2*L by omega)
  have endbound : (L:ℝ≥0∞) * (L * μ G) ≤ L * (L * (((4*D:ℕ):ℝ≥0∞)*ε)) := by
    refine key.trans ?_
    refine le_trans (mul_le_mul_right lin (D:ℝ≥0∞)) ?_
    calc
      _ ≤ (D:ℝ≥0∞)*(((2*L:ℕ):ℝ≥0∞)*(((2*L:ℕ):ℝ≥0∞)*ε)) := by gcongr
      _ = _ := by push_cast; ring
  have lp' : (L:ℝ≥0∞) ≠ 0 := by positivity
  exact (not_lt_of_ge endbound) (ENNReal.mul_lt_mul_right lp' (ENNReal.natCast_ne_top L)
    (ENNReal.mul_lt_mul_right lp' (ENNReal.natCast_ne_top L) low))
