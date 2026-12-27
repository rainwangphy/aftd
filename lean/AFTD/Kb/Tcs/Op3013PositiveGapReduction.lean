import AFTD.Prelude
import AFTD.Kb.Tcs.IsCompositeLanguage
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.LanguageWidth
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.Op3013FiniteProgressModel
import AFTD.Kb.Tcs.Op3013ProgressCompositeObstructions
import AFTD.Kb.Tcs.Op3013ProgressSafetyCover
import AFTD.Kb.Tcs.Op3013AlphabetSensitiveWidth
import AFTD.Kb.Tcs.Op3013GridReflectionWidth
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013ReflectionDelayCover

/-!
# op_3013_positive_gap_reduction

Topic: automata   Node: 1873972b7616

Provenance: helper lemma. Conditional reduction for OP-3013. The premise is the proposed estimate in op_3013_positive_gap_layer at fixed alphabet and C.

Fix a finite alphabet and natural C. Assume the positive gap layer bound for this C on every advancing counter, last missed step assignment, state d below n and positive scale m over the alphabet. Specifically assume at most C n times the cubed digit count of n regular supersets of index at most n+1 of all words ending at or below n outside d can rule out the aligned words of the indicated layer with positive delay, terminal label T below d, and gap T−r at least m and below 2m. Then every finite composite language of index N over this alphabet has width at most (C+81) times N times the fourth power of its binary digit count.
-/

namespace GateWidth
variable {α : Type}

lemma gap_budget (n C : ℕ) :
    n+1 + (2*n + 77*n*(Nat.log 2 n+1)^3 +
      (Nat.log 2 n+1)*(C*n*(Nat.log 2 n+1)^3)) ≤
      (C+81)*(n+2)*(Nat.log 2 (n+2)+1)^4 := by
  let a := Nat.log 2 n+1
  let b := Nat.log 2 (n+2)+1
  have hp : 0 < b := Nat.succ_pos _
  have hm : a ≤ b := Nat.succ_le_succ (Nat.log_mono_right (by omega))
  have h1 : 1 ≤ b^4 := Nat.pow_pos hp
  have h4 : a^4 ≤ b^4 := Nat.pow_le_pow_left hm _
  have h3 : a^3 ≤ b^4 := (Nat.pow_le_pow_left hm 3).trans
    (Nat.pow_le_pow_right hp (by decide : 3 ≤ 4))
  change n+1+(2*n+77*n*a^3+a*(C*n*a^3)) ≤ (C+81)*(n+2)*b^4
  calc
    _ = 3*n+1 + 77*n*a^3 + C*n*a^4 := by ring
    _ ≤ 4*(n+2)*b^4 + 77*(n+2)*b^4 + C*(n+2)*b^4 := Nat.add_le_add
      (Nat.add_le_add (by simpa using Nat.mul_le_mul (by omega : 3*n+1 ≤ 4*(n+2)) h1)
        (Nat.mul_le_mul (by omega) h3))
      (Nat.mul_le_mul (Nat.mul_le_mul_left C (by omega)) h4)
    _ = _ := by ring

end GateWidth

theorem op_3013_positive_gap_reduction {α : Type} [Finite α] (C : ℕ)
    (layer : ∀ (f : ℕ → α → ℕ) (t : α → ℕ)
      (n d m : ℕ), d < n → 0 < m → (∀ q a, q+1 ≤ f q a) →
      (∀ a, 1 ≤ t a ∧ t a ≤ n ∧ f (t a-1) a ≠ t a ∧
        ∀ i, t a ≤ i → i < n → f i a = i+1) →
      ∃ S : Finset (Language α), S.card ≤ C*n*(Nat.log 2 n+1)^3 ∧
        (∀ K ∈ S, K.IsRegular ∧ myhill_nerode_index K ≤ n+1 ∧
          ∀ w : List α, w.foldl f 0 ≤ n → w.foldl f 0 ≠ d → w ∈ K) ∧
        ∀ w : List α, ∀ e r D : ℕ, GateWidth.Ready f t w n d e r D →
          0 < D → ∀ hw : n+D < w.length, t w[n+D] < d →
          r+m ≤ t w[n+D] → t w[n+D] < r+2*m → ∃ K ∈ S, w ∉ K)
    (L : Language α) (fin : (L : Set (List α)).Finite) (comp : is_composite_language L) :
    language_width L ≤ (C+81)*myhill_nerode_index L*(Nat.log 2 (myhill_nerode_index L)+1)^4 := by
  classical
  obtain ⟨n,f,F,hi,hf,hF,hn,hL⟩ := op_3013_finite_progress_model L fin comp
  obtain ⟨hs,hc⟩ := op_3013_progress_composite_obstructions L f F n hL hf hn hF hi comp
  rw [hi]
  obtain ⟨B,hne,hcard,hB,hbad⟩ := op_3013_progress_base_cover f n F hf hn hF
  have hb : ∀ K ∈ B, K.IsRegular ∧ myhill_nerode_index K ≤ n+1 ∧ ∀ w ∈ L, w ∈ K :=
    fun K hk => ⟨(hB K hk).1,(hB K hk).2.1,fun w hw => (hB K hk).2.2 w ((hL w).mp hw)⟩
  by_cases safe : ∀ i < n, i ∈ F
  · obtain ⟨i,hni,cut⟩ := hc safe
    obtain ⟨G,hg,hG,hr⟩ := op_3013_progress_safety_cover f n i hf hni cut
    refine (GateWidth.union_width L n hi B G hne hb ?_ ?_).trans
      ((Nat.add_le_add hcard ?_).trans (GateWidth.gap_budget n C))
    · exact fun K hk => ⟨(hG K hk).1,(hG K hk).2.1,fun w hw =>
        (hG K hk).2.2 w (hF _ ((hL w).mp hw))⟩
    · intro w hw hp
      obtain ⟨hl,ho⟩ := hbad w (mt (hL w).mpr hw) hp
      exact hr w hl fun p h hpn => ho p p h hpn le_rfl (by omega)
    · omega
  · push Not at safe
    obtain ⟨d,hd,hr⟩ := safe
    have ex (a : α) : ∃ t, 1 ≤ t ∧ t ≤ n ∧ f (t-1) a ≠ t ∧
        ∀ i, t ≤ i → i < n → f i a = i+1 := by
      let U := (Finset.range n).filter fun i => f i a ≠ i+1
      obtain ⟨i,hi,hs⟩ := hs a
      have hU : U.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hs⟩⟩
      let m := U.max' hU
      have hm : m ∈ U := Finset.max'_mem U hU
      obtain ⟨ht,hn⟩ := Finset.mem_filter.mp hm
      have := Finset.mem_range.mp ht
      refine ⟨m+1,by omega,by omega,by simpa using hn,?_⟩
      intro k hk hkn
      by_contra ne
      have : k ≤ m := Finset.le_max' U k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkn,ne⟩)
      omega
    choose t ht using ex
    obtain ⟨U,cU,hU,eU⟩ := GateWidth.rounded_grid f t n d (n+1) (Nat.succ_pos _)
    rw [Nat.div_eq_of_lt (by omega : d < n+1), Nat.zero_add] at cU
    obtain ⟨V,cV,hV,eV⟩ := op_3013_reflection_delay_cover f t (fun a => min d (t a-0)) n d hd
    choose G cG hG eG using fun b : ℕ => layer f t n d (2^b) hd (Nat.two_pow_pos b) hf ht
    let I := Finset.range (Nat.log 2 n+1)
    let S := U ∪ V ∪ I.biUnion G
    have cc : (I.biUnion G).card ≤ (Nat.log 2 n+1)*(C*n*(Nat.log 2 n+1)^3) := by
      simpa only [I,Finset.card_range] using Finset.card_biUnion_le_card_mul I G _
        (fun i _ => cG i)
    have cs := (Finset.card_union_le (U ∪ V) (I.biUnion G)).trans
      (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add cU cV)) cc)
    have good (K : Language α) (hk : K ∈ S) : GateWidth.admissible f n d K := by
      rcases Finset.mem_union.mp hk with hu|hi
      · exact (Finset.mem_union.mp hu).elim (hU _) (hV _)
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hi
      exact hG _ _ hi
    refine (GateWidth.union_width L n hi B S hne hb ?_ ?_).trans
      ((Nat.add_le_add hcard cs).trans (GateWidth.gap_budget n C))
    · intro K hk
      obtain ⟨reg,small,yes⟩ := good K hk
      refine ⟨reg,small,?_⟩
      intro w hw
      have hw' := (hL w).mp hw
      exact yes w (hF _ hw') (fun e => hr (e ▸ hw'))
    · intro w hw hp
      obtain ⟨hl,ho⟩ := hbad w (mt (hL w).mpr hw) hp
      obtain ⟨e,r,D,h,cut⟩ := GateWidth.prepare f t n d hd hf ht w hl ho
      have close (q : D = 0 ∨ ∃ hw : n+D < w.length, r ≤ t w[n+D] ∧
          t w[n+D] ≤ d ∧ t w[n+D] - r = 0) : ∃ K ∈ S, w ∉ K := by
        obtain ⟨K,hk,ho⟩ := eV w e r D (GateWidth.toTrigger h 0 q)
        exact ⟨K,Finset.mem_union_left _ (Finset.mem_union_right _ hk),ho⟩
      by_cases zero : D = 0
      · exact close (Or.inl zero)
      obtain ⟨htm,hrm⟩ := cut.resolve_left zero
      by_cases big : d ≤ t w[n+D]
      · obtain ⟨K,hk,ho⟩ := eU w e r D h htm (Or.inl big)
        exact ⟨K,Finset.mem_union_left _ (Finset.mem_union_left _ hk),ho⟩
      by_cases eq : r = t w[n+D]
      · exact close (Or.inr ⟨htm,hrm,by omega,by omega⟩)
      let b := Nat.log 2 (t w[n+D]-r)
      have hib : b ∈ I := Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.log_mono_right (by omega)))
      have lo : 2^b ≤ t w[n+D]-r := Nat.pow_log_le_self 2 (by omega)
      have up : t w[n+D]-r < 2*2^b := by
        rw [← pow_succ']
        exact Nat.lt_pow_succ_log_self Nat.one_lt_two _
      obtain ⟨K,hk,ho⟩ := eG b w e r D h (by omega) htm (by omega) (by omega) (by omega)
      exact ⟨K,Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,hib,hk⟩),ho⟩
