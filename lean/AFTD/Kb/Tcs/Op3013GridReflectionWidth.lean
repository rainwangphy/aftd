import AFTD.Prelude
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.LanguageWidth
import AFTD.Kb.Tcs.IsCompositeLanguage
import AFTD.Kb.Tcs.Op3013FiniteProgressModel
import AFTD.Kb.Tcs.Op3013ProgressCompositeObstructions
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.Op3013ProgressSafetyCover
import AFTD.Kb.Tcs.Op3013AlphabetSensitiveWidth
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013ReflectionDelayCover

/-!
# op_3013_grid_reflection_width

Topic: automata   Node: 22ed2f0e7a63

Provenance: original. Related work: OP-3013, arXiv:2612.05989 Theorem 4.1, Section 5 and Appendix D.1.2. Parameterized refinement combining the earlier subquadratic estimate with modular reflections.

For every finite type α and every language L over α which is finite as a set of words and composite, let N denote the index of L. For every positive natural number m the width of L is at most N times the sum of the natural number quotient of N by m, three, and 77 times m times the cube of the number of binary digits of N.
-/

namespace GateWidth
variable {α : Type}

lemma toTrigger {f : ℕ → α → ℕ} {t : α → ℕ} {n d e r D : ℕ} {w : List α}
    (h : Ready f t w n d e r D) (l : ℕ)
    (cut : D = 0 ∨ ∃ hw : n+D < w.length, r ≤ t w[n+D] ∧
      t w[n+D] ≤ d ∧ t w[n+D] - r = l) :
    Trigger f t (fun a => min d (t a-l)) w n d e r D := by
  have hl := h.len
  have hr := h.hr
  have hd := h.hd
  refine ⟨hd,h.hf,fun a => min_le_left _ _,hl,hr,h.eqn,h.pre,h.letters,?_,?_⟩
  · intro i hi hg
    have := h.tail i hi hg
    exact h.ht _ _ (by omega) (by omega)
  rcases cut with he|⟨hw,ht,hT,he⟩
  · exact Or.inl he
  · exact Or.inr ⟨hw,ht,by omega,Or.inl hT⟩

lemma rounded_grid (f : ℕ → α → ℕ) (t : α → ℕ) (n d m : ℕ) (hm : 0 < m) :
    ∃ S : Finset (Language α), S.card ≤ (d/m+2)*n ∧
      (∀ K ∈ S, admissible f n d K) ∧
      ∀ w : List α, ∀ e r D : ℕ, Ready f t w n d e r D →
        ∀ hw : n+D < w.length, (d ≤ t w[n+D] ∨ r+m ≤ t w[n+D]) → ∃ K ∈ S, w ∉ K := by
  classical
  let I := Finset.range (d/m+2) ×ˢ Finset.Ioc d n
  let S := I.image fun u => fixedFactor f t n d (min d (u.1*m)) u.2
  refine ⟨S.filter (admissible f n d),?_,fun K hk => (Finset.mem_filter.mp hk).2,?_⟩
  · refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_product,Finset.card_range,Nat.card_Ioc]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  · intro w e r D h hw big
    have hd := h.hd
    have hr := h.hr
    have ht := (h.letters _ hw).1
    obtain ⟨i,hi,hyr,hyT⟩ : ∃ i ≤ d/m+1, r ≤ min d (i*m) ∧ min d (i*m) ≤ t w[n+D] := by
      rcases big with a|a
      · have := Nat.mod_lt d hm
        have := Nat.mod_add_div' d m
        refine ⟨d/m+1,le_rfl,?_⟩
        rw [Nat.succ_mul]
        omega
      · obtain ⟨i,hi,hyr,hy⟩ := rounding r d m hr hm
        exact ⟨i,hi,hyr,by omega⟩
    have inn (j : ℕ) (hj : d < j) (hjn : j ≤ n) :
        fixedFactor f t n d (min d (i*m)) j ∈ S := by
      exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by dsimp; omega),Finset.mem_Ioc.mpr ⟨hj,hjn⟩⟩,rfl⟩
    obtain ⟨K,hk,ha,ne⟩ := fixed_hit h S (min d (i*m)) (n+D) n hyr (min_le_left _ _) hw
      (by omega) le_rfl le_rfl ⟨hyT,by omega⟩ inn
    exact ⟨K,Finset.mem_filter.mpr ⟨hk,ha⟩,ne⟩

lemma mix_residual (f : ℕ → α → ℕ) (n d m : ℕ) (hd : d < n) (hm : 0 < m)
    (hf : ∀ q a, q+1 ≤ f q a) (hskip : ∀ a, ∃ i < n, f i a ≠ i+1) :
    ∃ S : Finset (Language α), S.card ≤ (d/m+2)*n + m*(77*n*(Nat.log 2 n+1)^3) ∧
      (∀ K ∈ S, admissible f n d K) ∧
      ∀ w : List α, n < w.length →
        (∀ (i p : ℕ) (hp : p < w.length), i < n → i ≤ p →
          p+n ≤ w.length+i → f i w[p] = i+1) → ∃ K ∈ S, w ∉ K := by
  classical
  have ex (a : α) : ∃ t, 1 ≤ t ∧ t ≤ n ∧ f (t-1) a ≠ t ∧
      ∀ i, t ≤ i → i < n → f i a = i+1 := by
    let U := (Finset.range n).filter fun i => f i a ≠ i+1
    obtain ⟨i,hi,hs⟩ := hskip a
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
  obtain ⟨S,cS,hS,cut⟩ := rounded_grid f t n d m hm
  choose G cG hG hitG using fun l : ℕ =>
    op_3013_reflection_delay_cover f t (fun a => min d (t a-l)) n d hd
  let I := Finset.range m
  have cc : (I.biUnion G).card ≤ m*(77*n*(Nat.log 2 n+1)^3) := by
    simpa only [I,Finset.card_range] using Finset.card_biUnion_le_card_mul I G _
      (fun i _ => cG i)
  refine ⟨S ∪ I.biUnion G,(Finset.card_union_le _ _).trans (Nat.add_le_add cS cc),?_,?_⟩
  · intro K hk
    rcases Finset.mem_union.mp hk with hh|hh
    · exact hS _ hh
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hh
    exact hG _ _ hi
  · intro w hl ok
    obtain ⟨e,r,D,h,H⟩ := prepare f t n d hd hf ht w hl ok
    have near (l : ℕ) (hlim : l < m) (hc : D = 0 ∨ ∃ hw : n+D < w.length,
        r ≤ t w[n+D] ∧ t w[n+D] ≤ d ∧ t w[n+D] - r = l) :
        ∃ K ∈ S ∪ I.biUnion G, w ∉ K := by
      obtain ⟨K,hk,hn⟩ := hitG l w e r D (toTrigger h l hc)
      exact ⟨K,Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨l,Finset.mem_range.mpr hlim,hk⟩),hn⟩
    rcases H with he|⟨hw,hr⟩
    · exact near 0 hm (Or.inl he)
    by_cases hbig : d ≤ t w[n+D] ∨ r+m ≤ t w[n+D]
    · obtain ⟨K,hk,ho⟩ := cut w e r D h hw hbig
      exact ⟨K,Finset.mem_union_left _ hk,ho⟩
    exact near (t w[n+D] - r) (by omega) (Or.inr ⟨hw,hr,by omega,rfl⟩)

lemma mix_budget (n d m : ℕ) (hd : d ≤ n) :
    n+1 + ((d/m+2)*n + m*(77*n*(Nat.log 2 n+1)^3)) ≤
      (n+2)*((n+2)/m+3+77*m*(Nat.log 2 (n+2)+1)^3) := by
  have hq : d/m ≤ (n+2)/m := Nat.div_le_div_right (by omega)
  have hlog : Nat.log 2 n+1 ≤ Nat.log 2 (n+2)+1 :=
    Nat.succ_le_succ (Nat.log_mono_right (by omega))
  have hu := Nat.pow_le_pow_left hlog 3
  change _ ≤ (n+2)*((n+2)/m+3+77*m*(Nat.log 2 (n+2)+1)^3)
  calc
    _ ≤ n+2 + (((n+2)/m+2)*(n+2) + m*(77*(n+2)*(Nat.log 2 (n+2)+1)^3)) :=
      Nat.add_le_add (by omega) (Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) hu)))
    _ = _ := by ring

end GateWidth

theorem op_3013_grid_reflection_width {α : Type} [Finite α] (L : Language α)
    (fin : (L : Set (List α)).Finite) (comp : is_composite_language L)
    (m : ℕ) (hm : 0 < m) :
    language_width L ≤ myhill_nerode_index L * (myhill_nerode_index L/m + 3 +
      77*m*(Nat.log 2 (myhill_nerode_index L)+1)^3) := by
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
      ((Nat.add_le_add hcard ?_).trans (GateWidth.mix_budget n n m le_rfl))
    · exact fun K hk => ⟨(hG K hk).1,(hG K hk).2.1,fun w hw =>
        (hG K hk).2.2 w (hF _ ((hL w).mp hw))⟩
    · intro w hw hp
      obtain ⟨hl,ho⟩ := hbad w (mt (hL w).mpr hw) hp
      exact hr w hl fun p h hpn => ho p p h hpn le_rfl (by omega)
    · rw [Nat.add_mul, Nat.two_mul]
      omega
  · push Not at safe
    obtain ⟨d,hd,hr⟩ := safe
    obtain ⟨G,hg,hG,hout⟩ := GateWidth.mix_residual f n d m hd hm hf hs
    refine (GateWidth.union_width L n hi B G hne hb ?_ ?_).trans
      ((Nat.add_le_add hcard hg).trans (GateWidth.mix_budget n d m hd.le))
    · intro K hk
      refine ⟨(hG K hk).1,(hG K hk).2.1,?_⟩
      intro w hw
      have hw' := (hL w).mp hw
      exact (hG K hk).2.2 w (hF _ hw') (fun e => hr (e ▸ hw'))
    · intro w hw hp
      obtain ⟨hl,ho⟩ := hbad w (mt (hL w).mpr hw) hp
      exact hout w hl ho
