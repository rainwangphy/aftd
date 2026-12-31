import AFTD.Prelude
import AFTD.Kb.Tcs.CarouselForcingClosedReduction
import AFTD.Kb.Tcs.CarouselClosedShadowBound
import AFTD.Kb.Tcs.CarouselCleanLowerCount
import AFTD.Kb.Tcs.CanonicalCarouselFourDensityTendsto
import AFTD.Kb.Tcs.CarouselStandardCount
import AFTD.Kb.Tcs.CarouselPoolLine
import AFTD.Kb.Tcs.CarouselExchangeFaultsBound
import AFTD.Kb.Tcs.CarouselClosedPoolClean
import AFTD.Kb.Tcs.CarouselExchangeErrorSum
import AFTD.Kb.Tcs.DigraphIsTournament
import AFTD.Kb.Tcs.DigraphInducedCopyCount
import AFTD.Kb.Tcs.CarouselPoolStandard
import AFTD.Kb.Tcs.CarouselCanonicalOddCount
import AFTD.Kb.Tcs.CarouselCanonicalEvenStep
import AFTD.Kb.Tcs.CarouselShadowRatio
import AFTD.Kb.Tcs.CarouselSupportEquality
import AFTD.Kb.Tcs.CanonicalCarouselTournament

/-!
# canonical_carousel_density_forcing

Topic: combinatorics   Node: 2bd8429f1118

Provenance: helper lemma. step towards odd_carousel_limit_forcing

For any natural k > 2 and ε > 0, there exist δ > 0 and N such that every tournament T on Fin n (n ≥ N) with (2k+1)-carousel density at least 4^{-k} - δ has 4-vertex carousel density within ε of the canonical host's 4-vertex carousel density.
-/

namespace CrSeries
open Cr CrScale Finset Filter
open scoped Topology

def spaced (j u d : ℕ) := 2 * ((u / 2 - (j+1)*(2*d+3)).choose j)

structure Profile (T : Host) (m K : ℕ) (J : ℝ) where
  u : ℕ
  w : ℕ
  d : ℕ
  un : u ≤ T.n
  wu : w ≤ u
  uw : u ≤ w + d
  size : (T.n:ℝ)^2 ≤ (u:ℝ)^2 * J
  score : (K:ℝ) * (d:ℝ)^2 ≤ (T.n:ℝ)^2 * (m:ℝ)^2 * J
  ratio : (m-2)*(1+4*(2*d)) < w →
    (T.n:ℝ)^2 * spaced (m-2) w (2*d) ≤ (B m u : ℝ) * J
  four : (w - 3) * spaced 3 w (2*d) ≤ 2 * T.C 4

theorem profile_exists (T : Host) (m K : ℕ) (h : Cr.Closed T.S m)
    (pos : 0 < T.C m) (pn : 0 < T.n) (J : ℝ) (j0 : 0 ≤ J)
    (cap : (T.n:ℝ)^3 * B (m-2) T.n + K * (T.load m:ℝ) ≤
      (T.C m:ℝ) * T.n * J) : Nonempty (Profile T m K J) := by
  have hb := h.big
  have ho := h.odd
  have de : (deck T.S m).card = T.C m := congrArg card h.pure.deck_eq
  obtain ⟨U,hu,c,s⟩ := h.pick_score K (de.symm ▸ pos)
  obtain ⟨X,hx⟩ := piece_rep hu
  have cl := h.clean hx
  obtain ⟨W,D,sub,uw,d2,hd⟩ := trim T.hs U
  have cw := cl.sub sub
  let A := (part T.S m U).card
  let Y := (shadow T.S m U).card
  have ca : (0:ℝ) < A := Nat.cast_pos.mpr (card_pos.mpr ⟨X,mem_part.mpr hx⟩)
  have cp : (0:ℝ) < T.C m := Nat.cast_pos.mpr pos
  have np : (0:ℝ) < T.n := Nat.cast_pos.mpr pn
  rw [de] at c s
  have c' : (T.C m:ℝ) * ((T.n:ℝ)^3 * Y) ≤
      (A:ℝ) * ((T.n:ℝ)^3 * B (m-2) T.n + K * (T.load m:ℝ)) := by
    unfold Host.load
    push_cast
    exact_mod_cast c
  have s' : (T.C m:ℝ) * K * (imbalance T.S U:ℝ) ≤
      (T.n:ℝ) * (m:ℝ)^2 * ((T.n:ℝ)^3 * B (m-2) T.n + K * (T.load m:ℝ)) := by
    unfold Host.load
    push_cast
    exact_mod_cast s
  have main : (T.n:ℝ)^2 * Y ≤ (A:ℝ) * J := by
    apply le_of_mul_le_mul_left _ (mul_pos cp np)
    linarith only [c',mul_le_mul_of_nonneg_left cap ca.le]
  have ac : (A:ℝ) ≤ (U.card:ℝ)^2 * Y := by exact_mod_cast h.coarse U
  have py : (0:ℝ) < Y := by
    by_contra! hy
    exact (ca.trans_le ac).not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hy)
  refine ⟨⟨U.card,W.card,D,card_le_univ _,card_le_card sub,uw,?_,?_,?_,?_⟩⟩
  · apply le_of_mul_le_mul_right _ py
    linarith only [main,mul_le_mul_of_nonneg_right ac j0]
  · have d' : (D:ℝ)^2 ≤ (imbalance T.S U:ℝ) := by exact_mod_cast d2
    apply le_of_mul_le_mul_left _ cp
    linarith only [s',mul_le_mul_of_nonneg_left cap (mul_nonneg np.le (sq_nonneg (m:ℝ))),
      mul_le_mul_of_nonneg_left d' (mul_nonneg cp.le (Nat.cast_nonneg K))]
  · intro large
    have r : Odd (m-2) := by rw [Nat.odd_iff] at ho ⊢;omega
    have lower : spaced (m-2) W.card (2*D) ≤ Y := by
      refine (CrSpaced.count T.hs cw _ hd (by omega : 1 ≤ m-2)).trans (card_le_card ?_)
      intro Z hz
      obtain ⟨B',bc,zb⟩ := Clean.extend_large T.hs cw _ hd r (by omega) large hz
      obtain ⟨_,zc,zt⟩ := mem_copies.mp hz
      obtain ⟨bw,sz,st⟩ := mem_copies.mp bc
      refine mem_filter.mpr ⟨mem_deck.mpr
        ⟨zc,zt.reg T.hs (zc.symm ▸ r) (by omega)⟩,B',?_,zb⟩
      rw [h.part_copies hu]
      exact mem_copies.mpr ⟨bw.trans sub,by omega,st⟩
    have a : A ≤ B m U.card := by
      unfold A
      rw [h.part_copies hu]
      exact copies_le T.hs m ho (by omega) _
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr lower) (sq_nonneg _)).trans
      (main.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr a) j0))
  · have sub4 : copies T.S 4 W ⊆ copies T.S 4 univ :=
      fun _ hy => mem_copies.mpr ⟨subset_univ _,(mem_copies.mp hy).2⟩
    refine (Nat.mul_le_mul_left _ (CrSpaced.count T.hs cw _ hd
      (by decide : 1 ≤ 3))).trans ?_
    rw [← Clean.four T.hs cw]
    exact Nat.mul_le_mul_left _ (card_le_card sub4)

end CrSeries

namespace CrSeries
open Cr CrScale CrSample Filter Finset
open scoped Topology
variable {k m : ℕ} {ε : ℝ}

theorem model.profiles (hk : 2 < k) (h : model k ε (fun T => Cr.Closed T.S (2*k+1)))
    (K N : ℕ) (J : ℝ) (hj : base (2*k+1-2) / base (2*k+1) < J) :
    ∃ T : Host, N < T.n ∧ T.den 4 ≤ 1/2 - ε ∧ Nonempty (Profile T (2*k+1) K J) := by
  obtain ⟨T,hn,hp,h4,hc⟩ := h.seq hk
  let m := 2*k+1
  have hb : 5 ≤ m := by unfold m;omega
  have h0 := base_pos m
  have h1 := base_pos (m-2)
  have j0 := (div_pos h1 h0).trans hj
  have l := (bin_self (m-2) hn).add ((norm_load hk hn (fun i => (hp i).pure) hc).const_mul (K:ℝ))
  rw [mul_zero,add_zero] at l
  have r := (norm_copies hn hc).mul_const J
  have lt := l.eventually_lt r (by rw [mul_comm];exact (div_lt_iff₀ h0).mp hj)
  obtain ⟨i,ci,ni,a⟩ := (((norm_copies hn hc).eventually (lt_mem_nhds h0)).and
    ((hn.eventually (eventually_gt_atTop N)).and lt)).exists
  have n : 0 < (T i).n := Nat.zero_lt_of_lt ni
  have q : (0:ℝ) < (T i).n := Nat.cast_pos.mpr n
  have c : 0 < (T i).C m := Nat.cast_pos.mp (pos_of_mul_pos_left
    (show (0:ℝ) < ((T i).C m:ℝ) * (((T i).n:ℝ)^m)⁻¹ by rw [← div_eq_mul_inv]; exact ci)
    (by positivity))
  refine ⟨T i,ni,h4 i,profile_exists _ m K (hp i) c n J j0.le ?_⟩
  let x := ((T i).n:ℝ)
  change (B (m-2) (T i).n : ℝ) / x^(m-2) + (K:ℝ) * (((T i).load m:ℝ) / x^(m+1)) <
    ((T i).C m:ℝ) / x^m * J at a
  have e : x^m = x^(m-2)*x^2 := by rw [← pow_add,Nat.sub_add_cancel (by omega : 2 ≤ m)]
  have xp : 0 < x := q
  rw [pow_succ,e] at a
  field_simp at a
  change x^3 * _ + _ ≤ _ * x * _
  linarith only [a]

theorem top_of_ratio {n u : ℕ → ℕ} {b : ℝ}
    (hn : Tendsto n atTop atTop)
    (hub : Tendsto (fun i => (u i : ℝ) / n i) atTop (𝓝 b)) (hb : 0 < b) :
    Tendsto u atTop atTop := by
  refine (tendsto_natCast_atTop_iff (R := ℝ)).mp ?_
  have a := hub.pos_mul_atTop hb (tendsto_natCast_atTop_atTop.comp hn)
  refine a.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  exact div_mul_cancel₀ _ (by exact_mod_cast hi.ne' : (n i:ℝ) ≠ 0)

theorem contradiction {T : ℕ → Host} {K : ℕ → ℕ} {J : ℕ → ℝ}
    (hm : 5 ≤ m) (he : 0 < ε) (hn : Tendsto (fun i => (T i).n) atTop atTop)
    (pn : ∀ i, 0 < (T i).n) (hk : Tendsto K atTop atTop)
    (hj : Tendsto J atTop (𝓝 (base (m-2) / base m)))
    (h4 : ∀ i, (T i).den 4 ≤ 1/2 - ε)
    (p : ∀ i, Profile (T i) m (K i) (J i))
    {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hub : Tendsto (fun i => ((p i).u : ℝ) / (T i).n) atTop (𝓝 b)) : False := by
  let n (i : ℕ) := (T i).n
  let u (i : ℕ) := (p i).u
  let w (i : ℕ) := (p i).w
  let d (i : ℕ) := (p i).d
  have np (i) : (0:ℝ) < n i := Nat.cast_pos.mpr (pn i)
  have hb' : 0 < b := by
    have t : 1 ≤ b^2 * (base (m-2) / base m) := by
      apply ge_of_tendsto ((hub.pow 2).mul hj)
      refine Eventually.of_forall fun i => ?_
      change 1 ≤ ((u i : ℝ) / n i)^2 * J i
      rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (pow_pos (np i) 2),one_mul]
      exact (p i).size
    by_contra! h
    rw [le_antisymm h hb.1,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] at t
    norm_num at t
  have hu : Tendsto u atTop atTop := top_of_ratio hn hub hb'
  have hd : Tendsto (fun i => (d i : ℝ) / n i) atTop (𝓝 0) := by
    have z := (hj.const_mul ((m:ℝ)^2)).div_atTop
      (show Tendsto (fun i => (K i : ℝ)) atTop atTop from tendsto_natCast_atTop_atTop.comp hk)
    refine Metric.tendsto_nhds.mpr fun e ep => ?_
    filter_upwards [z.eventually (gt_mem_nhds (show (0:ℝ) < e^2 by positivity)),
      hk.eventually (eventually_gt_atTop 0)] with i l kpos
    have kp : (0:ℝ) < K i := Nat.cast_pos.mpr kpos
    rw [Real.dist_eq,sub_zero]
    apply (sq_lt_sq₀ (abs_nonneg _) ep.le).mp
    rw [sq_abs,div_pow]
    refine lt_of_le_of_lt ?_ l
    rw [div_le_div_iff₀ (pow_pos (np i) 2) kp]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using (p i).score


  have hw : Tendsto (fun i => (w i:ℝ) / n i) atTop (𝓝 b) := by
    have a := hub.sub hd
    rw [sub_zero] at a
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le a hub ?_ ?_
    · intro i
      change (u i:ℝ) / n i - (d i:ℝ) / n i ≤ _
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr (by exact_mod_cast (p i).uw))
        (np i).le
    exact fun i => div_le_div_of_nonneg_right (Nat.cast_le.mpr (p i).wu) (np i).le
  have hw' := top_of_ratio hn hw hb'
  have hd2 : Tendsto (fun i => ((2*d i:ℕ):ℝ) / n i) atTop (𝓝 0) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc,mul_zero] using hd.const_mul 2
  have large : ∀ᶠ i in atTop, (m-2)*(1+4*(2*d i)) < w i := by
    have one : Tendsto (fun i => (1:ℝ) / n i) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
    have sm : Tendsto (fun i => (((m-2)*(1+4*(2*d i)):ℕ):ℝ) / n i) atTop (𝓝 0) := by
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,mul_div_assoc,
        add_div,mul_zero,add_zero] using
        (one.add (hd2.const_mul 4)).const_mul (((m-2:ℕ):ℝ))
    filter_upwards [sm.eventually_lt hw hb'] with i hi
    exact Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right (np i)).mp hi)
  have q : base (m-2) * b^(m-2) ≤ base m * b^m * (base (m-2) / base m) := by
    refine le_of_tendsto_of_tendsto (spaced_limit (m-2) hn hw' hw hb' hd2)
      ((bin_limit m hn hu hub).mul hj) ?_
    filter_upwards [large] with i big
    change (2:ℝ) * _ / (n i:ℝ)^(m-2) ≤ ((B m (u i):ℝ) / (n i:ℝ)^m) * J i
    have e : (n i:ℝ)^m = (n i:ℝ)^2 * (n i:ℝ)^(m-2) := by
      rw [← pow_add,Nat.add_sub_of_le (by omega : 2 ≤ m)]
    rw [e,div_mul_eq_mul_div,div_mul_eq_div_div,div_le_div_iff_of_pos_right
      (pow_pos (np i) _),le_div_iff₀ (pow_pos (np i) 2),mul_comm]
    simpa only [spaced,Nat.cast_mul,Nat.cast_ofNat] using (p i).ratio big
  have b1 : b = 1 := by
    have z := base_pos m
    have eq : base m * b^m * (base (m-2) / base m) = base (m-2) * b^m := by
      field_simp
    rw [eq] at q
    have v := le_of_mul_le_mul_left q (base_pos _)
    have e : b^m = b^(m-2)*b^2 := by rw [← pow_add,Nat.sub_add_cancel (by omega : 2 ≤ m)]
    rw [e] at v
    have v' : 1 ≤ b^2 := le_of_mul_le_mul_left (by simpa using v :
      b^(m-2)*1 ≤ b^(m-2)*b^2) (pow_pos hb' _)
    nlinarith [hb.1,hb.2]
  have sp := spaced_limit 3 hn hw' hw hb' hd2
  rw [b1,one_pow,mul_one] at sp
  have w3 : Tendsto (fun i => ((w i-3:ℕ):ℝ) / n i) atTop (𝓝 1) := by
    have z : Tendsto (fun i => (3:ℝ) / n i) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
    have l := hw.sub z
    rw [b1,sub_zero] at l
    refine l.congr' ?_
    filter_upwards [hw'.eventually (eventually_ge_atTop 3)] with i hi
    simp only [Nat.cast_sub hi,Nat.cast_ofNat,sub_div]
  have f : 1 * base 3 ≤ (2 * (1/2 - ε)) * (1 / ((4:ℕ).factorial:ℝ)) := by
    refine le_of_tendsto_of_tendsto (w3.mul sp) ((choose_self 4 hn).const_mul (2*(1/2-ε))) ?_
    filter_upwards [hn.eventually (eventually_ge_atTop 4)] with i ni
    have up := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos ni) :
      (0:ℝ) < (n i).choose 4)).mp (h4 i)
    change _ / (n i:ℝ) * (_ / (n i:ℝ)^3) ≤ _ * (_ / (n i:ℝ)^4)
    rw [div_mul_div_comm,← pow_succ',← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (pow_nonneg (np i).le _)
    have v : ((w i-3:ℕ):ℝ) * (spaced 3 (w i) (2*d i):ℝ) ≤ 2 * ((T i).C 4:ℝ) := by
      exact_mod_cast (p i).four
    simp only [spaced,Nat.cast_mul,Nat.cast_ofNat] at v
    exact v.trans (by linarith only [up])
  norm_num [base,Nat.factorial] at f
  linarith


theorem model.impossible (hk : 2 < k) (he : 0 < ε)
    (h : model k ε (fun T => Cr.Closed T.S (2*k+1))) : False := by
  let m := 2*k+1
  let J (i : ℕ) := base (m-2) / base m + ((i:ℝ)+1)⁻¹
  have ex (i : ℕ) := model.profiles hk h (i+1) i (J i)
    (lt_add_of_pos_right _ (by positivity))
  choose T hn h4 pp using ex
  let p (i : ℕ) := Classical.choice (pp i)
  have top : Tendsto (fun i => (T i).n) atTop atTop :=
    tendsto_atTop_mono (fun i => (hn i).le) tendsto_id
  have v (i) : ((p i).u : ℝ) / (T i).n ∈ Set.Icc (0:ℝ) 1 := by
    have pn : 0 < ((T i).n:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (hn i))
    exact ⟨by positivity,(div_le_one pn).mpr (Nat.cast_le.mpr (p i).un)⟩
  obtain ⟨b,hb,f,mono,lim⟩ := isCompact_Icc.tendsto_subseq v
  have tf := mono.tendsto_atTop
  have add : Tendsto (fun i : ℕ => i+1) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_succ i) tendsto_id
  have z : Tendsto (fun i : ℕ => ((i:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa using (show Tendsto (fun i : ℕ => ((i+1:ℕ):ℝ)⁻¹) atTop (𝓝 0) from
      (tendsto_natCast_atTop_atTop.comp add).inv_tendsto_atTop)
  have j : Tendsto J atTop (𝓝 (base (m-2) / base m)) := by
    simpa only [add_zero] using z.const_add (base (m-2) / base m)
  exact CrSeries.contradiction (T := T ∘ f) (m := m) (by unfold m;omega) he
    (top.comp tf) (fun i => Nat.zero_lt_of_lt (hn (f i))) (add.comp tf)
    (j.comp tf) (fun i => h4 (f i)) (fun i => p (f i)) hb lim

theorem force (k : ℕ) (hk : 2 < k) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ T : Host, N ≤ T.n →
      ((4:ℝ)^k)⁻¹ - δ ≤ T.den (2*k+1) → |T.den 4 - 1/2| < ε := by
  let e := min ε 1
  have ep : 0 < e := lt_min he one_pos
  have e1 : e ≤ 1 := min_le_right _ _
  have no : ¬ model k e (fun _ => True) := by
    intro h
    have p := model.pure hk ep e1 h
    have c := model.closed hk (by linarith : 0 < e/2) (by linarith) p
    exact model.impossible hk (by linarith : 0 < e/2/2) c
  unfold model at no
  push Not at no
  obtain ⟨δ,dp,N,l⟩ := no
  obtain ⟨M,hi⟩ := eventually_atTop.1 (canonical_carousel_four_density_tendsto.eventually
    (gt_mem_nhds (lt_add_of_pos_right _ he)))
  refine ⟨δ,dp,max N M,fun T hn ht => abs_lt.mpr ⟨?_,?_⟩⟩
  · have low := l T (le_trans (le_max_left _ _) hn) trivial ht
    linarith [show e ≤ ε from min_le_left _ _]
  have a := hi T.n (le_trans (le_max_right _ _) hn)
  have b := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr T.four_upper)
    (Nat.cast_nonneg (T.n.choose 4))
  exact sub_lt_iff_lt_add'.mpr (b.trans_lt a)

end CrSeries

/-- For any k > 2, near-maximal density of C_{2k+1} forces the 4-vertex carousel density to be close to that of the canonical carousel host C_n. -/
theorem canonical_carousel_density_forcing (k : ℕ) (hk : 2 < k) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ T : Digraph (Fin n), digraph_is_tournament T →
        ((4 : ℝ) ^ k)⁻¹ - δ ≤
          (digraph_induced_copy_count (canonical_carousel_tournament (2 * k + 1)) T : ℝ) /
            (n.choose (2 * k + 1) : ℝ) →
        |(digraph_induced_copy_count (canonical_carousel_tournament 4) T : ℝ) /
          (n.choose 4 : ℝ) -
          (digraph_induced_copy_count (canonical_carousel_tournament 4) (canonical_carousel_tournament n) : ℝ) /
            (n.choose 4 : ℝ)| < ε := by
  intro ε he
  obtain ⟨δ,dp,N,h⟩ := CrSeries.force k hk (ε/2) (half_pos he)
  obtain ⟨M,hi⟩ := Filter.eventually_atTop.1
    (Metric.tendsto_nhds.mp canonical_carousel_four_density_tendsto (ε/2) (half_pos he))
  refine ⟨δ,dp,max N M,?_⟩
  intro n hn T ht low
  let U : CrSeries.Host := ⟨Fin n,inferInstance,inferInstance,Cr.signT T,Cr.signT_skew ht⟩
  have c : U.n = n := Fintype.card_fin n
  have den (j : ℕ) : U.den j =
      (digraph_induced_copy_count (canonical_carousel_tournament j) T : ℝ) / (n.choose j:ℝ) := by
    rw [CrSeries.Host.den,c,carousel_standard_count ht]
  have a := h U (by rw [c];omega) (by rw [den];exact low)
  have b := hi n (by omega)
  rw [den] at a
  rw [Real.dist_eq] at b
  rw [abs_lt] at a b ⊢
  constructor <;> linarith
