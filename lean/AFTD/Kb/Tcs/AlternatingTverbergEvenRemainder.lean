import AFTD.Prelude
import AFTD.Kb.Tcs.OrderTypeHomogeneousSmoothing
import AFTD.Kb.Tcs.OrderTypeHomogeneousEvenCycle
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.Tcs.AlternatingTverbergHalfspaceWitness
import AFTD.Kb.Tcs.OrderTypeHomogeneousNoAlternation
import AFTD.Kb.Tcs.AlternatingTverbergRankStep
import AFTD.Kb.Tcs.AlternatingTverbergFailureOfInsertion
import AFTD.Kb.Tcs.AlternatingTverbergSimplexSite
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.Tcs.AlternatingTverbergTolerantMono
import AFTD.Kb.Tcs.AlternatingTverbergThresholdMem

/-!
# alternating_tverberg_even_remainder

Topic: combinatorics   Node: 0b7a76c18bd7

Provenance: original. Related work: OP-4489, arXiv:2612.40327, Question 1. Cyclic extension by a partial round and its implications for threshold remainders.

For positive even dimension d and r≥2, write the zero-tolerance alternating threshold minus one as qr+s with 0≤s<r. Then q≤s(d/2).
-/

set_option maxHeartbeats 3200000

private theorem alternating_tverberg_window_swings {d n m : ℕ}
    (P : Fin n → Prop) (u v : Fin m → Fin n) (Z : Finset (Fin m))
    (hu : ∀ b ∈ Z, ¬ P (u b)) (hv : ∀ b ∈ Z, P (v b))
    (hle : ∀ b, u b ≤ v b) (hsep : ∀ b c, b < c → v b < u c)
    (hvar : ¬ ∃ f : Fin (d+2) ↪o Fin n, ∀ j, P (f j) ↔ j.val % 2 = 1) :
    Z.card ≤ (d+1)/2 := by
  by_contra! hZ
  let q : Fin (d+2) → Fin Z.card := fun j => ⟨j.val / 2, by omega⟩
  let b (j : Fin (d+2)) := Z.orderEmbOfFin rfl (q j)
  have hmem (j : Fin (d+2)) : b j ∈ Z := Z.orderEmbOfFin_mem rfl (q j)
  let f (j : Fin (d+2)) := if j.val % 2 = 1 then v (b j) else u (b j)
  have hs : StrictMono f := by
    intro j k hjk
    have hvjk : j.val < k.val := hjk
    by_cases hq : j.val / 2 = k.val / 2
    · have hb : b j = b k := congrArg (Z.orderEmbOfFin rfl) (show q j = q k from Fin.ext hq)
      have hlt : u (b k) < v (b k) :=
        lt_of_le_of_ne (hle _) fun he => hu _ (hmem k) (he.symm ▸ hv _ (hmem k))
      simp only [f, if_neg (show j.val % 2 ≠ 1 by omega),
        if_pos (show k.val % 2 = 1 by omega), hb]
      exact hlt
    · have hbk : b j < b k :=
        (Z.orderEmbOfFin rfl).strictMono (show q j < q k from Fin.lt_def.mpr (by dsimp [q]; omega))
      have hleft : f j ≤ v (b j) := by unfold f; split <;> first | exact hle _ | exact le_rfl
      have hright : u (b k) ≤ f k := by unfold f; split <;> first | exact hle _ | exact le_rfl
      exact lt_of_le_of_lt hleft (lt_of_lt_of_le (hsep _ _ hbk) hright)
  apply hvar
  refine ⟨OrderEmbedding.ofStrictMono f hs, fun j => ?_⟩
  change P (f j) ↔ j.val % 2 = 1
  by_cases h : j.val % 2 = 1
  · simp only [f, if_pos h, h, iff_true]
    exact hv _ (hmem j)
  · simp only [f, if_neg h, h, iff_false]
    exact hu _ (hmem j)

private theorem alternating_tverberg_window_run {d n r s : ℕ} (hr : 2 ≤ r) (hs : s < r)
    (hn : s*r*((d+1)/2)+s < n)
    (P : Fin n → Fin r → Prop)
    (pass : ∀ (j : Fin n) (i : Fin r), j.val%r = i.val → P j i)
    (var : ∀ i : Fin r, ¬ ∃ f : Fin (d+2) ↪o Fin n, ∀ j, P (f j) i ↔ j.val%2 = 1) :
    ∃ j : Fin n, j.val+s < n ∧
       ∀ (a : ℕ), a ≤ s → ∀ i : Fin r, (j.val+a)%r = i.val → P j i := by
  classical
  by_contra! h
  let u (b : Fin (n-s)) : Fin n := ⟨b.val,by omega⟩
  have mark (b : Fin (n-s)) : ∃ x : Fin s × Fin r,
      (b.val+x.1.val+1)%r = x.2.val ∧ ¬ P (u b) x.2 := by
    obtain ⟨a,ha,i,hi,hp⟩ := h (u b) (by dsimp [u]; omega)
    change (b.val+a)%r = i.val at hi
    have ha' : 0 < a := by
      by_contra! hz
      apply hp
      exact pass (u b) i (by simpa [u,show a=0 by omega] using hi)
    exact ⟨(⟨a-1,by omega⟩,i),by simpa [show b.val+(a-1)+1=b.val+a by omega] using hi,hp⟩
  choose x hx hn' using mark
  let A (z : Fin s × Fin r) := Finset.univ.filter fun b => x b = z
  have count (z : Fin s × Fin r) : (A z).card ≤ (d+1)/2 := by
    let v (b : Fin (n-s)) : Fin n := ⟨b.val+z.1.val+1, by omega⟩
    have hz (b : Fin (n-s)) (hb : b ∈ A z) : (v b).val % r = z.2.val := by
      have := hx b
      rwa [(Finset.mem_filter.mp hb).2] at this
    have sep (b c : Fin (n-s)) (hb : b ∈ A z) (hc : c ∈ A z) (hlt : b < c) :
        v b < u c := by
      have hbc : (v b).val < (v c).val := by dsimp [v]; omega
      have div : r ∣ (v c).val - (v b).val :=
        (Nat.modEq_iff_dvd' hbc.le).mp ((hz b hb).trans (hz c hc).symm)
      have le := Nat.le_of_dvd (Nat.sub_pos_of_lt hbc) div
      change (v b).val < (u c).val
      dsimp [v,u] at *
      omega
    let f := (A z).orderEmbOfFin rfl
    have mem (b) : f b ∈ A z := (A z).orderEmbOfFin_mem rfl b
    have bound := alternating_tverberg_window_swings (fun j => P j z.2) (u ∘ f)
      (v ∘ f) Finset.univ (by
        intro b _
        have := hn' (f b)
        rwa [(Finset.mem_filter.mp (mem b)).2] at this)
      (fun b _ => pass _ _ (hz _ (mem b)))
      (fun b => Fin.le_def.mpr (by dsimp [u,v]; omega))
      (fun b c hbc => sep _ _ (mem b) (mem c) (f.strictMono hbc)) (var z.2)
    simpa using bound
  have H : n-s ≤ s*r*((d+1)/2) := by
    have e := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
      (f := x) (fun _ _ => Finset.mem_univ _)
    have z : (∑ b, (A b).card) ≤ ∑ _b : Fin s × Fin r, (d+1)/2 :=
      Finset.sum_le_sum fun b _ => count b
    change (Finset.univ : Finset (Fin (n-s))).card = ∑ b, (A b).card at e
    rw [← e] at z
    simpa using z
  omega


private theorem alternating_tverberg_packet_gain {d n r s : ℕ} (hr : 2 ≤ r)
    (heven : Even d) (hd : d+1 ≤ n) (hdv : r ∣ n)
    (p : Fin n → Fin d → ℝ) (hp : is_order_type_homogeneous d n p)
    (L : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (b : Fin r → ℝ)
    (he : ∀ x, ∃ i, L i x ≤ b i)
    (hg : ∀ (k : Fin n) (i : Fin r), k.val%r = i.val → b i < L i (p k))
    (j : Fin n)
    (hpass : ∀ (a : ℕ), a ≤ s → ∀ i : Fin r, (j.val+a)%r = i.val → b i < L i (p j)) :
    ¬ alternating_tverberg_tolerant d r 0 (n+s+1) := by
  classical
  haveI : NeZero r := ⟨by omega⟩
  let π (l : Fin (n+s+1)) : Fin n :=
    ⟨min l.val (max j.val (l.val-(s+1))),by omega⟩
  have hπ : Monotone π := by
    intro l k hl
    change (π l).val ≤ (π k).val
    dsimp [π]
    omega
  have hπ' : Function.Surjective π := by
    intro l
    by_cases hl : l.val ≤ j.val
    · refine ⟨⟨l.val,by omega⟩,Fin.ext ?_⟩
      dsimp [π]; omega
    · refine ⟨⟨l.val+s+1,by omega⟩,Fin.ext ?_⟩
      dsimp [π]; omega
  let H (i : Fin r) := {x : Fin d → ℝ | b i < L i x}
  let U (l : Fin (n+s+1)) := ⋂ i : Fin r, if p (π l) ∈ H i then H i else Set.univ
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
  obtain ⟨q,hq,hU⟩ := order_type_homogeneous_smoothing hd p hp π hπ hπ' U ho hu
  let k : Fin (n+s+1) := ⟨j.val+s+1,by omega⟩
  let g := finCycle k
  let c : Fin r := ⟨j.val%r,Nat.mod_lt _ (by omega)⟩
  intro ht
  obtain ⟨x,hx⟩ := ht _ (order_type_homogeneous_even_cycle heven q hq k) ∅ (by simp)
  obtain ⟨i,hi⟩ := he x
  have hc : Convex ℝ (H i) := convex_halfSpace_gt (L i).toLinearMap.isLinear (b i)
  apply not_lt.mpr hi
  refine convexHull_min ?_ hc (Set.mem_iInter.mp hx (i-c))
  rintro _ ⟨l,⟨hl,_⟩,rfl⟩
  have hcol : (l.val+j.val)%r = i.val := by
    rw [Nat.add_mod,hl]
    change ((i-c)+c).val = i.val
    rw [sub_add_cancel]
  have hv : (g l).val = (l.val + (j.val+s+1))%(n+s+1) := rfl
  have hm : p (π (g l)) ∈ H i := by
    by_cases h : l.val+j.val < n
    · rw [Nat.mod_eq_of_lt (by omega)] at hv
      apply hg
      rw [show (π (g l)).val = l.val+j.val by dsimp [π]; omega]
      exact hcol
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at hv
      have hmod : (l.val+j.val-n)%r = i.val := by
        calc
          _ = ((l.val+j.val-n)+n)%r := by
            rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hdv]
            simp only [Nat.add_zero,Nat.mod_mod]
          _ = i.val := by rw [Nat.sub_add_cancel (by omega)]; exact hcol
      by_cases hy : l.val ≤ n
      · apply hg
        rw [show (π (g l)).val = l.val+j.val-n by dsimp [π]; omega]
        exact hmod
      · rw [show π (g l) = j by apply Fin.ext; dsimp [π]; omega]
        exact hpass (l.val-n) (by omega) i (by
          rw [show j.val+(l.val-n) = l.val+j.val-n by omega]
          exact hmod)
  have mem := Set.mem_iInter.mp (hU (g l)) i
  rw [if_pos hm] at mem
  exact mem


private theorem alternating_tverberg_even_gain {d n r s : ℕ} (hr : 2 ≤ r)
    (heven : Even d) (hd : d+1 ≤ n) (hdv : r ∣ n) (hs : s < r)
    (hn : s*r*((d+1)/2)+s < n)
    (bad : ¬ alternating_tverberg_tolerant d r 0 n) :
    ¬ alternating_tverberg_tolerant d r 0 (n+s+1) := by
  obtain ⟨p,Y,L,b,hp,hY,he,hg⟩ := alternating_tverberg_halfspace_witness hr bad
  have pass (j : Fin n) (i : Fin r) (h : j.val%r=i.val) : b i < L i (p j) :=
    hg j i h (by simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hY)])
  obtain ⟨j,_,hpass⟩ := alternating_tverberg_window_run hr hs hn
    (fun k i => b i < L i (p k)) pass
    (fun i => order_type_homogeneous_no_alternation p hp (L i) (b i))
  exact alternating_tverberg_packet_gain hr heven hd hdv p hp L b he pass j hpass

/-- For positive even dimension d and r≥2, write the zero-tolerance alternating threshold minus one as qr+s with 0≤s<r. Then q≤s(d/2). -/
theorem alternating_tverberg_even_remainder {d r : ℕ} (heven : Even d) (hd : 1 ≤ d)
    (hr : 2 ≤ r) :
    let F := alternating_tverberg_number d r 0 - 1
    F/r ≤ (F%r)*(d/2) := by
  intro F
  have lower : ∀ k, k+1 < alternating_tverberg_number k r 0 := by
    intro k
    induction k with
    | zero =>
      have hbad := alternating_tverberg_failure_of_insertion hr
        (alternating_tverberg_simplex_site (d := 0) (n := 1) hr (by simp; omega)) 0
      simp only [Nat.mul_zero,Nat.add_zero] at hbad
      by_contra! h
      exact hbad (alternating_tverberg_tolerant_mono _ _ _ _ _ h (alternating_tverberg_threshold_mem hr _))
    | succ k ih =>
      have h := alternating_tverberg_rank_step hr k 0
      omega
  have hbase : d+1 < alternating_tverberg_number d r 0 := lower d
  have hp : 0 < r := by omega
  let s := F%r
  let q := F/r
  have hmod : s < r := Nat.mod_lt F hp
  have hsum : s+r*q = F := Nat.mod_add_div F r
  have hF : F+1 = alternating_tverberg_number d r 0 := by unfold F; omega
  by_contra! h
  change s * (d/2) < q at h
  have hard : d+1 ≤ r*q := by
    by_contra! hsmall
    have hsp : 1 ≤ s := by omega
    have hle := Nat.mul_le_mul_right (d/2) hsp
    have hle' := Nat.mul_le_mul_right q hr
    omega
  have hbad : ¬ alternating_tverberg_tolerant d r 0 (r*q) := by
    intro htol
    have hem : alternating_tverberg_number d r 0 ≤ r*q :=
      Nat.sInf_le (s := {n | alternating_tverberg_tolerant d r 0 n}) htol
    omega
  have hh : (d+1)/2 = d/2 := by obtain ⟨v,hv⟩ := heven; omega
  have size : s*r*((d+1)/2)+s < r*q := by
    have bar := Nat.mul_le_mul_left r (show s*(d/2)+1 ≤ q from h)
    rw [Nat.mul_succ, ← Nat.mul_assoc, Nat.mul_comm r s] at bar
    rw [hh]
    omega
  have hb := alternating_tverberg_even_gain hr heven hard (dvd_mul_right r q)
    hmod size hbad
  rw [show r*q+s+1 = alternating_tverberg_number d r 0 by omega] at hb
  exact hb (alternating_tverberg_threshold_mem hr 0)
