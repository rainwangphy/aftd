import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphModularChromaticIndex
import AFTD.Kb.Tcs.Mod3DenseIncidenceSubset
import AFTD.Kb.Tcs.Mod3StarExtension
import AFTD.Kb.Tcs.SimpleGraphIsOneModKEdgeColoring

/-!
# modular_chromatic_index_three_le_twenty_four

Topic: graphs   Node: 37e1df3d4cda

Provenance: helper lemma. Auxiliary lemma for the refutation of the universal statement of OP-4300. The graph-independent bounds in arXiv:2612.35798, Section 1 motivate the fixed modulus.

Every finite simple graph admits a 1 mod 3 edge coloring with at most 24 colors.
-/

namespace In2734
open Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

def inc (F : Finset G.edgeSet) (v : V) :=
  F.filter fun e => v ∈ e.val

@[simp] theorem mem_inc {F : Finset G.edgeSet} {v : V} {e : G.edgeSet} :
    e ∈ inc F v ↔ e ∈ F ∧ v ∈ e.val := mem_filter

theorem inc_star {T : Finset G.edgeSet} {v w : V} (h : ∀ e ∈ T, v ∈ e.val)
    (hne : w ≠ v) : (inc T w).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro a ha b hb
  obtain ⟨ha₁, ha₂⟩ := mem_inc.mp ha
  obtain ⟨hb₁, hb₂⟩ := mem_inc.mp hb
  exact Subtype.ext (Sym2.eq_of_ne_mem hne ha₂ (h _ ha₁) hb₂ (h _ hb₁))

theorem inc_union {P T : Finset G.edgeSet} (h : Disjoint P T) (v : V) :
    (inc (P ∪ T) v).card = (inc P v).card + (inc T v).card := by
  unfold inc
  rw [filter_union, card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))]

theorem light (F : Finset G.edgeSet) (S : Finset V) (hs : S.Nonempty)
    (hf : F.card ≤ 2 * S.card) : ∃ v ∈ S, (inc F v).card ≤ 4 := by
  have hsum : ∑ v ∈ S, (inc F v).card ≤ 2 * F.card := by
    calc
      _ = ∑ v ∈ S, ∑ e ∈ F, if v ∈ e.val then (1 : ℕ) else 0 := by simp [inc]
      _ = ∑ e ∈ F, ∑ v ∈ S, if v ∈ e.val then (1 : ℕ) else 0 := sum_comm
      _ ≤ ∑ _e ∈ F, (2 : ℕ) := by
        apply sum_le_sum
        intro e _
        rw [sum_boole, Nat.cast_id]
        have hsub : (S.filter fun v => v ∈ e.val) ⊆ e.val.toFinset :=
          fun v hv => Sym2.mem_toFinset.mpr (mem_filter.mp hv).2
        apply (card_le_card hsub).trans
        rw [Sym2.card_toFinset]
        split <;> decide
      _ = 2 * F.card := by simp [Nat.mul_comm]
  by_contra! h
  have hlt : ∑ _v ∈ S, (4 : ℕ) < ∑ v ∈ S, (inc F v).card :=
    sum_lt_sum_of_nonempty hs h
  simp only [sum_const, smul_eq_mul] at hlt
  omega

def valid (F : Finset G.edgeSet) :=
  ∀ v, (inc F v).card = 0 ∨ (inc F v).card % 3 = 1

def inside (F : Finset G.edgeSet) (S : Finset V) :=
  F.filter fun e => e.val.toFinset ⊆ S

@[simp] theorem mem_inside {F : Finset G.edgeSet} {S : Finset V} {e : G.edgeSet} :
    e ∈ inside F S ↔ e ∈ F ∧ ∀ w ∈ e.val, w ∈ S := by
  simp [inside, subset_iff]

set_option maxHeartbeats 800000 in
theorem residual [Fintype V] [DecidableRel G.Adj] :
    ∃ H : Finset G.edgeSet, valid H ∧
      ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (inc (inside (univ \ H) S) v).card ≤ 6 := by
  classical
  let L := (univ : Finset (Finset G.edgeSet)).filter valid
  have h0 : L.Nonempty := ⟨∅, by simp [L, valid, inc]⟩
  obtain ⟨H, hH, hmax⟩ := exists_max_image L card h0
  have hv : valid H := (mem_filter.mp hH).2
  let R := univ \ H
  have no : ∀ T ⊆ R, T.Nonempty → (∀ v,
      let n := (inc H v).card + (inc T v).card
      n = 0 ∨ n % 3 = 1) → False := by
    intro T hT ht ok
    have hd : Disjoint H T :=
      disjoint_left.mpr fun _ he h => (mem_sdiff.mp (hT h)).2 he
    have hvalid : valid (H ∪ T) := by
      intro v
      rw [inc_union hd]
      exact ok v
    have hm := hmax (H ∪ T) (mem_filter.mpr ⟨mem_univ _, hvalid⟩)
    rw [card_union_of_disjoint hd] at hm
    have := card_pos.mpr ht
    omega
  refine ⟨H, hv, ?_⟩
  intro S hs
  let C := S.filter fun v => (inc H v).card ≠ 0
  by_cases hc : C.Nonempty
  · let F := inside R C
    have hf : F.card ≤ 2 * C.card := by
      by_contra! hbig
      obtain ⟨T,hT,ht,hdiv⟩ := mod3_dense_incidence_subset (fun v (e : G.edgeSet) => v ∈ e.val) F C hbig
      refine no T (fun _ h => (mem_inside.mp (hT h)).1) ht ?_
      intro w
      dsimp only
      by_cases hw : w ∈ C
      · have h1 := (hv w).resolve_left (mem_filter.mp hw).2
        have h2 : (inc T w).card % 3 = 0 := hdiv w hw
        right
        omega
      · have h2 : inc T w = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro e he
          obtain ⟨he',hew⟩ := mem_inc.mp he
          exact hw ((mem_inside.mp (hT he')).2 w hew)
        simpa [h2] using hv w
    obtain ⟨v,hvC,hv4⟩ := light F C hc hf
    let A := inc (inside R S) v
    let B := A \ inc F v
    have hb : B.card ≤ 2 := by
      by_contra! hbig
      obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (show 3 ≤ B.card by omega)
      have hA : ∀ e ∈ T, e ∈ A := fun _ he => (mem_sdiff.mp (hT he)).1
      have hstar : ∀ e ∈ T, v ∈ e.val := fun _ he => (mem_inc.mp (hA _ he)).2
      refine no T (fun _ h => (mem_inside.mp (mem_inc.mp (hA _ h)).1).1)
        (card_pos.mp (by omega)) ?_
      intro w
      dsimp only
      by_cases hw : w = v
      · subst w
        have hinc : inc T v = T := filter_true_of_mem hstar
        rw [hinc, ht]
        have := (hv v).resolve_left (mem_filter.mp hvC).2
        omega
      · have hw1 := inc_star hstar hw
        by_cases hz : (inc T w).card = 0
        · simpa [hz] using hv w
        have hzH : (inc H w).card = 0 := by
          by_contra hpos
          obtain ⟨e,he⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
          obtain ⟨heT,hew⟩ := mem_inc.mp he
          obtain ⟨heR,heS⟩ := mem_inside.mp (mem_inc.mp (hA _ heT)).1
          have heC : w ∈ C := mem_filter.mpr ⟨heS w hew, hpos⟩
          apply (mem_sdiff.mp (hT heT)).2
          refine mem_inc.mpr ⟨mem_inside.mpr ⟨heR, ?_⟩, hstar _ heT⟩
          intro x hx
          rw [(Sym2.mem_and_mem_iff hw).mp ⟨hew, hstar e heT⟩, Sym2.mem_iff] at hx
          rcases hx with rfl | rfl
          · exact heC
          · exact hvC
        omega
    refine ⟨v, (mem_filter.mp hvC).1, ?_⟩
    change A.card ≤ 6
    have hsub : A ⊆ inc F v ∪ B := by
      intro e he
      by_cases he' : e ∈ inc F v
      · exact mem_union_left _ he'
      · exact mem_union_right _ (mem_sdiff.mpr ⟨he,he'⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
  · obtain ⟨v,hvs⟩ := hs
    refine ⟨v,hvs,?_⟩
    have hem : inside R S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨heR,heS⟩ := mem_inside.mp he
      refine no {e} (singleton_subset_iff.mpr heR) (singleton_nonempty e) ?_
      intro w
      dsimp only
      by_cases hw : w ∈ e.val
      · have hz : (inc H w).card = 0 := by
          by_contra hn
          exact hc ⟨w, mem_filter.mpr ⟨heS w hw, hn⟩⟩
        rw [hz]
        simp [inc,filter_singleton,hw]
      · simpa [inc,filter_singleton,hw] using hv w
    change (inc (inside R S) v).card ≤ 6
    simp [hem, inc]

def touch (R : Finset G.edgeSet) (S : Finset V) :=
  R.filter fun e => ∃ v ∈ S, v ∈ e.val

@[simp] theorem mem_touch {R : Finset G.edgeSet} {S : Finset V} {e : G.edgeSet} :
    e ∈ touch R S ↔ e ∈ R ∧ ∃ v ∈ S, v ∈ e.val := mem_filter

def atVertex (P : Finset G.edgeSet) (c : G.edgeSet → Fin 23) (v : V) :=
  ∀ i, let n := ((inc P v).filter fun e => c e = i).card
       n = 0 ∨ n % 3 = 1

theorem extend {P T : Finset G.edgeSet} {v : V} (c : G.edgeSet → Fin 23)
    (hd : Disjoint P T) (ht : ∀ e ∈ T, v ∈ e.val)
    (hdeg : (inc P v).card ≤ 6) (hi : Set.InjOn c ↑(inc P v))
    (hout : ∀ e ∈ T, ∀ w ∈ e.val, w ≠ v →
      (inc P w).card ≤ 5 ∧ Set.InjOn c ↑(inc P w)) :
    ∃ c' : G.edgeSet → Fin 23, atVertex (P ∪ T) c' v ∧
      (∀ w, (∀ e ∈ T, w ∉ e.val) → atVertex P c w → atVertex (P ∪ T) c' w) ∧
      (∀ w, w ≠ v → Set.InjOn c ↑(inc P w) → Set.InjOn c' ↑(inc (P ∪ T) w)) := by
  classical
  let ban := fun e : G.edgeSet =>
    if h : v ∈ e.val then (inc P (Sym2.Mem.other h)).image c else ∅
  have hb : ∀ e ∈ T, (ban e).card ≤ 5 := by
    intro e he
    have hh := ht _ he
    dsimp [ban]
    rw [dif_pos hh]
    exact card_image_le.trans (hout e he _ (Sym2.other_mem hh)
      (Sym2.other_ne (G.not_isDiag_of_mem_edgeSet e.property) hh)).1
  obtain ⟨g, hg, hg'⟩ := mod3_star_extension (inc P v) T c ban hb hdeg hi
  let c' := fun e => if e ∈ T then g e else c e
  have hc : ∀ e ∈ P, c' e = c e := by
    intro e he
    exact if_neg (disjoint_left.mp hd he)
  have hneq : ∀ w, w ≠ v → ∀ a ∈ inc P w, ∀ b ∈ inc T w, c' a ≠ c' b := by
    intro w hw a ha b hb'
    obtain ⟨haP, haw⟩ := mem_inc.mp ha
    obtain ⟨hbT, hbw⟩ := mem_inc.mp hb'
    have hh := ht b hbT
    have hw' : Sym2.Mem.other hh = w := by
      have he := Sym2.other_spec hh
      exact Sym2.congr_right.mp (he.trans ((Sym2.mem_and_mem_iff hw.symm).mp ⟨hh,hbw⟩))
    rw [hc _ haP, show c' b = g b from if_pos hbT]
    intro heq
    apply hg b hbT
    dsimp [ban]
    rw [dif_pos hh, hw']
    exact mem_image.mpr ⟨a,ha,heq⟩
  refine ⟨c', ?_, ?_, ?_⟩
  · intro i
    have hinc : inc T v = T := filter_true_of_mem ht
    have hP : (inc P v).filter (fun e => c' e = i) =
        (inc P v).filter (fun e => c e = i) :=
      filter_congr fun e he => by rw [hc _ (mem_inc.mp he).1]
    have hT : T.filter (fun e => c' e = i) = T.filter (fun e => g e = i) :=
      filter_congr fun e he => by simp [c',he]
    have hU : inc (P ∪ T) v = inc P v ∪ T := by
      exact (filter_union (fun e : G.edgeSet => v ∈ e.val) P T).trans (congrArg (inc P v ∪ ·) hinc)
    dsimp only
    have hd' : Disjoint ((inc P v).filter (fun e => c e = i)) (T.filter (fun e => g e = i)) :=
      hd.mono ((filter_subset _ _).trans (filter_subset _ _)) (filter_subset _ _)
    rw [hU, filter_union, hP, hT, card_union_of_disjoint hd']
    exact hg' i
  · intro w hw hwc i
    have hU : inc (P ∪ T) w = inc P w := by
      ext e
      simp only [mem_inc, mem_union]
      exact ⟨fun ⟨h,h'⟩ => ⟨h.resolve_right (fun hT => hw e hT h'), h'⟩,
        fun h => ⟨.inl h.1,h.2⟩⟩
    have hP : (inc P w).filter (fun e => c' e = i) =
        (inc P w).filter (fun e => c e = i) :=
      filter_congr fun e he => by rw [hc _ (mem_inc.mp he).1]
    dsimp only
    rw [hU,hP]
    exact hwc i
  · intro w hw hiw a ha b hb' heq
    have hU : inc (P ∪ T) w = inc P w ∪ inc T w := filter_union _ _ _
    change a ∈ inc (P ∪ T) w at ha
    change b ∈ inc (P ∪ T) w at hb'
    rw [hU,mem_union] at ha hb'
    rcases ha with ha | ha <;> rcases hb' with hb' | hb'
    · rw [hc _ (mem_inc.mp ha).1, hc _ (mem_inc.mp hb').1] at heq
      exact hiw ha hb' heq
    · exact False.elim (hneq w hw a ha b hb' heq)
    · exact False.elim (hneq w hw b hb' a ha heq.symm)
    · exact card_le_one.mp (inc_star ht hw) _ ha _ hb'

set_option maxHeartbeats 800000 in
theorem sweep (R : Finset G.edgeSet)
    (hr : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (inc (inside R S) v).card ≤ 6)
    (S : Finset V) (ho : ∀ w ∉ S, (inc (touch R S) w).card ≤ 6) :
    ∃ c : G.edgeSet → Fin 23, (∀ w ∈ S, atVertex (touch R S) c w) ∧
      (∀ w ∉ S, Set.InjOn c ↑(inc (touch R S) w)) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S = ∅
    · subst S
      exact ⟨fun _ => 0, by simp, by simp [touch, inc]⟩
    obtain ⟨v,hv,h6⟩ := hr S (nonempty_iff_ne_empty.mpr hs)
    let U := S.erase v
    let P := touch R U
    let Q := touch R S
    let T := Q \ P
    have hpq : P ⊆ Q := by
      intro e he
      obtain ⟨heR,w,hw,hew⟩ := mem_touch.mp he
      exact mem_touch.mpr ⟨heR,w,(mem_erase.mp hw).2,hew⟩
    have hd : Disjoint P T := sdiff_disjoint.symm
    have hq : Q = P ∪ T := (union_sdiff_of_subset hpq).symm
    have hT : ∀ e ∈ T, v ∈ e.val := by
      intro e he
      obtain ⟨heQ,heP⟩ := mem_sdiff.mp he
      obtain ⟨heR,w,hw,hew⟩ := mem_touch.mp heQ
      by_cases h : w = v
      · exact h ▸ hew
      · exact False.elim (heP (mem_touch.mpr ⟨heR,w,mem_erase.mpr ⟨h,hw⟩,hew⟩))
    have houtside : ∀ e ∈ T, ∀ w ∈ e.val, w ≠ v → w ∉ S := by
      intro e he w hew hw hwS
      obtain ⟨heQ,heP⟩ := mem_sdiff.mp he
      exact heP (mem_touch.mpr ⟨(mem_touch.mp heQ).1,w,mem_erase.mpr ⟨hw,hwS⟩,hew⟩)
    have hp6 : (inc P v).card ≤ 6 := by
      apply le_trans _ h6
      apply card_le_card
      intro e he
      obtain ⟨heP,hev⟩ := mem_inc.mp he
      obtain ⟨heR,w,hw,hew⟩ := mem_touch.mp heP
      obtain ⟨hne,hws⟩ := mem_erase.mp hw
      refine mem_inc.mpr ⟨mem_inside.mpr ⟨heR,?_⟩,hev⟩
      intro u hu
      rw [(Sym2.mem_and_mem_iff hne).mp ⟨hew,hev⟩,Sym2.mem_iff] at hu
      rcases hu with rfl | rfl
      · exact hws
      · exact hv
    have hpu : ∀ w ∉ U, (inc P w).card ≤ 6 := by
      intro w hw
      by_cases h : w = v
      · exact h.symm ▸ hp6
      have hws : w ∉ S := fun hw' => hw (mem_erase.mpr ⟨h,hw'⟩)
      exact (card_le_card (filter_subset_filter _ hpq)).trans (ho w hws)
    obtain ⟨c,hc,hi⟩ := ih U (erase_ssubset hv) hpu
    have h5 : ∀ e ∈ T, ∀ w ∈ e.val, w ≠ v →
        (inc P w).card ≤ 5 ∧ Set.InjOn c ↑(inc P w) := by
      intro e he w hew hne
      have hws := houtside _ he _ hew hne
      have hle : (inc Q w).card ≤ 6 := ho _ hws
      rw [hq,inc_union hd] at hle
      have hpos : 0 < (inc T w).card := card_pos.mpr ⟨e,mem_inc.mpr ⟨he,hew⟩⟩
      exact ⟨by omega, hi w (fun hh => hws (mem_erase.mp hh).2)⟩
    obtain ⟨c',hv',hold,hnew⟩ := extend c hd hT hp6 (hi v (notMem_erase _ _)) h5
    change ∃ c : G.edgeSet → Fin 23, (∀ w ∈ S, atVertex Q c w) ∧
      (∀ w ∉ S, Set.InjOn c ↑(inc Q w))
    rw [hq]
    refine ⟨c',?_,?_⟩
    · intro w hw
      by_cases h : w = v
      · exact h.symm ▸ hv'
      exact hold w (fun e he hew => houtside e he w hew h hw)
        (hc w (mem_erase.mpr ⟨h,hw⟩))
    · intro w hw
      exact hnew w (fun h => hw (h.symm ▸ hv)) (hi _ fun hh => hw (mem_erase.mp hh).2)

theorem color [Fintype V] (R : Finset G.edgeSet)
    (hr : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (inc (inside R S) v).card ≤ 6) :
    ∃ c : G.edgeSet → Fin 23, ∀ w, atVertex R c w := by
  have ht : touch R univ = R := by
    ext e
    exact mem_touch.trans ⟨And.left, fun he => ⟨he,_,mem_univ _,Sym2.out_fst_mem e.val⟩⟩
  obtain ⟨c,hc,_⟩ := sweep R hr univ (by simp)
  exact ⟨c,fun w => ht ▸ hc w (mem_univ _)⟩
end In2734

open Finset In2734 in
theorem modular_chromatic_index_three_le_twenty_four {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    simple_graph_modular_chromatic_index G 3 ≤ 24 := by
  obtain ⟨H,hH,hR⟩ := residual (G := G)
  obtain ⟨c,hc⟩ := color (univ \ H) hR
  let f : G.edgeSet → Fin 24 := fun e => if e ∈ H then 0 else (c e).succ
  refine Nat.sInf_le (s := {m : ℕ | ∃ c : G.edgeSet → Fin m,
    simple_graph_is_one_mod_k_edge_coloring G 3 m c}) ⟨f,?_⟩
  intro v i
  dsimp only
  cases i using Fin.cases with
  | zero =>
    have h : (univ.filter fun e : G.edgeSet => v ∈ e.val ∧ f e = 0) = inc H v := by
      ext e
      by_cases he : e ∈ H <;> simp [f,he]
    rw [h]
    exact hH v
  | succ i =>
    have h : (univ.filter fun e : G.edgeSet => v ∈ e.val ∧ f e = i.succ) =
        (inc (univ \ H) v).filter (fun e => c e = i) := by
      ext e
      by_cases he : e ∈ H <;> simp [f,he, Ne.symm (Fin.succ_ne_zero i)]
    rw [h]
    exact hc v i
