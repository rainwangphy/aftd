import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsPrivateReserve
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsThreeOccurrences

/-!
# mms_two_occurrence_label_reserve

Topic: fair_division   Node: e0500eb4f710

Provenance: helper lemma. OP-4106, session 6 on subadditive_half_mms. Experiment 76702, state/campaigns/subadditive_half_mms/private.md. Compare arXiv:2612.31277 §4 and arXiv:2506.20317 Theorem 11.

Let k be a natural number and α a type of goods with decidable equality. Each of k rows offers k+1 internally disjoint finite classes of goods with a monotone self-dual rule for each class. A good cannot belong to classes of three distinct rows. One can choose a label per row so that for every new row of k+1 internally disjoint finite classes with monotone self-dual rules, some label from that row and the fixed labels from the first k rows admit simultaneous wins on pairwise disjoint sets.
-/

open Classical

def mms_two_occurrence_label_reserve_others {α : Type} [DecidableEq α] (k : ℕ)
    (C : Fin k → Fin (k+1) → Finset α) (p : Fin k → Fin (k+1)) (i : Fin k) : Finset α :=
  (Finset.univ.erase i).biUnion fun l => C l (p l)

theorem mms_two_occurrence_label_reserve_win_disjoint
    {α : Type} [DecidableEq α] {C : Finset α} {W : Finset α → Prop}
    (h : mms_self_dual C W) {S T : Finset α}
    (hT : T ⊆ C) (hd : Disjoint S T) :
    ¬ (W S ∧ W T) := by
  rintro ⟨ws, wt⟩
  have hsub : T ⊆ C \ S := by
    intro x hxT
    refine Finset.mem_sdiff.mpr ⟨hT hxT, ?_⟩
    exact fun hxS => Finset.disjoint_left.mp hd hxS hxT
  have wcs : W (C \ S) := h.1 T (C \ S) hsub wt
  exact (h.2 S).mp ws wcs

theorem mms_two_occurrence_label_reserve_loss_incompatible
    {α : Type} [DecidableEq α] (k : ℕ)
    (C : Fin k → Fin (k+1) → Finset α) (W : Fin k → Fin (k+1) → Finset α → Prop)
    (hsep : ∀ i, Pairwise fun j l => Disjoint (C i j) (C i l))
    (hdual : ∀ i j, mms_self_dual (C i j) (W i j))
    (htriple : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → ∀ i j l,
      ∀ z ∈ C a i, z ∈ C b j → z ∉ C c l)
    (p q : Fin k → Fin (k+1)) (i : Fin k)
    (hpi : p i = q i) (hne : ∀ j, j ≠ i → p j ≠ q j)
    (hp : W i (p i) (mms_two_occurrence_label_reserve_others k C p i))
    (hq : W i (q i) (mms_two_occurrence_label_reserve_others k C q i)) :
    False := by
  let Ci := C i (p i)
  let S := Ci ∩ mms_two_occurrence_label_reserve_others k C p i
  let T := Ci ∩ mms_two_occurrence_label_reserve_others k C q i
  have hSp : W i (p i) S :=
    (mms_self_dual_local (hdual i (p i)) _).mpr hp
  have hTq0 : W i (q i) (C i (q i) ∩ mms_two_occurrence_label_reserve_others k C q i) :=
    (mms_self_dual_local (hdual i (q i)) _).mpr hq
  have hT : W i (p i) T := by
    simpa [T, Ci, hpi] using hTq0
  have hdis : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro z hzS hzT
    have hzCi : z ∈ C i (p i) := (Finset.mem_inter.mp hzS).1
    obtain ⟨a, ha, hzA⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hzS).2
    obtain ⟨b, hb, hzB⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hzT).2
    have hai : a ≠ i := (Finset.mem_erase.mp ha).1
    have hbi : b ≠ i := (Finset.mem_erase.mp hb).1
    have hab : a ≠ b := by
      intro hab
      subst b
      have hpne : p a ≠ q a := hne a hai
      exact Finset.disjoint_left.mp ((hsep a) hpne) hzA hzB
    have hzNot : z ∉ C i (p i) :=
      htriple a b i hab hai hbi (p a) (q b) (p i) z hzA hzB
    exact hzNot hzCi
  exact mms_two_occurrence_label_reserve_win_disjoint (hdual i (p i))
    (by simpa [T, Ci] using Finset.inter_subset_left) hdis ⟨hSp, hT⟩

theorem mms_two_occurrence_label_reserve_exists_private
    {α : Type} [DecidableEq α] (k : ℕ)
    (C : Fin k → Fin (k+1) → Finset α) (W : Fin k → Fin (k+1) → Finset α → Prop)
    (hsep : ∀ i, Pairwise fun j l => Disjoint (C i j) (C i l))
    (hdual : ∀ i j, mms_self_dual (C i j) (W i j))
    (htriple : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → ∀ i j l,
      ∀ z ∈ C a i, z ∈ C b j → z ∉ C c l) :
    ∃ p : Fin k → Fin (k+1),
      ∀ i, W i (p i) (C i (p i) \ mms_two_occurrence_label_reserve_others k C p i) := by
  classical
  have priv_iff : ∀ (p : Fin k → Fin (k+1)) (i : Fin k),
      (W i (p i) (C i (p i) \ mms_two_occurrence_label_reserve_others k C p i) ↔
        ¬ W i (p i) (mms_two_occurrence_label_reserve_others k C p i)) := by
    intro p i
    let O := mms_two_occurrence_label_reserve_others k C p i
    let P := C i (p i) \ O
    have hC : C i (p i) \ P = C i (p i) ∩ O := by
      ext x
      simp [P]
    rw [show C i (p i) \ O = P from rfl, (hdual i (p i)).2 P, hC]
    exact not_congr (mms_self_dual_local (hdual i (p i)) O)
  by_contra hno
  have hloss : ∀ p : Fin k → Fin (k+1),
      ∃ i : Fin k, W i (p i) (mms_two_occurrence_label_reserve_others k C p i) := by
    intro p
    have hnp : ¬ ∀ i, W i (p i)
        (C i (p i) \ mms_two_occurrence_label_reserve_others k C p i) := by
      intro hp
      exact hno ⟨p, hp⟩
    obtain ⟨i, hi⟩ := not_forall.mp hnp
    refine ⟨i, ?_⟩
    by_contra hW
    exact hi ((priv_iff p i).mpr hW)
  let Tuple := Fin k → Fin (k+1)
  let move : Tuple → Fin k → Fin (k+1) → Tuple :=
    fun p i t j => if j = i then p j else p j + t
  let g : Tuple → Fin k := fun p => Classical.choose (hloss p)
  have hg : ∀ p, W (g p) (p (g p))
      (mms_two_occurrence_label_reserve_others k C p (g p)) :=
    fun p => Classical.choose_spec (hloss p)
  let F : Tuple × Fin (k+1) → Tuple × Fin k :=
    fun z => (move z.1 (g z.1) z.2, g z.1)
  have hinj : Function.Injective F := by
    rintro ⟨p, t⟩ ⟨q, s⟩ heq
    simp only [F, Prod.mk.injEq] at heq
    obtain ⟨hmove0, hgp_eq_gq⟩ := heq
    let i := g p
    have hgq : g q = i := hgp_eq_gq.symm
    have hm : move p i t = move q i s := by
      simpa [i, hgq] using hmove0
    have hpi : p i = q i := by
      have := congrFun hm i
      simpa [move] using this
    have hmj : ∀ j, j ≠ i → p j + t = q j + s := by
      intro j hj
      have := congrFun hm j
      simpa [move, hj] using this
    have hts : t = s := by
      by_contra hts
      have hne : ∀ j, j ≠ i → p j ≠ q j := by
        intro j hj hpq
        apply hts
        have := hmj j hj
        rw [hpq] at this
        exact add_left_cancel this
      have hgp : W i (p i) (mms_two_occurrence_label_reserve_others k C p i) := by
        simpa [i] using hg p
      have hgq_loss : W i (q i) (mms_two_occurrence_label_reserve_others k C q i) := by
        simpa [hgq, i] using hg q
      exact mms_two_occurrence_label_reserve_loss_incompatible k C W hsep hdual htriple
        p q i hpi hne hgp hgq_loss
    have hpq : p = q := by
      funext j
      by_cases hj : j = i
      · subst j
        exact hpi
      · have := hmj j hj
        rw [hts] at this
        exact add_right_cancel this
    exact Prod.ext hpq hts
  have hcard := Fintype.card_le_of_injective F hinj
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  have hpos : 0 < Fintype.card Tuple :=
    Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, Nat.succ_pos k⟩⟩
  have := Nat.le_of_mul_le_mul_left hcard hpos
  omega

theorem mms_two_occurrence_label_reserve {α : Type} [DecidableEq α] (k : ℕ)
    (C : Fin k → Fin (k+1) → Finset α) (W : Fin k → Fin (k+1) → Finset α → Prop) :
    (∀ i, Pairwise fun j l => Disjoint (C i j) (C i l)) →
    (∀ i j, mms_self_dual (C i j) (W i j)) →
    (∀ a b c, a ≠ b → a ≠ c → b ≠ c → ∀ i j l, ∀ z ∈ C a i, z ∈ C b j → z ∉ C c l) →
    ∃ p : Fin k → Fin (k+1), ∀ (D : Fin (k+1) → Finset α) (V : Fin (k+1) → Finset α → Prop),
      (Pairwise fun j l => Disjoint (D j) (D l)) →
      (∀ j, mms_self_dual (D j) (V j)) →
      ∃ (j : Fin (k+1)) (A : Fin k → Finset α) (B : Finset α), (∀ i, W i (p i) (A i)) ∧ V j B ∧
        (Pairwise fun i l => Disjoint (A i) (A l)) ∧ ∀ i, Disjoint (A i) B := by
  intro hsep hdual htriple
  obtain ⟨p, hp⟩ :=
    mms_two_occurrence_label_reserve_exists_private k C W hsep hdual htriple
  let P : Fin k → Finset α := fun i =>
    C i (p i) \ mms_two_occurrence_label_reserve_others k C p i
  have hPsub : ∀ i, P i ⊆ C i (p i) := fun i => Finset.sdiff_subset
  have hPsep : Pairwise fun i l => Disjoint (P i) (C l (p l)) := by
    intro i l hil
    rw [Finset.disjoint_left]
    intro x hxP hxCl
    have hxNot := (Finset.mem_sdiff.mp hxP).2
    refine hxNot ?_
    exact Finset.mem_biUnion.mpr
      ⟨l, Finset.mem_erase.mpr ⟨hil.symm, Finset.mem_univ l⟩, hxCl⟩
  have hcard : Fintype.card (Fin k) < Fintype.card (Fin (k+1)) := by simp
  have htripleSel : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      ∀ z ∈ C a (p a), z ∈ C b (p b) → z ∉ C c (p c) := by
    intro a b c hab hac hbc z hza hzb
    exact htriple a b c hab hac hbc (p a) (p b) (p c) z hza hzb
  refine ⟨p, ?_⟩
  intro D V hDsep hDdual
  obtain ⟨j, S, T, hST, hSsep, hTsep, hres⟩ :=
    mms_private_reserve (fun i => C i (p i)) P (fun i => W i (p i)) D
      hcard (fun i => hdual i (p i)) hPsub hp hPsep htripleSel hDsep
  let X := Finset.univ.biUnion S
  let Y := Finset.univ.biUnion T
  by_cases htrace : V j (X ∩ D j)
  · refine ⟨j, T, X ∩ D j, ?_, htrace, hTsep, ?_⟩
    · intro i
      exact (hST i).2
    · intro i
      rw [Finset.disjoint_left]
      intro x hxT hxB
      have hxY : x ∈ Y := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxT⟩
      exact Finset.disjoint_left.mp hres.symm hxY hxB
  · have hVB : V j (D j \ (X ∩ D j)) := by
      by_contra hc
      have hvt : V j (X ∩ D j) := ((hDdual j).2 (X ∩ D j)).mpr hc
      exact htrace hvt
    refine ⟨j, S, D j \ (X ∩ D j), ?_, hVB, hSsep, ?_⟩
    · intro i
      exact (hST i).1
    · intro i
      rw [Finset.disjoint_left]
      intro x hxS hxB
      have hxB' := Finset.mem_sdiff.mp hxB
      have hxX : x ∈ X := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxS⟩
      exact hxB'.2 (Finset.mem_inter.mpr ⟨hxX, hxB'.1⟩)
