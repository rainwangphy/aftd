import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteThresholdEmbedding

/-!
# finite_threshold_overflow

Topic: graphs   Node: 76b6dc702442

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. Assign unmatched large primes to a shared small anchor.

For finite sets A and J of natural numbers take natural-valued functions d,c and a nonincreasing natural-valued allowance δ. At every natural k assume the count of r in A with d(r) ≥ k is at most the count of j in J with c(j) ≥ k plus δ(k). Then a single subset P of A satisfies the threshold inequalities without allowance, and at every k at most δ(k) members of A outside P have d(r) ≥ k.
-/

theorem finite_threshold_overflow (A J : Finset ℕ) (d c δ : ℕ → ℕ)
    (ant : Antitone δ)
    (bound : ∀ k, (A.filter fun r => k ≤ d r).card ≤
      (J.filter fun j => k ≤ c j).card + δ k) :
    ∃ P : Finset ℕ, P ⊆ A ∧
      (∀ k, (P.filter fun r => k ≤ d r).card ≤ (J.filter fun j => k ≤ c j).card) ∧
      ∀ k, ((A \ P).filter fun r => k ≤ d r).card ≤ δ k := by
  classical
  let L := A.sup d
  let z (i : ℕ) := Nat.findGreatest (fun k => i < δ k) L
  let D := J.disjSum (Finset.range (δ 0))
  let w := Sum.elim c z
  have req (k : ℕ) : (A.filter fun r => k ≤ d r).card ≤
      (D.filter fun j => k ≤ w j).card := by
    by_cases hk : k ≤ L
    · refine (bound k).trans ?_
      let T := J.filter fun j => k ≤ c j
      have sub : T.disjSum (Finset.range (δ k)) ⊆ D.filter fun j => k ≤ w j := by
        rintro (j|i) h
        · obtain ⟨hj,hc⟩ := Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp h)
          exact Finset.mem_filter.mpr ⟨Finset.inl_mem_disjSum.mpr hj,hc⟩
        have hi := Finset.mem_range.mp (Finset.inr_mem_disjSum.mp h)
        exact Finset.mem_filter.mpr ⟨Finset.inr_mem_disjSum.mpr
          (Finset.mem_range.mpr (lt_of_lt_of_le hi (ant (Nat.zero_le _)))),
          Nat.le_findGreatest (P:=fun t => i < δ t) hk hi⟩
      simpa only [T,Finset.card_disjSum,Finset.card_range] using Finset.card_le_card sub
    have hem : (A.filter fun r => k ≤ d r) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro r hr
      obtain ⟨hr,hd⟩ := Finset.mem_filter.mp hr
      exact hk (hd.trans (Finset.le_sup (f:=d) hr))
    rw [hem,Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨f,hf,hc⟩ := finite_threshold_embedding A D d w req
  let g (r : ℕ) := if h : r ∈ A then f ⟨r,h⟩ else Sum.inl 0
  have eq (r : ℕ) (hr : r ∈ A) : g r = f ⟨r,hr⟩ := dif_pos hr
  have inj {S : Finset ℕ} (h : S ⊆ A) : Set.InjOn g ↑S := by
    intro r hr s hs he
    rw [eq _ (h hr),eq _ (h hs)] at he
    exact congrArg Subtype.val (hf he)
  have prop (r : ℕ) (hr : r ∈ A) : g r ∈ D ∧ d r ≤ w (g r) := by
    rw [eq r hr]
    exact hc ⟨r,hr⟩
  let P := A.filter fun r => (g r).isLeft
  have sub : P ⊆ A := Finset.filter_subset _ _
  refine ⟨P,sub,?_,?_⟩
  · intro k
    let E := (J.filter fun j => k ≤ c j).image (Sum.inl : ℕ → ℕ ⊕ ℕ)
    refine le_trans (b:=E.card) ?_ Finset.card_image_le
    apply Finset.card_le_card_of_injOn g _ (inj ((Finset.filter_subset _ _).trans sub))
    intro r hr
    obtain ⟨hp,hd⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr,hl⟩ := Finset.mem_filter.mp hp
    obtain ⟨hm,hw⟩ := prop _ hr
    cases he : g r with
    | inr i => simp [he] at hl
    | inl j =>
      rw [he] at hm hw
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
        ⟨Finset.inl_mem_disjSum.mp hm,hd.trans hw⟩,rfl⟩
  intro k
  let E := (Finset.range (δ k)).image (Sum.inr : ℕ → ℕ ⊕ ℕ)
  have boundE : E.card ≤ δ k := Finset.card_image_le.trans (le_of_eq (Finset.card_range _))
  refine le_trans ?_ boundE
  apply Finset.card_le_card_of_injOn g _ (inj ((Finset.filter_subset _ _).trans Finset.sdiff_subset))
  intro r hr
  obtain ⟨hp,hd⟩ := Finset.mem_filter.mp hr
  obtain ⟨hr,hn⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hm,hw⟩ := prop _ hr
  cases he : g r with
  | inl j => exact (hn (Finset.mem_filter.mpr ⟨hr,by simp [he]⟩)).elim
  | inr i =>
    rw [he] at hm hw
    have hi := Finset.mem_range.mp (Finset.inr_mem_disjSum.mp hm)
    have hz : i < δ (z i) := Nat.findGreatest_spec (P:=fun t => i < δ t) (Nat.zero_le L) hi
    exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr
      (lt_of_lt_of_le hz (ant (hd.trans hw))),rfl⟩
