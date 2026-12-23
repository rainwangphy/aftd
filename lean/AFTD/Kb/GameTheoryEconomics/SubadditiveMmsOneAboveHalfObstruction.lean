import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsPairOrientationIffLift
import AFTD.Kb.GameTheoryEconomics.MmsBlockScoreValid
import AFTD.Kb.GameTheoryEconomics.MmsBlockScore
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualFull
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# subadditive_mms_one_above_half_obstruction

Topic: fair_division   Node: 070c4d55a782

Provenance: original. Related work: OP-4106, arXiv:2612.31277 §4, and the mixed ordinal and multiplicative benchmarks of arXiv:2502.05141 §4.1, Theorem 4. Extends the two-blocker construction of mms_pair_orientation_iff_lift to arbitrary numbers of agents. The ordinary uniform half-share question remains open.

For every natural k and positive integer d there are finitely many indivisible goods and k+2 agents with normalized monotone subadditive real valuations. Agent zero has positive (2k+1)-way maximin share and every other agent has positive d-way maximin share. In every complete allocation, either agent zero gets at most half of that (2k+1)-way benchmark, or at least one of the remaining k+1 agents gets at most one third of that agent's d-way benchmark.
-/

namespace MmsTournament
open Finset

theorem obstruct {k d m : ℕ}
    (g : Fin m → Fin (2*k+1)) (P : Fin (k+1) → Fin m → Fin d)
    (r : Fin (2*k+1) → (Fin (k+1) → Fin d) → Fin m)
    (hg : ∀ a x, g (r a x) = a) (hp : ∀ i a x, P i (r a x) = x i) :
    ∃ W : Fin (k+1) → Fin d → Finset (Fin m) → Prop,
      (∀ i j, mms_self_dual (bundle_of (P i) j) (W i j)) ∧
      ∀ (x : Fin (k+1) → Fin d) (X : Fin (k+1) → Finset (Fin m)),
        (∀ i, W i (x i) (X i)) → Pairwise (fun i j => Disjoint (X i) (X j)) →
        ∀ a : Fin (2*k+1), ∃ i, ∃ z ∈ X i, g z = a := by
  classical
  let C := fun i => bundle_of (P i)
  let I := Fin (2*k+1)
  let delta (a b : I) := if a.val ≤ b.val then b.val - a.val
    else 2*k+1 + b.val - a.val
  let F := fun P : Finset I => ∃ a, P = {a}
  let H := fun Q P : Finset I => ∃ a b, P = {a} ∧ Q = {b} ∧ 1 ≤ delta a b ∧ delta a b ≤ k
  have orient (P Q : Finset I) (p : F P) (q : F Q) (dis : Disjoint P Q) : H P Q ∨ H Q P := by
    obtain ⟨a,rfl⟩ := p
    obtain ⟨b,rfl⟩ := q
    have ne : a ≠ b := by simpa using dis
    have diff : a.val ≠ b.val := fun h => ne (Fin.ext h)
    by_cases e : delta a b ≤ k
    · right
      exact ⟨a,b,rfl,rfl,by unfold delta; split <;> omega,e⟩
    left
    refine ⟨b,a,rfl,rfl,?_⟩
    unfold delta at e ⊢
    split_ifs at * <;> omega
  have hc (i j) : (C i j).Nonempty :=
    ⟨r 0 (fun _ => j),by simp [C,bundle_of,hp]⟩
  have full (i j) (a : I) : ∃ z ∈ C i j, g z = a :=
    ⟨r a (fun _ => j),by simp [C,bundle_of,hp],hg _ _⟩
  choose W hw useW using fun i j =>
    MmsOrientation.build (F := F) H orient g (C i j) (hc i j) (full i j)
  refine ⟨W,hw,?_⟩
  intro x X wins ds a
  by_contra! bad
  have forced (i : Fin (k+1)) : ∃ b : I, r b x ∈ X i ∧ 1 ≤ delta a b ∧ delta a b ≤ k := by
    obtain ⟨Q,_,_,⟨a',b,e,rfl,h1,h2⟩,h⟩ := useW i (x i) {a} ⟨a,rfl⟩ (X i)
      (fun z hz => by simpa using bad i z hz) (wins i)
      (fun b => r b x) (fun b => hg b x) (by intro b; simp [C,bundle_of,hp])
    have eq : a = a' := by simpa using e
    subst a'
    exact ⟨b,h b (by simp),h1,h2⟩
  choose b hb w le using forced
  let index (i : Fin (k+1)) : Fin k := ⟨delta a (b i) - 1, by have h1 := w i; have h2 := le i; omega⟩
  have inj : Function.Injective index := by
    intro i j e
    have p := congrArg Fin.val e
    change delta a (b i) - 1 = delta a (b j) - 1 at p
    have h1 := w i
    have h2 := w j
    have eq : b i = b j := by
      apply Fin.ext
      unfold delta at p h1 h2
      split_ifs at * <;> omega
    by_contra ne
    exact Finset.disjoint_left.mp (ds ne) (hb i) (eq.symm ▸ hb j)
  have h := Fintype.card_le_of_injective index inj
  simp at h

theorem floor {n m : ℕ} (v : Finset (Fin m) → ℝ) (P : Fin m → Fin n)
    (a : ℝ) (h : ∀ i, a ≤ v (bundle_of P i)) (hn : 0 < n) :
    a ≤ maximin_share v n := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  unfold maximin_share
  apply le_trans _ (le_ciSup (Finite.bddAbove_range _) P)
  exact le_ciInf h

end MmsTournament

theorem subadditive_mms_one_above_half_obstruction (k d : ℕ) (hd : 0 < d) :
    ∃ (m : ℕ) (v : Fin (k+2) → Finset (Fin m) → ℝ),
      (∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
        ∀ S T, v i (S ∪ T) ≤ v i S + v i T) ∧
      0 < maximin_share (v 0) (2*k+1) ∧
      (∀ i : Fin (k+1), 0 < maximin_share (v i.succ) d) ∧
      ∀ σ : Fin m → Fin (k+2),
        v 0 (bundle_of σ 0) ≤ (1/2 : ℝ) * maximin_share (v 0) (2*k+1) ∨
        ∃ i : Fin (k+1), v i.succ (bundle_of σ i.succ) ≤
          (1/3 : ℝ) * maximin_share (v i.succ) d := by
  classical
  let α := Fin (2*k+1) × (Fin (k+1) → Fin d)
  let m := Fintype.card α
  let e : Fin m ≃ α := (Fintype.equivFin α).symm
  have : Nonempty (Fin m) := ⟨e.symm (0,fun _ => ⟨0,hd⟩)⟩
  let g (z : Fin m) := (e z).1
  let P (i : Fin (k+1)) (z : Fin m) := (e z).2 i
  let r := fun a x => e.symm (a,x)
  obtain ⟨W,hw,stop⟩ := MmsTournament.obstruct g P r
    (by intro a x; simp [g,r]) (by intro i a x; simp [P,r])
  let L (S : Finset (Fin m)) : ℝ :=
    if S = ∅ then 0 else if ∃ a, bundle_of g a ⊆ S then 2 else 1
  let U (i) := mms_block_score (P i) (W i)
  let v : Fin (k+2) → Finset (Fin m) → ℝ := Fin.cons L U
  have zero : v 0 = L := rfl
  have succ (i : Fin (k+1)) : v i.succ = U i := by simp [v]
  have hL : 2 ≤ maximin_share L (2*k+1) := by
    apply MmsTournament.floor L g _ _ (by omega)
    intro a
    have mem : r a (fun _ => ⟨0,hd⟩) ∈ bundle_of g a := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp only [r,g,Equiv.apply_symm_apply]⟩
    have nz := Finset.nonempty_iff_ne_empty.mp (show (bundle_of g a).Nonempty from ⟨_,mem⟩)
    have all : ∃ b, bundle_of g b ⊆ bundle_of g a := ⟨a,Finset.Subset.refl _⟩
    simp [L,nz,all]
  have hU (i) : 3 ≤ maximin_share (U i) d := by
    apply MmsTournament.floor (U i) (P i) _ _ hd
    intro j
    have nz := (mms_self_dual_full (hw i j)).2.2.ne_empty
    have all : ∃ b, bundle_of (P i) b ⊆ bundle_of (P i) j := ⟨j,Finset.Subset.refl _⟩
    simp [U,mms_block_score,nz,all]
  refine ⟨m,v,?_,?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero =>
      rw [zero]
      have h0 : L ∅ = 0 := by simp [L]
      refine ⟨h0,⟨h0.ge,?_⟩,?_⟩
      · intro S T st
        have mono : (∃ a, bundle_of g a ⊆ S) → ∃ a, bundle_of g a ⊆ T :=
          fun ⟨a,h⟩ => ⟨a,h.trans st⟩
        have emp : T = ∅ → S = ∅ := fun ht => Finset.Subset.antisymm (ht ▸ st) (Finset.empty_subset _)
        unfold L
        split_ifs <;> first | norm_num <;> done | tauto
      intro S T
      by_cases s : S = ∅
      · simp [s,h0]
      by_cases t : T = ∅
      · simp [t,h0]
      unfold L
      simp only [if_neg s,if_neg t]
      split_ifs <;> norm_num
    | succ i =>
      rw [succ]
      exact mms_block_score_valid (hw i)
  · rw [zero]; linarith
  · intro i; rw [succ]; linarith [hU i]
  intro σ
  simp only [zero,succ]
  by_contra! bad
  obtain ⟨a,ha⟩ : ∃ a, bundle_of g a ⊆ bundle_of σ 0 := by
    by_contra h
    have hi : L (bundle_of σ 0) ≤ 1 := by unfold L; rw [if_neg h]; split <;> norm_num
    linarith [bad.1]
  let X (i : Fin (k+1)) := bundle_of σ i.succ
  have wins (i) : ∃ j, W i j (X i) := by
    by_contra nw
    have no : ¬∃ j, bundle_of (P i) j ⊆ X i := by
      rintro ⟨j,hj⟩
      exact nw ⟨j,(hw i j).1 _ _ hj (mms_self_dual_full (hw i j)).2.1⟩
    have hi : U i (X i) ≤ 1 := by
      unfold U mms_block_score
      rw [if_neg no,if_neg nw]
      split <;> norm_num
    have hb : (1/3 : ℝ) * maximin_share (U i) d < U i (X i) := bad.2 i
    linarith [hU i]
  choose x hx using wins
  have ds : Pairwise (fun i j => Disjoint (X i) (X j)) := by
    intro i j ne
    exact Finset.disjoint_left.mpr fun _ hi hj =>
      ne (Fin.succ_injective _ (((Finset.mem_filter.mp hi).2).symm.trans (Finset.mem_filter.mp hj).2))
  obtain ⟨i,z,hz,eq⟩ := stop x X hx ds a
  have got : σ z = 0 := (Finset.mem_filter.mp (ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩))).2
  exact Fin.succ_ne_zero i (((Finset.mem_filter.mp hz).2).symm.trans got)
