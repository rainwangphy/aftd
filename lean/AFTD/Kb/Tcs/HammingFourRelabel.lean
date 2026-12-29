import AFTD.Prelude
import AFTD.Kb.Tcs.HammingShortOppositePaths

/-!
# hamming_four_relabel

Topic: graphs   Node: 9862fb3793b5

Provenance: helper lemma. OP-4398. IN-3355 and IN-3367. Helper for the binary Hamming cells, extending the opposite endpoints used in the cycle construction of arXiv:2612.38329. Experiments 90931 and 90934.

Fix k. Suppose over the four symbols 0 through 3 the zero word can reach each direction-zero line with ones in the first d nonzero coordinates and zero in the remaining nonzero coordinates, for d from 0 to 3, by a path using k distinct words and k distinct lines. Then for every four-element alphabet its coordinate-line incidence graph on words indexed by the same alphabet admits such a path from any word to any line.
-/

set_option maxHeartbeats 1000000 in
theorem hamming_four_relabel {k : ℕ}
    (h : ∀ d : Fin 4, WGSmall.Path k (fun _ : Fin 4 => (0 : Fin 4))
      (fun z : Fin 4 => if z.val ≤ d.val then (1 : Fin 4) else 0) 0)
    {K : Type*} [Fintype K] (hc : Fintype.card K = 4) (w v : K → K) (e : K) :
    WGSmall.Path k w v e := by
  classical
  let S := Finset.univ.filter fun z => z ≠ e ∧ w z ≠ v z
  have mem (z : K) : z ∈ S ↔ z ≠ e ∧ w z ≠ v z := by simp [S]
  have he : e ∉ S := by simp [mem]
  have hd : S.card < 4 := by
    have upper := Finset.card_le_univ (insert e S)
    rw [Finset.card_insert_of_notMem he,hc] at upper
    exact upper
  let E : Fin 4 ≃ K := (Fintype.equivFinOfCardEq hc).symm
  let D : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let f (i : Fin (S.card+1)) := E ⟨i.val,by omega⟩
  let g (i : Fin S.card) := (D i).val
  have fi : Function.Injective f := by
    intro i j eq
    have vals := congrArg Fin.val (E.injective eq)
    exact Fin.ext vals
  have gi : Function.Injective (Fin.cons (α := fun _ => K) e g) := by
    apply Fin.cons_injective_of_injective
    · rintro ⟨i,hi⟩
      exact he (hi ▸ (show g i ∈ S from (D i).property))
    · exact Subtype.val_injective.comp D.injective
  obtain ⟨ρ,hρ⟩ := Equiv.Perm.exists_extending_pair _ _ fi gi
  let π : Fin 4 ≃ K := E.trans ρ
  have h0 : π 0 = e := by
    have eq := hρ 0
    rw [Fin.cons_zero] at eq
    exact eq
  have hs (i : Fin S.card) : π ⟨i.val+1,by omega⟩ = g i := by
    have eq := hρ i.succ
    rw [Fin.cons_succ] at eq
    exact eq
  have indexed (z : Fin 4) (nz : z ≠ 0) : z.val ≤ S.card ↔ π z ∈ S := by
    constructor
    · intro le
      have pos : z.val ≠ 0 := fun hz => nz (Fin.ext hz)
      let i : Fin S.card := ⟨z.val-1,by omega⟩
      have eq : z = ⟨i.val+1,by omega⟩ := by
        apply Fin.ext
        change z.val = z.val-1+1
        omega
      rw [eq,hs]
      exact (D i).property
    · intro hz
      obtain ⟨i,hi⟩ := D.surjective ⟨π z,hz⟩
      have eq : (⟨i.val+1,by omega⟩ : Fin 4) = z :=
        π.injective ((hs i).trans (congrArg Subtype.val hi))
      rw [← eq]
      exact i.isLt
  have two (a b c d : K) (diff : a ≠ b ↔ c ≠ d) :
      ∃ σ : Equiv.Perm K, σ a = c ∧ σ b = d := by
    by_cases eq : a=b
    · have eq' : c=d := by by_contra ne; exact diff.mpr ne eq
      exact ⟨Equiv.swap a c,by simp,by rw [← eq,← eq']; simp⟩
    have eq' := diff.mp eq
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair
      (fun z : Bool => if z then a else b) (fun z => if z then c else d)
      (by intro i j; cases i <;> cases j <;> simp [eq,Ne.symm eq])
      (by intro i j; cases i <;> cases j <;> simp [eq',eq'.symm])
    exact ⟨σ,hσ true,hσ false⟩
  obtain ⟨x,t,xi,ti,step,x0,tlast,last⟩ := h ⟨S.card,hd⟩
  have maps (z : Fin 4) : ∃ σ : Equiv.Perm K, σ (E (x 0 z))=w (π z) ∧
      (π z ≠ e → σ (E (x (k-1) z))=v (π z)) := by
    by_cases hn : π z = e
    · exact ⟨Equiv.swap (E (x 0 z)) (w (π z)),by simp,fun ne => (ne hn).elim⟩
    have nz : z ≠ 0 := fun hz => hn ((congrArg π hz).trans h0)
    have diff : E (x 0 z) ≠ E (x (k-1) z) ↔ w (π z) ≠ v (π z) := by
      rw [x0,last z nz]
      change E 0 ≠ E (if z.val ≤ S.card then 1 else 0) ↔ w (π z) ≠ v (π z)
      by_cases le : z.val ≤ S.card
      · rw [if_pos le]
        exact iff_of_true (E.injective.ne (show (0 : Fin 4) ≠ 1 by decide))
          ((mem _).mp ((indexed z nz).mp le)).2
      · rw [if_neg le]
        exact iff_of_false (fun ne => ne rfl)
          (fun ne => le ((indexed z nz).mpr ((mem _).mpr ⟨hn,ne⟩)))
    obtain ⟨σ,h1,h2⟩ := two _ _ _ _ diff
    exact ⟨σ,h1,fun _ => h2⟩
  choose σ h1 h2 using maps
  let y (i : ℕ) (z : K) := σ (π.symm z) (E (x i (π.symm z)))
  have atπ (i : ℕ) (z : Fin 4) : y i (π z) = σ z (E (x i z)) := by simp [y]
  refine ⟨y,fun i => π (t i),?_,?_,?_,?_,(congrArg π tlast).trans h0,?_⟩
  · intro i hi j hj eq
    apply xi hi hj
    funext z
    apply E.injective
    apply (σ z).injective
    rw [← atπ,← atπ,eq]
  · intro i hi j hj eq same
    apply ti i hi j hj (π.injective eq)
    intro z hz
    apply E.injective
    apply (σ z).injective
    rw [← atπ,← atπ]
    exact same (π z) (π.injective.ne hz)
  · intro i hi s hs'
    obtain ⟨z,rfl⟩ := π.surjective s
    rw [atπ,atπ,step _ hi z (fun hz => hs' (congrArg π hz))]
  · funext s
    obtain ⟨z,rfl⟩ := π.surjective s
    rw [atπ,h1]
  · intro s hs'
    obtain ⟨z,rfl⟩ := π.surjective s
    rw [atπ,h2 _ hs']
