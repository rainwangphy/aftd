import AFTD.Prelude
import AFTD.Kb.Tcs.WengerHammingSeparatedPath

/-!
# wenger_hamming_opposite_paths

Topic: graphs   Node: 044806513067

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1. Opposite endpoints for the Hamming cells of prime size at least seven.

In every field F of prime order p at least seven, let k be either p^p or p^p−1. For every word w and coordinate line specified by direction e and word v off e, there is an alternating path with k distinct words and k distinct lines from w to that line. Each line is encoded by its direction and all the coordinates of the preceding word except that direction. It contains the next word whenever one follows.
-/

namespace WGOpp
variable {F : Type*} [Field F]

lemma two (a b c d : F) (h : a ≠ b ↔ c ≠ d) :
    ∃ σ : Equiv.Perm F, σ a = c ∧ σ b = d := by
  classical
  by_cases e : a=b
  · have e' : c=d := by by_contra ne; exact h.mpr ne e
    exact ⟨Equiv.swap a c,by simp,by rw [← e,← e']; simp⟩
  have e' := h.mp e
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun z : Bool => if z then a else b) (fun z => if z then c else d)
    (by rintro (_|_) (_|_) <;> simp [e,Ne.symm e]) (by rintro (_|_) (_|_) <;> simp [e',e'.symm])
  exact ⟨σ,hσ true,hσ false⟩

open Finset
lemma order [Fintype F] {p d : ℕ} [CharP F p] (hp : 7 ≤ p) (hd : d < p)
    (a e : F) (S : Finset F) (hs : S.card = d) (he : e ∉ S) :
    ∃ π : Equiv.Perm F, π a=e ∧ ∀ z,
      (∃ i < d, a+((i+1 : ℕ) : F)*3=z) ↔ π z ∈ S := by
  classical
  let t := fun i : ℕ => a+(i : F)*3
  let f := fun i : Fin (d+1) => t i.val
  let E : Fin d ≃ S := (Fintype.equivFinOfCardEq (by simpa using hs : Fintype.card S=d)).symm
  let g := fun i : Fin d => (E i).val
  have fi : Function.Injective f := by
    intro i j h
    exact Fin.ext ((WGHam.spread hp a d hd).1 (show i.val ≤ d by omega)
      (show j.val ≤ d by omega) h)
  have gi : Function.Injective (Fin.cons (α := fun _ => F) e g) := by
    apply Fin.cons_injective_of_injective
    · rintro ⟨i,hi⟩
      exact he (hi ▸ (show g i ∈ S from (E i).property))
    · exact Subtype.val_injective.comp E.injective
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair _ _ fi gi
  have h0 : π a=e := by simpa [f,t] using hπ 0
  have h1 (i : Fin d) : π (a+((i.val+1 : ℕ) : F)*3)=g i := by
    simpa only [f,t,Fin.val_succ,Fin.cons_succ] using hπ i.succ
  refine ⟨π,h0,fun z => ⟨?_,?_⟩⟩
  · rintro ⟨i,hi,rfl⟩
    exact (h1 ⟨i,hi⟩).symm ▸ (show g ⟨i,hi⟩ ∈ S from (E ⟨i,hi⟩).property)
  · intro hz
    obtain ⟨i,hi⟩ := E.surjective ⟨π z,hz⟩
    exact ⟨i.val,i.isLt,π.injective ((h1 i).trans (congrArg Subtype.val hi))⟩
end WGOpp

set_option maxHeartbeats 1000000

theorem wenger_hamming_opposite_paths (F : Type*) [Field F] [Fintype F]
    (p : ℕ) [CharP F p] (hp : p.Prime) (hf : Fintype.card F = p) (hp7 : 7 ≤ p)
    (k : ℕ) (hk : k = p^p ∨ k = p^p-1)
    (w v : F → F) (e : F) :
    ∃ (x : ℕ → F → F) (t : ℕ → F), Set.InjOn x (Set.Iio k) ∧
      (∀ i < k, ∀ j < k, t i=t j → (∀ z, z ≠ t i → x i z=x j z) → i=j) ∧
      (∀ i, i+1 < k → ∀ z, z ≠ t i → x (i+1) z=x i z) ∧
      x 0=w ∧ t (k-1)=e ∧ (∀ z, z ≠ e → x (k-1) z=v z) := by
  classical
  let S := Finset.univ.filter fun z => z ≠ e ∧ w z ≠ v z
  have mem (z : F) : z ∈ S ↔ z ≠ e ∧ w z ≠ v z := by simp [S]
  have he : e ∉ S := by simp [mem]
  have hd : S.card < p := by
    have h := Finset.card_le_univ (insert e S)
    rw [Finset.card_insert_of_notMem he,hf] at h
    omega
  obtain ⟨x,t,xi,ti,step,diff⟩ := wenger_hamming_separated_path F p hp hf hp7 k hk S.card hd
  obtain ⟨π,hπ,hπ'⟩ := WGOpp.order hp7 hd (t (k-1)) e S rfl he
  have maps (z : F) : ∃ σ : Equiv.Perm F, σ (x 0 z)=w (π z) ∧
      (π z ≠ e → σ (x (k-1) z)=v (π z)) := by
    by_cases h : π z = e
    · exact ⟨Equiv.swap (x 0 z) (w (π z)),by simp,fun ne => (ne h).elim⟩
    have nz : z ≠ t (k-1) := by intro hz; rw [hz] at h; exact h hπ
    obtain ⟨σ,h1,h2⟩ := WGOpp.two (x 0 z) (x (k-1) z) (w (π z)) (v (π z))
      (by rw [diff z nz,hπ',mem,and_iff_right h])
    exact ⟨σ,h1,fun _ => h2⟩
  choose σ h1 h2 using maps
  let y := fun (i : ℕ) (z : F) => σ (π.symm z) (x i (π.symm z))
  have apply (i : ℕ) (z : F) : y i (π z) = σ z (x i z) := by simp [y]
  refine ⟨y,fun i => π (t i),?_,?_,?_,?_,hπ,?_⟩
  · intro i hi j hj h
    apply xi hi hj
    funext z
    apply (σ z).injective
    rw [← apply,← apply,h]
  · intro i hi j hj eq heq
    apply ti i hi j hj (π.injective eq)
    intro z hz
    apply (σ z).injective
    rw [← apply,← apply]
    exact heq (π z) (π.injective.ne hz)
  · intro i hi s hs
    obtain ⟨z,rfl⟩ := π.surjective s
    rw [apply,apply,step _ hi z (fun h => hs (congrArg π h))]
  · funext s
    obtain ⟨z,rfl⟩ := π.surjective s
    rw [apply,h1]
  · intro s hs
    obtain ⟨z,rfl⟩ := π.surjective s
    rw [apply,h2 _ hs]
