import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFiniteProgram
import AFTD.Kb.Tcs.UlamLargeLayoutRate
import AFTD.Kb.Tcs.UlamLayoutRateLower
import AFTD.Kb.Tcs.UlamFullLayoutRigidity
import AFTD.Kb.Tcs.UlamPolynomialAnticode
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLayoutRigidity
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_layout_program

Topic: combinatorics   Node: 8c7956ebf653

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/layout-3959.md

There exists a threshold T such that for every positive n and d≤n, writing t=n−d, the following hypothesis suffices for the full size, attainment and rigidity conclusions of the Ulam anticode conjecture at n,d. If 3≤t<T, assume that some natural C satisfies ULayoutRate t C. Outside that range no such assumption is required.
-/

set_option maxHeartbeats 1000000
namespace UAllMarks
open UBound Finset
variable {n d : ℕ}

lemma cover (S : Pool n) (sd : (univ \ S).card = d)
    (F : Fam n)
    (inj : ∀ a ∈ F, ∀ b ∈ F, (∀ i ∉ S, pos a i = pos b i) → a = b) :
    F.card ≤ n.descFactorial d ∧ (n.descFactorial d ≤ F.card → ULay.Full F S) := by
  classical
  let Q := (univ : Pool n) \ S
  let L := ↥Q ↪ Fin n
  let f (w : Word n) : L :=
    ⟨fun i => w.symm i, fun i j h => Subtype.ext (w.symm.injective h)⟩
  have h : Set.InjOn f ↑F := by
    intro a ha b hb e
    apply inj a ha b hb
    intro i hi
    exact congrArg (fun g : L => (g ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩).val) e
  have qd : Q.card = d := sd
  have size : (univ : Finset L).card = n.descFactorial d := by
    rw [card_univ,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe,qd]
  have same : (F.image f).card = F.card := card_image_of_injOn h
  constructor
  · rw [← same,← size]
    exact card_le_univ _
  intro big w
  have all : F.image f = univ := eq_of_subset_of_card_le (subset_univ _) (by omega)
  obtain ⟨a,ha,p⟩ := mem_image.mp (show f w ∈ F.image f by rw [all]; exact mem_univ _)
  exact ⟨a,ha,fun i hi => congrArg (fun g : L =>
    (g ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩).val) p.symm⟩

end UAllMarks
open UBound Finset

theorem ulam_layout_program :
    ∃ T : ℕ, ∀ n d : ℕ, 1 ≤ n → d ≤ n →
    (3 ≤ n-d → n-d < T → ∃ C : ℕ, ULayoutRate (n-d) C) →
    let ok := fun F : Finset (Equiv.Perm (Fin n)) =>
      ∀ π ∈ F, ∀ σ ∈ F, n - d ≤ ulam_lcs n π σ
    IsGreatest {s : ℕ | ∃ F : Finset (Equiv.Perm (Fin n)), ok F ∧ F.card = s}
      (n.descFactorial d) ∧
    (d + 2 < n → ∀ F : Finset (Equiv.Perm (Fin n)), ok F →
      F.card = n.descFactorial d →
      ∃ (A : Finset (Fin n)) (τ : Equiv.Perm (Fin n)), A.card = n - d ∧
        ∀ π : Equiv.Perm (Fin n), π ∈ F ↔
          ∀ x ∈ A, ∀ y ∈ A, (π.symm x < π.symm y ↔ τ.symm x < τ.symm y)) := by
  classical
  obtain ⟨T,long⟩ := ulam_large_layout_rate
  refine ⟨T,?_⟩
  intro n d hn hd tests
  have large (ht : 3 ≤ n-d) (F : Fam n) (hf : Anti F d) (big : n.descFactorial d ≤ F.card) :
      ∃ (Q : Pool n) (v : Word n), Q.card = d ∧ F = cylinder v Q := by
    have h : ∃ C, ULayoutRate (n-d) C := by
      rcases lt_or_ge (n-d) T with lt|ge
      · exact tests ht lt
      exact ⟨_,(long _ ge).1⟩
    obtain ⟨C,hc⟩ := h
    obtain ⟨S,G,st,gf,inj,pay⟩ := hc n d (by omega) F hf
    have sd : (univ \ S).card = d := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,st]
      omega
    have u := Nat.mul_le_mul_left (C+1) big
    rw [add_mul,one_mul] at u
    have full := (UAllMarks.cover S sd G inj).2 (by omega)
    obtain ⟨v,r⟩ := ulam_full_layout_rigidity S (by omega) F (by
      rw [st,Nat.sub_sub_self hd]; exact hf) (by
        intro a
        obtain ⟨b,hb,eq⟩ := full a
        exact ⟨b,gf hb,eq⟩)
    exact ⟨_,v,sd,r⟩
  obtain ⟨Q,_,hq⟩ := Finset.exists_subset_card_eq
    (show d ≤ (univ : Pool n).card by simpa using hd)
  let b : Word n := Equiv.refl _
  have size : (cylinder b Q).card = n.descFactorial d := by rw [card_cylinder,hq]
  refine ⟨⟨⟨cylinder b Q,anti_cylinder b Q hq,size⟩,?_⟩,?_⟩
  · rintro s ⟨F,hf,rfl⟩
    by_cases ht : n-d ≤ 2
    · exact UTest.small hn hd ht F hf
    by_contra! bad
    obtain ⟨D,a,e,r⟩ := large (by omega) F hf bad.le
    rw [r, card_cylinder, e] at bad
    exact (lt_irrefl _) bad
  · intro h F hf eq
    obtain ⟨D,a,e,r⟩ := large (by omega) F hf eq.ge
    refine ⟨univ \ D,a,?_,?_⟩
    · rw [card_sdiff_of_subset (subset_univ D), card_univ, Fintype.card_fin, e]
    intro π
    rw [r]
    exact mem_cylinder
