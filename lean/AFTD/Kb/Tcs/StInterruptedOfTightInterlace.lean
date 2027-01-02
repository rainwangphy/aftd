import AFTD.Prelude
import AFTD.Kb.Tcs.StPermutedChoice
import AFTD.Kb.Tcs.StClearPair
import AFTD.Kb.Tcs.StCrowdedOfInterrupted
import AFTD.Kb.Tcs.StOrderedCutGain

/-!
# st_interrupted_of_tight_interlace

Topic: graphs   Node: 31f04814d85f

Provenance: helper lemma. IN-4065, OP-3769, Conjecture 4 of arXiv:2612.21926. Reduction for st_crowded_triples in state/campaigns/revised_st_conjecture/ordered-cuts-4065.md. The fixed-end construction reuses the method in state/techniques/2026-12-29-op-4398-5.md. Experiments 104614, 104652, 104662 and 104690.

If STSplice.TightInterlace holds then STSplice.Hard holds, the interrupted choice requirement for the ordered two-sided triple problem.
-/

open STJoin STSplice STPermute
open scoped Classical

namespace STSplice

def LocalRow {I A : Type} (a b : I → Fin 3 → A) (i : I) : Prop :=
  ∀ j, ∃ k, b i j = a i k

def NoPair {I A : Type} (a b : I → Fin 3 → A) (i : I) : Prop :=
  ∀ j k, j ≠ k →
    (a i j = b i j → a i k ≠ b i k) ∧ (a i j = b i k → a i k ≠ b i j)

def Mixed {I A : Type} (p : I → Fin 3 → ℕ) (a b : I → Fin 3 → A) (i r : I) : Prop :=
  i ≠ r ∧ ¬ (LocalRow a b i ∧ LocalRow a b r) ∧
  ∃ j k s t, p i j < p r s ∧ p r s < p i k ∧ ¬ (p i j < p r t ∧ p r t < p i k)

def TightInterlace : Prop :=
  ∀ {I A : Type} (N : ℕ) (S : Finset I) (T : Finset A) (p : I → Fin 3 → ℕ)
    (a b : I → Fin 3 → A),
    T.card = S.card + 2 → Covers S T a b → Spacing N p →
    (∀ i ∈ S, Function.Injective (a i) ∧ Function.Injective (b i)) →
    (∀ U : Finset I, U.Nonempty → U ⊆ S →
      ∀ W : Finset A, Covers U W a b → U.card + 2 ≤ W.card) →
    (∀ i ∈ S, NoPair a b i) →
    (∃ i ∈ S, ∃ r ∈ S, Mixed p a b i r) → Wins N S p a b

end STSplice

open STJoin STSplice STPermute
open scoped Classical

namespace STSplice

lemma mixing {I A : Type} {N : ℕ} {S : Finset I} {p : I → Fin 3 → ℕ}
    {a b : I → Fin 3 → A}
    (sp : Spacing N p) (bad : ¬ Wins N S p a b) (ne : S.Nonempty)
    (pair : ∀ i ∈ S, NoPair a b i)
    (cut : ∀ i ∈ S, ∀ j k, p i j < p i k → b i j ≠ a i k →
      ∃ r ∈ S.erase i, ∃ s, p i j < p r s ∧ p r s < p i k) :
    ∃ i ∈ S, ∃ r ∈ S, Mixed p a b i r := by
  let low (u : I) := min (p u 0) (min (p u 1) (p u 2))
  let high (u : I) := max (p u 0) (max (p u 1) (p u 2))
  obtain ⟨i,hi,mn⟩ := Finset.exists_min_image S (fun r => high r - low r) ne
  have sep (u v : Fin 3) (n : u ≠ v) : p i u ≠ p i v := by
    have := sp.2 i u i v (.inr n)
    omega
  have s₁ := sep 0 1 (by decide)
  have s₂ := sep 0 2 (by decide)
  have s₃ := sep 1 2 (by decide)
  obtain ⟨j,k,l,h₁,h₂⟩ : ∃ j k l, p i j < p i k ∧ p i k < p i l := by
    rcases lt_or_gt_of_ne s₁ with h|h
    · by_cases m : p i 0 < p i 2
      · rcases lt_or_gt_of_ne s₃ with e|e
        · exact ⟨0,1,2,h,e⟩
        · exact ⟨0,2,1,m,e⟩
      · exact ⟨2,0,1,by omega,h⟩
    · by_cases m : p i 1 < p i 2
      · rcases lt_or_gt_of_ne s₂ with e|e
        · exact ⟨1,0,2,h,e⟩
        · exact ⟨1,2,0,m,e⟩
      · exact ⟨2,1,0,by omega,h⟩
  have km : k ≠ l := fun e => Nat.ne_of_lt h₂ (congrArg (p i) e)
  have inj := (st_slots_injective sp bad i hi).1
  obtain ⟨q,pq,dif⟩ : ∃ q, p i j < p i q ∧ b i j ≠ a i q := by
    by_cases f : b i j = a i k
    · exact ⟨l,by omega,fun h => km (inj (f.symm.trans h))⟩
    · exact ⟨k,h₁,f⟩
  obtain ⟨r,hr,s,l₁,l₂⟩ := cut i hi j q pq dif
  obtain ⟨ri,rs⟩ := Finset.mem_erase.mp hr
  have outside : ¬ ∀ t, p i j < p r t ∧ p r t < p i q := by
    intro all
    have u₀ := all 0
    have u₁ := all 1
    have u₂ := all 2
    have sm := mn r rs
    have low' (t : Fin 3) : low i ≤ p i t := by
      unfold low; rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with e|e|e <;> subst t <;> omega
    have high' (t : Fin 3) : p i t ≤ high i := by
      unfold high; rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with e|e|e <;> subst t <;> omega
    have lo := low' j
    have up := high' q
    unfold high low at sm
    unfold low at lo
    unfold high at up
    omega
  refine ⟨i,hi,r,rs,ri.symm,?_,?_⟩
  · rintro ⟨ci,cr⟩
    have tri (u) (hu : u ∈ S) (h : LocalRow a b u) : Triangle a b u := by
      have z := st_slots_injective sp bad u hu
      exact cases_three z.1 z.2 h (fun j k jk => (pair u hu j k jk).1)
        (fun j k jk => (pair u hu j k jk).2)
    obtain ⟨d,md⟩ := (tri i hi ci).1 j q (fun e => Nat.ne_of_lt pq (congrArg (p i) e))
    exact outside (together sp bad hi rs ri.symm (tri r rs cr) md l₁ l₂)
  · obtain ⟨t,ht⟩ := not_forall.mp outside
    exact ⟨j,q,s,t,l₁,l₂,ht⟩

end STSplice

open STJoin STSplice STPermute
open scoped Classical

theorem st_gain_of_tight_interlace (claim : TightInterlace) {I A : Type} {N : ℕ} {p : I → Fin 3 → ℕ}
    (sp : Spacing N p) (m : ℕ) :
    ∀ (S : Finset I) (T : Finset A) (a b : I → Fin 3 → A), S.card ≤ m →
      S.Nonempty → T.card ≤ S.card + 1 → Covers S T a b → Wins N S p a b := by
  induction m with
  | zero =>
    intro S T a b size ne
    have := Finset.card_pos.mpr ne
    omega
  | succ m ih =>
    intro S T a b size ne cnt cov
    by_contra bad
    have inj := st_slots_injective sp bad
    have extend {U : Finset I} (sub : U ⊆ S) (w : Wins N U p a b) : False := by
      obtain ⟨D,f,ok,slots⟩ := w
      apply bad
      refine ⟨D,f,ok,?_⟩
      intro u d
      obtain ⟨i,h,j,c⟩ := slots u d
      exact ⟨i,sub h,j,c⟩
    have minimal (U : Finset I) (un : U.Nonempty) (prop : U ⊂ S)
        (W : Finset A) (covers : Covers U W a b) : U.card+2 ≤ W.card := by
      by_contra! small
      have := Finset.card_lt_card prop
      exact extend prop.1 (ih U W a b (by omega) un (by omega) covers)
    have large : 4 ≤ T.card := by
      by_contra! few
      apply bad
      refine st_permuted_choice sp (m+1) S T a b size ne cnt cov ?_
      intro i hi j
      have sub : Finset.univ.image (a i) ⊆ T := by
        intro z hz
        obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hz
        exact (cov i hi k).1
      have card : (Finset.univ.image (a i)).card = 3 := by
        rw [Finset.card_image_of_injective _ (inj i hi).1]
        simp
      have all := Finset.eq_of_subset_of_card_le sub (by omega)
      have member := (cov i hi j).2
      rw [← all] at member
      obtain ⟨k,_,e⟩ := Finset.mem_image.mp member
      exact ⟨k,e.symm⟩
    have solve (i) (hi : i ∈ S) (u v) (hu : u ∈ T) (hv : v ∈ T) (dif : u ≠ v) :
        Wins N (S.erase i) p (fun r s => merge u v (a r s))
          (fun r s => merge u v (b r s)) := by
      have c1 := Finset.card_erase_of_mem hi
      have c2 := Finset.card_erase_of_mem hu
      have many : 3 ≤ T.card := by
        have sub : Finset.univ.image (a i) ⊆ T := by
          intro z hz
          obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
          exact (cov i hi j).1
        simpa [Finset.card_image_of_injective _ (inj i hi).1] using Finset.card_le_card sub
      refine ih _ (T.erase u) _ _ (by omega) (Finset.card_pos.mp (by omega)) (by omega) ?_
      · have mem {z} (hz : z ∈ T) : merge u v z ∈ T.erase u := by
          apply Finset.mem_erase.mpr
          unfold merge
          split
          · exact ⟨dif.symm,hv⟩
          · exact ⟨by assumption,hz⟩
        intro r hr t
        have h := cov r (Finset.mem_erase.mp hr).2 t
        exact ⟨mem h.1,mem h.2⟩
    have rigid (i) (hi : i ∈ S) : NoPair a b i := by
      have small (j k) (before : p i j < p i k) :
          (a i j = b i j → a i k ≠ b i k) ∧ (a i j = b i k → a i k ≠ b i j) := by
        have dif : a i j ≠ a i k := fun m => Nat.ne_of_lt before (congrArg (p i) ((inj i hi).1 m))
        have less := solve i hi _ _ (cov i hi j).1 (cov i hi k).1 dif
        exact ⟨fun q e => bad (st_flexible_delete sp hi before q e dif less),
          fun q e => bad (st_opposite_delete sp hi before e q dif less)⟩
      intro j k d
      rcases sp.2 i j i k (.inr d) with l|l
      · exact small j k (by omega)
      · have q := small k j (by omega)
        exact ⟨fun e e' => q.1 e' e,fun e e' => q.2 e' e⟩
    have cut (i) (hi : i ∈ S) (j k) (before : p i j < p i k) (dif : b i j ≠ a i k) :
        ∃ r ∈ S.erase i, ∃ s, p i j < p r s ∧ p r s < p i k := by
      by_contra clear
      exact bad (st_clear_pair sp hi before dif (Finset.erase_subset i S)
        (Finset.notMem_erase i S) clear (solve i hi _ _ (cov i hi j).2 (cov i hi k).1 dif))
    obtain ⟨i,hi,r,hr,mix⟩ := mixing sp bad ne rigid cut
    have few : ({i,r} : Finset I).card < S.card := by
      rw [Finset.card_pair mix.1]
      omega
    obtain ⟨z,hz,other⟩ := Finset.exists_mem_notMem_of_card_lt_card few
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at other
    have im : i ∈ S.erase z := Finset.mem_erase.mpr ⟨Ne.symm other.1,hi⟩
    have rm : r ∈ S.erase z := Finset.mem_erase.mpr ⟨Ne.symm other.2,hr⟩
    have sub := Finset.erase_subset z S
    have exact' : Covers (S.erase z) T a b := fun u hu => cov u (sub hu)
    have bound := minimal _ ⟨i,im⟩ (Finset.erase_ssubset hz) T exact'
    have eq : T.card = (S.erase z).card + 2 := by
      have := Finset.card_erase_of_mem hz
      omega
    apply extend sub
    refine claim N _ T p a b eq exact' sp (fun u hu => inj u (sub hu)) ?_
      (fun u hu => rigid u (sub hu)) ⟨i,im,r,rm,mix⟩
    intro U un incl
    exact minimal U un ⟨Finset.Subset.trans incl sub,
      fun h => Finset.notMem_erase z S (incl (h hz))⟩

theorem st_interrupted_of_tight_interlace (claim : TightInterlace) : STSplice.Hard := by
  intro I A N S T p a b ne count cov sp _ _ _ _
  exact st_gain_of_tight_interlace claim sp S.card S T a b le_rfl ne (by omega) cov
