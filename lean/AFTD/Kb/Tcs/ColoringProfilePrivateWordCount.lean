import AFTD.Prelude

/-!
# coloring_profile_private_word_count

Topic: information   Node: 500280867361

Provenance: helper lemma. OP-4154, IN-2599. Counting sunflower traces for coloring profiles (arXiv:2612.27023). Direct slot construction for op_4154_sunflower_trace_count, following the decomposition proposed in memory 74450 and tested in experiments 74410 and 74411.

Given a finite set of slots with an alphabet of size d for each slot, the number of assignments of private words of total length k is d^k times the number of weak compositions of k into that many slots. This includes an empty set of slots.
-/

open Finset
set_option maxHeartbeats 2200000
set_option maxRecDepth 2200
noncomputable section
namespace TraceSlots
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} {k : ℕ}

abbrev Code (X : ι → Type) (k : ℕ) :=
  Σ m : ↥((univ : Finset ι).finsuppAntidiag k), (i : ι) → Fin (m.val i) → X i

def unpack (p : Code X k) (i : ι) := List.ofFn (p.2 i)

lemma unpack_total (p : Code X k) : ∑ i, (unpack p i).length = k := by
  simp only [unpack,List.length_ofFn]
  exact (mem_finsuppAntidiag.mp p.1.property).1

lemma unpack_injective : Function.Injective (unpack (X:=X) (k:=k)) := by
  rintro ⟨m,u⟩ ⟨l,v⟩ h
  have e : m = l := by
    apply Subtype.ext
    ext i
    simpa only [unpack,List.length_ofFn] using congrArg List.length (congrFun h i)
  subst l
  have : u = v := funext fun i => List.ofFn_inj.mp (congrFun h i)
  rw [this]

lemma pack (l : (i : ι) → List (X i)) (h : ∑ i, (l i).length = k) :
    ∃ p : Code X k, unpack p = l := by
  let m : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (l i).length)
  have e (i) : m i = (l i).length := by simp [m]
  have hm : m ∈ (univ : Finset ι).finsuppAntidiag k :=
    mem_finsuppAntidiag.mpr ⟨by simp only [e,h],subset_univ _⟩
  refine ⟨⟨⟨m,hm⟩,fun i => fun r => (l i).get (Fin.cast (e i) r)⟩,?_⟩
  funext i
  change List.ofFn (fun r : Fin (m i) => (l i).get (Fin.cast (e i) r)) = l i
  generalize_proofs eq
  generalize m i = a at eq ⊢
  subst a
  exact List.ofFn_get _

end TraceSlots
end

theorem coloring_profile_private_word_count {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : ι → Type) [∀ i, Fintype (X i)] (k d : ℕ) (h : ∀ i, Fintype.card (X i) = d) :
    Fintype.card (TraceSlots.Code X k) =
      d^k * Nat.choose (Fintype.card ι + k - 1) k := by
  unfold TraceSlots.Code
  rw [Fintype.card_sigma]
  have each (m : ↥((univ : Finset ι).finsuppAntidiag k)) :
      Fintype.card ((i : ι) → Fin (m.val i) → X i) = d^k := by
    rw [Fintype.card_pi]
    simp_rw [Fintype.card_fun,h,Fintype.card_fin]
    rw [prod_pow_eq_pow_sum,(mem_finsuppAntidiag.mp m.property).1]
  simp_rw [each]
  rw [sum_const,card_univ,Fintype.card_coe,card_finsuppAntidiag_nat_eq_choose,card_univ,
    smul_eq_mul,mul_comm]
