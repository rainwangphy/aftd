import AFTD.Prelude
import AFTD.Kb.Tcs.UlamCommonOrderCore
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_transitive_growth

Topic: combinatorics   Node: 153cb072aa5c

Provenance: helper lemma. IN-3731, helper for ulam_anticode_conjecture. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 §6 Problem 2. Finite form of a bound on Ulam anticodes with transitive automorphism group on the alphabet. Experiments 97850 and 97852 test numerical effectiveness.

Let t=n−d, L=(r−1)h. Assume k≤h, h!≥D binom(n,h), k!≥D binom(L,k), L²≤nc and h+k+c≤t+1. Then a diameter-d family preserved by a transitive group of relabelings has size at most n!/D^r.
-/

namespace UGrow
open Finset UBound
lemma low {n c : ℕ} (hn : 0 < n) (F : Fam n)
    (tr : ∀ x y : Fin n, ∃ g : Word n, g x = y ∧ ∀ a ∈ F, a.trans g ∈ F)
    (S : Pool n) (small : S.card * S.card ≤ n * c) :
    ∃ g : Word n, (∀ a ∈ F, a.trans g ∈ F) ∧ (S ∩ S.image g).card ≤ c := by
  classical
  let H := (univ : Fam n).filter fun g => ∀ a ∈ F, a.trans g ∈ F
  let z : Fin n := ⟨0, hn⟩
  have ne : H.Nonempty := by
    obtain ⟨g, _, hg⟩ := tr z z
    exact ⟨g, mem_filter.mpr ⟨mem_univ _, hg⟩⟩
  let hits (x : Fin n) := H.filter fun g : Word n => x ∈ S.image g
  have one (x y : Fin n) : (hits x).card ≤ (hits y).card := by
    obtain ⟨ρ, xy, keep⟩ := tr x y
    apply card_le_card_of_injOn (fun g : Word n => g.trans ρ)
    · intro g hg
      obtain ⟨gh, gx⟩ := mem_filter.mp hg
      obtain ⟨i, hi, gi⟩ := mem_image.mp gx
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_image.mpr ⟨i, hi, ?_⟩⟩
      · intro a ha
        exact keep (a.trans g) ((mem_filter.mp gh).2 a ha)
      · change ρ (g i) = y
        rw [gi, xy]
    intro g _ h _ eq
    apply Equiv.ext
    intro i
    exact ρ.injective (congrArg (fun k : Word n => k i) eq)
  let m := (hits z).card
  have inc (R : Pool n) : (∑ g ∈ H, (R ∩ S.image g).card) = R.card * m := by
    calc
      _ = ∑ g ∈ H, (R.filter fun x => x ∈ S.image g).card := by
        simp only [filter_mem_eq_inter]
      _ = ∑ x ∈ R, (hits x).card := by
        simp only [hits, card_filter]
        exact sum_comm
      _ = ∑ _x ∈ R, m := sum_congr rfl fun x _ => le_antisymm (one x z) (one z x)
      _ = _ := by simp
  have whole : n * m = H.card * S.card := by
    calc
      n * m = ∑ g ∈ H, (S.image g).card := by
        simpa only [univ_inter, card_univ, Fintype.card_fin] using (inc univ).symm
      _ = ∑ _g ∈ H, S.card := sum_congr rfl fun g _ => card_image_of_injective _ g.injective
      _ = _ := by simp
  have bound : S.card * m ≤ H.card * c := by
    apply Nat.le_of_mul_le_mul_left _ hn
    calc
      n * (S.card * m) = S.card * (n * m) := mul_left_comm _ _ _
      _ = S.card * (H.card * S.card) := by rw [whole]
      _ = H.card * (S.card * S.card) := mul_left_comm _ _ _
      _ ≤ H.card * (n * c) := Nat.mul_le_mul_left _ small
      _ = n * (H.card * c) := mul_left_comm _ _ _
  by_contra! no
  apply bound.not_gt
  calc
    H.card * c = ∑ _g ∈ H, c := by simp
    _ < ∑ g ∈ H, (S ∩ S.image g).card :=
      sum_lt_sum_of_nonempty ne fun g hg => no g (mem_filter.mp hg).2
    _ = S.card * m := inc S

lemma carry {n t h : ℕ} {F : Fam n} {S : Pool n} {a g : Word n}
    (keep : ∀ q ∈ F, q.trans g ∈ F) (core : Core F t h S a) :
    Core F t h (S.image g) (a.trans g) := by
  intro q qf
  let f : Word n → Word n := fun w => w.trans g
  have inj : Function.Injective f := by
    intro u v e
    exact Equiv.ext fun i => g.injective (congrArg (fun w : Word n => w i) e)
  have eq : F.image f = F := eq_of_subset_of_card_le (image_subset_iff.mpr keep)
    (card_image_of_injective F inj).ge
  obtain ⟨p,pf,rfl⟩ := mem_image.mp (show q ∈ F.image f by rw [eq]; exact qf)
  obtain ⟨V,vs,sz,agree⟩ := core p pf
  refine ⟨V.image g,image_mono g vs,by rwa [card_image_of_injective _ g.injective],?_⟩
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  simpa only [f,pos,Equiv.symm_trans_apply,Equiv.symm_apply_apply] using agree u hu v hv

end UGrow
open UBound Finset

theorem ulam_transitive_growth {n d t h k c r D : ℕ} (hn : 0 < n) (size : n = d+t)
    (F : Fam n) (ok : Anti F d)
    (tr : ∀ x y : Fin n, ∃ g : Word n, g x = y ∧ ∀ a ∈ F, a.trans g ∈ F)
    (cost : n.choose h * D ≤ h.factorial) (kh : k ≤ h)
    (short : ((r-1)*h).choose k * D ≤ k.factorial)
    (room : (r-1)*h * ((r-1)*h) ≤ n*c) (threshold : h+k+c ≤ t+1) :
    F.card * D^r ≤ n.factorial := by
  by_contra! big
  obtain ⟨S,sz,⟨a,_,hit⟩,other⟩ := ulam_common_order_core size F ok cost big
  obtain ⟨g,keep,few⟩ := UGrow.low hn F tr S ((Nat.mul_le_mul sz sz).trans room)
  have cost' : (S.image g).card.choose k * D ≤ k.factorial := by
    rw [card_image_of_injective _ g.injective]
    exact (Nat.mul_le_mul_right _ (Nat.choose_le_choose k sz)).trans short
  have moved := UGrow.carry (t:=t) (h:=h) (S:=S) (a:=a) keep hit
  have spill := other _ _ k kh cost' moved
  omega
