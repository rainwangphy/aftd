import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamExtremalReplacement
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamTranslatedReplacement

/-!
# ulam_order_boundary

Topic: combinatorics   Node: 05773b7ccbc8

Provenance: helper lemma. IN-4082, OP-4544. arXiv:2403.02276 Conjecture 1, arXiv:2612.40620 Section 6. Extremal-generator approach using ulam_uniform_order_gap and ulam_extremal_replacement. See state/campaigns/ulam_anticode_conjecture/slices-4082.md. Experiment 104719.

Let 2 ≤ t ≤ n. Suppose P is a nonempty anticode of diameter at most n−t, with membership determined by the relative order on C. Then there are t marks S and a nonempty family D disjoint from P whose membership is determined by the order on C, such that each member of D agrees outside S in absolute positions with some member of P.
-/

set_option maxHeartbeats 1600000
open Finset UBound UChoice UGapSpin UShadow
open Finset UBound UChoice UGapSpin
namespace UShadow

lemma order_exit {n t : ℕ} (ht : 2 ≤ t) (tn : t ≤ n)
    (C : Pool n) (P : Fam n) (ne : P.Nonempty) (sat : ClosedOn C P)
    (anti : Anti P (n-t)) :
    ∃ p ∈ P, ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ p.trans (Equiv.swap x y) ∉ P := by
  classical
  obtain ⟨a,ha⟩ := ne
  let score (v : Word n) := ∑ z ∈ C, pos a z * pos v z
  obtain ⟨p,hp,low⟩ := P.exists_min_image score ⟨a,ha⟩
  have diff : ¬ Same (Fin.revPerm.trans a) p C := by
    intro same
    have high := anti a ha _ (sat p hp _ same)
    have small := reverse_small a ht
    omega
  have aligned : ∃ x ∈ C, ∃ y ∈ C, pos a x < pos a y ∧ pos p x < pos p y := by
    by_contra no
    apply diff
    intro x hx y hy
    change ((a.symm x).rev < (a.symm y).rev ↔ pos p x < pos p y)
    rw [Fin.rev_lt_rev]
    change pos a y < pos a x ↔ pos p x < pos p y
    constructor
    · intro lt
      rcases lt_trichotomy (pos p x) (pos p y) with h|h|h
      · exact h
      · exact (lt.ne (congrArg (pos a) (p.symm.injective (Fin.ext h)).symm)).elim
      exact (no ⟨y,hy,x,hx,lt,h⟩).elim
    intro lt
    rcases lt_trichotomy (pos a y) (pos a x) with h|h|h
    · exact h
    · exact (lt.ne (congrArg (pos p) (a.symm.injective (Fin.ext h)).symm)).elim
    exact (no ⟨x,hx,y,hy,h,lt⟩).elim
  obtain ⟨x,hx,y,hy,axy,pxy⟩ := aligned
  have xy : x ≠ y := fun eq => axy.ne (congrArg (pos a) eq)
  refine ⟨p,hp,x,hx,y,hy,xy,?_⟩
  let b := p.trans (Equiv.swap x y)
  intro hb
  have le := low b hb
  have hy' : y ∈ C.erase x := mem_erase.mpr ⟨xy.symm,hy⟩
  have parts (v : Word n) :
      score v = (∑ z ∈ (C.erase x).erase y, pos a z * pos v z) +
        pos a y * pos v y + pos a x * pos v x := by
    unfold score
    rw [← sum_erase_add C (fun z => pos a z * pos v z) hx,
      ← sum_erase_add (C.erase x) (fun z => pos a z * pos v z) hy']
  have rest : (∑ z ∈ (C.erase x).erase y, pos a z * pos b z) =
      ∑ z ∈ (C.erase x).erase y, pos a z * pos p z := by
    apply sum_congr rfl
    intro z hz
    obtain ⟨zy,hz'⟩ := mem_erase.mp hz
    have zx := (mem_erase.mp hz').1
    change pos a z * pos p (Equiv.swap x y z) = _
    rw [Equiv.swap_apply_of_ne_of_ne zx zy]
  have bx : pos b x = pos p y := congrArg (pos p) (Equiv.swap_apply_left x y)
  have by' : pos b y = pos p x := congrArg (pos p) (Equiv.swap_apply_right x y)
  have strict := mul_add_mul_lt_mul_add_mul axy pxy
  rw [parts p,parts b,rest,bx,by'] at le
  omega

end UShadow
open UShadow

theorem ulam_order_boundary {n t : ℕ} (ht : 2 ≤ t) (tn : t ≤ n)
    (C : Pool n) (P : Fam n) (ne : P.Nonempty) (sat : ClosedOn C P)
    (anti : Anti P (n-t)) :
    ∃ (S : Pool n) (D : Fam n), S.card = t ∧ D.Nonempty ∧ ClosedOn C D ∧
      Disjoint D P ∧ ∀ d ∈ D, ∃ p ∈ P, Agree S p d := by
  classical
  obtain ⟨p,hp,x,hx,y,hy,xy,out⟩ := order_exit ht tn C P ne sat anti
  obtain ⟨S,sub,_,sz⟩ := exists_subsuperset_card_eq (subset_univ ({x,y} : Pool n))
    (show ({x,y} : Pool n).card ≤ t by simpa [xy] using ht)
    (show t ≤ (univ : Pool n).card by simpa using tn)
  let τ := Equiv.swap x y
  let b := p.trans τ
  let D : Fam n := univ.filter fun d => Same d b C
  have mem (d : Word n) : d ∈ D ↔ Same d b C := by simp [D]
  have keep (z : Fin n) (hz : z ∈ C) : τ z ∈ C := by
    by_cases zx : z = x
    · subst z
      simpa [τ] using hy
    by_cases zy : z = y
    · subst z
      simpa [τ] using hx
    rwa [show τ z = z from Equiv.swap_apply_of_ne_of_ne zx zy]
  have undo (z : Fin n) : τ (τ z) = z := by
    change ((Equiv.swap x y).trans (Equiv.swap x y)) z = z
    exact DFunLike.congr_fun (Equiv.swap_swap x y) z
  refine ⟨S,D,sz,⟨b,(mem b).mpr (Same.refl _ _)⟩,?_,?_,?_⟩
  · intro d hd w hw
    exact (mem w).mpr (hw.trans ((mem d).mp hd))
  · refine disjoint_left.mpr ?_
    intro d hd dp
    exact out (sat d dp b ((mem d).mp hd).symm)
  intro d hd
  refine ⟨d.trans τ,sat p hp _ ?_,?_⟩
  · intro i hi j hj
    have co := (mem d).mp hd _ (keep i hi) _ (keep j hj)
    change pos d (τ i) < pos d (τ j) ↔ pos p (τ (τ i)) < pos p (τ (τ j)) at co
    rw [undo,undo] at co
    exact co
  intro z hz
  have zx : z ≠ x := fun eq => hz (sub (by simp [eq]))
  have zy : z ≠ y := fun eq => hz (sub (by simp [eq]))
  change pos d (τ z) = pos d z
  rw [show τ z = z from Equiv.swap_apply_of_ne_of_ne zx zy]
