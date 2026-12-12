import AFTD.Prelude
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.LuDyadicLift
import AFTD.Kb.Tcs.LuSignedTraceGirth
import AFTD.Kb.Tcs.LuTransferAppend

/-!
# lu_odd_doubling

Topic: graphs   Node: 8c75fdd81466

Provenance: helper lemma. Signed variant of the odd doubling argument in https://mathdiscoveries.org/results/lazebnik-ustimenko (2026-12-07, Proposition 15).

Over any field, an odd word w of nonzero increments with diagonal difference divisible by X to the length of w yields another such word of twice the length.
-/

namespace LUJac
open Polynomial
variable {F E : Type} [Field F] [Field E]

inductive Weave : List F → List F → Prop
  | last (a : F) : Weave [a] [a,1]
  | pair (a b : F) {u v : List F} (h : Weave u v) :
      Weave (a::b::u) (a::1::b::(-1)::v)

theorem weave_exists (u : List F) (hl : Odd u.length) : ∃ v, Weave u v := by
  match u with
  | [] => simp at hl
  | [a] => exact ⟨_,.last a⟩
  | a::b::u =>
    obtain ⟨v,hv⟩ := weave_exists u (by
      obtain ⟨m,hm⟩ := hl
      simp only [List.length_cons] at hm
      exact ⟨m-1,by omega⟩)
    exact ⟨_,.pair a b hv⟩

theorem weave_stats {u v : List F} (h : Weave u v) (hz : ∀ a ∈ u, a ≠ 0) :
    v.length = 2*u.length ∧ ∀ a ∈ v, a ≠ 0 := by
  induction h with
  | last a => simpa using hz
  | pair a b h ih =>
    simp only [List.forall_mem_cons] at hz
    obtain ⟨hl,hv⟩ := ih hz.2.2
    simp only [List.length_cons,List.forall_mem_cons]
    exact ⟨by omega,hz.1,one_ne_zero,hz.2.1,neg_ne_zero.mpr one_ne_zero,hv⟩

noncomputable def J (i : E) : Matrix (Fin 2) (Fin 2) E[X] := !![C i,0;-1,-X]

theorem weave_sim {u v : List F} (h : Weave u v) (i : E) (hi : i^2 = -1)
    (f g : F[X] →+* E[X]) (hs : ∀ a, f (C a) = g (C a)) (hf : f X = C i * X^2) (hg : g X = X) :
    LUWalk.twist E[X] * f.mapMatrix (lu_transfer u) * J i =
      C i • (J i * (LUWalk.twist E[X] * g.mapMatrix (lu_transfer v))) := by
  have hi' : (C i)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
  induction h with
  | last a =>
    apply Matrix.ext; intro k l
    fin_cases k <;> fin_cases l <;>
      simp [lu_transfer,LUWalk.twist,J,RingHom.mapMatrix_apply,Matrix.mul_apply,Matrix.vecMul,dotProduct,
        Fin.sum_univ_two,hf,hg,hs] <;> ring_nf <;> rw [hi'] <;> ring
  | @pair a b u v h ih =>
    have he : f.mapMatrix (lu_transfer [a,b]) * J i =
        J i * g.mapMatrix (lu_transfer [a,1,b,-1]) := by
      apply Matrix.ext; intro k l
      fin_cases k <;> fin_cases l <;>
        simp [lu_transfer,J,RingHom.mapMatrix_apply,Matrix.mul_apply,
          Fin.sum_univ_two,hf,hg,hs] <;> ring_nf <;> try rw [hi']
      all_goals
        try rw [show (C i)^3 = -C i by rw [pow_succ,hi',neg_one_mul]]
        ring
    change LUWalk.twist E[X] * f.mapMatrix (lu_transfer ([a,b] ++ u)) * J i =
      C i • (J i * (LUWalk.twist E[X] * g.mapMatrix (lu_transfer ([a,1,b,-1] ++ v))))
    rw [lu_transfer_append,lu_transfer_append,map_mul,map_mul,← Matrix.mul_assoc,Matrix.mul_assoc,
      he,← Matrix.mul_assoc,ih,Matrix.smul_mul]
    simp only [Matrix.mul_assoc]

theorem weave_trace {u v : List F} (h : Weave u v) (i : E) (hi : i^2 = -1)
    (f g : F[X] →+* E[X]) (hs : ∀ a, f (C a) = g (C a)) (hf : f X = C i * X^2) (hg : g X = X) :
    f (lu_transfer u 0 0 - lu_transfer u 1 1) = C i * g (lu_transfer v 0 0 - lu_transfer v 1 1) := by
  have hi0 : i ≠ 0 := by intro e; simp [e] at hi
  have hn : (J i).det ≠ 0 := by simp [J,Matrix.det_fin_two,hi0]
  have he := weave_sim h i hi f g hs hf hg
  rw [← Matrix.mul_smul] at he
  have ht := trace_similar _ _ _ he hn
  rw [Matrix.trace_smul] at ht
  simpa [Matrix.trace_fin_two,LUWalk.twist,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,
    sub_eq_add_neg,RingHom.mapMatrix_apply] using ht
end LUJac

open Polynomial in
theorem lu_odd_doubling {F : Type} [Field F] (w : List F) (hl : Odd w.length)
    (hz : ∀ a ∈ w, a ≠ 0) (ht : X ^ w.length ∣ lu_transfer w 0 0 - lu_transfer w 1 1) :
    ∃ v : List F, v.length = 2*w.length ∧ (∀ a ∈ v, a ≠ 0) ∧
      X ^ v.length ∣ lu_transfer v 0 0 - lu_transfer v 1 1 := by
  obtain ⟨v,hv⟩ := LUJac.weave_exists w hl
  obtain ⟨hlen,hn⟩ := LUJac.weave_stats hv hz
  refine ⟨v,hlen,hn,?_⟩
  let E := AlgebraicClosure F
  let j : F →+* E := algebraMap F E
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : E) (show 0 < 2 by decide)
  have hi0 : i ≠ 0 := by intro e; simp [e] at hi
  let f := eval₂RingHom (C.comp j) (C i * X^2)
  let g := mapRingHom j
  have hf : f X = C i * X^2 := by simp [f]
  have he := LUJac.weave_trace hv i hi f g (by intro a; simp [f,g]) hf (by simp [g])
  have hm := _root_.map_dvd f ht
  rw [he,map_pow,hf,mul_pow,← pow_mul,← hlen] at hm
  have hu := (isUnit_iff_ne_zero.mpr hi0).map (C : E →+* E[X])
  have hd := hu.dvd_mul_left.mp (dvd_trans (dvd_mul_left _ _) hm)
  rw [X_pow_dvd_iff] at hd ⊢
  intro n h
  have h' := hd n h
  change ((lu_transfer v 0 0 - lu_transfer v 1 1).map j).coeff n = 0 at h'
  rw [coeff_map] at h'
  exact j.injective (by rw [h',map_zero])
