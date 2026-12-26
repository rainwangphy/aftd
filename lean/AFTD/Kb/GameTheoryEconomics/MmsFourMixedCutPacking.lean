import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsThreeTightReplacement
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks

/-!
# mms_four_mixed_cut_packing

Topic: fair_division   Node: 66e46d8fc86e

Provenance: helper lemma. OP-4106, IN-2838, session 1 of subadditive_half_mms_five. Compare arXiv:2502.05141 Lemma 3 and arXiv:2612.31277 §4. The mixed benchmark is used after removing a first bundle.

Each of three agents has three pairwise disjoint classes, and a fourth has four pairwise disjoint classes. For each agent and each split of any of their classes, one of the two parts wins for that agent. Then the four agents have pairwise disjoint winning sets.
-/

namespace MmsReserveFour
open Finset
variable {α : Type} [DecidableEq α]

def Good (W : Fin 3 → Finset α → Prop) (R : Finset α → Prop) : Prop :=
  ∃ (X : Fin 3 → Finset α) (Y : Finset α), (∀ i, W i (X i)) ∧ R Y ∧
    Pairwise (fun i j => Disjoint (X i) (X j)) ∧ ∀ i, Disjoint (X i) Y

omit [DecidableEq α] in
theorem finish {W : Fin 3 → Finset α → Prop} {R : Finset α → Prop}
    {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {X Y Z L : Finset α} (x : W i X) (y : W j Y) (z : W k Z) (l : R L)
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z)
    (xl : Disjoint X L) (yl : Disjoint Y L) (zl : Disjoint Z L) : Good W R := by
  let F := fun t => if t = i then X else if t = j then Y else Z
  have fx : F i = X := by simp [F]
  have fy : F j = Y := by simp [F,ij.symm]
  have fz : F k = Z := by simp [F,ik.symm,jk.symm]
  have cases (p : Fin 3) : p = i ∨ p = j ∨ p = k := by omega
  refine ⟨F,L,?_,l,?_,?_⟩
  · intro p
    rcases cases p with rfl|rfl|rfl <;> simp_all only
  · intro p q h
    rcases cases p with e|e|e <;> rcases cases q with f|f|f <;>
      rw [e,f] at h ⊢ <;> simp only [fx,fy,fz] <;>
      first | exact (h rfl).elim | assumption | exact xy.symm | exact xz.symm | exact yz.symm
  · intro p
    rcases cases p with h|h|h <;> simp [h,fx,fy,fz,xl,yl,zl]

theorem pair {P Q : Fin 3 → Prop} (h : ∀ i, P i ∨ Q i) :
    (∃ i j, i ≠ j ∧ P i ∧ P j) ∨ (∃ i j, i ≠ j ∧ Q i ∧ Q j) := by
  rcases h 0 with a|a <;> rcases h 1 with b|b <;> rcases h 2 with c|c <;>
    first | exact .inl ⟨0,1,by decide,a,b⟩ | exact .inr ⟨0,1,by decide,a,b⟩
          | exact .inl ⟨0,2,by decide,a,c⟩ | exact .inr ⟨0,2,by decide,a,c⟩
          | exact .inl ⟨1,2,by decide,b,c⟩ | exact .inr ⟨1,2,by decide,b,c⟩

theorem reserve {W : Fin 3 → Finset α → Prop} {R : Finset α → Prop}
    {C : Fin 3 → Fin 3 → Finset α} {D : Finset α}
    (cut : mms_cut_blocks W C) (cr : ∀ S, R (D ∩ S) ∨ R (D \ S))
    {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {S T U : Finset α} (w : W i S) (v : W i T) (h : W j U)
    (st : Disjoint S T) (su : Disjoint S U) (tu : Disjoint T U)
    (sd : Disjoint S D) (td : Disjoint T D) (ud : Disjoint U D) : Good W R := by
  classical
  by_contra bad
  let M := S ∪ (T ∪ U)
  have md : Disjoint M D := disjoint_union_left.mpr ⟨sd,disjoint_union_left.mpr ⟨td,ud⟩⟩
  apply mms_three_tight_replacement W C M (fun i => (cut i).1) _ _ i j k ij ik jk S T U
    subset_union_left (subset_union_left.trans subset_union_right)
    (subset_union_right.trans subset_union_right) w v h st su tu
  · intro p q l pq pl ql A B F a b c x y z ab af bf
    have rd : R D := by
      rcases cr ∅ with w'|w'
      · exact False.elim (bad (finish pq pl ql x y z w' ab af bf (by simp) (by simp) (by simp)))
      simpa using w'
    exact bad (finish pq pl ql x y z rd ab af bf (Disjoint.mono_left a md)
      (Disjoint.mono_left b md) (Disjoint.mono_left c md))
  · intro p q l pq pl ql A B a b x y ab
    rcases pair ((cut l).2 · (A ∪ B)) with ok | ⟨m,n,ne,e,f⟩
    · exact ok
    exfalso
    have ad := Disjoint.mono_left a md
    have bd := Disjoint.mono_left b md
    have da (r) : Disjoint A (C l r \ (A ∪ B)) :=
      Disjoint.mono_left subset_union_left sdiff_disjoint.symm
    have db (r) : Disjoint B (C l r \ (A ∪ B)) :=
      Disjoint.mono_left subset_union_right sdiff_disjoint.symm
    rcases cr (C l m) with r|r
    · exact bad (finish pq pl ql x y f r ab (da n) (db n)
        (Disjoint.mono_right inter_subset_left ad) (Disjoint.mono_right inter_subset_left bd)
        (Disjoint.mono sdiff_subset inter_subset_right ((cut l).1 ne.symm)))
    · exact bad (finish pq pl ql x y e r ab (da m) (db m)
        (Disjoint.mono_right sdiff_subset ad) (Disjoint.mono_right sdiff_subset bd)
        (Disjoint.mono_left sdiff_subset sdiff_disjoint.symm))

lemma two {W : Fin 3 → Finset α → Prop} {C : Fin 3 → Fin 3 → Finset α}
    (cut : mms_cut_blocks W C) (i : Fin 3) (P Q : Finset α) (pq : Disjoint P Q) :
    ∃ (S T : Finset α), W i S ∧ W i T ∧ Disjoint S T ∧
      ((Disjoint S P ∧ Disjoint T P) ∨ (Disjoint S Q ∧ Disjoint T Q)) := by
  rcases pair ((cut i).2 · P) with ⟨a,b,n,s,t⟩|⟨a,b,n,s,t⟩
  · exact ⟨_,_,s,t,Disjoint.mono inter_subset_left inter_subset_left ((cut i).1 n),
      Or.inr ⟨Disjoint.mono_left inter_subset_right pq,Disjoint.mono_left inter_subset_right pq⟩⟩
  · exact ⟨_,_,s,t,Disjoint.mono sdiff_subset sdiff_subset ((cut i).1 n),
      Or.inl ⟨sdiff_disjoint,sdiff_disjoint⟩⟩

lemma start {W : Fin 3 → Finset α → Prop} {R : Finset α → Prop}
    {C : Fin 3 → Fin 3 → Finset α} {D E : Finset α}
    (cut : mms_cut_blocks W C) (cd : ∀ S, R (D ∩ S) ∨ R (D \ S))
    (ce : ∀ S, R (E ∩ S) ∨ R (E \ S)) (de : Disjoint D E)
    {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {A B : Finset α} (a : W i A) (b : W i B) (ab : Disjoint A B)
    (aa : Disjoint A (D ∪ E)) (bb : Disjoint B (D ∪ E)) : Good W R := by
  obtain ⟨ad,ae⟩ := disjoint_union_right.mp aa
  obtain ⟨bd,be⟩ := disjoint_union_right.mp bb
  have h : Disjoint (A ∪ D) (B ∪ E) := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨ab,ae⟩,disjoint_union_right.mpr ⟨bd.symm,de⟩⟩
  obtain ⟨S,T,s,t,st,⟨hs,ht⟩|⟨hs,ht⟩⟩ := two cut j _ _ h
  · obtain ⟨sa,sd⟩ := disjoint_union_right.mp hs
    obtain ⟨ta,td⟩ := disjoint_union_right.mp ht
    exact reserve cut cd ij.symm jk ik s t a st sa ta sd td ad
  · obtain ⟨sb,se⟩ := disjoint_union_right.mp hs
    obtain ⟨tb,te⟩ := disjoint_union_right.mp ht
    exact reserve cut ce ij.symm jk ik s t b st sb tb se te be

end MmsReserveFour
open MmsReserveFour Finset

theorem mms_four_mixed_cut_packing {α : Type} [DecidableEq α]
    {W : Fin 3 → Finset α → Prop} {R : Finset α → Prop}
    {C : Fin 3 → Fin 3 → Finset α} {D : Fin 4 → Finset α}
    (cut : mms_cut_blocks W C) (dd : Pairwise fun i j => Disjoint (D i) (D j))
    (cr : ∀ j S, R (D j ∩ S) ∨ R (D j \ S)) :
    ∃ (X : Fin 3 → Finset α) (Y : Finset α), (∀ i, W i (X i)) ∧ R Y ∧
      Pairwise (fun i j => Disjoint (X i) (X j)) ∧ ∀ i, Disjoint (X i) Y := by
  have h : Disjoint (D 0 ∪ D 1) (D 2 ∪ D 3) := by
    simp only [disjoint_union_left, disjoint_union_right]
    exact ⟨⟨dd (by decide),dd (by decide)⟩,dd (by decide),dd (by decide)⟩
  obtain ⟨S,T,s,t,st,⟨p,q⟩|⟨p,q⟩⟩ := two cut 0 _ _ h
  · exact start (i := 0) (j := 1) (k := 2) cut (cr 0) (cr 1) (dd (by decide))
      (by decide) (by decide) (by decide) s t st p q
  · exact start (i := 0) (j := 1) (k := 2) cut (cr 2) (cr 3) (dd (by decide))
      (by decide) (by decide) (by decide) s t st p q
