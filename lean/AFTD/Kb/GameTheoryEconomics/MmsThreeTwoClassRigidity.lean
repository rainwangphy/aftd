import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks

/-!
# mms_three_two_class_rigidity

Topic: fair_division   Node: 512f0040bfef

Provenance: original. Related work: OP-4106, arXiv:2612.31277 §4. Structural refinement of the three-agent cut problem of arXiv:2502.05141, Lemma 2. Experiments 74378,74737. Two protected classes per missing agent arise after allocating some of the other agents.

Let three agents have arbitrary winning predicates on finite subsets of a common ground set. Give each agent two disjoint classes with the property that, for every class and every split of it into two complementary parts, at least one part wins for its owner. If there is no choice of three pairwise disjoint winning sets, one per agent, then for every pair of agents i,j (possibly equal) and every set S winning for i, its intersection with some class of j wins for j.
-/

theorem mms_three_two_class_rigidity {α : Type} [DecidableEq α]
    {W : Fin 3 → Finset α → Prop} {C : Fin 3 → Fin 2 → Finset α}
    (cut : mms_cut_blocks W C)
    (fail : ¬ ∃ X : Fin 3 → Finset α, (∀ i, W i (X i)) ∧
      Pairwise (fun i j => Disjoint (X i) (X j))) :
    ∀ i j S, W i S → ∃ b, W j (C j b ∩ S) := by
  classical
  have no {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      {P Q R : Finset α} (p : W i P) (q : W j Q) (r : W k R)
      (pq : Disjoint P Q) (pr : Disjoint P R) (qr : Disjoint Q R) : False := by
    have cases (l : Fin 3) : l = i ∨ l = j ∨ l = k := by omega
    let X (l : Fin 3) := if l = i then P else if l = j then Q else R
    have a : X i = P := by simp [X]
    have b : X j = Q := by simp [X,ij.symm]
    have c : X k = R := by simp [X,ik.symm,jk.symm]
    apply fail
    refine ⟨X,fun l => ?_,fun l m lm => ?_⟩
    · rcases cases l with rfl|rfl|rfl <;> simp_all only
    · rcases cases l with hl|hl|hl <;> rcases cases m with hm|hm|hm <;>
        rw [hl,hm] at lm ⊢ <;> simp only [a,b,c] <;>
        first | exact (lm rfl).elim | assumption | exact pq.symm | exact pr.symm | exact qr.symm
  have split (k : Fin 3) (t : Fin 2) (j : Fin 3) :
      ∃ (Q : Finset α) (u : Fin 2), Q ⊆ C k t ∧ W k Q ∧ Disjoint Q (C j u) := by
    rcases (cut k).2 t (C j 0) with q|q
    · exact ⟨_,1,Finset.inter_subset_left,q,
        Disjoint.mono_left Finset.inter_subset_right ((cut j).1 (by decide : (0 : Fin 2) ≠ 1))⟩
    exact ⟨_,0,Finset.sdiff_subset,q,Finset.sdiff_disjoint⟩
  have isolated {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      {P : Finset α} (p : W i P) {t : Fin 2} (d : Disjoint P (C k t)) :
      ∃ b, W j (C j b ∩ P) := by
    obtain ⟨Q,b,hq,q,dq⟩ := split k t j
    refine ⟨b,((cut j).2 b P).resolve_right ?_⟩
    exact fun w => no ik ij jk.symm p q w (Disjoint.mono_right hq d)
      Finset.disjoint_sdiff (Disjoint.mono_right Finset.sdiff_subset dq)
  have confined {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      {P : Finset α} (p : W i P) {a} (s : P ⊆ C i a) :
      ∃ b, W j (C j b ∩ P) := by
    choose Q u hq q dq using fun t => split k t j
    choose L x hl l dl using fun t => split j (u t) i
    have stop (t) (A : Finset α) (da : A ⊆ C i (x t)) (wa : W i A) (e : Disjoint A (Q t)) :
        False :=
      no ik ij jk.symm wa (q t) (l t) e
        (Disjoint.mono_left da (dl t).symm) (Disjoint.mono_right (hl t) (dq t))
    have hx (t) : W i (C i (x t) ∩ Q t) :=
      ((cut i).2 _ _).resolve_right fun w => stop t _ Finset.sdiff_subset w Finset.sdiff_disjoint
    have ne : x 0 ≠ x 1 := by
      intro eq
      have ds : Disjoint (Q 0) (Q 1) :=
        Disjoint.mono (hq 0) (hq 1) ((cut k).1 (by decide : (0 : Fin 2) ≠ 1))
      exact stop 1 _ (by rw [← eq]; exact Finset.inter_subset_left) (hx 0)
        (Disjoint.mono_left Finset.inter_subset_right ds)
    obtain ⟨t,ht⟩ : ∃ t, a ≠ x t := by
      by_cases e : a = x 0
      · exact ⟨1, e ▸ ne⟩
      exact ⟨0,e⟩
    obtain ⟨c,r⟩ := isolated ik ij jk.symm (hx t)
      (Disjoint.mono_left Finset.inter_subset_right (dq t))
    refine ⟨u t, ((cut j).2 (u t) P).resolve_right ?_⟩
    exact fun w => no ik ij jk.symm p r w
      (Disjoint.mono s (Finset.inter_subset_right.trans Finset.inter_subset_left) ((cut i).1 ht))
      Finset.disjoint_sdiff (Disjoint.mono
        (Finset.inter_subset_right.trans Finset.inter_subset_right) Finset.sdiff_subset (dq t))
  intro i j S w
  obtain ⟨k,ik,jk⟩ : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨h,ih,kh⟩ : ∃ h : Fin 3, i ≠ h ∧ k ≠ h := by
    fin_cases i <;> fin_cases k <;> decide
  by_cases e : i = j
  · subst j
    by_contra! bad
    have wins (b : Fin 2) : W i (C i b \ S) := ((cut i).2 b S).resolve_left (bad b)
    obtain ⟨_,u⟩ := confined ik ih kh (wins 0) Finset.sdiff_subset
    obtain ⟨_,v⟩ := confined ih ik kh.symm (wins 1) Finset.sdiff_subset
    exact no ik ih kh w u v
      (Disjoint.mono_right Finset.inter_subset_right Finset.disjoint_sdiff)
      (Disjoint.mono_right Finset.inter_subset_right Finset.disjoint_sdiff)
      (Disjoint.mono (Finset.inter_subset_right.trans Finset.sdiff_subset)
        (Finset.inter_subset_right.trans Finset.sdiff_subset)
        ((cut i).1 (by decide : (0 : Fin 2) ≠ 1)))
  by_contra! bad
  have wins (b : Fin 2) : W j (C j b \ S) := ((cut j).2 b S).resolve_left (bad b)
  obtain ⟨_,v⟩ := confined jk (Ne.symm e) ik.symm (wins 1) Finset.sdiff_subset
  exact no e ik jk w (wins 0) v Finset.disjoint_sdiff
    (Disjoint.mono_right Finset.inter_subset_right Finset.disjoint_sdiff)
    (Disjoint.mono Finset.sdiff_subset (Finset.inter_subset_right.trans Finset.sdiff_subset)
      ((cut j).1 (by decide : (0 : Fin 2) ≠ 1)))
