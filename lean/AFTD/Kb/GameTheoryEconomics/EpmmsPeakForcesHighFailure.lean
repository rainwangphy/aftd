import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsPeakReplacementBlocked
import AFTD.Kb.GameTheoryEconomics.EpmmsObstructingTriple
import AFTD.Kb.GameTheoryEconomics.EpmmsCandidateRedivide
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider

/-!
# epmms_peak_forces_high_failure

Topic: fair_division   Node: 895c63d473a9

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515, Section 6. Compare arXiv:2612.28336, Sections 2–4.

For an extremal Hall obstruction among accepted partitions and every voter i outside its neighborhood, there are three pairwise disjoint bundles A,B,C. All bundles in the least peak are worth at most A to i. B belongs to the extremal peak outside the least peak, has at least three goods, and is worth strictly more than A. C is worth strictly more than B. A fails toward B and B toward C, but A is satisfactory toward C. Voter i rejects A and B. Each voter outside the neighborhood can use a different witness.
-/

set_option maxHeartbeats 2000000
open Finset E3130
namespace E3130
variable {n m : ℕ}
abbrev Slot (n m : ℕ) := Fin n × Goods m
def tag (x : Fin n → Goods m) (k : Fin n) : Slot n m := (k,x k)
lemma tag_inj (x : Fin n → Goods m) : Function.Injective (tag x) :=
  fun _ _ e => congrArg Prod.fst e
lemma tag_eq {x y : Fin n → Goods m} {k : Fin n} (e : y k = x k) :
    tag y k = tag x k := Prod.ext rfl e
noncomputable abbrev votes (u : Fin n → Fin m → ℝ) (b : Slot n m) := voters u b.2
noncomputable def pool (u : Fin n → Fin m → ℝ) : Finset (Finset (Slot n m)) := by
  classical
  exact univ.filter fun P => (∃ x, part x ∧ univ.image (tag x) = P) ∧
    ∀ b ∈ P, (votes u b).Nonempty
lemma member_pool {u : Fin n → Fin m → ℝ} {P : Finset (Slot n m)} :
    P ∈ pool u ↔ (∃ x, part x ∧ univ.image (tag x) = P) ∧
      ∀ b ∈ P, (votes u b).Nonempty := by classical simp [pool]
end E3130

theorem epmms_peak_forces_high_failure {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) {P T K : Finset (Slot n m)}
    (h : crown (votes u) (pool u) P T K)
    (i : Fin n) (hi : i ∉ nb (votes u) T) :
    ∃ A B C, B ∈ T \ K ∧ (∀ z ∈ K, worth (u i) z.2 ≤ worth (u i) A) ∧
      ¬ takes u i A ∧ ¬ takes u i B.2 ∧ barrier (u i) A B.2 C := by
  classical
  have tp := h.2.1.1
  obtain ⟨z,hz,mx⟩ := exists_max_image K (fun b => worth (u i) b.2) h.2.2.2.2.1
  let L := T.erase z ∪ P.filter fun b => worth (u i) b.2 < worth (u i) z.2
  have lp : L ⊆ P.erase z := by
    intro b hb
    rcases mem_union.mp hb with m|hh
    · exact erase_subset_erase z tp m
    obtain ⟨hb,lt⟩ := mem_filter.mp hh
    exact mem_erase.mpr ⟨fun e => lt.ne (congrArg (fun c : Slot n m => worth (u i) c.2) e),hb⟩
  obtain ⟨⟨x,hx,ex⟩,acc⟩ := member_pool.mp h.1
  let F := univ.filter fun k => tag x k ∈ L
  have xp (k) : tag x k ∈ P := by rw [← ex];exact mem_image_of_mem _ (mem_univ _)
  have eq (k) : k ∈ F ↔ tag x k ∈ L := by simp [F]
  obtain ⟨y,hy,fy,ty,sat⟩ := epmms_minimum_squares_divider _ (hu i) x hx F (worth (u i) z.2)
    (fun k kf => le_of_not_gt fun lt => kf ((eq k).mpr (mem_union_right _
      (mem_filter.mpr ⟨xp k,lt⟩))))
  have keep : T.erase z ⊆ univ.image (tag y) := by
    intro b hb
    obtain ⟨k,hk,rfl⟩ := mem_image.mp (show b ∈ univ.image (tag x) by rw [ex]; exact tp (mem_erase.mp hb).2)
    exact mem_image.mpr ⟨k,hk,tag_eq (fy _ ((eq k).mpr (mem_union_left _ hb)))⟩
  obtain ⟨a,af,ra⟩ : ∃ a, a ∉ F ∧ ¬ takes u i (y a) := by
    by_contra! all
    have hq : univ.image (tag y) ∈ pool u := by
      refine member_pool.mpr ⟨⟨y,hy,rfl⟩,?_⟩
      intro b hb
      obtain ⟨k,_,rfl⟩ := mem_image.mp hb
      by_cases kf : k ∈ F
      · rw [tag_eq (fy _ kf)];exact acc _ (xp k)
      exact ⟨i,voter.mpr (all k kf)⟩
    obtain ⟨b,hb,bn,sub⟩ := epmms_peak_replacement_blocked h z hz _ hq keep
    obtain ⟨k,_,rfl⟩ := mem_image.mp hb
    apply hi
    apply sub
    apply voter.mpr
    apply all
    intro kf
    rw [tag_eq (fy _ kf)] at bn
    exact bn (lp ((eq k).mp kf))
  have loc (k) (bad : ¬ ok (u i) (y a) (y k)) : tag y k ∈ T \ K := by
    have kf : k ∈ F := by by_contra h'; exact bad (sat _ af _ h')
    have ne : a ≠ k := by rintro rfl; contradiction
    have high : worth (u i) z.2 < worth (u i) (y k) := by
      by_contra! l
      exact bad (epmms_ok_of_value _ _ _ (l.trans (ty _ af)) (hy.1 _ _ ne))
    have yl : tag y k ∈ L := by rw [tag_eq (fy _ kf)];exact (eq k).mp kf
    refine mem_sdiff.mpr ⟨?_,fun hk => high.not_ge (mx _ hk)⟩
    rcases mem_union.mp yl with hy'|hy'
    · exact (mem_erase.mp hy').2
    exact (high.not_ge (mem_filter.mp hy').2.le).elim
  have rej (k) (bad : ¬ ok (u i) (y a) (y k)) : ¬ takes u i (y k) :=
    fun w => hi (incl (mem_sdiff.mp (loc k bad)).1 (voter.mpr w))
  obtain ⟨b,c,w⟩ := epmms_obstructing_triple u i (hu i) y hy a ra rej
  have bad := w.2.2.2.2.2.2.1
  exact ⟨_,_,_,loc b bad,fun s hs => (mx s hs).trans (ty a af),ra,rej b bad,w⟩
