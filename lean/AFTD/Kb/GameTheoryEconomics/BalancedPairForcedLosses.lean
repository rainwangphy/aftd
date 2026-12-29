import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedPairTightObstruction

/-!
# balanced_pair_forced_losses

Topic: fair_division   Node: 1de31b1e9ff6

Provenance: helper lemma. IN-3256, OP-3985, Balanced Fair Division, arXiv:2612.29275 §7, Appendix B. Strengthens balanced_pair_tight_obstruction for the balanced_pair_single_bad approach. See the packets campaign note.

Suppose each observer has a triple with floor t given by a lower bound on its values for all pairs in that triple. Assume the sum of floors is maximum subject to all row families covering at least twice their size, and take disjoint own pairs in the triples. Suppose two distinct spare items make the same own pair j unsafe for observers i and l, respectively, each of whom strictly prefers every pair in the corresponding extended triple to its own pair. There is a family S of at least two owners containing j and excluding both observers. Every triple containing an S member’s own pair and meeting that member’s floor lies in the union of the own pairs of S. For each attack separately, let α be a floor on the attacking triple for its observer. For every b in S, any triple containing two items drawn from that observer’s own pair and the spares other than the attacking spare has floor β for b only if α minus the observer’s original floor is at most the original floor of b minus β.
-/

open Finset Cover3145
set_option maxHeartbeats 1200000
namespace Spare3256
variable {n m : ℕ} {v : Values n m} {t : Fin n → ℝ}
  {C T : Bundles n m} {i j b : Fin n} {d : Fin m}

def lock (C T : Bundles n m) (i j : Fin n) (d : Fin m) (S : Finset (Fin n)) :=
  j ∈ S ∧ i ∉ S ∧ S.biUnion T ⊆ insert d (S.biUnion C)

def witness (v : Values n m) (C : Bundles n m) (t : Fin n → ℝ) (T : Bundles n m) :=
  ∀ a, C a ⊆ T a ∧ floorBound 2 (v a) (T a) (t a)

def forced (v : Values n m) (C : Bundles n m) (t : Fin n → ℝ) (i j : Fin n)
    (d : Fin m) (b : Fin n) :=
  ∃ T, witness v C t T ∧ ∀ S, lock C T i j d S → b ∈ S

def outside (C : Bundles n m) (i : Fin n) (d : Fin m) (P : Finset (Fin m)) :=
  P.card = 2 ∧ d ∉ P ∧ ∀ a, a ≠ i → Disjoint P (C a)

def loss (v : Values n m) (C : Bundles n m) (t : Fin n → ℝ)
    (i j : Fin n) (d : Fin m) (b : Fin n) :=
  ∀ X P α β, outside C i d P → P ⊆ X →
    floorBound 2 (v i) (insert d (C j)) α → floorBound 2 (v b) X β →
    α - t i ≤ t b - β

lemma exists_lock (opt : optimalCover 2 v T t) (pc : packed 2 C T)
    (fd : ∀ a, d ∉ C a) (hit : attack 2 v C i j d)
    {U : Bundles n m} (w : witness v C t U) :
    ∃ S, lock C U i j d S := by
  have pu : packed 2 C U := ⟨fun a => ⟨(pc.1 a).1,(w a).1⟩,pc.2⟩
  have ou : optimalCover 2 v U t := by
    refine ⟨⟨fun a => (w a).2, fun A => ?_⟩,opt.2⟩
    simpa only [Cover3145.count pu A] using card_le_card (Cover3145.subset pu A)
  exact constrained ou pu fd hit

lemma exclusion (opt : optimalCover 2 v T t) (pc : packed 2 C T)
    (fd : ∀ a, d ∉ C a) (hit : attack 2 v C i j d) :
    ¬ forced v C t i j d i := by
  rintro ⟨U,w,h⟩
  obtain ⟨S,hs⟩ := exists_lock opt pc fd hit w
  exact hs.2.1 (h S hs)

lemma follow (opt : optimalCover 2 v T t) (pc : packed 2 C T)
    (fd : ∀ a, d ∉ C a) (hit : attack 2 v C i j d)
    (h : forced v C t i j d b) (X : Finset (Fin m))
    (sub : C b ⊆ X) (high : floorBound 2 (v b) X (t b))
    {x : Fin m} (hx : x ∈ X) (ne : x ≠ d) :
    ∃ a, forced v C t i j d a ∧ x ∈ C a := by
  obtain ⟨U,w,f⟩ := h
  let V := Function.update U b X
  have wv : witness v C t V := by
    intro a
    by_cases ab : a = b
    · subst a
      simpa [V] using And.intro sub high
    simpa [V,ab] using w a
  have step (S) (hs : lock C V i j d S) : x ∈ S.biUnion C := by
    have bs : b ∈ S := by
      by_contra off
      apply off
      apply f S
      refine ⟨hs.1,hs.2.1,?_⟩
      intro g hg
      obtain ⟨l,hl,gl⟩ := mem_biUnion.mp hg
      have lb : l ≠ b := by rintro rfl; contradiction
      exact hs.2.2 (mem_biUnion.mpr ⟨l,hl,by simpa [V,lb] using gl⟩)
    have hx' : x ∈ S.biUnion V := mem_biUnion.mpr ⟨b,bs,by simpa [V] using hx⟩
    exact (mem_insert.mp (hs.2.2 hx')).resolve_left ne
  obtain ⟨A,ha⟩ := exists_lock opt pc fd hit wv
  obtain ⟨a,_,xa⟩ := mem_biUnion.mp (step A ha)
  refine ⟨a,⟨V,wv,?_⟩,xa⟩
  intro S hs
  obtain ⟨l,hl,xl⟩ := mem_biUnion.mp (step S hs)
  have al : a = l := by
    by_contra neq
    exact disjoint_left.mp (pc.2 a l neq) xa xl
  rwa [al]

lemma simultaneous (pc : packed 2 C T) (fd : ∀ a, d ∉ C a)
    {U : Bundles n m} {S : Finset (Fin n)}
    (ls : lock C U i j d S) (fb : ∀ A, lock C U i j d A → b ∈ A)
    (w : witness v C t U)
    {X P : Finset (Fin m)} (hp : outside C i d P) (px : P ⊆ X)
    (A : Finset (Fin n)) :
    2 * A.card ≤ (A.biUnion (Function.update (Function.update U b X) i (insert d (C j)))).card := by
  classical
  let V := Function.update (Function.update U b X) i (insert d (C j))
  let D := A.biUnion V
  let B := A.erase i
  let R := B.erase b
  let Z : Finset (Fin m) := if b ∈ B then P else ∅
  have ri : i ∉ R := fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl
  have rb : b ∉ R := notMem_erase _ _
  have zz : Z ⊆ P := by unfold Z; split <;> simp
  have zsub : Z ⊆ D := by
    intro x hx
    by_cases hb : b ∈ B
    · obtain ⟨ne,ha⟩ := mem_erase.mp hb
      exact mem_biUnion.mpr ⟨b,ha,by simpa [V,ne] using px (zz hx)⟩
    simp [Z,hb] at hx
  have zcard : Z.card + 2 * R.card = 2 * B.card := by
    by_cases hb : b ∈ B
    · have := card_erase_add_one hb
      simp only [Z,if_pos hb,hp.1,R]
      omega
    simp [Z,R,hb]
  have dis (W : Finset (Fin n)) (off : i ∉ W) : Disjoint Z (W.biUnion C) := by
    refine disjoint_left.mpr fun x xz hw => ?_
    obtain ⟨a,ha,xa⟩ := mem_biUnion.mp hw
    have ne : a ≠ i := by rintro rfl; contradiction
    exact disjoint_left.mp (hp.2.2 a ne) (zz xz) xa
  have usub : R.biUnion U ⊆ D := by
    intro x hx
    obtain ⟨a,ha,xa⟩ := mem_biUnion.mp hx
    obtain ⟨ab,hb⟩ := mem_erase.mp ha
    obtain ⟨ai,aa⟩ := mem_erase.mp hb
    exact mem_biUnion.mpr ⟨a,aa,by simpa [V,ab,ai] using xa⟩
  have pu : packed 2 C U := ⟨fun a => ⟨(pc.1 a).1,(w a).1⟩,pc.2⟩
  have sub : Z ∪ R.biUnion C ⊆ D :=
    union_subset zsub ((Cover3145.subset pu R).trans usub)
  have size : (Z ∪ R.biUnion C).card = 2 * B.card := by
    rw [card_union_of_disjoint (dis R ri),Cover3145.count pc R,zcard]
  change 2 * A.card ≤ D.card
  by_cases ia : i ∈ A
  · have new : insert d (C j) ⊆ D := fun x hx =>
      mem_biUnion.mpr ⟨i,ia,by simpa [V] using hx⟩
    have fresh : d ∉ Z ∪ R.biUnion C := by
      intro hd
      rcases mem_union.mp hd with h|h
      · exact hp.2.1 (zz h)
      obtain ⟨a,_,ha⟩ := mem_biUnion.mp h
      exact fd a ha
    have small : insert d (Z ∪ R.biUnion C) ⊆ D :=
      insert_subset (new (mem_insert_self _ _)) sub
    by_contra lt
    have eq := eq_of_subset_of_card_le small (by
      rw [card_insert_of_notMem fresh,size]
      have ca : B.card + 1 = A.card := card_erase_add_one ia
      omega)
    apply rb
    have jb : j ∈ R := by
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (C j).card by rw [(pc.1 j).1]; decide)
      have xd : x ≠ d := by rintro rfl; exact fd j hx
      have xz : x ∉ Z := by
        intro h
        exact disjoint_left.mp (dis S ls.2.1) h (mem_biUnion.mpr ⟨j,ls.1,hx⟩)
      have xx : x ∈ insert d (Z ∪ R.biUnion C) := eq.symm ▸ new (mem_insert_of_mem hx)
      obtain ⟨a,ha,xa⟩ := mem_biUnion.mp ((mem_union.mp
        ((mem_insert.mp xx).resolve_left xd)).resolve_left xz)
      have ja : j = a := by
        by_contra ne
        exact disjoint_left.mp (pc.2 j a ne) hx xa
      rwa [ja]
    suffices b ∈ S ∩ R from (mem_inter.mp this).2
    apply fb
    refine ⟨mem_inter.mpr ⟨ls.1,jb⟩,fun h => ri (mem_inter.mp h).2,?_⟩
    intro x hx
    obtain ⟨a,ha,xa⟩ := mem_biUnion.mp hx
    obtain ⟨as',ar⟩ := mem_inter.mp ha
    by_cases xd : x = d
    · exact mem_insert.mpr (Or.inl xd)
    have xs := (mem_insert.mp (ls.2.2 (mem_biUnion.mpr ⟨a,as',xa⟩))).resolve_left xd
    have xx : x ∈ insert d (Z ∪ R.biUnion C) := eq.symm ▸ usub (mem_biUnion.mpr ⟨a,ar,xa⟩)
    have xr := (mem_union.mp ((mem_insert.mp xx).resolve_left xd)).resolve_left
      (fun h => disjoint_left.mp (dis S ls.2.1) h xs)
    exact mem_insert_of_mem (Cover3145.meet pc S R (mem_inter.mpr ⟨xs,xr⟩))
  · have ba : B = A := erase_eq_of_notMem ia
    rw [← ba,← size]
    exact card_le_card sub

lemma pays (opt : optimalCover 2 v T t) (pc : packed 2 C T)
    (fd : ∀ a, d ∉ C a) (hit : attack 2 v C i j d)
    (h : forced v C t i j d b) : loss v C t i j d b := by
  intro X P α β hp px ai ab
  obtain ⟨U,w,f⟩ := h
  obtain ⟨S,ls⟩ := exists_lock opt pc fd hit w
  have bi : b ≠ i := fun eq => ls.2.1 (eq ▸ f S ls)
  let V := Function.update (Function.update U b X) i (insert d (C j))
  let r := fun a => t a + (if a = i then α - t i else 0) + (if a = b then β - t b else 0)
  have bound (a) : floorBound 2 (v a) (V a) (r a) := by
    by_cases ea : a = i
    · subst a
      have ri : r i = α := by simp [r,bi.symm]
      simpa only [V,Function.update_self,ri] using ai
    by_cases eb : a = b
    · subst a
      have rb : r b = β := by simp [r,bi]
      simpa only [V,Function.update_of_ne bi,Function.update_self,rb] using ab
    simpa [r,V,ea,eb] using (w a).2
  have hle := opt.2 V r ⟨bound, simultaneous pc fd ls f w hp px⟩
  simp only [r,sum_add_distrib,sum_ite_eq',mem_univ,if_true] at hle
  linarith

def trap (v : Values n m) (C : Bundles n m) (t : Fin n → ℝ) (S : Finset (Fin n)) :=
  ∀ a ∈ S, ∀ X, C a ⊆ X → floorBound 2 (v a) X (t a) → X ⊆ S.biUnion C
end Spare3256
open Spare3256

theorem balanced_pair_forced_losses {n m : ℕ} {v : Values n m}
    {T C : Bundles n m} {t : Fin n → ℝ} (opt : optimalCover 2 v T t)
    (pc : packed 2 C T) (i l j : Fin n) (d e : Fin m) (ne : d ≠ e)
    (fd : ∀ a, d ∉ C a) (fe : ∀ a, e ∉ C a)
    (ad : attack 2 v C i j d) (ae : attack 2 v C l j e) :
    ∃ S : Finset (Fin n), j ∈ S ∧ i ∉ S ∧ l ∉ S ∧ 2 ≤ S.card ∧
      trap v C t S ∧ ∀ b ∈ S, loss v C t i j d b ∧ loss v C t l j e b := by
  classical
  let S := univ.filter fun b => forced v C t i j d b ∧ forced v C t l j e b
  have mem (a) : a ∈ S ↔ forced v C t i j d a ∧ forced v C t l j e a := by simp [S]
  have w : witness v C t T := fun a => ⟨(pc.1 a).2,opt.1.1 a⟩
  have js : j ∈ S := (mem j).mpr ⟨⟨T,w,fun _ h => h.1⟩,⟨T,w,fun _ h => h.1⟩⟩
  have hi : i ∉ S := fun h => exclusion opt pc fd ad ((mem i).mp h).1
  have hl : l ∉ S := fun h => exclusion opt pc fe ae ((mem l).mp h).2
  have tr : trap v C t S := by
    intro b hb X sub high x hx
    obtain ⟨bd,be⟩ := (mem b).mp hb
    have xd : x ≠ d := by
      rintro rfl
      obtain ⟨a,_,ha⟩ := follow opt pc fe ae be X sub high hx ne
      exact fd a ha
    obtain ⟨a,ha,xa⟩ := follow opt pc fd ad bd X sub high hx xd
    have xe : x ≠ e := by rintro rfl; exact fe a xa
    obtain ⟨c,hc,xc⟩ := follow opt pc fe ae be X sub high hx xe
    have ac : a = c := by
      by_contra h
      exact disjoint_left.mp (pc.2 a c h) xa xc
    subst c
    exact mem_biUnion.mpr ⟨a,(mem a).mpr ⟨ha,hc⟩,xa⟩
  have size := card_le_card (tr j js (T j) (w j).1 (w j).2)
  rw [Cover3145.count pc S,(w j).2.1] at size
  refine ⟨S,js,hi,hl,by omega,tr,?_⟩
  intro b hb
  exact ⟨pays opt pc fd ad ((mem b).mp hb).1,pays opt pc fe ae ((mem b).mp hb).2⟩
