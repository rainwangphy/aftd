import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.StableCompressionPunctureSaturation
import AFTD.Kb.Tcs.StableCompressionPunctureBlocks
import AFTD.Kb.Tcs.StableCompressionPuncturesPerfectCode
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# stable_compression_one_free_dichotomy

Topic: learning   Node: fbb354a57d82

Provenance: helper lemma. OP-3800, arXiv:2612.23478 Lemma 39 and Theorem 2 and arXiv:2612.21318 Proposition 2. Intersect the certificate complement with the active directions. Its rows coincide, and an additional winning direction must bring a disjoint row of at least p active directions. These two rows exhaust all 2p directions.

On 2p+1 axes with p≥2, exclude one axis f. Suppose each active single deletion is consistent and has a block of p+1 axes including itself, predicting the same word upon further deletion of any one other block element. At a word with a set of p+1 directions where each pair deletion predicts the word, at least one active single deletion predicts the word. Every active single deletion predicts the word if and only if each of them does so with exactly p active elements in its block.
-/

open Finset StablePuncture
namespace OneFree
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] {f : X} {p : ℕ} {A : Learner X} {H : Set (Word X)}
def axes (f : X) := (univ : Finset X).erase f
def win (A : Learner X) (f : X) (w : Word X) := (dirs A w).erase f
def row (A : Learner X) (f : X) (w : Word X) (i : X) := (block A w i).erase f
@[simp] lemma mem_axes (f i : X) : i∈axes f ↔ i≠f := by simp [axes]
@[simp] lemma mem_win (A : Learner X) (f : X) (w : Word X) (i : X) :
    i∈win A f w ↔ i∈axes f ∧ out A w i=w := by simp [win]
@[simp] lemma mem_row (A : Learner X) (f : X) (w : Word X) (i j : X) :
    j∈row A f w i ↔ j∈axes f ∧ (i=j ∨ onPair A w i j j=w j) := by simp [row]
def Complete (H : Set (Word X)) (f : X) :=
  ∀ w : Word X, ∀ i ∈ axes f, w ∉ H → StablePuncture.flip i w ∈ H
structure Sat (A : Learner X) (f : X) (p : ℕ) : Prop where
  correct : ∀ (w : Word X), ∀ i ∈ axes f, ∀ j, j≠i → out A w i j=w j
  size : ∀ (w : Word X), ∀ i ∈ axes f, (block A w i).card=p+1
  pair : ∀ (w : Word X), ∀ i ∈ axes f, ∀ j ∈ block A w i, onPair A w i j=out A w i

lemma sat_of_stable (hn : Fintype.card X=2*p+1) (h : Complete H f)
    (hs : has_stable_sample_compression H p) :
    ∃ A : Learner X, Sat A f p ∧ ∀ w ∈ H, Full A p w := by
  obtain ⟨A,a⟩ := hs
  have localG (w : Word X) (i : X) (hi : i∈axes f) :
      (∀ j, j≠i → out A w i j=w j) ∧ ∃ T : Finset X, i ∉ T ∧ T.card≤p ∧
      ∀ B : Finset X, i ∈ B → (∀ j ∈ B, j ∉ T) → A (cut w B)=out A w i := by
    have ex : ∃ g ∈ H, ∀ j, j≠i → g j=w j := by
      by_cases m : w∈H
      · exact ⟨w,m,fun _ _ => rfl⟩
      exact ⟨StablePuncture.flip i w,h w i hi m,fun _ e => other e _⟩
    obtain ⟨g,hg,hgi⟩ := ex
    have hR : is_realizable_sample H (cut w {i}) := by
      refine ⟨g,hg,fun e he => ?_⟩
      simp only [mem_cut,mem_singleton] at he
      exact (hgi _ he.1).trans he.2
    obtain ⟨r,C,u,l,t⟩ := a _ hR
    refine ⟨fun j ne => r (j,w j) (by simp [ne]), C.image Prod.fst,?_,card_image_le.trans l,?_⟩
    · intro m
      obtain ⟨e,he,rfl⟩ := mem_image.mp m
      exact ((mem_cut _ _ _).mp (u he)).1 (mem_singleton_self _)
    intro B hi hj
    apply t
    · intro e he
      exact (mem_cut _ _ _).mpr ⟨fun m => hj e.1 m (mem_image_of_mem _ he),
        ((mem_cut _ _ _).mp (u he)).2⟩
    intro e he
    simp only [mem_cut,mem_singleton] at he ⊢
    exact ⟨fun k => he.1 (k.symm ▸ hi),he.2⟩

  have low' (w : Word X) (i : X) (hi : i∈axes f) :
      ∃ T : Finset X, univ \ T ⊆ block A w i ∧ p+1 ≤ (univ \ T).card ∧
        ∀ B : Finset X, i ∈ B → B ⊆ univ \ T → A (cut w B)=out A w i := by
    obtain ⟨T,hiT,tc,st⟩ := (localG w i hi).2
    refine ⟨T,?_,?_,fun B hi hB => st B hi fun j hj => (mem_sdiff.mp (hB hj)).2⟩
    · intro j hj
      have tj := (mem_sdiff.mp hj).2
      apply (mem_block _ _ _ _).mpr
      by_cases h : i=j
      · exact Or.inl h
      right
      have e := st {i,j} (by simp) (by
        intro u hu
        rcases mem_insert.mp hu with rfl|h'
        · exact hiT
        rwa [mem_singleton.mp h'])
      exact (congrFun e j).trans ((localG w i hi).1 j (Ne.symm h))
    rw [card_sdiff_of_subset (subset_univ _),card_univ,hn]
    omega
  have eq (w : Word X) (i : X) (hi : i ∈ axes f) : (block A w i).card=p+1 := by
    have h' (v : Word X) : p+1 ≤ (block A v i).card := by
      obtain ⟨_,s,c,_⟩ := low' v i hi
      exact c.trans (card_le_card s)
    have e : ∑ v : Word X, (p+1) = ∑ v : Word X, (block A v i).card := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
      rw [totalBlock,hn,sum_const,smul_eq_mul,card_univ]
      ring
    exact ((sum_eq_sum_iff_of_le (fun v _ => h' v)).mp e w (mem_univ w)).symm
  refine ⟨A,⟨fun w i hi => (localG w i hi).1,eq,?_⟩,?_⟩
  · intro w i hi j hj
    obtain ⟨T,s,c,u⟩ := low' w i hi
    apply u {i,j} (by simp)
    rw [eq_of_subset_of_card_le s ((eq w i hi).le.trans c)]
    exact insert_subset (by simp) (singleton_subset_iff.mpr hj)
  intro w hw
  have hr : is_realizable_sample H (cut w ∅) :=
    ⟨w,hw,fun e he => ((mem_cut _ _ _).mp he).2⟩
  obtain ⟨r,C,u,l,t⟩ := a _ hr
  let K := univ \ C.image Prod.fst
  refine ⟨K,?_,?_⟩
  · have tc := card_image_le (s:=C) (f:=Prod.fst)
    unfold K
    rw [card_sdiff_of_subset (subset_univ _),card_univ,hn]
    omega
  intro i hi j hj
  have v : A (cut w ∅)=w := funext fun j => r (j,w j) (by simp)
  refine (t (cut w {i,j}) ?_ ?_).trans v
  · intro e he
    refine (mem_cut _ _ _).mpr ⟨?_,((mem_cut _ _ _).mp (u he)).2⟩
    intro z
    have k := mem_image_of_mem Prod.fst he
    rcases mem_insert.mp z with z|z
    · rw [z] at k;exact (mem_sdiff.mp hi).2 k
    rw [mem_singleton.mp z] at k;exact (mem_sdiff.mp hj).2 k
  intro e he
  exact (mem_cut _ _ _).mpr ⟨by simp,((mem_cut _ _ _).mp he).2⟩


lemma size_axes (hn : Fintype.card X=2*p+1) (f : X) : (axes f).card=2*p := by
  rw [axes,card_erase_of_mem (mem_univ _),card_univ,hn,Nat.add_sub_cancel]
lemma win_sub (w : Word X) : win A f w ⊆ axes f := fun i hi => (mem_win _ _ _ _).mp hi |>.1
lemma self {i : X} (hi : i∈axes f) (w : Word X) : i∈row A f w i :=
  (mem_row _ _ _ _ _).mpr ⟨hi,Or.inl rfl⟩
lemma size_row (a : Sat A f p) (w : Word X) {i : X} (hi : i∈axes f) :
    p ≤ (row A f w i).card ∧ (row A f w i).card≤p+1 := by
  unfold row
  by_cases m : f∈block A w i
  · rw [card_erase_of_mem m,a.size w i hi];omega
  rw [erase_eq_of_notMem m,a.size w i hi];omega
lemma eq_out (a : Sat A f p) (w : Word X) {i : X} (hi : i∈axes f) :
    i ∈ win A f w ↔ out A w i i=w i := by
  rw [mem_win,and_iff_right hi]
  exact ⟨fun e => congrFun e _,fun r => funext fun j =>
    if h : j=i then h.symm ▸ r else a.correct w i hi j h⟩
lemma opp (a : Sat A f p) (w : Word X) {i : X} (hi : i∈axes f) :
    i ∈ win A f (StablePuncture.flip i w) ↔ i ∉ win A f w := by
  have e : out A (StablePuncture.flip i w) i=out A w i := by
    unfold out; rw [cut_flip _ (mem_singleton_self i)]
  rw [eq_out a _ hi,eq_out a _ hi,e,same]
  cases w i <;> cases out A w i i <;> decide
lemma owned (a : Sat A f p) (w : Word X) {i j : X}
    (hi : i∈win A f w) (hj : j∈row A f w i) : onPair A w i j=w :=
  (a.pair w i (win_sub w hi) j (mem_erase.mp hj).2).trans ((mem_win _ _ _ _).mp hi).2
lemma both (a : Sat A f p) (w : Word X) {i j : X} (hi : i∈axes f) (hj : j∈axes f)
    (ne : i≠j) (hij : j∈row A f w i) (hji : i∈row A f w j) : j∈win A f w := by
  rw [eq_out a _ hj,←a.pair w j hj i (mem_erase.mp hji).2,onSwap]
  exact (((mem_row _ _ _ _ _).mp hij).2.resolve_left ne)
lemma join (a : Sat A f p) (w : Word X) {i j : X}
    (hi : i∈win A f w) (hj : j∈row A f w i) : j∈win A f w ∧ i∈row A f w j := by
  have e : onPair A w j i=w := (onSwap _ _ _ _).trans (owned a w hi hj)
  have m : i∈row A f w j := (mem_row _ _ _ _ _).mpr ⟨win_sub w hi,Or.inr (congrFun e i)⟩
  refine ⟨(mem_win _ _ _ _).mpr ⟨((mem_row _ _ _ _ _).mp hj).1,?_⟩,m⟩
  exact (a.pair w j ((mem_row _ _ _ _ _).mp hj).1 i (mem_erase.mp m).2).symm.trans e
lemma nonzero (a : Sat A f p) (w : Word X) (m : (win A f w).Nonempty) :
    p ≤ (win A f w).card := by
  obtain ⟨i,hi⟩ := m
  exact (size_row a w (win_sub w hi)).1.trans (card_le_card
    (show row A f w i ⊆ win A f w from fun _ hj => (join a w hi hj).1))

lemma across (A : Learner X) (w : Word X) {i j : X} (hj : j∈axes f) (ne : i≠j) :
    j ∈ row A f (StablePuncture.flip i (StablePuncture.flip j w)) i ↔ j ∉ row A f w i := by
  have q : onPair A (StablePuncture.flip i (StablePuncture.flip j w)) i j=onPair A w i j := by
    unfold onPair
    rw [cut_flip (StablePuncture.flip j w) (by simp : i ∈ ({i,j}:Finset X)),cut_flip w (by simp : j ∈ ({i,j}:Finset X))]
  rw [mem_row,mem_row,and_iff_right hj,and_iff_right hj,or_iff_right ne,or_iff_right ne,
    q,other ne.symm,same]
  cases w j <;> cases onPair A w i j j <;> decide

lemma dichotomy (hn : Fintype.card X=2*p+1) (hp : 2≤p) (a : Sat A f p)
    (w : Word X) (h : Full A p w) :
    ((win A f w).Nonempty ∧ ∀ i ∈ win A f w, ∀ j ∈ win A f w, j∈row A f w i) ∨
    (win A f w=axes f ∧ ∀ i∈axes f, (row A f w i).card=p) := by
  obtain ⟨K,hK,cl⟩ := h
  have sub (i : X) (hi : i∈K) (m : i∈axes f) : block A w i=K := by
    have t : K ⊆ block A w i := fun j hj => (mem_block _ _ _ _).mpr
      (Or.inr (congrFun (cl i hi j hj) j))
    exact (eq_of_subset_of_card_le t ((a.size w i m).le.trans hK)).symm
  let R := K.erase f
  have sz : p ≤ R.card := by
    by_cases h : f∈K
    · unfold R;rw [card_erase_of_mem h];omega
    unfold R;rw [erase_eq_of_notMem h];omega
  have rs : R ⊆ win A f w := by
    intro i hi
    obtain ⟨q,t⟩ := mem_erase.mp hi
    exact (mem_win _ _ _ _).mpr ⟨(mem_axes _ _).mpr q,by
      simpa [onPair,out] using cl i t i t⟩
  have rowin {i : X} (hi : i∈R) : row A f w i=R := by
    rw [row,sub i (mem_erase.mp hi).2 (win_sub w (rs hi))]
  have rowout {i : X} (hi : i∈win A f w) (e : i∉R) : Disjoint (row A f w i) R := by
    refine disjoint_left.mpr ?_
    intro j hj hjR
    have y := (join a w hi hj).2
    rw [rowin hjR] at y
    exact e y
  by_cases d : win A f w ⊆ R
  · left
    exact ⟨(card_pos.mp (show 0<R.card by omega)).mono rs,
      fun i hi j hj => (rowin (d hi)).symm ▸ d hj⟩
  right
  obtain ⟨i,hi,ni⟩ := not_subset.mp d
  have z {j : X} (hj : j∈win A f w) (nj : j∉R) :
      row A f w j ∪ R = axes f := by
    apply eq_of_subset_of_card_le (union_subset (fun _ hk => ((mem_row _ _ _ _ _).mp hk).1)
      (rs.trans (win_sub w)))
    rw [size_axes hn,card_union_of_disjoint (rowout hj nj)]
    have := (size_row a w (win_sub w hj)).1
    omega
  have all : win A f w=axes f := by
    apply Subset.antisymm (win_sub w)
    rw [←z hi ni]
    exact union_subset (fun _ hj => (join a w hi hj).1) rs
  have sizes {j : X} (hj : j∈win A f w) (nj : j∉R) :
      (row A f w j).card+R.card=2*p := by
    rw [←card_union_of_disjoint (rowout hj nj),z hj nj,size_axes hn]
  refine ⟨all,?_⟩
  intro j hj
  have ti := sizes hi ni
  have li := (size_row a w (win_sub w hi)).1
  by_cases e : j∈R
  · rw [rowin e];omega
  have := sizes (all.symm ▸ hj) e
  omega
end
end OneFree

open StablePuncture OneFree in

theorem stable_compression_one_free_dichotomy {X : Type*} [Fintype X] {p : ℕ}
    (hn : Fintype.card X=2*p+1) (hp : 2≤p) {f : X} {A : Learner X} (a : Sat A f p)
    (w : Word X) (h : Full A p w) :
    (win A f w).Nonempty ∧
    (win A f w=axes f ↔ ∀ i∈axes f, (row A f w i).card=p ∧ i∈win A f w) := by
  classical
  rcases dichotomy hn hp a w h with ⟨ne,s⟩|⟨e,c⟩
  · have no : win A f w ≠ axes f := by
      obtain ⟨i,hi⟩ := ne
      intro q
      have t := card_le_card (show win A f w ⊆ row A f w i from s i hi)
      have := (size_row a w (win_sub w hi)).2
      rw [q,size_axes hn] at t
      omega
    exact ⟨ne,iff_of_false no (fun q => no (Finset.Subset.antisymm (win_sub w)
      (fun i hi => (q i hi).2)))⟩
  rw [e]
  exact ⟨Finset.card_pos.mp (by rw [size_axes hn];omega),iff_of_true rfl (fun i hi => ⟨c i hi,hi⟩)⟩
