import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.HasStableSampleCompression

/-!
# stable_compression_puncture_saturation

Topic: learning   Node: 39cae4275d1a

Provenance: helper lemma. OP-3800. AFTD question motivated by arXiv:2612.23478, Lemma 39 and Theorem 2, and arXiv:2612.21318, Proposition 2. The complement of the retained set is contained in the block. Pair every word with its single flip at j to count the incidence of each j other than i exactly half the time. The lower bound therefore holds at equality for every word.

On 2p+1 binary coordinates assume the learner is consistent and stable with budget p on every sample missing just one coordinate i. For any total word w, form a block from i and all other j where deleting both i and j still predicts w at j. This block has p+1 elements, and deleting any subset of the block containing i leaves the entire prediction unchanged from deleting only i.
-/

open Finset
namespace StablePuncture
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X]

abbrev Word (X : Type*) := X → Bool
abbrev Learner (X : Type*) := Finset (X × Bool) → Word X
def flip (i : X) (w : Word X) : Word X := fun j => if j=i then !(w j) else w j

@[simp] lemma same (i : X) (w : Word X) : flip i w i= !(w i) := by simp [flip]
lemma other {i j : X} (h : j≠i) (w : Word X) : flip i w j=w j := by simp [flip,h]
@[simp] lemma twice (i : X) (w : Word X) : flip i (flip i w)=w := by
  funext j
  by_cases h : j=i <;> simp [flip,h]
lemma flip_sum (i : X) (g : Word X → ℕ) : ∑ w, g (flip i w)=∑ w, g w := by
  exact Equiv.sum_comp (show Word X ≃ Word X from ⟨flip i,flip i,twice i,twice i⟩) g

def cut (w : Word X) (B : Finset X) : Finset (X × Bool) :=
  univ.filter fun e => e.1 ∉ B ∧ w e.1=e.2
@[simp] lemma mem_cut (w : Word X) (B : Finset X) (e : X × Bool) :
    e ∈ cut w B ↔ e.1 ∉ B ∧ w e.1=e.2 := by simp [cut]
lemma cut_flip (w : Word X) {i : X} {B : Finset X} (hi : i ∈ B) :
    cut (flip i w) B=cut w B := by
  ext e
  simp only [mem_cut]
  exact and_congr_right fun h => by rw [other (show e.1≠i by rintro u;exact h (u.symm ▸ hi))]
def out (A : Learner X) (w : Word X) (i : X) := A (cut w {i})
def onPair (A : Learner X) (w : Word X) (i j : X) := A (cut w {i,j})
lemma onSwap (A : Learner X) (w : Word X) (i j : X) :
    onPair A w i j=onPair A w j i := by rw [onPair,onPair,pair_comm]
def dirs (A : Learner X) (w : Word X) : Finset X := univ.filter fun i => out A w i=w
@[simp] lemma mem_dirs (A : Learner X) (w : Word X) (i : X) :
    i ∈ dirs A w ↔ out A w i=w := by simp [dirs]
def block (A : Learner X) (w : Word X) (i : X) : Finset X :=
  univ.filter fun j => i=j ∨ onPair A w i j j=w j
@[simp] lemma mem_block (A : Learner X) (w : Word X) (i j : X) :
    j ∈ block A w i ↔ i=j ∨ onPair A w i j j=w j := by simp [block]

def Extends (H : Set (Word X)) :=
  ∀ w : Word X, ∀ i : X, ∃ h ∈ H, ∀ j, j≠i → h j=w j
def Good (A : Learner X) (p : ℕ) : Prop :=
  ∀ (w : Word X) (i : X), (∀ j, j≠i → out A w i j=w j) ∧
    ∃ T : Finset X, i ∉ T ∧ T.card≤p ∧
      ∀ B : Finset X, i ∈ B → (∀ j ∈ B, j ∉ T) → A (cut w B)=out A w i

def Full (A : Learner X) (p : ℕ) (w : Word X) :=
  ∃ K : Finset X, p+1≤K.card ∧ ∀ i ∈ K, ∀ j ∈ K, onPair A w i j=w
lemma getGood {H : Set (Word X)} {p : ℕ} (hn : Fintype.card X=2*p+1) (h : Extends H)
    (hs : has_stable_sample_compression H p) :
    ∃ A : Learner X, Good A p ∧ ∀ w ∈ H, Full A p w := by
  obtain ⟨A,a⟩ := hs
  refine ⟨A,?_,?_⟩
  · intro w i
    obtain ⟨g,hg,hgi⟩ := h w i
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

lemma total (B : Word X → Finset X) (c : X → ℕ)
    (hc : ∀ w i, (if i∈B w then 1 else 0)+(if i∈B (flip i w) then 1 else 0)=c i) :
    2*(∑ w, (B w).card)=Fintype.card (Word X)*(∑ i,c i) := by
  have ee (T : Finset X) : T.card=∑ i:X, if i ∈ T then 1 else 0 := by simp
  simp_rw [ee]
  rw [sum_comm,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  let g (w : Word X) : ℕ := if i∈B w then 1 else 0
  calc
    _ = (∑ w, g w)+(∑ w, g (flip i w)) := by rw [flip_sum,two_mul]
    _ = _ := by rw [←sum_add_distrib];exact sum_const_nat (fun w _ => hc w i)

lemma totalBlock (A : Learner X) (i : X) :
    2*(∑ w, (block A w i).card)=Fintype.card (Word X)*(Fintype.card X+1) := by
  have e : (∑ j : X, ((1:ℕ) + if i=j then 1 else 0))=Fintype.card X+1 := by
    rw [sum_add_distrib];simp
  rw [←e]
  apply total
  intro w j
  by_cases ne : i=j
  · simp [mem_block,ne]
  have q : onPair A (flip j w) i j=onPair A w i j := by
    unfold onPair;rw [cut_flip _ (by simp : j ∈ ({i,j}:Finset X))]
  simp only [mem_block,ne,false_or,q,same,ite_false]
  cases w j <;> cases onPair A w i j j <;> decide

lemma low {p : ℕ} {A : Learner X} (hn : Fintype.card X=2*p+1) (a : Good A p)
    (w : Word X) (i : X) :
    ∃ T : Finset X, univ \ T ⊆ block A w i ∧ p+1 ≤ (univ \ T).card ∧
      ∀ B : Finset X, i ∈ B → B ⊆ univ \ T → A (cut w B)=out A w i := by
  obtain ⟨T,hiT,tc,st⟩ := (a w i).2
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
    exact (congrFun e j).trans ((a w i).1 j (Ne.symm h))
  rw [card_sdiff_of_subset (subset_univ _),card_univ,hn]
  omega
end
end StablePuncture

open StablePuncture in

theorem stable_compression_puncture_saturation {X : Type*} [Fintype X] {p : ℕ}
    (hn : Fintype.card X=2*p+1) {A : Learner X} (a : Good A p) (w : Word X) (i : X) :
    (block A w i).card=p+1 ∧
      ∀ B : Finset X, i ∈ B → B ⊆ block A w i → A (cut w B)=out A w i := by
  classical
  have h (v : Word X) : p+1 ≤ (block A v i).card := by
    obtain ⟨_,s,c,_⟩ := low hn a v i
    exact c.trans (card_le_card s)
  have e : ∑ v : Word X, (p+1) = ∑ v : Word X, (block A v i).card := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
    rw [totalBlock,hn,sum_const,smul_eq_mul,card_univ]
    ring
  have v := (sum_eq_sum_iff_of_le (fun v _ => h v)).mp e w (mem_univ w)
  obtain ⟨T,s,c,u⟩ := low hn a w i
  exact ⟨v.symm,fun B hi hB => u B hi (by rw [eq_of_subset_of_card_le s (v ▸ c)];exact hB)⟩
