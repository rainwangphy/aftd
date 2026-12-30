import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiSpineExtremePairs
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# bonsai_spine_sparse_layout

Topic: combinatorics   Node: 5f8b4adb5442

Provenance: helper lemma. IN-3381, OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. Compactness of the paired lists of side forms in bonsai_spine_defect_recognition.

Consider a sequence of words over a fixed finite set S in a type with decidable equality and a distinguished blank symbol z. Suppose lengths tend to infinity and each word has at most D nonblank positions. Along a strictly increasing subsequence the words eventually equal a fixed head followed by a fixed list of between one and D+1 words, each preceded by a run of blanks whose length tends to infinity. For any four prefix lengths between zero and the number of runs, the difference between the first two cumulative run lengths minus the difference between the next two is eventually constant, tends to positive infinity or tends to negative infinity.
-/

namespace BonsaiLayout
open Filter
variable {α : Type*}

def insertGaps (z : α) (g : ℕ → ℕ) : List (List α) → List α
  | [] => []
  | w :: l => List.replicate (g 0) z ++ w ++ insertGaps z (fun j => g (j+1)) l

def depth (g : ℕ → ℕ) (j : ℕ) : ℤ := ∑ i ∈ Finset.range j, (g i : ℤ)

end BonsaiLayout

namespace BonsaiLayout
open Filter
variable {α : Type*}

def slots (l : List α) : List (List α) := l.map (fun x => [x]) ++ [[]]

lemma encode [DecidableEq α] (z : α) (l : List α) :
    ∃ g, l = insertGaps z g (slots (l.filter (fun x => decide (x ≠ z)))) := by
  induction l with
  | nil =>
      exact ⟨fun _ => 0, by simp [slots, insertGaps]⟩
  | cons a l ih =>
      obtain ⟨g,h⟩ := ih
      by_cases ha : a = z
      · subst a
        refine ⟨fun i => if i = 0 then g 0 + 1 else g i, ?_⟩
        simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        generalize he : slots (l.filter (fun x => decide (x ≠ z))) = t at h ⊢
        cases t with
        | nil => simp [slots] at he
        | cons u us =>
          rw [h]
          simp [insertGaps, List.replicate_succ]
      · refine ⟨fun i => if i = 0 then 0 else g (i-1), ?_⟩
        simp only [List.filter_cons, show decide (a ≠ z) = true from decide_eq_true ha,
          ↓reduceIte, slots, List.map_cons, List.cons_append, insertGaps]
        simp [slots] at h
        simpa [List.append_assoc] using congrArg (List.cons a) h

lemma fixed [DecidableEq α] (z : α) (S : Finset α) (D : ℕ) (p : ℕ → List α)
    (finite : ∀ i, ∀ a ∈ p i, a ∈ S)
    (sparse : ∀ i, ((p i).filter (fun a => decide (a ≠ z))).length ≤ D) :
    ∃ (φ : ℕ → ℕ) (l : List α), StrictMono φ ∧ l.length ≤ D ∧
      ∀ i, (p (φ i)).filter (fun a => decide (a ≠ z)) = l := by
  let q (i : ℕ) := (p i).filter (fun a => decide (a ≠ z))
  have hq (i) : ∀ a ∈ q i, a ∈ S :=
    fun a ha => finite i a (List.mem_filter.mp ha).1
  have fs := (List.finite_length_le ↥S D).image (List.map (Subtype.val : ↥S → α))
  have hmem (i) : q i ∈ List.map (Subtype.val : ↥S → α) '' {l : List ↥S | l.length ≤ D} := by
    refine ⟨(q i).attachWith (fun a => a ∈ S) (hq i), ?_, List.attachWith_map_subtype_val (hq i)⟩
    simpa [q] using sparse i
  obtain ⟨l,_,hl⟩ := (fs.frequently_exists (l := atTop) (p := fun l i => q i = l)).mp
    (Eventually.of_forall (fun i => ⟨q i, hmem i, rfl⟩)).frequently
  obtain ⟨φ,hφ,h⟩ := extraction_of_frequently_atTop hl
  exact ⟨φ,l,hφ,by rw [← h 0]; exact sparse _,h⟩

lemma absorb (z : α) (l : List (List α)) (r : ℕ → ℕ → ℕ)
    (hs : ∀ j < l.length, BonsaiSpace.stable (fun i => (r i j : ℤ))) :
    ∃ (a : List α) (b : List (List α)) (g : ℕ → ℕ → ℕ),
      b.length ≤ l.length ∧
      (∀ᶠ i in atTop, insertGaps z (r i) l = a ++ insertGaps z (g i) b) ∧
      ∀ j < b.length, Tendsto (fun i => g i j) atTop atTop := by
  induction l generalizing r with
  | nil => exact ⟨[],[],r,by simp [insertGaps]⟩
  | cons w l ih =>
    obtain ⟨a,b,g,hlen,eqn,large⟩ := ih (fun i j => r i (j+1))
      (fun j hj => hs _ (by simpa using hj))
    rcases hs 0 (by simp) with ⟨k,hk⟩ | up | down
    · refine ⟨List.replicate k.toNat z ++ w ++ a,b,g,by simp; omega,?_,large⟩
      filter_upwards [eqn,hk] with i hi he
      have he' : r i 0 = k.toNat := by omega
      simp only [insertGaps, he', hi, List.append_assoc]
    · refine ⟨[],(w ++ a) :: b,fun i j => if j = 0 then r i 0 else g i (j-1),
        by simpa, ?_, ?_⟩
      · filter_upwards [eqn] with i hi
        simp [insertGaps, hi, List.append_assoc]
      · rintro (_|j) hj
        · simpa using (tendsto_natCast_atTop_iff.mp up)
        · simpa using large j (by simpa using hj)
    · obtain ⟨i,hi⟩ := (tendsto_atBot.mp down (-1)).exists
      omega

end BonsaiLayout

open Filter BonsaiSpace BonsaiLayout in
theorem bonsai_spine_sparse_layout {α : Type*} [DecidableEq α] (z : α) (S : Finset α)
    (D : ℕ) (p : ℕ → List α)
    (finite : ∀ i, ∀ a ∈ p i, a ∈ S)
    (sparse : ∀ i, ((p i).filter (fun a => decide (a ≠ z))).length ≤ D)
    (long : Tendsto (fun i => (p i).length) atTop atTop) :
    ∃ (φ : ℕ → ℕ) (head : List α) (tail : List (List α)) (g : ℕ → ℕ → ℕ),
      StrictMono φ ∧ 1 ≤ tail.length ∧ tail.length ≤ D+1 ∧
      (∀ᶠ i in atTop, p (φ i) = head ++ insertGaps z (g i) tail) ∧
      (∀ j < tail.length, Tendsto (fun i => g i j) atTop atTop) ∧
      (∀ a ≤ tail.length, ∀ b ≤ tail.length, ∀ c ≤ tail.length, ∀ d ≤ tail.length,
        BonsaiSpace.stable (fun i => (BonsaiLayout.depth (g i) a - BonsaiLayout.depth (g i) b) -
          (BonsaiLayout.depth (g i) c - BonsaiLayout.depth (g i) d))) := by
  obtain ⟨φ,l,hφ,hl,h⟩ := fixed z S D p finite sparse
  have code (i) : ∃ r, p (φ i) = insertGaps z r (slots l) := by
    simpa only [h i] using encode z (p (φ i))
  choose r hr using code
  obtain ⟨ψ,hψ,st⟩ := BonsaiSpace.extract
    (fun i (j : Fin (slots l).length) => (r i j.val : ℤ))
  obtain ⟨a,b,g,le,eqn,large⟩ := absorb z (slots l) (fun i => r (ψ i))
    (fun j hj => st ⟨j,hj⟩)
  have e : ∀ᶠ i in atTop, p (φ (ψ i)) = a ++ insertGaps z (g i) b :=
    eqn.mono (fun i e => (hr (ψ i)).trans e)
  have pos : 1 ≤ b.length := by
    by_contra! h0
    have hb : b = [] := List.length_eq_zero_iff.mp (by omega)
    have grows := long.comp (hφ.comp hψ).tendsto_atTop
    obtain ⟨i,hi,hi'⟩ := (e.and (tendsto_atTop.mp grows (a.length+1))).exists
    change a.length + 1 ≤ (p (φ (ψ i))).length at hi'
    simp [hi,hb,insertGaps] at hi'
  obtain ⟨θ,hθ,_,stable⟩ := bonsai_spine_position_subsequence
    (fun i (j : Fin (b.length+1)) => BonsaiLayout.depth (g i) j.val)
  refine ⟨(φ ∘ ψ) ∘ θ,a,b,g ∘ θ,(hφ.comp hψ).comp hθ,pos,
    le.trans (by simpa [slots] using hl), hθ.tendsto_atTop.eventually e,
    fun j hj => (large j hj).comp hθ.tendsto_atTop, ?_⟩
  intro i hi j hj k hk m hm
  exact stable ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,by omega⟩ ⟨m,by omega⟩
