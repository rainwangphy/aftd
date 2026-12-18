import AFTD.Prelude
import AFTD.Kb.Tcs.NoClashTeachingEdgeSaturation
import AFTD.Kb.Tcs.NoClashTeachingOmittedCodeBound
import AFTD.Kb.Tcs.StableCompressionPunctureSaturation
import AFTD.Kb.Tcs.StableCompressionPuncturesPerfectCode

/-!
# no_clash_teaching_perfect_face_restriction

Topic: learning   Node: 96ef094fe480

Provenance: original. Related work: OP-3946, related to arXiv:2612.23478 Lemma 39 and the critical density bound of OP-3800

Let X,Y be finite types with decidable equality on X. Write n for the cardinality of X and suppose n=2p+1 for a natural p. Let H be a set of functions X to Bool satisfying n times 2^n at most (n+1) times H.ncard. Let T assign a finite subset of X to every binary word on X. Suppose that every member of H is assigned at most p points, and any two distinct members of H differ on some point in the union of their assigned sets. Let e embed Y into X and let E map binary words on Y to binary words on X with E(w)(e(y))=w(y) for all w,y, and E(u)(x)=E(v)(x) for any two words u,v and any x outside the range of e. Suppose for every binary word w on Y there is exactly one binary word c on Y with E(c) outside H and Hamming distance from c to w at most one. Then for each w with E(w) in H, twice the number of y in Y for which e(y) belongs to T(E(w)) is strictly less than the cardinality of Y. Also, for all distinct u,v with E(u),E(v) in H there exists y in Y such that e(y) is in T(E(u)) or T(E(v)), and u(y) differs from v(y).
-/

open Finset StablePuncture

theorem no_clash_teaching_perfect_face_restriction
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (p : ℕ) (hn : Fintype.card X = 2 * p + 1)
    (H : Set (X → Bool))
    (hd : Fintype.card X * 2 ^ Fintype.card X ≤ (Fintype.card X + 1) * H.ncard)
    (T : (X → Bool) → Finset X)
    (ht : ∀ h ∈ H, (T h).card ≤ p)
    (hc : ∀ g ∈ H, ∀ h ∈ H, g ≠ h → ∃ x, (x ∈ T g ∨ x ∈ T h) ∧ g x ≠ h x)
    (e : Y ↪ X) (E : (Y → Bool) → X → Bool)
    (he : ∀ w y, E w (e y) = w y)
    (hfix : ∀ x, x ∉ Set.range e → ∀ u v, E u x = E v x)
    (hcode : ∀ w : Y → Bool, ∃! c : Y → Bool, E c ∉ H ∧ hammingDist c w ≤ 1) :
    (∀ w, E w ∈ H →
       2 * (Finset.univ.filter fun y : Y => e y ∈ T (E w)).card < Fintype.card Y) ∧
    (∀ u, E u ∈ H → ∀ v, E v ∈ H → u ≠ v →
       ∃ y, (e y ∈ T (E u) ∨ e y ∈ T (E v)) ∧ u y ≠ v y) := by
  classical
  have inj : Function.Injective E := by
    intro u v h
    funext y
    rw [← he u y,← he v y,h]
  have nc (u : Y → Bool) (hu : E u ∈ H) (v : Y → Bool) (hv : E v ∈ H) (hne : u ≠ v) :
      ∃ y, (e y ∈ T (E u) ∨ e y ∈ T (E v)) ∧ u y ≠ v y := by
    obtain ⟨x,hx,hne'⟩ := hc _ hu _ hv (inj.ne hne)
    have hr : x ∈ Set.range e := by
      by_contra hh
      exact hne' (hfix x hh u v)
    obtain ⟨y,rfl⟩ := hr
    rw [he,he] at hne'
    exact ⟨y,hx,hne'⟩
  refine ⟨?_,nc⟩
  have edge (w : Y → Bool) (i : Y) :
      (E w ∈ H ∧ e i ∉ T (E w)) ↔ ¬(E (StablePuncture.flip i w) ∈ H ∧ e i ∉ T (E (StablePuncture.flip i w))) := by
    apply no_clash_teaching_edge_saturation p hn H hd T ht hc
    · rw [he,he,same]
      cases w i <;> decide
    intro x hx
    by_cases hr : x ∈ Set.range e
    · obtain ⟨y,rfl⟩ := hr
      rw [he,he,other (show y ≠ i from fun h => hx (congrArg e h))]
    exact hfix x hr _ _
  have near (w : Y → Bool) (hw : E w ∈ H) : ∃ i, E (StablePuncture.flip i w) ∉ H := by
    obtain ⟨c,⟨hch,hcw⟩,_⟩ := hcode w
    have hne : c ≠ w := by rintro rfl; contradiction
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    have hflip : StablePuncture.flip i w = c := by
      funext j
      by_cases hji : j = i
      · subst j
        rw [same]
        revert hi; cases c i <;> cases w i <;> decide
      rw [other hji]
      by_contra hf
      change (univ.filter (fun t => c t ≠ w t)).card ≤ 1 at hcw
      have h1 : j ∈ univ.filter (fun t => c t ≠ w t) := mem_filter.mpr ⟨mem_univ _,Ne.symm hf⟩
      have h2 : i ∈ univ.filter (fun t => c t ≠ w t) := mem_filter.mpr ⟨mem_univ _,hi⟩
      exact hji (card_le_one.mp hcw j h1 i h2)
    exact ⟨i,hflip.symm ▸ hch⟩
  have unique (w : Y → Bool) {i j : Y} (hi : E (StablePuncture.flip i w) ∉ H)
      (hj : E (StablePuncture.flip j w) ∉ H) : i = j := by
    have hh := (hcode w).unique
      ⟨hi,by rw [hammingDist_comm]; exact TeachingCode.neighbor _ _⟩
      ⟨hj,by rw [hammingDist_comm]; exact TeachingCode.neighbor _ _⟩
    by_contra hne
    have heq := congrFun hh i
    rw [same,other hne] at heq
    revert heq; cases w i <;> decide
  intro w hw
  let A := univ.filter fun i : Y => e i ∈ T (E w)
  let B := univ.filter fun i : Y => E (StablePuncture.flip i w) ∈ H ∧ e i ∉ T (E w)
  have step (i : Y) (hi : i ∈ A) :
      E (StablePuncture.flip i w) ∈ H ∧ e i ∉ T (E (StablePuncture.flip i w)) := by
    by_contra hz
    exact ((edge w i).mpr hz).2 (mem_filter.mp hi).2
  have pairs (i : A) : ∃ j : Y, j ∈ B ∧ E (StablePuncture.flip j (StablePuncture.flip i w)) ∉ H := by
    obtain ⟨hi,hti⟩ := step i i.property
    obtain ⟨j,hj⟩ := near _ hi
    have hij : i.val ≠ j := by
      intro hh
      subst j
      exact hj (by rwa [twice])
    have hh := (edge (StablePuncture.flip i w) j).mpr (fun h => hj h.1)
    have hji : E (StablePuncture.flip i (StablePuncture.flip j w)) ∉ H := by rwa [commute]
    have hk := (edge (StablePuncture.flip j w) i).mpr (fun h => hji h.1)
    refine ⟨j,mem_filter.mpr ⟨mem_univ _,hk.1,?_⟩,hj⟩
    intro hmark
    have hj' := (step j (mem_filter.mpr ⟨mem_univ _,hmark⟩)).2
    have hn' : StablePuncture.flip i.val w ≠ StablePuncture.flip j w := by
      intro h
      have heq := congrFun h i.val
      rw [same,other hij] at heq
      revert heq; cases w i.val <;> decide
    obtain ⟨k,hk',hdiff⟩ := nc _ hi _ hk.1 hn'
    by_cases hki : k = i.val
    · subst k
      exact hk'.elim hti hk.2
    by_cases hkj : k = j
    · subst k
      exact hk'.elim hh.2 hj'
    exact hdiff ((other hki w).trans (other hkj w).symm)
  choose f hf hhole using pairs
  let g : A → B := fun i => ⟨f i,hf i⟩
  have hg : Function.Injective g := by
    intro i j h
    have h' : f i = f j := congrArg Subtype.val h
    apply Subtype.ext
    apply unique (StablePuncture.flip (f j) w)
    · rw [commute,← h']
      exact hhole i
    · rw [commute]
      exact hhole j
  have hle : A.card ≤ B.card := by simpa using Fintype.card_le_of_injective g hg
  have hdisj : Disjoint A B := disjoint_left.mpr fun i hi hj =>
    (mem_filter.mp hj).2.2 (mem_filter.mp hi).2
  obtain ⟨k,hk⟩ := near w hw
  have hmiss : k ∉ A ∪ B := by
    intro ht'
    rcases mem_union.mp ht' with ht'|ht'
    · exact hk (step k ht').1
    · exact hk (mem_filter.mp ht').2.1
  have hc' := card_le_univ (insert k (A ∪ B))
  rw [card_insert_of_notMem hmiss,card_union_of_disjoint hdisj] at hc'
  change 2 * A.card < Fintype.card Y
  omega
