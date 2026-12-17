import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiBranchSizeRigidity
import AFTD.Kb.Tcs.BonsaiOptimalMatching
import AFTD.Kb.Tcs.BonsaiHookNextCounts
import AFTD.Kb.Tcs.BonsaiBranchMatch
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.BonsaiDescendants
import AFTD.Kb.Tcs.BonsaiFringeCount
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.BonsaiHookTwoSizes

/-!
# bonsai_upper_hooks_of_rigid_branches

Topic: combinatorics   Node: b0ef102dab8e

Provenance: original. Related work: OP-3598, arXiv:2612.18870 Conjecture 6.9, Corollary 7.7 and Remark 7.8. The paper recovers the leaf count and checks all trees through 26 vertices. This is a structural sufficient condition at arbitrary order using only the upper half of the hook moments.

For any natural n let A and B be inclusive ancestor orders on Fin n. Suppose every two proper descendant subtrees of equal size, one in each order, can be matched by a permutation sending their roots to each other and preserving and reflecting all ancestor rows inside the first subtree on all vertices. If the rational hook moments coincide for every positive m strictly less than n with n ≤ 2m, then some permutation of Fin n preserves and reflects the full ancestor relation from A to B.
-/

private theorem bonsai_row_card {n : ℕ} {A B : Fin n → Fin n → Prop} {e : Equiv.Perm (Fin n)}
    {x : Fin n} (h : ∀ v, A x v ↔ B (e x) (e v)) :
    (bonsai_descendants A x).card = (bonsai_descendants B (e x)).card := by
  have he : (bonsai_descendants A x).map e.toEmbedding = bonsai_descendants B (e x) := by
    ext y
    obtain ⟨v,rfl⟩ := e.surjective y
    change e.toEmbedding v ∈ _ ↔ _
    rw [Finset.mem_map', bonsai_descendants_mem, bonsai_descendants_mem]
    exact h _
  rw [← he,Finset.card_map]

private theorem bonsai_extend_agree {n : ℕ} {A B : Fin n → Fin n → Prop}
    {e f : Equiv.Perm (Fin n)} {x : Fin n} (hA : is_bonsai_ancestor_order A)
    (he : bonsai_branch_match A B e x) (h : ∀ y, A x y → f y = e y) :
    bonsai_branch_match A B f x := by
  intro u hu v
  rw [h u hu]
  constructor
  · intro hv
    rw [h v (hA.2.2.1 _ _ _ hu hv)]
    exact (he u hu v).mp hv
  · intro hv
    obtain ⟨z,hz⟩ := e.surjective (f v)
    rw [← hz] at hv
    have hz' := (he u hu z).mpr hv
    have eq : z = v := f.injective ((h z (hA.2.2.1 _ _ _ hu hz')).trans hz)
    exact eq ▸ hz'

private theorem bonsai_patch_perm {n : ℕ} (e g : Equiv.Perm (Fin n)) (P Q : Fin n → Prop)
    (hd : ∀ x, P x → ¬ Q x) (h : ∀ x y, P x → Q y → e x ≠ g y) :
    ∃ f : Equiv.Perm (Fin n), (∀ x, P x → f x = e x) ∧ (∀ y, Q y → f y = g y) := by
  classical
  let t := {x : Fin n // P x ∨ Q x}
  let a (x : t) := x.val
  let b (x : t) := if P x.val then e x.val else g x.val
  have inj : Function.Injective b := by
    intro x y hxy
    apply Subtype.ext
    dsimp only [b] at hxy
    split_ifs at hxy with hx hy hy
    · exact e.injective hxy
    · exact (h _ _ hx (y.property.resolve_left hy) hxy).elim
    · exact (h _ _ hy (x.property.resolve_left hx) hxy.symm).elim
    · exact g.injective hxy
  obtain ⟨f,hf⟩ := Equiv.Perm.exists_extending_pair a b Subtype.val_injective inj
  refine ⟨f,fun x hx => ?_,fun y hy => ?_⟩
  · simpa [a,b,hx] using hf ⟨x,Or.inl hx⟩
  · have hn : ¬ P y := by
      intro hp
      exact hd _ hp hy
    simpa [a,b,hn] using hf ⟨y,Or.inr hy⟩

private theorem bonsai_large_meets {n : ℕ} {A : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) {u v w : Fin n} (hu : A u w) (hv : A v w)
    (h : (bonsai_descendants A v).card ≤ (bonsai_descendants A u).card) : A u v := by
  rcases hA.2.2.2.2 _ _ _ hu hv with hh|hh
  · exact hh
  · have he := Finset.eq_of_subset_of_card_le (bonsai_descendants_nested hA hh) h
    rw [bonsai_descendants_injective hA he]
    exact hA.1 _

private theorem bonsai_proper_not_root {n : ℕ} {A : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) {r x : Fin n} (hr : ∀ v, A r v)
    (h : (bonsai_descendants A x).card < n) : ¬ A x r := by
  intro hxr
  have hx : x = r := hA.2.1 _ _ hxr (hr x)
  have hu : bonsai_descendants A r = Finset.univ := by ext v; simp [bonsai_descendants_mem, hr]
  rw [hx, hu, Finset.card_univ, Fintype.card_fin] at h
  exact Nat.lt_irrefl _ h

private theorem bonsai_below_match {n : ℕ} {A B : Fin n → Fin n → Prop}
    {e : Equiv.Perm (Fin n)} (hA : is_bonsai_ancestor_order A)
    {x u : Fin n} (he : bonsai_branch_match A B e x) (hu : A x u) :
    bonsai_branch_match A B e u :=
  fun v hv => he v (hA.2.2.1 _ _ _ hu hv)

private theorem bonsai_maximal_patch {n : ℕ} {A B : Fin n → Fin n → Prop} {r s : Fin n}
    (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (hr : ∀ u, A r u) (hs : ∀ u, B s u)
    (e : Equiv.Perm (Fin n)) (her : e r = s)
    (hop : ∀ f : Equiv.Perm (Fin n), f r = s → ∀ i, ¬ bonsai_branch_match A B e i →
      bonsai_branch_match A B f i → ∃ j,
        (bonsai_descendants A i).card ≤ (bonsai_descendants A j).card ∧
        bonsai_branch_match A B e j ∧ ¬ bonsai_branch_match A B f j)
    (x z : Fin n) (hx : ¬ bonsai_branch_match A B e x)
    (hz : ¬ bonsai_branch_match A B e z)
    (hsize : (bonsai_descendants A x).card = (bonsai_descendants B (e z)).card)
    (hproper : (bonsai_descendants A x).card < n)
    (g : Equiv.Perm (Fin n)) (hg : g x = e z) (hm : bonsai_branch_match A B g x) :
    False := by
  let P (t : Fin n) := t = r ∨ ∃ j,
    (bonsai_descendants A x).card ≤ (bonsai_descendants A j).card ∧
    bonsai_branch_match A B e j ∧ A j t
  have hd (t : Fin n) (ht : P t) : ¬ A x t := by
    intro hv
    rcases ht with rfl|⟨j,hj,hje,hjt⟩
    · exact bonsai_proper_not_root hA hr hproper hv
    · exact hx (bonsai_below_match hA hje (bonsai_large_meets hA hjt hv hj))
  have hcross (t u : Fin n) (ht : P t) (hu : A x u) : e t ≠ g u := by
    intro eq
    have hz' := (hm x (hA.1 x) u).mp hu
    rw [hg,← eq] at hz'
    rcases ht with rfl|⟨j,hj,hje,hjt⟩
    · rw [her] at hz'
      exact bonsai_proper_not_root hB hs (hsize ▸ hproper) hz'
    · have hjs := bonsai_row_card (e:=e) (hje j (hA.1 j))
      have hju := (hje j (hA.1 j) t).mp hjt
      rw [hsize,hjs] at hj
      have hjz := bonsai_large_meets hB hju hz' hj
      exact hz (bonsai_below_match hA hje ((hje j (hA.1 j) z).mpr hjz))
  obtain ⟨f,fp,fx⟩ := bonsai_patch_perm e g P (A x) hd hcross
  have fr := (fp r (Or.inl rfl)).trans her
  obtain ⟨j,hj,hje,hjf⟩ := hop f fr x hx (bonsai_extend_agree hA hm fx)
  exact hjf (bonsai_extend_agree hA hje (fun u hu => fp u (Or.inr ⟨j,hj,hje,hu⟩)))

private theorem bonsai_full_size_match {n : ℕ} {A B : Fin n → Fin n → Prop}
    {e : Equiv.Perm (Fin n)} (hA : is_bonsai_ancestor_order A)
    (hpatch : ∀ x z, ¬ bonsai_branch_match A B e x → ¬ bonsai_branch_match A B e z →
      (bonsai_descendants A x).card = (bonsai_descendants B (e z)).card →
      (bonsai_descendants A x).card < n → False)
    (j : ℕ) (hj : j < n) (heq : bonsai_fringe_count A j = bonsai_fringe_count B j) :
    ∀ x, (bonsai_descendants A x).card = j ∨ (bonsai_descendants B (e x)).card = j →
      bonsai_branch_match A B e x := by
  classical
  let U := Finset.univ.filter (fun x => (bonsai_descendants A x).card = j)
  let V := Finset.univ.filter (fun x => (bonsai_descendants B (e x)).card = j)
  let G := bonsai_branch_match A B e
  have u (x : Fin n) : x ∈ U ↔ (bonsai_descendants A x).card = j := by simp [U]
  have v (x : Fin n) : x ∈ V ↔ (bonsai_descendants B (e x)).card = j := by simp [V]
  have eq : U.card = V.card := by
    refine heq.trans (Eq.symm ?_)
    unfold bonsai_fringe_count
    exact Finset.card_equiv e fun x => by simp [V]
  have good : U.filter G = V.filter G := by
    ext x
    simp only [U,V,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases hg : G x
    · rw [bonsai_row_card (e:=e) (hg x (hA.1 x))]
    · simp [hg]
  have cnt : (U.filter (fun x => ¬ G x)).card = (V.filter (fun x => ¬ G x)).card := by
    have ha := Finset.card_filter_add_card_filter_not (s:=U) G
    rw [good,eq] at ha
    exact Nat.add_left_cancel (ha.trans (Finset.card_filter_add_card_filter_not (s:=V) G).symm)
  intro x hx
  by_contra hn
  have pos : 0 < (U.filter (fun x => ¬ G x)).card := by
    rcases hx with hu|hv
    · exact Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨(u x).mpr hu,hn⟩⟩
    · rw [cnt]
      exact Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨(v x).mpr hv,hn⟩⟩
  obtain ⟨a,ha⟩ := Finset.card_pos.mp pos
  rw [cnt] at pos
  obtain ⟨b,hb⟩ := Finset.card_pos.mp pos
  rw [Finset.mem_filter,u] at ha
  rw [Finset.mem_filter,v] at hb
  exact hpatch a b ha.2 hb.2 (ha.1.trans hb.1.symm) (ha.1 ▸ hj)

theorem bonsai_upper_hooks_of_rigid_branches {n : ℕ} (A B : Fin n → Fin n → Prop)
    (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (hrig : bonsai_branch_size_rigidity A B)
    (h : ∀ m : ℕ, 0 < m → m < n → n ≤ 2*m →
      bonsai_hook_moment A m = bonsai_hook_moment B m) :
    ∃ e : Equiv.Perm (Fin n), ∀ x y, A x y ↔ B (e x) (e y) := by
  classical
  obtain ⟨r,hr⟩ := hA.2.2.2.1
  obtain ⟨s,hs⟩ := hB.2.2.2.1
  let a (x : Fin n) := (bonsai_descendants A x).card
  have pos (x : Fin n) : 0 < a x :=
    Finset.card_pos.mpr ⟨x, (bonsai_descendants_mem _ _ _).mpr (hA.1 x)⟩
  obtain ⟨e,her,hop⟩ := bonsai_optimal_matching r s a pos (bonsai_branch_match A B)
  let b (x : Fin n) := (bonsai_descendants B (e x)).card
  let row (x : Fin n) := ∀ y, A x y ↔ B (e x) (e y)
  have patch (x z : Fin n) (hx : ¬ bonsai_branch_match A B e x)
      (hz : ¬ bonsai_branch_match A B e z) (he : a x = b z) (hl : a x < n) : False := by
    obtain ⟨g,hg,hm⟩ := hrig x (e z) hl he
    exact bonsai_maximal_patch hA hB hr hs e her hop x z hx hz he hl g hg hm
  have propA (x : Fin n) (hx : x ≠ r) : a x < n := by
    have hne : bonsai_descendants A x ≠ Finset.univ := fun hu =>
      hx (hA.2.1 _ _ ((bonsai_descendants_mem _ _ _).mp (hu.symm ▸ Finset.mem_univ r)) (hr x))
    simpa [a] using Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,hne⟩)
  have propB (x : Fin n) (hx : x ≠ r) : 0 < b x ∧ b x < n := by
    have hne : bonsai_descendants B (e x) ≠ Finset.univ := by
      intro hu
      apply hx
      apply e.injective
      rw [her]
      exact hB.2.1 _ _ ((bonsai_descendants_mem _ _ _).mp (hu.symm ▸ Finset.mem_univ s)) (hs _)
    exact ⟨Finset.card_pos.mpr ⟨e x,(bonsai_descendants_mem _ _ _).mpr (hB.1 _)⟩,
      by simpa [b] using Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,hne⟩)⟩
  have root : row r := by intro y; rw [her]; exact iff_of_true (hr y) (hs _)
  have layers (j : ℕ) : ∀ x, a x ≤ j ∨ n ≤ a x + j ∨ b x ≤ j ∨ n ≤ b x + j → row x := by
    induction j with
    | zero =>
      intro x hx
      by_cases er : x = r
      · exact er.symm ▸ root
      have := pos x
      have := propA x er
      have := propB x er
      omega
    | succ j ih =>
      intro x hx
      by_cases old : a x ≤ j ∨ n ≤ a x + j ∨ b x ≤ j ∨ n ≤ b x + j
      · exact ih x old
      let k := j+1
      let m := n-k
      have hn : n=k+m := by unfold m k; omega
      have hk : 0 < k := by unfold k; omega
      have hkm : k ≤ m := by unfold m k; omega
      have he := bonsai_hook_next_counts hA hB hn hk hkm e
        (fun t ht => ih t (by change a t < k ∨ m < a t ∨ b t < k ∨ m < b t at ht; have hkj : k=j+1 := rfl; omega))
        (h m (by omega) (by omega) (by omega))
      have hx' : (a x = k ∨ b x = k) ∨ (a x = m ∨ b x = m) := by have hkj : k=j+1 := rfl; omega
      rcases hx' with ha|ha
      · exact bonsai_full_size_match hA patch k (by omega) he.1 x ha x (hA.1 x)
      · exact bonsai_full_size_match hA patch m (by omega) he.2 x ha x (hA.1 x)
  exact ⟨e,fun x => layers n x (by omega)⟩
