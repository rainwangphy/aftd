import AFTD.Prelude

/-!
# ef1_common_signs_with_one_unrestricted_agent

Topic: fair_division   Node: e34a65ca4da6

Provenance: original. Related work: OP-4560, Section 8, Open Question 1 of EF1 Exists for Three Agents with Arbitrary Valuations (https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf). Related range restriction in arXiv:2411.19881. The sign partition question came from AFTD's four-agent campaign and experiment 79460.

For natural numbers n and m, fix one agent i₀ in Fin n, arbitrary real valuations v_i on all subsets of Fin m, a Boolean label s(X) for every set of items X, and a Boolean d_i for each agent. For each of the two labels, at most n singleton sets have that label. For every agent i other than i₀ and every X, if s(X) = d_i then v_i(X) ≥ v_i(∅), and if s(X) ≠ d_i then v_i(X) ≤ v_i(∅). Then there is a complete allocation a from items to agents with bundles A_i = {g | a(g) = i} such that for every pair of agents i and j either v_i(A_j) ≤ v_i(A_i), or some item g in A_i ∪ A_j satisfies v_i(A_j ∖ {g}) ≤ v_i(A_i ∖ {g}).
-/

namespace EfSign
open Finset

def Block {α : Type} [DecidableEq α] (s : Finset α → Bool) (B : Finset α) : Prop :=
  (∃ x, B = {x}) ∨ (∃ x y, B = {x,y} ∧ s {x} ≠ s {y})

def Good {α : Type} [DecidableEq α] (s : Finset α → Bool) (b : Bool) (A : Finset α) : Prop :=
  s A = b ∧ ∃ x ∈ A, A.erase x = ∅ ∨ s (A.erase x) ≠ b

def Pack {α : Type} [DecidableEq α] (s : Finset α → Bool) (b : Bool) (A : Finset α) (k : ℕ) : Prop :=
  ∃ P : Finset (Finset α), P.card ≤ k ∧ P.biUnion id = A ∧
    (∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X Y) ∧ ∀ X ∈ P, Good s b X

section

theorem initial {α : Type} [DecidableEq α] (s : Finset α → Bool) (M : Finset α)
    (n : ℕ) (hc : ∀ b, (M.filter fun x => s {x} = b).card ≤ n) :
    ∃ F : Finset (Finset α), F.card ≤ n ∧ F.biUnion id = M ∧
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) ∧ ∀ A ∈ F, Block s A := by
  induction n generalizing M with
  | zero =>
    have hM : M = ∅ := by
      by_contra h
      obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr h
      exact Nat.not_lt_of_le (hc (s {x}))
        (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx,rfl⟩⟩)
    exact ⟨∅, by simp [hM]⟩
  | succ n ih =>
    by_cases he : M = ∅
    · exact ⟨∅, by simp [he]⟩
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have step : ∃ A : Finset α, A ⊆ M ∧ Block s A ∧
        ∀ z ∈ M, ∃ w ∈ A, s {w} = s {z} := by
      by_cases h : ∃ y ∈ M, s {x} ≠ s {y}
      · obtain ⟨y,hy,hxy⟩ := h
        refine ⟨{x,y}, Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hy⟩,
          Or.inr ⟨x,y,rfl,hxy⟩, ?_⟩
        intro z _
        by_cases hz : s {x} = s {z}
        · exact ⟨x, by simp, hz⟩
        have two : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c := by decide
        exact ⟨y, by simp, two _ _ _ hxy hz⟩
      · refine ⟨{x}, Finset.singleton_subset_iff.mpr hx, Or.inl ⟨x,rfl⟩, ?_⟩
        intro z hz
        exact ⟨x, by simp, Classical.byContradiction fun hne => h ⟨z,hz,hne⟩⟩
    obtain ⟨A,hAM,hA,hrep⟩ := step
    have hcount : ∀ b, ((M \ A).filter fun z => s {z} = b).card ≤ n := by
      intro b
      by_cases hp : ((M \ A).filter fun z => s {z} = b).Nonempty
      · obtain ⟨z,hz⟩ := hp
        obtain ⟨hz',hzb⟩ := Finset.mem_filter.mp hz
        obtain ⟨w,hw,hwz⟩ := hrep z (Finset.mem_sdiff.mp hz').1
        have sub : ((M \ A).filter fun t => s {t} = b) ⊆
            (M.filter fun t => s {t} = b) := by
          intro t ht
          obtain ⟨ht',htb⟩ := Finset.mem_filter.mp ht
          exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ht').1,htb⟩
        have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).mpr
          ⟨w, Finset.mem_filter.mpr ⟨hAM hw,hwz.trans hzb⟩,
            fun h' => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h').1).2 hw⟩)
        exact Nat.le_of_lt_succ (lt_of_lt_of_le hlt (hc b))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hp, Finset.card_empty]
        exact Nat.zero_le _
    obtain ⟨F,hF,hcov,hdis,hblocks⟩ := ih (M \ A) hcount
    have hsep : ∀ B ∈ F, Disjoint A B := by
      intro B hB
      refine Finset.disjoint_left.mpr ?_
      intro t htA htB
      have ht : t ∈ F.biUnion id := Finset.mem_biUnion.mpr ⟨B,hB,htB⟩
      rw [hcov] at ht
      exact (Finset.mem_sdiff.mp ht).2 htA
    refine ⟨insert A F, (Finset.card_insert_le A F).trans (Nat.succ_le_succ hF), ?_, ?_, ?_⟩
    · rw [Finset.biUnion_insert, hcov, id_eq, Finset.union_sdiff_of_subset hAM]
    · intro X hxmem Y hymem hne
      rcases Finset.mem_insert.mp hxmem with rfl | hX
      · rcases Finset.mem_insert.mp hymem with rfl | hY
        · exact (hne rfl).elim
        · exact hsep _ hY
      · rcases Finset.mem_insert.mp hymem with rfl | hY
        · exact (hsep _ hX).symm
        · exact hdis _ hX _ hY hne
    · intro X hX
      rcases Finset.mem_insert.mp hX with rfl | hX
      · exact hA
      · exact hblocks _ hX

end
theorem place {n m : ℕ} (i₀ : Fin n) (f : Finset (Fin m) → ℝ)
    (P : Finset (Finset (Fin m))) (hc : P.card ≤ n) (hu : P.biUnion id = univ)
    (hd : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) :
    ∃ a : Fin m → Fin n,
      let A : Fin n → Finset (Fin m) := fun i => univ.filter (fun g => a g = i)
      (∀ i, A i ∈ P ∨ A i = ∅) ∧ ∀ j, f (A j) ≤ f (A i₀) := by
  classical
  obtain ⟨e⟩ : Nonempty (↥P ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hc)
  have hcover : ∀ g : Fin m, ∃ B : ↥P, g ∈ B.val := by
    intro g
    have hg : g ∈ P.biUnion id := by rw [hu]; exact mem_univ _
    obtain ⟨B, hB, hgB⟩ := mem_biUnion.mp hg
    exact ⟨⟨B, hB⟩, hgB⟩
  choose part hpart using hcover
  let slot : Fin n → Finset (Fin m) := fun i => univ.filter (fun g => e (part g) = i)
  have hslot : ∀ i, slot i ∈ P ∨ slot i = ∅ := by
    intro i
    by_cases hi : ∃ B : ↥P, e B = i
    · obtain ⟨B, rfl⟩ := hi
      have hEq : slot (e B) = B.val := by
        ext g
        simp only [slot, mem_filter, mem_univ, true_and]
        constructor
        · intro h
          rw [← e.injective h]
          exact hpart g
        · intro hg
          have h : (part g).val = B.val := by
            by_contra hne
            exact Finset.disjoint_left.mp (hd _ (part g).property _ B.property hne) (hpart g) hg
          exact congrArg e (Subtype.ext h)
      rw [hEq]
      exact .inl B.property
    · right
      exact eq_empty_of_forall_notMem fun g hg => hi ⟨part g, (mem_filter.mp hg).2⟩
  obtain ⟨k, _, hk⟩ := exists_max_image (univ : Finset (Fin n)) (fun i => f (slot i))
    ⟨i₀, mem_univ _⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap i₀ k
  let a : Fin m → Fin n := fun g => σ.symm (e (part g))
  have hs (i : Fin n) : (univ.filter fun g => a g = i) = slot (σ i) := by
    ext g
    simp only [a, slot, mem_filter, σ.symm_apply_eq]
  refine ⟨a, ?_⟩
  dsimp only
  constructor
  · intro i
    rw [hs]
    exact hslot _
  · intro j
    have hσ : σ i₀ = k := Equiv.swap_apply_left _ _
    rw [hs, hs, hσ]
    exact hk (σ j) (mem_univ _)
theorem cross_orient {α : Type} [DecidableEq α] {s : Finset α → Bool}
    {x y : α} (h : s {x} ≠ s {y}) (b : Bool) :
    ∃ a c : α, ({x,y} : Finset α) = {a,c} ∧ a ≠ c ∧ s {a} = b ∧ s {c} ≠ b := by
  have hxy : x ≠ y := by
    rintro rfl
    exact h rfl
  by_cases hb : s {x} = b
  · exact ⟨x, y, rfl, hxy, hb, fun hy => h (hb.trans hy.symm)⟩
  · have aux : ∀ p q r : Bool, p ≠ q → p ≠ r → q = r := by decide
    exact ⟨y, x, Finset.pair_comm x y, Ne.symm hxy, aux _ _ _ h hb, hb⟩

theorem block_good {α : Type} [DecidableEq α] {s : Finset α → Bool} {B : Finset α}
    (h : Block s B) : Good s (s B) B := by
  refine ⟨rfl, ?_⟩
  rcases h with ⟨x, rfl⟩ | ⟨x, y, rfl, hxy⟩
  · exact ⟨x, by simp, Or.inl (by simp)⟩
  · obtain ⟨a, c, heq, hac, _, hc⟩ := cross_orient hxy (s {x,y})
    refine ⟨a, by rw [heq]; simp, Or.inr ?_⟩
    have hdel : ({x,y} : Finset α).erase a = {c} := by
      rw [heq, Finset.erase_insert (by simpa using hac : a ∉ ({c} : Finset α))]
    rwa [hdel]

theorem cross_one {α : Type} [DecidableEq α] {s : Finset α → Bool}
    {b : Bool} {A : Finset α} (h : Good s b A) : Pack s b A 2 := by
  refine ⟨{A}, by simp, by simp, ?_, ?_⟩
  · simp
  · simpa using h

theorem cross {α : Type} [DecidableEq α] {s : Finset α → Bool} {B X : Finset α}
    (h : Block s B) (hd : Disjoint X B) (hne : s X ≠ s (X ∪ B)) :
    Pack s (s (X ∪ B)) (X ∪ B) 2 := by
  rcases h with ⟨x, rfl⟩ | ⟨x, y, rfl, hxy⟩
  · have hx := Finset.disjoint_singleton_right.mp hd
    rw [Finset.union_singleton] at hne ⊢
    apply cross_one
    refine ⟨rfl, x, Finset.mem_insert_self _ _, Or.inr ?_⟩
    rwa [Finset.erase_insert hx]
  · obtain ⟨a, c, heq, hac, ha, _⟩ := cross_orient hxy (s (X ∪ {x,y}))
    rw [heq] at hd
    rw [heq, Finset.union_insert, Finset.union_singleton] at ha hne ⊢
    have hax : a ∉ X := fun hm => Finset.disjoint_left.mp hd hm (by simp)
    have hcx : c ∉ X := fun hm => Finset.disjoint_left.mp hd hm (by simp)
    have harest : a ∉ insert c X := by simp [hac, hax]
    by_cases hr : s (insert c X) = s (insert a (insert c X))
    · have hs : Good s (s (insert a (insert c X))) {a} :=
        ⟨ha, a, by simp, Or.inl (by simp)⟩
      have ht : Good s (s (insert a (insert c X))) (insert c X) := by
        refine ⟨hr, c, Finset.mem_insert_self _ _, Or.inr ?_⟩
        rwa [Finset.erase_insert hcx]
      have hdis : Disjoint ({a} : Finset α) (insert c X) :=
        Finset.disjoint_singleton_left.mpr harest
      refine ⟨{{a}, insert c X}, Finset.card_le_two, ?_, ?_, ?_⟩
      · rw [Finset.biUnion_insert, Finset.singleton_biUnion]
        exact Finset.singleton_union a (insert c X)
      · intro U hU W hW hne'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hU hW
        rcases hU with rfl | rfl <;> rcases hW with rfl | rfl
        · exact (hne' rfl).elim
        · exact hdis
        · exact hdis.symm
        · exact (hne' rfl).elim
      · intro U hU
        simp only [Finset.mem_insert, Finset.mem_singleton] at hU
        rcases hU with rfl | rfl
        · exact hs
        · exact ht
    · apply cross_one
      refine ⟨rfl, a, Finset.mem_insert_self _ _, Or.inr ?_⟩
      rwa [Finset.erase_insert harest]

section
variable {α : Type} [DecidableEq α] {s : Finset α → Bool} {b : Bool}
  {F U : Finset (Finset α)}

def Sep (D : Finset (Finset α)) := ∀ X ∈ D, ∀ Y ∈ D, X ≠ Y → Disjoint X Y

omit [DecidableEq α] in
theorem sep_sub (hd : Sep F) (h : U ⊆ F) : Sep U :=
  fun X hx Y hy => hd X (h hx) Y (h hy)

theorem same (hd : Sep F) (hb : ∀ X ∈ F, Block s X)
    (he : ∀ X ∈ F, s X = b) : Pack s b (F.biUnion id) F.card := by
  refine ⟨F,le_rfl,rfl,hd,?_⟩
  intro X hX
  rw [← he X hX]
  exact block_good (hb X hX)

theorem combine (hd : Sep F) (h : U ⊆ F)
    (hp : Pack s b (U.biUnion id) U.card)
    (hq : Pack s b ((F \ U).biUnion id) (F \ U).card) :
    Pack s b (F.biUnion id) F.card := by
  obtain ⟨P,hp,ep,dp,gp⟩ := hp
  obtain ⟨Q,hq,eq,dq,gq⟩ := hq
  have disc : ∀ X ∈ P, ∀ Y ∈ Q, Disjoint X Y := by
    intro X hx Y hy
    apply disjoint_left.mpr
    intro a ha ha'
    have h1 : a ∈ P.biUnion id := mem_biUnion.mpr ⟨X,hx,ha⟩
    have h2 : a ∈ Q.biUnion id := mem_biUnion.mpr ⟨Y,hy,ha'⟩
    rw [ep] at h1
    rw [eq] at h2
    obtain ⟨B,hB,haB⟩ := mem_biUnion.mp h1
    obtain ⟨C,hC,haC⟩ := mem_biUnion.mp h2
    obtain ⟨hc,hc'⟩ := mem_sdiff.mp hC
    exact disjoint_left.mp (hd B (h hB) C hc (fun e => hc' (e ▸ hB))) haB haC
  refine ⟨P ∪ Q, ?_, ?_, ?_, ?_⟩
  · have := card_sdiff_add_card_eq_card h
    exact (card_union_le _ _).trans (by omega)
  · rw [union_biUnion,ep,eq,← union_biUnion,union_sdiff_of_subset h]
  · intro X hx Y hy hne
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact dp X hx Y hy hne
    · exact disc X hx Y hy
    · exact (disc Y hy X hx).symm
    · exact dq X hx Y hy hne
  · intro X hx
    exact (mem_union.mp hx).elim (gp X) (gq X)

/-- Follow a change of color from a nonempty subfamily to the full family.
A first change needs only two parts, even if it involves many blocks. -/
theorem first_change (hd : Sep F) (hb : ∀ X ∈ F, Block s X)
    (h : U ⊆ F) (hu : U.Nonempty)
    (hne : s (U.biUnion id) ≠ s (F.biUnion id)) :
    ∃ D ⊆ F, U ⊆ D ∧ Pack s (s (F.biUnion id)) (D.biUnion id) D.card := by
  classical
  let L := F.powerset.filter fun D => U ⊆ D ∧ s (D.biUnion id) = s (F.biUnion id)
  have hL : L.Nonempty := ⟨F,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h,rfl⟩⟩
  obtain ⟨D,hD,hmin⟩ := exists_min_image L card hL
  obtain ⟨hD',hud,he⟩ := mem_filter.mp hD
  have hdf := mem_powerset.mp hD'
  have hlt : U.card < D.card := by
    apply card_lt_card
    exact ⟨hud,fun h' => hne ((congrArg (fun C : Finset (Finset α) =>
      s (C.biUnion id)) (Subset.antisymm hud h')).trans he)⟩
  obtain ⟨A,ha,hau⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hprev : s ((D.erase A).biUnion id) ≠ s (D.biUnion id) := by
    intro hx
    have hx' : D.erase A ∈ L :=
      mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hdf),
        subset_erase.mpr ⟨hud,hau⟩,hx.trans he⟩
    exact (Nat.not_le_of_lt (card_erase_lt_of_mem ha)) (hmin _ hx')
  have hd' : Disjoint ((D.erase A).biUnion id) A := by
    apply disjoint_left.mpr
    intro i hi hi'
    obtain ⟨B,hB,hiB⟩ := mem_biUnion.mp hi
    obtain ⟨hne',hB'⟩ := mem_erase.mp hB
    exact disjoint_left.mp (hd _ (hdf hB') _ (hdf ha) hne') hiB hi'
  have he' : (D.erase A).biUnion id ∪ A = D.biUnion id := by
    calc
      _ = (insert A (D.erase A)).biUnion id := by rw [biUnion_insert,id_eq,union_comm]
      _ = _ := by rw [insert_erase ha]
  have hc := cross (hb A (hdf ha)) hd' (by rwa [he'])
  rw [he',he] at hc
  obtain ⟨P,hp,rest⟩ := hc
  have := card_pos.mpr hu
  exact ⟨D,hdf,hud,P,by omega,rest⟩

/-- The blocks of sign opposite to the union either trigger a first change
or contain a subfamily that admits a partition of either sign. -/
theorem partition (hd : Sep F) (hb : ∀ X ∈ F, Block s X) :
    ∃ b, Pack s b (F.biUnion id) F.card := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    let t := s (F.biUnion id)
    let N := F.filter fun X => s X ≠ t
    have hn : N ⊆ F := filter_subset _ _
    have hn' : ∀ X ∈ N, s X ≠ t := fun _ hx => (mem_filter.mp hx).2
    by_cases h : N.Nonempty
    · by_cases ht : s (N.biUnion id) = t
      · obtain ⟨B,hB⟩ := h
        have e : s (({B} : Finset (Finset α)).biUnion id) ≠ s (N.biUnion id) := by
          rw [ht,singleton_biUnion]
          exact hn' B hB
        obtain ⟨D,hdn,hbd,hD⟩ := first_change (sep_sub hd hn) (fun X hx => hb X (hn hx))
          (singleton_subset_iff.mpr hB) (singleton_nonempty _) e
        rw [ht] at hD
        have hdf := hdn.trans hn
        obtain ⟨b,hb'⟩ := ih (F \ D) (sdiff_ssubset hdf
          ⟨B,singleton_subset_iff.mp hbd⟩) (sep_sub hd sdiff_subset)
          (fun X hX => hb X (mem_sdiff.mp hX).1)
        refine ⟨b,combine hd hdf ?_ hb'⟩
        by_cases e : b = t
        · exact e.symm ▸ hD
        apply same (sep_sub hd hdf) (fun X hx => hb X (hdf hx))
        intro X hX
        exact (by decide : ∀ i j k : Bool, i ≠ k → j ≠ k → i = j)
          _ _ _ (hn' X (hdn hX)) e
      · obtain ⟨D,hdf,hnd,hD⟩ := first_change hd hb hn h ht
        refine ⟨t,combine hd hdf hD (same (sep_sub hd sdiff_subset)
          (fun X hx => hb X (mem_sdiff.mp hx).1) ?_)⟩
        intro X hx
        by_contra hxt
        exact (mem_sdiff.mp hx).2 (hnd (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hxt⟩))
    · refine ⟨t,same hd hb ?_⟩
      intro X hx
      by_contra hxt
      exact h ⟨X,mem_filter.mpr ⟨hx,hxt⟩⟩
end


end EfSign

open Finset EfSign in
theorem ef1_common_signs_with_one_unrestricted_agent
    (n m : ℕ) (i₀ : Fin n) (v : Fin n → Finset (Fin m) → ℝ)
    (s : Finset (Fin m) → Bool) (d : Fin n → Bool)
    (hc : ∀ b, (univ.filter fun x : Fin m => s {x} = b).card ≤ n)
    (hs : ∀ i, i ≠ i₀ → ∀ X,
      (s X = d i → v i ∅ ≤ v i X) ∧ (s X ≠ d i → v i X ≤ v i ∅)) :
    ∃ a : Fin m → Fin n, ∀ i j : Fin n,
      let A : Fin n → Finset (Fin m) := fun k => Finset.univ.filter (fun g => a g = k)
      v i (A j) ≤ v i (A i) ∨
        ∃ g ∈ A i ∪ A j, v i ((A j).erase g) ≤ v i ((A i).erase g) := by
  obtain ⟨F,hF,he,hsep,hblocks⟩ := initial s univ n hc
  obtain ⟨b,P,hp,hu,hd,hgood⟩ := EfSign.partition (F := F) (s := s) hsep hblocks
  obtain ⟨a,hslots,hmax⟩ := place i₀ (v i₀) P (hp.trans hF) (hu.trans he) hd
  let A := fun k => univ.filter (fun g => a g = k)
  have slots : ∀ k, Good s b (A k) ∨ A k = ∅ :=
    fun k => (hslots k).imp_left (hgood _)
  refine ⟨a,?_⟩
  intro i j
  change v i (A j) ≤ v i (A i) ∨
    ∃ g ∈ A i ∪ A j, v i ((A j).erase g) ≤ v i ((A i).erase g)
  by_cases hi : i = i₀
  · subst i
    exact .inl (hmax j)
  by_cases hij : i = j
  · subst j
    exact .inl le_rfl
  have hdis : Disjoint (A i) (A j) :=
    disjoint_left.mpr fun _ h₁ h₂ => hij ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  by_cases h : b = d i
  · have hi' : v i ∅ ≤ v i (A i) := by
      rcases slots i with h'|h'
      · exact (hs i hi _).1 (h'.1.trans h)
      · rw [h']
    rcases slots j with ⟨_,g,hg,her⟩ | hj
    · refine .inr ⟨g,mem_union_right _ hg,?_⟩
      rw [erase_eq_of_notMem (fun hg' => disjoint_left.mp hdis hg' hg)]
      rcases her with hzero|hneq
      · rwa [hzero]
      · exact ((hs i hi _).2 (fun heq => hneq (heq.trans h.symm))).trans hi'
    · exact .inl (hj.symm ▸ hi')
  · have hj' : v i (A j) ≤ v i ∅ := by
      rcases slots j with h'|h'
      · exact (hs i hi _).2 (fun heq => h (h'.1.symm.trans heq))
      · rw [h']
    rcases slots i with ⟨_,g,hg,her⟩ | hi'
    · refine .inr ⟨g,mem_union_left _ hg,?_⟩
      rw [erase_eq_of_notMem (fun hg' => disjoint_left.mp hdis hg hg')]
      rcases her with hzero|hneq
      · rwa [hzero]
      · have ht := (by decide : ∀ x y z : Bool, x ≠ y → y ≠ z → x = z)
          _ _ _ hneq h
        exact hj'.trans ((hs i hi _).1 ht)
    · exact .inl (hi'.symm ▸ hj')
