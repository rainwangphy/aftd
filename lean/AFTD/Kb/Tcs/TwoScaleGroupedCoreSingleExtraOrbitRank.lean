import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteFallingFactorialMomentSeparation
import AFTD.Kb.Tcs.GroupedSkeletonSingleExtraLayerSums
import AFTD.Kb.Tcs.SubdividedStarPrefixOrbitRank
import AFTD.Kb.Tcs.GroupedSkeletonShortPrefixIsolation
import AFTD.Kb.Tcs.F

/-!
# two_scale_grouped_core_single_extra_orbit_rank

Topic: graphs   Node: 5759a90ae2cd

Provenance: helper lemma. Special-family orbit-rank criterion for the one-extra-record method related to arXiv:2612.02091v1, Conjecture 4.4.

A core has at least two nonempty groups, with each group hub joined to a center by H unit edges and joined to each of its terminal sites by A unit edges, where H and A are positive. Place one distinct mandatory token on each terminal and one extra token at a variable core vertex. An automorphism-invariant rational vertex weight that annihilates every full ordered prefix-hull word column must vanish at every core vertex.
-/

open Finset SimpleGraph

namespace TwoScaleGroupedCore

abbrev Vertex (b q A H : ℕ) := Option ((Fin b × Fin H) ⊕ (Fin q × Fin A))

def forward {b q A H : ℕ} (g : Fin q → Fin b) : Vertex b q A H → Vertex b q A H → Prop
  | none, some (Sum.inl (_, k)) => k.val = 0
  | some (Sum.inl (i, k)), some (Sum.inl (j, l)) => i = j ∧ l.val = k.val + 1
  | some (Sum.inl (i, k)), some (Sum.inr (j, l)) => i = g j ∧ k.val + 1 = H ∧ l.val = 0
  | some (Sum.inr (i, k)), some (Sum.inr (j, l)) => i = j ∧ l.val = k.val + 1
  | _, _ => False

def graph {b q A H : ℕ} (g : Fin q → Fin b) : SimpleGraph (Vertex b q A H) where
  Adj x y := forward g x y ∨ forward g y x
  symm := ⟨by intro x y h; exact h.symm⟩
  loopless := ⟨by
    intro x
    cases x with
    | none => simp [forward]
    | some x =>
      cases x with
      | inl p => rcases p with ⟨i,k⟩; simp [forward]
      | inr p => rcases p with ⟨i,k⟩; simp [forward]⟩

noncomputable def record {b q A H : ℕ} (ha : 0 < A) (g : Fin q → Fin b)
    (x : Vertex b q A H) (w : Fin (q+1) → ℕ) : ℕ := by
  classical
  let G : SimpleGraph (Vertex b q A H) := graph g
  let last : Fin A := ⟨A-1, by omega⟩
  let token : Fin (q+1) → Vertex b q A H :=
    Fin.lastCases x (fun j => some (Sum.inr (j,last)))
  exact ((univ : Finset (Equiv.Perm (Fin (q+1)))).filter fun p => ∀ j,
    ((univ : Finset (Vertex b q A H)).filter fun z => ∃ i k : Fin (q+1),
      i ≤ j ∧ k ≤ j ∧ G.dist (token (p i)) z + G.dist z (token (p k)) =
        G.dist (token (p i)) (token (p k))).card = w j).card
end TwoScaleGroupedCore

namespace TwoScaleGroupedCore
open Classical StarPrefix
noncomputable section
set_option maxHeartbeats 1200000
variable {b q A h m : ℕ}

abbrev Flat (m q A : ℕ) := GroupedSkeletonCore.Vertex m q A

def flatten (e : Index b h m) : Flat m q A ≃ Vertex b q A h where
  toFun
    | .inl i => match e i with
      | .inl _ => none
      | .inr t => some (.inl t)
    | .inr t => some (.inr t)
  invFun
    | none => .inl (root e)
    | some (.inl (i,k)) => .inl (stem e i k)
    | some (.inr t) => .inr t
  left_inv := by
    intro x
    rcases x with i|t
    · rcases cases_index e i with rfl|⟨j,k,rfl⟩ <;> simp [root,stem]
    · rfl
  right_inv := by
    rintro (_|⟨⟨i,k⟩|t⟩)
    · simp [root]
    · simp [stem]
    · rfl

lemma mapRoot (e : Index b h m) : flatten (A:=A) (q:=q) e (.inl (root e)) = none := by
  simp [flatten,root]

lemma mapStem (e : Index b h m) (i : Fin b) (k : Fin h) :
    flatten (A:=A) (q:=q) e (.inl (stem e i k)) = some (.inl (i,k)) := by
  simp [flatten,stem]

lemma mapArm (e : Index b h m) (j : Fin q) (l : Fin A) :
    flatten e (.inr (j,l)) = some (.inr (j,l)) := rfl

def relabel (e : Index b h m) (hh : 0<h) (g : Fin q → Fin b) :
    GroupedSkeletonGlue.Gr A (net e) (hub e hh ∘ g) ≃g graph (A:=A) (H:=h) g := by
  refine ⟨flatten e,?_⟩
  intro x y
  change (graph g).Adj (flatten e x) (flatten e y) ↔
    (GroupedSkeletonGlue.Gr A (net e) (hub e hh ∘ g)).Adj x y
  rcases x with x|⟨j,l⟩ <;> rcases y with y|⟨r,s⟩
  · rcases cases_index e x with rfl|⟨i,k,rfl⟩ <;>
      rcases cases_index e y with rfl|⟨u,w,rfl⟩ <;>
      simp only [mapRoot,mapStem] <;>
      simp [graph,forward,GroupedSkeletonGlue.Gr,GroupedSkeletonCore.graph,
        GroupedSkeletonCore.forward,net,root,stem,base,comap_adj]
    tauto
  · rcases cases_index e x with rfl|⟨i,k,rfl⟩ <;>
      simp only [mapRoot,mapStem,mapArm] <;>
      simp [graph,forward,GroupedSkeletonGlue.Gr,GroupedSkeletonCore.graph,
        GroupedSkeletonCore.forward,hub,root,stem]
    simp only [Fin.ext_iff]
    omega
  · rcases cases_index e y with rfl|⟨i,k,rfl⟩ <;>
      simp only [mapRoot,mapStem,mapArm] <;>
      simp [graph,forward,GroupedSkeletonGlue.Gr,GroupedSkeletonCore.graph,
        GroupedSkeletonCore.forward,hub,root,stem]
    simp only [Fin.ext_iff]
    omega
  · rfl

def site (ha : 0<A) (x : Vertex b q A h) : Fin (q+1) → Vertex b q A h :=
  Fin.lastCases x (fun j => some (.inr (j,⟨A-1,by omega⟩)))

lemma tok_eq (e : Index b h m) (ha : 0<A) (x : Flat m q A) (j : Fin (q+1)) :
    site ha (flatten e x) j = flatten e (GroupedSkeletonGlue.tok ha x j) := by
  rcases Fin.eq_castSucc_or_eq_last j with ⟨l,rfl⟩|rfl
  · simp [site,mapArm]
  · simp [site]

lemma rec_eq (e : Index b h m) (hh : 0<h) (ha : 0<A) (g : Fin q → Fin b)
    (x : Flat m q A) (w : Fin (q+1) → ℕ) :
    record ha g (flatten e x) w = GroupedSkeletonCore.record ha (net e) (hub e hh ∘ g) x w := by
  let G := graph (A:=A) (H:=h) g
  let K := GroupedSkeletonGlue.Gr A (net e) (hub e hh ∘ g)
  have hd (u v : Flat m q A) : G.dist (flatten e u) (flatten e v) = K.dist u v :=
    iso_dist (relabel e hh g) (GroupedSkeletonGlue.Gr_conn (conn e) (Fin.pos (root e))) _ _
  let f := site ha (flatten e x)
  let F := GroupedSkeletonGlue.tok ha x
  have card (p : Equiv.Perm (Fin (q+1))) (j : Fin (q+1)) :
      (univ.filter fun z => ∃ i k, i ≤ j ∧ k ≤ j ∧
        G.dist (f (p i)) z + G.dist z (f (p k)) = G.dist (f (p i)) (f (p k))).card =
      (univ.filter fun z => ∃ i k, i ≤ j ∧ k ≤ j ∧
        K.dist (F (p i)) z + K.dist z (F (p k)) = K.dist (F (p i)) (F (p k))).card := by
    symm
    rw [← card_image_of_injective _ (flatten e).injective]
    apply congrArg Finset.card
    ext z
    obtain ⟨z,rfl⟩ := (flatten (q:=q) (A:=A) e).surjective z
    simp only [mem_image,Equiv.apply_eq_iff_eq,exists_eq_right]
    simp only [mem_filter,mem_univ,true_and,f,F,tok_eq,hd]
  unfold record GroupedSkeletonCore.record
  dsimp only
  apply congrArg Finset.card
  ext p
  simp only [mem_filter,mem_univ,true_and]
  apply forall_congr'
  intro j
  exact iff_of_eq (congrArg (· = w j) (card p j))

def permute (g : Fin q → Fin b) (σ : Equiv.Perm (Fin b)) (τ : Equiv.Perm (Fin q))
    (he : ∀ j, g (τ j) = σ (g j)) : graph (A:=A) (H:=h) g ≃g graph (A:=A) (H:=h) g := by
  let e := Equiv.optionCongr (Equiv.sumCongr (Equiv.prodCongr σ (Equiv.refl (Fin h)))
    (Equiv.prodCongr τ (Equiv.refl (Fin A))))
  have hf (x y : Vertex b q A h) : forward g (e x) (e y) ↔ forward g x y := by
    rcases x with _|⟨⟨i,k⟩|⟨j,l⟩⟩ <;> rcases y with _|⟨⟨u,d⟩|⟨v,t⟩⟩ <;>
      simp [e,forward,he]
  exact ⟨e,by intro x y; exact or_congr (hf x y) (hf y x)⟩

lemma group_perm (g : Fin q → Fin b) (i j : Fin b)
    (he : GroupedSkeletonCore.groupSize g i = GroupedSkeletonCore.groupSize g j) :
    ∃ τ : Equiv.Perm (Fin q), ∀ l, g (τ l) = Equiv.swap i j (g l) := by
  let σ := Equiv.swap i j
  have eq (u : Fin b) : GroupedSkeletonCore.groupSize g u = GroupedSkeletonCore.groupSize g (σ u) := by
    by_cases hi : u = i
    · simpa [σ,hi]
    by_cases hj : u = j
    · simpa [σ,hj] using he.symm
    rw [show σ u = u from Equiv.swap_apply_of_ne_of_ne hi hj]
  let T (u) := {l // g l = u}
  have card (u : Fin b) : Fintype.card (T u) = Fintype.card (T (σ u)) := by
    unfold T
    simp only [Fintype.card_subtype]
    exact eq u
  let f (u) : T u ≃ T (σ u) := Fintype.equivOfCardEq (card u)
  let E := Equiv.sigmaFiberEquiv g
  refine ⟨E.symm.trans ((Equiv.sigmaCongr σ f).trans E),?_⟩
  intro l
  exact (f (g l) ⟨l,rfl⟩).property

variable {g : Fin q → Fin b} {a : Vertex b q A h → ℚ}

lemma stem_invariant (inv : ∀ (e : graph (A:=A) (H:=h) g ≃g graph (A:=A) (H:=h) g) x,
    a (e x) = a x) (i j : Fin b)
    (he : GroupedSkeletonCore.groupSize g i = GroupedSkeletonCore.groupSize g j) (k : Fin h) :
    a (some (.inl (i,k))) = a (some (.inl (j,k))) := by
  obtain ⟨τ,hτ⟩ := group_perm g i j he
  have h := inv (permute g _ _ hτ) (some (.inl (i,k)))
  change a (some (.inl (Equiv.swap i j i,k))) = _ at h
  rw [Equiv.swap_apply_left] at h
  exact h.symm

lemma arm_invariant (inv : ∀ (e : graph (A:=A) (H:=h) g ≃g graph (A:=A) (H:=h) g) x,
    a (e x) = a x) (i j : Fin q)
    (he : GroupedSkeletonCore.groupSize g (g i) = GroupedSkeletonCore.groupSize g (g j))
    (k : Fin A) : a (some (.inr (i,k))) = a (some (.inr (j,k))) := by
  obtain ⟨τ,hτ⟩ := group_perm g _ _ he
  have hj : g (τ i) = g j := (hτ i).trans (Equiv.swap_apply_left _ _)
  have ht (l) : g (Equiv.swap (τ i) j l) = Equiv.refl _ (g l) := by
    by_cases hl : l = τ i
    · rw [hl,Equiv.swap_apply_left]; exact hj.symm
    by_cases hl' : l = j
    · rw [hl',Equiv.swap_apply_right]; exact hj
    rw [Equiv.swap_apply_of_ne_of_ne hl hl']; rfl
  have z : a (some (.inr (τ i,k))) = a (some (.inr (i,k))) :=
    inv (permute g _ _ hτ) (some (.inr (i,k)))
  have z' : a (some (.inr (Equiv.swap (τ i) j (τ i),k))) = a (some (.inr (τ i,k))) :=
    inv (permute g _ _ ht) (some (.inr (τ i,k)))
  rw [Equiv.swap_apply_left] at z'
  exact (z'.trans z).symm

end
end TwoScaleGroupedCore

open Finset SimpleGraph in
theorem two_scale_grouped_core_single_extra_orbit_rank
    {b q A H : ℕ} (hb : 2 ≤ b) (ha : 0 < A) (hh : 0 < H)
    (g : Fin q → Fin b) (hs : ∀ i, ∃ j, g j = i)
    (a : TwoScaleGroupedCore.Vertex b q A H → ℚ)
    (hinv : ∀ (e : (TwoScaleGroupedCore.graph (A:=A) (H:=H) g) ≃g (TwoScaleGroupedCore.graph (A:=A) (H:=H) g)) x,
      a (e x) = a x)
    (hw : ∀ w, ∑ x, a x * (TwoScaleGroupedCore.record ha g x w : ℚ) = 0) :
    ∀ x, a x = 0 := by
  classical
  open TwoScaleGroupedCore StarPrefix in
    let e := (Fintype.equivFin (Star b H)).symm
    let a' := fun z : Flat (Fintype.card (Star b H)) q A => a (flatten e z)
    have hq : 2 ≤ q := by
      obtain ⟨i,hi⟩ := hs ⟨0,by omega⟩
      obtain ⟨j,hj⟩ := hs ⟨1,by omega⟩
      have ne : i ≠ j := by
        intro eq
        rw [eq,hj] at hi
        have := congrArg Fin.val hi
        simp at this
      omega
    have hw' (w) : ∑ z, a' z *
        (GroupedSkeletonCore.record ha (net e) (hub e hh ∘ g) z w : ℚ) = 0 := by
      rw [← hw w]
      apply Fintype.sum_equiv (flatten e)
      intro z
      rw [rec_eq e hh]
    have h := subdivided_star_prefix_orbit_rank e hh ha hq g hs a' hw'
      (by
        intro i j he l
        exact arm_invariant hinv i j he l)
      (by
        intro i j he k
        unfold a'
        rw [mapStem,mapStem]
        exact stem_invariant hinv i j he k)
    intro x
    obtain ⟨z,rfl⟩ := (flatten (q:=q) (A:=A) e).surjective x
    exact h z
