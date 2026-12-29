import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1CommonCutSecretive
import AFTD.Kb.GameTheoryEconomics.Ef1CutSupport

/-!
# ef1_two_row_orbits

Topic: fair_division   Node: 1ee3b03db8c8

Provenance: original. Related work: OP-4560, https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf Section 8. Original partial result from the general cut support reduction. Compare ef1_common_cut_secretive on equality across parallel pieces and the arbitrary valuation counterexamples at https://hexagonmath.org/2612.03439v2. Experiments 89052 and 89065 tested the need for an action on all goods.

Let k and m be natural numbers with k positive. There are k rows of m goods each. A piece is a subset of the grid, as in EfCopies.Piece k m. Index two teams by Bool and their members by Fin k, so the agents are the pairs (b,i) in Bool × Fin k. Fix a real valuation u b of pieces for each team and a real valuation v (b,i) for each agent. For each b and i fix a permutation e b i of the k rows. Suppose that for each b and row j the map i ↦ e b i j is injective. Assume EfRowOrbit.Respects (u b) (v (b,i)) (e b i) for every b and i. This means every weak comparison by the team between pieces each contained in a single row holds for that member after applying the row permutation to both pieces. Their two rows may differ. Then there exists a natural cut t ≤ m with the following properties. The 2k indexed pieces are exactly EfCopies.strip m t p for p in Bool × Fin k, the row prefix of length t or the remaining suffix. Each grid cell belongs to the piece of exactly one index p. There is a bijection a from agent pairs to these piece indices, with no prescribed team side, such that for every agent pair i and every index p, EfCopies.Good holds for v i on the assigned strip of index a i versus the strip of index p. Explicitly the assigned strip is valued at least as highly as that rival, either directly or after erasing one item of their union from both strips wherever present. This allows one deletion total on either side of each comparison.
-/

namespace EfRowOrbit
open EfCopies EfRowVote Finset Function
variable {k m : ℕ}

def liftRow (m : ℕ) (e : Equiv.Perm (Fin k)) :
    (Fin k × Fin m) ↪ (Fin k × Fin m) :=
  (Equiv.prodCongr e (Equiv.refl (Fin m))).toEmbedding

def Single (A : Piece k m) := ∃ j, ∀ g ∈ A, g.1 = j

lemma narrow (t : ℕ) (p : Slot k) : Single (strip m t p) := by
  exact ⟨p.2,fun g hg => ((mem_filter.mp hg).2).1⟩

lemma permute (t : ℕ) (b : Bool) (j : Fin k) (e : Equiv.Perm (Fin k)) :
    (strip m t (b,j)).map (liftRow m e) = strip m t (b,e j) := by
  ext g
  rcases g with ⟨l,x⟩
  constructor
  · intro h
    obtain ⟨⟨r,y⟩,hr,hr'⟩ := mem_map.mp h
    change (e r,y) = (l,x) at hr'
    cases hr'
    rw [strip,mem_filter] at hr ⊢
    exact ⟨mem_univ _, congrArg e hr.2.1,hr.2.2⟩
  intro h
  rw [strip,mem_filter] at h
  have eq : l = e j := h.2.1
  subst l
  exact mem_map.mpr ⟨(j,x),mem_filter.mpr ⟨mem_univ _,rfl,h.2.2⟩,rfl⟩

def Respects (u v : Piece k m → ℝ) (e : Equiv.Perm (Fin k)) :=
  ∀ A B, Single A → Single B → u A ≤ u B →
    v (A.map (liftRow m e)) ≤ v (B.map (liftRow m e))

lemma keep {u v : Piece k m → ℝ} {e : Equiv.Perm (Fin k)} (hv : Respects u v e)
    {A B : Piece k m} (ha : Single A) (hb : Single B) (pass : Good u A B) :
    Good v (A.map (liftRow m e)) (B.map (liftRow m e)) := by
  rcases pass with h|⟨g,hg,h⟩
  · exact Or.inl (hv B A hb ha h)
  refine Or.inr ⟨liftRow m e g,?_,?_⟩
  · rw [← map_union]
    exact mem_map.mpr ⟨g,hg,rfl⟩
  rw [← map_erase,← map_erase]
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  exact hv _ _ ⟨b,fun y hy => hb y (mem_of_mem_erase hy)⟩
    ⟨a,fun y hy => ha y (mem_of_mem_erase hy)⟩ h

lemma split (hk : 0 < k) (u : Bool → Piece k m → ℝ) :
    ∃ t, t ≤ m ∧ ∃ f : Bool → Bool, Injective f ∧ ∀ i, Backs (u i) t (f i) := by
  classical
  obtain ⟨t,ht,_,h⟩ := ef1_cut_support hk u
  have pos (b : Bool) : Backs (u true) t b ∨ Backs (u false) t b := by
    have h0 := h b
    rw [Fintype.card_bool] at h0
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (univ.filter fun i => Backs (u i) t b).card by omega)
    have := (mem_filter.mp hi).2
    cases i
    · exact Or.inr this
    exact Or.inl this
  have either (i : Bool) := some_side hk (u i) t
  refine ⟨t,ht,?_⟩
  by_cases pair : Backs (u true) t true ∧ Backs (u false) t false
  · refine ⟨id,injective_id,?_⟩
    rintro (_|_)
    · exact pair.2
    exact pair.1
  have hp : Backs (u false) t true ∧ Backs (u true) t false := by
    have := pos true
    have := pos false
    have := either true
    have := either false
    tauto
  refine ⟨Bool.not,?_,?_⟩
  · intro a b
    cases a <;> cases b <;> simp
  rintro (_|_)
  · exact hp.1
  exact hp.2

end EfRowOrbit

open EfCopies EfRowOrbit Function in
theorem ef1_two_row_orbits {k m : ℕ} (hk : 0 < k)
    (u : Bool → Piece k m → ℝ) (v : Bool × Fin k → Piece k m → ℝ)
    (e : Bool → Fin k → Equiv.Perm (Fin k))
    (free : ∀ b j, Injective fun i => e b i j)
    (hv : ∀ b i, Respects (u b) (v (b,i)) (e b i)) :
    ∃ t, t ≤ m ∧ (∀ g : Fin k × Fin m, ∃! p, g ∈ strip m t p) ∧
      ∃ a : Bool × Fin k → Bool × Fin k, Bijective a ∧
        ∀ i p, Good (v i) (strip m t (a i)) (strip m t p) := by
  obtain ⟨t,ht,f,hf,pass⟩ := EfRowOrbit.split hk u
  unfold EfRowVote.Backs at pass
  choose j hj using pass
  let a : Bool × Fin k → Bool × Fin k := fun x => (f x.1,e x.1 x.2 (j x.1))
  have ha : Injective a := by
    rintro ⟨b,i⟩ ⟨c,l⟩ h
    change (f b,e b i (j b)) = (f c,e c l (j c)) at h
    have eq := hf (congrArg Prod.fst h)
    subst c
    exact Prod.ext rfl (free b (j b) (congrArg Prod.snd h))
  refine ⟨t,ht,sides_cover t,a,Finite.injective_iff_bijective.mp ha,?_⟩
  rintro ⟨b,i⟩ ⟨c,l⟩
  obtain ⟨r,hr⟩ := (e b i).surjective l
  have h := keep (hv b i) (narrow t _) (narrow t _) (hj b (c,r))
  rw [permute,permute,hr] at h
  exact h
