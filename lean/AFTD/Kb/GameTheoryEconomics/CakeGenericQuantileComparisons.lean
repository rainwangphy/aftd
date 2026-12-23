import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeFiniteAvoidanceCriterion
import AFTD.Kb.GameTheoryEconomics.CakeCountableOrderAutomorphismCriterion
import AFTD.Kb.GameTheoryEconomics.HasBoundedEnvyFreeIntervalProtocol
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cake_generic_quantile_comparisons

Topic: fair_division   Node: b4f9024f40a4

Provenance: original. Related work: OP-4191. Consequence of cake_finite_avoidance_criterion for finite menus of quantile levels and coefficients. The menu controls only which ties can be excluded, with no restriction on where a final allocation can cut.

Fix a positive natural number n. A bounded deterministic query protocol for complete envy-free division into at most two intervals per agent on all real nonatomic probability cakes, valid for every legal answer, exists if and only if the following holds. For every countable linearly ordered field K there exist finite subsets S,C of K. Consider any n order automorphisms E_i of K fixing zero and one, with E_0 the identity, satisfying both conditions below. At each interior point y at most one agent i has E_i(y) in S. Also, for each i, for every finite set P of points each of which is an endpoint 0 or 1 or an interior point y with E_j(y) in S for some j, and every function a from K to K with a(y) in C on P, if the sum of E_i(y) times a(y) over P belongs to C, then every y in P with nonzero coefficient is an endpoint or has E_i(y) in S. For every such family of automorphisms there exist a natural m, a sequence t from the naturals into K increasing weakly from t(0)=0 to t(m)=1, and owners o from Fin m to Fin n with at most two indices per owner. For all i,j the sum of E_i(t(l+1)) minus E_i(t(l)) over intervals l assigned to j is at most the corresponding sum over intervals assigned to i.
-/

namespace CakeMarked
open Finset CakeAvoid
noncomputable section
variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def blocked (S C V : Finset K) : Finset K :=
  let U := insert 0 (insert 1 (S ∪ V))
  S ∪ (U ×ˢ C).powerset.biUnion fun T =>
    C.biUnion fun b => C.image fun d => (b - ∑ p ∈ T, p.1 * p.2) / d

def Ground (S : Finset K) (E : Family K n) (y : K) : Prop :=
  y = 0 ∨ y = 1 ∨ (0 < y ∧ y < 1 ∧ ∃ j, E j y ∈ S)

lemma single {S C : Finset K} {E : Family K n} {x : ℕ → K}
    (fr : ∀ j, Free (fun _ => blocked S C) E x j)
    (h : Function.Surjective x) (y : K) (l : 0 < y) (r : y < 1)
    (i j : Fin n) (hi : E i y ∈ S) (hj : E j y ∈ S) : i=j := by
  have e : ∃ k, x k = y := h y
  have p := Nat.find_spec e
  obtain ⟨c,hc⟩ := fr (Nat.find e) (by rwa [p]) (by rwa [p]) (by
    intro k hk
    rw [p]
    exact Nat.find_min e hk)
  have u (a : Fin n) (ha : E a y ∈ S) : a = c := by
    by_contra ne
    apply hc a ne
    exact mem_union_left _ (by rwa [p])
  exact (u i hi).trans (u j hj).symm

lemma affine [Countable K] {S C : Finset K} {E : Family K n} {x : ℕ → K} (fix : Good E)
    (fr : ∀ j, Free (fun _ => blocked S C) E x j)
    (h : Function.Surjective x) (i : Fin n) (P : Finset K)
    (g : ∀ y ∈ P, Ground S E y) (a : K → K) (ha : ∀ y ∈ P, a y ∈ C)
    (b : K) (hb : b ∈ C) (e : ∑ y ∈ P, E i y * a y = b) :
    ∀ y ∈ P, a y ≠ 0 → y=0 ∨ y=1 ∨ E i y ∈ S := by
  classical
  let T := P.filter (fun y => a y ≠ 0 ∧ y ≠ 0 ∧ y ≠ 1 ∧ E i y ∉ S)
  by_contra! bad
  obtain ⟨y,hy,ay,zy,oy,ny⟩ := bad
  have ne : T.Nonempty := ⟨y,mem_filter.mpr ⟨hy,ay,zy,oy,ny⟩⟩
  let rk (z : K) := Nat.find (h z)
  have hit (z) : x (rk z) = z := Nat.find_spec (h z)
  obtain ⟨z,hz,mx⟩ := T.exists_max_image rk ne
  obtain ⟨pz,az,zz,oz,nz⟩ := mem_filter.mp hz
  obtain ⟨l,r,k,hk⟩ := ((g z pz).resolve_left zz).resolve_left oz
  have f := fr (rk z) (by rwa [hit]) (by rwa [hit]) (by
    intro j hj
    rw [hit]
    exact Nat.find_min (h z) hj)
  obtain ⟨c,hc⟩ := f
  have kc : k = c := by
    by_contra n
    exact hc _ n (mem_union_left _ (by rwa [hit]))
  have ic : i ≠ c := by
    intro w
    exact nz (by rwa [w,← kc])
  apply hc _ ic
  let V := earlier (E i) x (rk z)
  let U := insert 0 (insert 1 (S ∪ V))
  let R := (P.erase z).filter (fun w => a w ≠ 0)
  let M (w : K) := (E i w,a w)
  have sub : R.image M ⊆ U ×ˢ C := by
    intro p hp
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
    obtain ⟨hw,wa⟩ := mem_filter.mp hw
    obtain ⟨wz,pw⟩ := mem_erase.mp hw
    refine mem_product.mpr ⟨?_,ha w pw⟩
    change E i w ∈ U
    by_cases u : E i w ∈ S
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ u))
    by_cases v : w=0
    · subst w
      rw [(fix i).1]
      exact mem_insert_self _ _
    by_cases o : w=1
    · subst w
      rw [(fix i).2]
      exact mem_insert_of_mem (mem_insert_self _ _)
    have small : rk w < rk z := lt_of_le_of_ne
      (mx w (mem_filter.mpr ⟨pw,wa,v,o,u⟩)) (fun q => wz (by rw [← hit w,q,hit z]))
    refine mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ ?_))
    exact mem_earlier.mpr ⟨rk w,small,by rw [hit]⟩
  have sum : (∑ p ∈ R.image M, p.1*p.2) + E i z * a z = b := by
    rw [Finset.sum_image (show Set.InjOn M (↑R) from
      fun _ _ _ _ H => (E i).injective (congrArg Prod.fst H))]
    change (∑ w ∈ R, E i w * a w) + _ = b
    have eq : ∑ w ∈ R, E i w * a w = ∑ w ∈ P.erase z, E i w * a w := by
      unfold R
      rw [sum_filter]
      apply sum_congr rfl
      intro w _
      split
      · rfl
      rename_i h₀
      rw [not_not.mp h₀,mul_zero]
    rw [eq,sum_erase_add _ _ pz,e]
  rw [hit]
  refine mem_union_right _ (mem_biUnion.mpr ⟨R.image M,mem_powerset.mpr sub,
    mem_biUnion.mpr ⟨b,hb,mem_image.mpr ⟨a z,ha z pz,?_⟩⟩⟩)
  exact (div_eq_iff az).mpr (by linarith)
end
end CakeMarked

theorem cake_generic_quantile_comparisons {n : ℕ} (hn : 0 < n) :
    has_bounded_envy_free_interval_protocol n 2 ↔
    ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Countable K],
      ∃ S C : Finset K, ∀ E : Fin n → K ≃o K, E ⟨0,hn⟩ = OrderIso.refl K →
      (∀ i, E i 0 = 0 ∧ E i 1 = 1) →
      (∀ y : K, 0 < y → y < 1 → ∀ i j, E i y ∈ S → E j y ∈ S → i=j) →
      (∀ i (P : Finset K), (∀ y ∈ P, y=0 ∨ y=1 ∨ (0 < y ∧ y < 1 ∧ ∃ j, E j y ∈ S)) →
        ∀ a : K → K, (∀ y ∈ P, a y ∈ C) → ∀ b ∈ C,
        (∑ y ∈ P, E i y * a y) = b → ∀ y ∈ P, a y ≠ 0 → y=0 ∨ y=1 ∨ E i y ∈ S) →
      ∃ (m : ℕ) (t : ℕ → K) (o : Fin m → Fin n), t 0 = 0 ∧ t m = 1 ∧
        (∀ l < m, t l ≤ t (l+1)) ∧
        (∀ i, (Finset.univ.filter fun l => o l = i).card ≤ 2) ∧
        ∀ i j, (∑ l : Fin m, if o l = j then E i (t (l.val+1)) - E i (t l.val) else 0) ≤
          ∑ l : Fin m, if o l = i then E i (t (l.val+1)) - E i (t l.val) else 0 := by
  classical
  constructor
  · intro h K _ _ _ _
    refine ⟨∅,∅,?_⟩
    intro E z fix _ _
    exact (cake_countable_order_automorphism_criterion hn).mp h K E z fix
  intro h
  apply (cake_finite_avoidance_criterion hn).mpr
  intro K _ _ _ _
  obtain ⟨S,C,f⟩ := h K
  refine ⟨fun _ => CakeMarked.blocked S C,?_⟩
  rintro E z fix ⟨x,hx,avoid⟩
  have fr : ∀ j, CakeAvoid.Free (fun _ => CakeMarked.blocked S C) E x j := avoid
  exact f E z fix (CakeMarked.single fr hx) (CakeMarked.affine fix fr hx)
