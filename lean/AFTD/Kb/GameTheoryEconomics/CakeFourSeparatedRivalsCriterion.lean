import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeFourAdjacentRunnerField
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsShortAwardCriterion
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsInfinitesimalCriterion
import AFTD.Kb.GameTheoryEconomics.CakeTwoIntervalsOrderedFieldCriterion
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.CakeTwoStockMarginQueryBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeEnvyFreeIntervals
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.BoundedEnvyFreeTwoIntervalsThree

/-!
# cake_four_separated_rivals_criterion

Topic: fair_division   Node: 7d3b4d535569

Provenance: helper lemma. The separated case of cake_four_one_pair_query_bound, OP-4191, session 10, IN-2741. Experiments 77822 and 77829 use the opposite trimming orientation. See state/campaigns/bounded_envy_free_two_intervals/session10.md.

The existence of a uniformly bounded protocol for complete two-interval envy-free division of all four-agent profiles with the last two identical is equivalent to the following restricted assertion. On every countable linearly ordered field with four increasing bijections fixing zero and one, the last two equal to the identity, each interval is valued by its increment. For equal length quarters, suppose the first two rows have a common strict favorite and neither has a runner-up touching it. Then there is a complete envy-free division with at most two intervals per recipient.
-/

namespace CakeApart
open CakeThin CakeBack
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 3500
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def reflected (F : K ≃o K) : K ≃o K where
  toFun x := 1 - F (1-x)
  invFun x := 1 - F.symm (1-x)
  left_inv x := by simp
  right_inv x := by simp
  map_rel_iff' := by
    intro x y
    change 1 - F (1-x) ≤ 1 - F (1-y) ↔ x ≤ y
    rw [sub_le_sub_iff_left,F.le_iff_le,sub_le_sub_iff_left]

lemma turn (F : Fin 4 → K ≃o K) (d : Solved (fun i => ⇑(reflected (F i)))) :
    Solved (fun i => ⇑(F i)) := by
  obtain ⟨m,x,o,a,b,u,c,h⟩ := d
  let y (k : ℕ) := 1-x (m-k)
  let r : Equiv.Perm (Fin m) := Fin.revPerm
  refine ⟨m,y,o ∘ r,by simp [y,b],by simp [y,a],?_,?_,?_⟩
  · intro j p
    exact sub_le_sub_left (by
      have e : m-j = m-(j+1)+1 := by omega
      rw [e]
      exact u _ (by omega)) _
  · intro i
    have q := Equiv.sum_comp r (fun j => if o j=i then (1:ℕ) else 0)
    simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at q
    exact q.trans_le (c i)
  intro i j
  have rev (l : Fin m) :
      F i (y (l.val+1))-F i (y l.val) =
      reflected (F i) (x ((r l).val+1)) - reflected (F i) (x (r l).val) := by
    have x₁ : (r l).val = m-(l.val+1) := by
      change m-(l.val+1)=_
      rfl
    have x₂ : (r l).val+1 = m-l.val := by omega
    rw [x₂,x₁]
    change F i (1-x (m-(l.val+1))) - F i (1-x (m-l.val)) =
      (1-F i (1-x (m-l.val)))-(1-F i (1-x (m-(l.val+1))))
    ring
  have pay (z : Fin 4) :
      (∑ l : Fin m, if (o ∘ r) l=z then F i (y (l.val+1))-F i (y l.val) else 0) =
      ∑ l : Fin m, if o l=z then reflected (F i) (x (l.val+1)) - reflected (F i) (x l.val) else 0 := by
    simp only [Function.comp_apply,rev]
    exact Equiv.sum_comp r (fun l => if o l=z then
      reflected (F i) (x (l.val+1)) - reflected (F i) (x l.val) else 0)
  rw [pay,pay]
  exact h i j

def value (E : Fin 4 → K ≃o K) := scores (fun i => ⇑(E i))

def copy (E : Fin 4 → K ≃o K) := ∀ j : Fin 2, E j.succ.succ = OrderIso.refl K

def Next (E : Fin 4 → K ≃o K) (H J : Fin 4) :=
  (∀ z, z≠H → value E 0 z ≤ value E 0 J) ∨
  (∀ z, z≠H → value E 1 z ≤ value E 1 J)

lemma forward (E : Fin 4 → K ≃o K) (dup : copy E) (H J : Fin 4)
    (top : Lead (n:=2) (value E) H) (succ : H.val+1=J.val) (ch : Next E H J) :
    Solved (fun i => ⇑(E i)) := by
  have eq : (fun i => ⇑(E i)) = (![⇑(E 0),⇑(E 1),id,id] : Fin 4 → K → K) := by
    funext i y
    fin_cases i
    · rfl
    · rfl
    · exact congrArg (fun f : K ≃o K => f y) (dup 0)
    exact congrArg (fun f : K ≃o K => f y) (dup 1)
  rw [eq]
  let x := marks (K:=K) 4
  have inc (z : ℕ) := (mesh (K:=K) (N:=4) (by decide)).2.2 z
  have width (z : ℕ) : x (z+1)-x z=1/4 := by simp [x,marks]; ring
  have main (U V : Fin 4) (u : U≠H) (v : V≠H) (j : J≠H)
      (ok : CakeBorder.layout (x H.val) (x (J.val+1)) (x U.val) (x (U.val+1))
        (x V.val) (x (V.val+1))) :
      CakeBorder.Solved (E 0) (E 1) := by
    apply cake_four_adjacent_runner_field K (E 0) (E 1) (x H.val) (x J.val) (x (J.val+1))
      (x U.val) (x (U.val+1)) (x V.val) (x (V.val+1)) ok
      (by rw [←succ]; exact inc _) (inc _)
    · rw [width,width,width,←succ,width]
      exact ⟨rfl,rfl,rfl⟩
    have b (i : Fin 4) (hi : rival (n:=2) i) :
        max (value E i J) (max (value E i U) (value E i V)) ≤ value E i H :=
      max_le (top i hi J j).le (max_le (top i hi U u).le (top i hi V v).le)
    have e (i) (r : ∀ z, z≠H → value E i z ≤ value E i J) :
        value E i J = max (value E i J) (max (value E i U) (value E i V)) :=
      (max_eq_left (max_le (r U u) (r V v))).symm
    have r := ch.imp (e 0) (e 1)
    have b₀ := b 0 (.inl rfl)
    have b₁ := b 1 (.inr rfl)
    unfold value scores at b₀ b₁
    rw [succ] at b₀ b₁
    exact ⟨b₀,b₁,r⟩
  have z : x 0 = 0 := (mesh (K:=K) (N:=4) (by decide)).1
  have y : x 4 = 1 := (mesh (K:=K) (N:=4) (by decide)).2.1
  have idx : H=0 ∧ J=1 ∨ H=1 ∧ J=2 ∨ H=2 ∧ J=3 := by omega
  rcases idx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact main 2 3 (by decide) (by decide) (by decide)
      ⟨inc 2,inc 3,.inl ⟨z,rfl,rfl,y⟩⟩
  · exact main 0 3 (by decide) (by decide) (by decide)
      ⟨inc 0,inc 3,.inr (.inl ⟨z,rfl,rfl,y⟩)⟩
  exact main 0 1 (by decide) (by decide) (by decide)
    ⟨inc 0,inc 1,.inr (.inr (.inl ⟨z,rfl,rfl,y⟩))⟩

lemma backward (E : Fin 4 → K ≃o K) (dup : copy E) (H J : Fin 4)
    (top : Lead (n:=2) (value E) H) (succ : J.val+1=H.val) (ch : Next E H J) :
    Solved (fun i => ⇑(E i)) := by
  let D := fun i => reflected (E i)
  have dup' : copy D := by
    intro j
    ext x
    simp [D,dup j,reflected]
  have val (i z : Fin 4) : value D i z = value E i z.rev := by
    change (1-E i (1-marks 4 (z.val+1))) - (1-E i (1-marks 4 z.val)) =
      E i (marks 4 (z.rev.val+1))-E i (marks 4 z.rev.val)
    have a : 1-marks (K:=K) 4 (z.val+1)=marks 4 z.rev.val := by
      fin_cases z <;> norm_num [marks,Fin.rev]
    have b : 1-marks (K:=K) 4 z.val=marks 4 (z.rev.val+1) := by
      fin_cases z <;> norm_num [marks,Fin.rev]
    rw [a,b]; ring
  have rev (z : Fin 4) (p : z ≠ H.rev) : z.rev ≠ H := by
    rintro rfl
    simp at p
  apply turn E
  apply forward D dup' H.rev J.rev
  · intro i hi z p
    rw [val,val,Fin.rev_rev]
    exact top i hi _ (rev z p)
  · change 4-(H.val+1)+1=4-(J.val+1)
    omega
  have aux (i : Fin 4) (r : ∀ z, z≠H → value E i z ≤ value E i J) :
      ∀ z, z≠H.rev → value D i z ≤ value D i J.rev := by
    intro z hz
    rw [val,val,Fin.rev_rev]
    exact r _ (rev _ hz)
  exact ch.imp (aux 0) (aux 1)

def Hard (E : Fin 4 → K ≃o K) :=
  ∃ H, Lead (n:=2) (value E) H ∧ ∀ i, rival (n:=2) i → ∀ j : Fin 4,
    H.val+1=j.val ∨ j.val+1=H.val → ∃ r, r≠H ∧ value E i j < value E i r

def TestApart :=
  ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Countable K]
    (E : Fin 4 → K ≃o K), copy E → (∀ i, E i 0=0 ∧ E i 1=1) → Hard E →
    Solved (fun i => ⇑(E i))

lemma reduce : Uniform 2 ↔ TestApart := by
  constructor
  · intro h L _ _ _ _ E d f _
    exact CakeThin.strict (n:=2) (by decide) E d f (.inl h)
  intro test
  apply (CakeSign.combine (n:=2) (by decide)).mpr
  intro L _ _ _ _ E d f q
  obtain ⟨⟨H,u,_⟩,_⟩ := q
  by_cases haveOne : ∃ J : Fin 4, (H.val+1=J.val ∨ J.val+1=H.val) ∧ Next E H J
  · obtain ⟨J,j|j,e⟩ := haveOne
    · exact forward E d H J u j e
    exact backward E d H J u j e
  apply test L E d f
  refine ⟨H,u,?_⟩
  intro i hi j hj
  by_contra! h
  apply haveOne
  refine ⟨j,hj,?_⟩
  rcases hi with rfl|rfl
  · exact .inl h
  exact .inr h

lemma protocol : Uniform 2 ↔
    ∃ (T : ℕ) (p : RwCakeProtocol 4), rw_cake_queries_le T p ∧
      ∀ μ : Fin 4 → MeasureTheory.Measure ℝ, is_cake_profile μ →
        μ 2 = μ 3 → rw_cake_envy_free_intervals 2 μ p := by
  constructor
  · rintro ⟨t,p,g,h⟩
    refine ⟨t,p,g,?_⟩
    intro μ m s
    apply h μ m
    intro i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact s | exact s.symm
  rintro ⟨t,p,g,h⟩
  exact ⟨t,p,g,fun μ m e => h μ m (e 0 1)⟩
end
end CakeApart

theorem cake_four_separated_rivals_criterion :
    (∃ (T : ℕ) (p : RwCakeProtocol 4), rw_cake_queries_le T p ∧
      ∀ μ : Fin 4 → MeasureTheory.Measure ℝ, is_cake_profile μ →
        μ 2 = μ 3 → rw_cake_envy_free_intervals 2 μ p) ↔
    ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Countable K]
    (E : Fin 4 → K ≃o K), (∀ j : Fin 2, E j.succ.succ = OrderIso.refl K) →
    (∀ i, E i 0=0 ∧ E i 1=1) →
    (
      let V (i j : Fin 4) := E i (((j.val+1:ℕ):K)/((4 : ℕ):K)) - E i ((j.val:K)/((4 : ℕ):K))
      ∃ H, (∀ i, i=0 ∨ i=1 → ∀ j, j≠H → V i j < V i H) ∧
        ∀ i, i=0 ∨ i=1 → ∀ j : Fin 4, H.val+1=j.val ∨ j.val+1=H.val →
          ∃ r, r≠H ∧ V i j < V i r) →
    ∃ (k : ℕ) (x : ℕ → K) (o : Fin k → Fin 4), x 0=0 ∧ x k=1 ∧
      (∀ j < k, x j ≤ x (j+1)) ∧
      (∀ i, (Finset.univ.filter fun j => o j=i).card ≤ 2) ∧
      ∀ i j, (∑ r : Fin k, if o r=j then E i (x (r.val+1)) - E i (x r.val) else 0) ≤
        ∑ r : Fin k, if o r=i then E i (x (r.val+1)) - E i (x r.val) else 0 := by
  exact CakeApart.protocol.symm.trans CakeApart.reduce
