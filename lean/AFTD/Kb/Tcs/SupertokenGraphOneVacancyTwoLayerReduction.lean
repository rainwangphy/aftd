import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraphHighDensityCapacitySubadditivity
import AFTD.Kb.Tcs.SupertokenGraphPartitionWalkLengths
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# supertoken_graph_one_vacancy_two_layer_reduction

Topic: graphs   Node: f599375c07d6

Provenance: helper lemma. Independent routing argument for Conjecture 4.5 of arXiv:2611.06275 (OP-1169).

On any n-site graph, suppose that 2n labels, exactly two per site at both endpoints, can be routed in at most 2nm moves with capacity two everywhere and one fixed extra slot at any chosen root. If the one-vacancy walk bound km holds for capacities two and three, it holds for every capacity s≥2 with k+1=ns.
-/

open SimpleGraph Finset TokenCycleBalanced DenseCapacityJoin
namespace SupertokenRooted
variable {n : ℕ} [NeZero n]
def region (j : ℕ) (r : Fin n) : Set (C n j 3) :=
  {z | ∀ v,pop univ z.val v ≤ 2+(if v=r then 1 else 0)}
def uniform {j : ℕ} (z : C n j 3) := ∀ v,pop univ z.val v=2
def doubleRoute (G : SimpleGraph (Fin n)) (m : ℕ) :=
  ∀ (r : Fin n) (X Y : region (n*2) r),uniform X.val → uniform Y.val →
    ∃ p : ((supertoken_graph G (n*2) 3).induce (region (n*2) r)).Walk X Y,p.length ≤ n*2*m

theorem full {k : ℕ} (T : Finset (Fin k)) (f : Fin k→Fin n) (sz : T.card=n*2)
    (cap : ∀ v,pop T f v ≤ 2) : ∀ v,pop T f v=2 := by
  have eq : (∑ v,pop T f v)=(∑ _ : Fin n,(2:ℕ)) := by rw [TokenCycleLayers.sumPop,sz]; simp
  exact fun v => (sum_eq_sum_iff_of_le (fun v _ => cap v)).mp eq v (mem_univ v)

def trim {k : ℕ} (T : Finset (Fin k)) (f : Fin k→Fin n) (a : ℕ)
    (cap : ∀ v,pop T f v ≤ a) : C n T.card a :=
  ⟨fun j => f (ix T j),fun v => by change pop univ _ v ≤ a; rw [subCount]; exact cap v⟩
theorem reconstruct {k : ℕ} (T : Finset (Fin k)) (f : Fin k→Fin n) (i : Fin k) (hi : i∈T) :
    ix T ((T.orderIsoOfFin rfl).symm ⟨i,hi⟩)=i := by simp [ix,←Finset.coe_orderIsoOfFin_apply]

theorem route {k b : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) (hb : 1<b) (total : k+1=n*(2+b))
    (rooted : doubleRoute G m)
    (rest : ∀ j,j+1=n*b → ∀ X Y : C n j b,∃ p : (supertoken_graph G j b).Walk X Y,p.length ≤ j*m)
    (x y : C n k (2+b)) : ∃ p : (supertoken_graph G k (2+b)).Walk x y,p.length ≤ k*m := by
  classical
  obtain ⟨F,_,size,cx,cy⟩ := DensePacketPartition.choose b 1 (by decide) hb 2 0 (by decide) univ x.val y.val
    (by simpa [Nat.add_comm b 2] using total)
    (fun v => by simpa [Nat.add_comm b 2] using x.property v)
    (fun v => by simpa [Nat.add_comm b 2] using y.property v)
  have fc : F.card=n*2 := by simpa using size
  let R := univ \ F
  have comp : univ \ R=F := by ext i; simp [R]
  have sum : R.card+F.card=k := by simpa [R] using card_sdiff_add_card_eq_card (subset_univ F)
  have rs : R.card+1=n*b := by rw [Nat.mul_add] at total; omega
  have xf := full F x.val fc (fun v => (cx v).1)
  have yf := full F y.val fc (fun v => (cy v).1)
  let X := trim R x.val b fun v => (cx v).2
  let Y := trim R y.val b fun v => (cy v).2
  obtain ⟨p,hp⟩ := rest R.card rs X Y
  let H' := liftHom G R x.val b 2 (fun v => by rw [comp,xf])
  let H : supertoken_graph G R.card b →g supertoken_graph G k (2+b) :=
    { toFun := fun z => ⟨(H' z).val,fun v => (H' z).property v |>.trans (by omega)⟩
      map_rel' := fun h => H'.map_adj h }
  have low : ∃ r,pop R y.val r<b := by
    by_contra! no
    have ub : (∑ _ : Fin n,b) ≤ ∑ v,pop R y.val v := sum_le_sum (fun v _ => no v)
    rw [TokenCycleLayers.sumPop] at ub
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ub
    change n*b ≤ R.card at ub; omega
  obtain ⟨r,lr⟩ := low
  let K : (supertoken_graph G F.card 3).induce (region F.card r) →g supertoken_graph G k (2+b) :=
    { toFun := fun z => ⟨fill F y.val z.val.val,fun v => by
        change pop univ _ v ≤ 2+b
        rw [fullCount]
        have a := z.property v
        have c := (cy v).2
        by_cases eq : v=r
        · subst v; simp at a; change pop (univ \ F) y.val r<b at lr; omega
        · simp [eq] at a; omega⟩
      map_rel' := by
        rintro z w ⟨i,adj,other⟩
        refine ⟨ix F i,by simpa [onIx] using adj,?_⟩
        intro j ne
        by_cases hj : j∈F
        · let l := (F.orderIsoOfFin rfl).symm ⟨j,hj⟩
          have eq : ix F l=j := reconstruct F y.val j hj
          have li : l≠i := fun h => ne (eq.symm.trans (congrArg (ix F) h))
          change fill F y.val z.val.val j=fill F y.val w.val.val j
          simpa [fill,hj,l] using other l li
        · simp [fill,hj] }
  let node (f : Fin k→Fin n) (fullF : ∀ v,pop F f v=2) : region F.card r :=
    ⟨trim F f 3 (fun v => by rw [fullF]; decide),fun v => by
      change pop univ (fun j => f (ix F j)) v ≤ _
      rw [subCount,fullF]; omega⟩
  have even (f : Fin k→Fin n) (a : ∀ v,pop F f v=2) : uniform (node f a).val := by
    intro v; change pop univ (fun j => f (ix F j)) v=2
    rw [subCount,a]
  have localRoute (j : ℕ) (eq : j=n*2) (A B : region j r) (ha : uniform A.val) (hb' : uniform B.val) :
      ∃ q : ((supertoken_graph G j 3).induce (region j r)).Walk A B,q.length ≤ j*m := by
    subst j; exact rooted r A B ha hb'
  obtain ⟨q,hq⟩ := localRoute _ fc (node x.val xf) (node y.val yf) (even x.val xf) (even y.val yf)
  have start : H X=x := by
    apply Subtype.ext; funext i; change fill R x.val X.val i=x.val i
    by_cases hi : i∈R <;> simp [fill,hi,X,trim,reconstruct R x.val]
  have mid : H Y=K (node x.val xf) := by
    apply Subtype.ext; funext i; change fill R x.val Y.val i=fill F y.val (node x.val xf).val.val i
    by_cases hi : i∈F
    · have hr : i∉R := by simp [R,hi]
      simp [fill,hi,hr,node,trim,reconstruct F x.val]
    · have hr : i∈R := by simp [R,hi]
      simp [fill,hi,hr,Y,trim,reconstruct R y.val]
  have finish : K (node y.val yf)=y := by
    apply Subtype.ext; funext i; change fill F y.val (node y.val yf).val.val i=y.val i
    by_cases hi : i∈F <;> simp [fill,hi,node,trim,reconstruct F y.val]
  have budget := congrArg (·*m) sum; rw [Nat.add_mul] at budget
  exact ⟨((p.map H).copy start mid).append ((q.map K).copy rfl finish),by simp; omega⟩
end SupertokenRooted

theorem supertoken_graph_one_vacancy_two_layer_reduction {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    (m : ℕ) (rooted : SupertokenRooted.doubleRoute G m)
    (small : ∀ s k,(s=2 ∨ s=3) → k+1=n*s → ∀ x y : C n k s,
      ∃ p : (supertoken_graph G k s).Walk x y,p.length ≤ k*m)
    (s k : ℕ) (hs : 2 ≤ s) (total : k+1=n*s) (x y : C n k s) :
    ∃ p : (supertoken_graph G k s).Walk x y,p.length ≤ k*m := by
  induction s using Nat.strong_induction_on generalizing k with
  | h s ih =>
    by_cases base : s=2 ∨ s=3
    · exact small _ _ base total x y
    obtain ⟨b,rfl⟩ : ∃ b,s=2+b := ⟨s-2,by omega⟩
    exact SupertokenRooted.route G m (by omega) total rooted
      (fun j eq X Y => ih _ (by omega) j (by omega) eq X Y) x y
