import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteDenseEndpointExtractLayer
import AFTD.Kb.Tcs.SupertokenGraphPartitionWalkLengths
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.V

/-!
# supertoken_graph_high_density_capacity_subadditivity

Topic: graphs   Node: 1a0f241b413d

Provenance: original. Related work: Independent routing argument for Conjecture 4.5 of arXiv:2611.06275, OP-1169.

Let G be a simple graph on n>0 sites. Fix natural numbers a,b,i,j,u,v,A,B with u≤a, 0<v<b, i+u=na and j+v=nb. Assume every pair of i-label configurations at capacity a has a walk of length at most A in its supertoken graph over G, and every pair of j-label configurations at capacity b has one of length at most B. Then every pair of (i+j)-label configurations at capacity a+b has a walk of length at most A+B.
-/

open Finset TokenCycleBalanced
namespace DensePacketPartition
variable {n k : ℕ} [NeZero n]
theorem choose (s h : ℕ) (hh : 0<h) (hs : h<s)
    (l d : ℕ) (dl : d ≤ l) (T : Finset (Fin k)) (x y : Fin k→Fin n)
    (size : T.card+(h+d)=n*(s+l))
    (cx : ∀ v,pop T x v ≤ s+l) (cy : ∀ v,pop T y v ≤ s+l) :
    ∃ U⊆T, U.card+d=n*l ∧
      (∀ v,pop U x v ≤ l ∧ pop (T \ U) x v ≤ s) ∧
      (∀ v,pop U y v ≤ l ∧ pop (T \ U) y v ≤ s) := by
  classical
  induction l generalizing T d with
  | zero =>
    have dz : d=0 := by omega
    exact ⟨∅,by simp,by simp [dz],by simpa [pop] using cx,by simpa [pop] using cy⟩
  | succ l ih =>
    let part := decide (0<d)
    let e := if part then 1 else 0
    have ed : e ≤ d ∧ d-e ≤ l := by by_cases gt : 0<d <;> simp [part,e,gt] <;> omega
    obtain ⟨P,sub,pc,px,py⟩ := finite_dense_endpoint_extract_layer n k (s+(l+1)) (h+d) (by omega) (by omega)
      T x y size cx cy part
    change P.card+e=n at pc
    let R := T \ P
    have card : R.card+P.card=T.card := card_sdiff_add_card_eq_card sub
    have total : R.card+(h+(d-e))=n*(s+l) := by
      rw [show s+(l+1)=(s+l)+1 by omega,Nat.mul_succ] at size; omega
    obtain ⟨V,vr,vc,vx,vy⟩ := ih (d-e) ed.2 R total
      (fun v => by have := (px v).2; change pop R x v+1 ≤ _ at this; omega)
      (fun v => by have := (py v).2; change pop R y v+1 ≤ _ at this; omega)
    have dis : Disjoint P V := disjoint_left.mpr (fun i ip iv => (mem_sdiff.mp (vr iv)).2 ip)
    have compl : T \ (P∪V)=R \ V := by ext i; simp [R]; tauto
    have count (q : Fin k→Fin n) (p₁ : ∀ v,pop P q v ≤ 1 ∧ pop (T \ P) q v+1 ≤ s+(l+1))
        (p₂ : ∀ v,pop V q v ≤ l ∧ pop (R \ V) q v ≤ s) (v : Fin n) :
        pop (P∪V) q v ≤ l+1 ∧ pop (T \ (P∪V)) q v ≤ s := by
      have split : pop (P∪V) q v=pop P q v+pop V q v := by
        simp only [pop,filter_union]; exact card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _))
      have a := p₁ v; have b := p₂ v; rw [split,compl]; omega
    exact ⟨P∪V,union_subset sub (vr.trans sdiff_subset),by rw [card_union_of_disjoint dis,Nat.mul_succ]; omega,
      count x px vx,count y py vy⟩
end DensePacketPartition

theorem supertoken_graph_high_density_capacity_subadditivity {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    (a b i j u v A B : ℕ) (hu : u ≤ a) (hv : 0<v) (vb : v<b)
    (eq₁ : i+u=n*a) (eq₂ : j+v=n*b)
    (left : ∀ X Y : TokenCycleBalanced.C n i a, ∃ p : (supertoken_graph G i a).Walk X Y,p.length ≤ A)
    (right : ∀ X Y : TokenCycleBalanced.C n j b, ∃ p : (supertoken_graph G j b).Walk X Y,p.length ≤ B)
    (x y : TokenCycleBalanced.C n (i+j) (a+b)) :
    ∃ p : (supertoken_graph G (i+j) (a+b)).Walk x y,p.length ≤ A+B := by
  classical
  obtain ⟨F,_,fc,fx,fy⟩ := DensePacketPartition.choose b v hv vb a u hu univ x.val y.val
    (by simp only [card_univ,Fintype.card_fin,Nat.mul_add]; omega)
    (fun w => by simpa only [Nat.add_comm b a] using x.property w)
    (fun w => by simpa only [Nat.add_comm b a] using y.property w)
  have fs : F.card=i := by omega
  have rs : (univ \ F).card=j := by
    have z := card_sdiff_add_card_eq_card (subset_univ F)
    simp only [card_univ,Fintype.card_fin] at z; omega
  obtain ⟨x₁,y₁,x₂,y₂,_,_,glue⟩ := supertoken_graph_partition_walk_lengths G a b rfl x y F fx fy
  have p₁ : ∃ p : (supertoken_graph G F.card a).Walk x₁ y₁,p.length ≤ A := by
    have h : ∀ X Y : C n F.card a,∃ p : (supertoken_graph G F.card a).Walk X Y,p.length ≤ A := by rwa [fs]
    exact h x₁ y₁
  have p₂ : ∃ p : (supertoken_graph G (univ \ F).card b).Walk x₂ y₂,p.length ≤ B := by
    have h : ∀ X Y : C n (univ \ F).card b,∃ p : (supertoken_graph G (univ \ F).card b).Walk X Y,p.length ≤ B := by rwa [rs]
    exact h x₂ y₂
  obtain ⟨p,pa⟩ := p₁; obtain ⟨q,qb⟩ := p₂
  obtain ⟨w,len⟩ := glue p q
  exact ⟨w,by omega⟩
