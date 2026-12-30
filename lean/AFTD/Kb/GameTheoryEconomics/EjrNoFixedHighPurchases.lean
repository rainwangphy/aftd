import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrAdaptiveSurplusPrices
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrAdaptiveLinkedRepairs
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_no_fixed_high_purchases

Topic: social_choice   Node: b48156d1600a

Provenance: helper lemma. IN-3506, OP-22, approval rankings arXiv:2007.01795 §7.1 Q2. Obstruction in the support model of ejr_adaptive_high_purchases, extracted from 93518 and checked in 93522. It concerns interchanging the two last quantifiers in that model. It leaves approval rankings open.

At every integer t≥3 there are n=2t² voters, subsets D⊆S and two supports in S each having size (t+1)n/(2t). Take a=2 and two hits initially on D. With no promotions, the following holds. For every subset J of S outside D and the promotions, one hit is added on J. A list from F containing all promotions can then be chosen so that initial, J and list hits give each demand a voter with at least t+1 total hits. The sum of total hits truncated at t on S and multiplied by a must pay n times the length of this list and a times the combined sizes of D and J. However there is no subfamily P whose union outside D has twice its size at least n times the number of promotions, together with a single list that works in that sense simultaneously for every J outside D and those promotions in S.
-/

namespace EJRPrepaid
open Finset EJRThree
set_option maxHeartbeats 1600000
variable {n a t : ℕ} {S D A B X : Finset (Fin n)}
variable {F P : Finset (Finset (Fin n))}

lemma small (hn : 0<n) (ht : 1≤t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (bd : (S \ D).card*a ≤ n) :
    ∀ J ⊆ S \ D, ∃ L, works S D J F ∅ a t L := by
  have e : rest S D ∅=S \ D := by simp [rest]
  have x := ejr_adaptive_surplus_prices (k:=1) (P:=∅) (jr (S \ D)) hn ht (by decide) ds
    (empty_subset F) h (by intro i _; unfold jr; split_ifs <;> omega)
    (by intro i d; simp [jr,d]) (by simp [e,sumJ (show S \ D ⊆ S from sdiff_subset)])
    (by
      intro G g
      have q := sum_le_sum_of_subset ((h G g).1) (f:=jr (S \ D))
      rw [sumJ (show S \ D ⊆ S from sdiff_subset)] at q
      rw [one_mul]
      exact (Nat.mul_le_mul_right a q).trans bd)
  rw [← e]
  exact x.2.2

lemma twoCost (L : Blocks n) (i j : Fin n) (h : ∀ H ∈ L, i ∈ H → j ∉ H) :
    deg L i + deg L j ≤ L.length := by
  induction L with
  | nil => simp [EJRThree.nil]
  | cons H L ih =>
    have y := ih (fun B b => h B (by simp [b]))
    have z := h H (by simp)
    rw [more,more,List.length_cons]
    split_ifs <;> first | omega | (exfalso; tauto)

lemma frozenGap (ht : 3≤t) (nn : n=2*(t*t))
    (xs : X.card+1=t*t) (ad : A ⊆ D) (bd : B ⊆ D) (ab : Disjoint A B)
    (sd : S \ D=X) (ds : D ⊆ S) (dsize : D.card=2*(t+1)) :
    ¬ ∃ P ⊆ ({X ∪ A,X ∪ B} : Finset (Finset (Fin n))), afford S D 2 P ∧
      ∃ L, ∀ J ⊆ rest S D P, works S D J {X ∪ A,X ∪ B} P 2 t L := by
  rintro ⟨P,_,pay,L,q⟩
  have ep : P=∅ := by
    unfold afford at pay
    rw [sd] at pay
    by_contra u
    have p := card_pos.mpr (nonempty_iff_ne_empty.mpr u)
    have := Nat.mul_le_mul_right n (show 1≤P.card from p)
    omega
  subst P
  have r : rest S D ∅ = X := by simp [rest,sd]
  rw [r] at q
  obtain ⟨all,_,_,v⟩ := q ∅ (empty_subset X)
  have need : t+1 ≤ L.length := by
    by_contra! low
    have meet (H : Finset (Fin n))
        (m : X ∪ H ∈ ({X ∪ A,X ∪ B} : Finset (Finset (Fin n)))) :
        ∃ i ∈ H, i ∉ X ∧ t+1 ≤ 2+deg L i := by
      obtain ⟨i,z,u⟩ := v _ m
      change t+1 ≤ start D ∅ i + deg L i at u
      have le : deg L i ≤ L.length := List.length_filter_le _ _
      have d : i ∈ D := by
        by_contra nd
        simp [start,nd] at u
        omega
      have nx : i ∉ X := by rw [← sd]; simp [d]
      refine ⟨i,(mem_union.mp z).resolve_left nx,nx,?_⟩
      simpa [start,d] using u
    obtain ⟨i,ia,ix,u⟩ := meet A (by simp)
    obtain ⟨j,jb,jx,w⟩ := meet B (by simp)
    have e := twoCost L i j (by
      intro H h ih jh
      have hh := all H h
      simp only [mem_insert,mem_singleton] at hh
      rcases hh with rfl|rfl
      · exact disjoint_left.mp ab ((mem_union.mp jh).resolve_left jx) jb
      exact disjoint_left.mp ab ia ((mem_union.mp ih).resolve_left ix))
    omega
  have y := (q X le_rfl).2.2.1
  have up : L.length*n+(D.card+X.card)*2 ≤ S.card*(t*2) := by
    apply y.trans
    calc
      _ ≤ ∑ _i ∈ S, t*2 := sum_le_sum (fun i _ => Nat.mul_le_mul_right 2 (min_le_left _ _))
      _ = _ := by rw [sum_const,smul_eq_mul]
  have card := card_sdiff_add_card_eq_card ds
  rw [sd] at card
  have f := Nat.mul_le_mul_right n need
  have eqn := congrArg (fun b => (t+1)*b) nn
  linarith only [eqn,up,f,xs,dsize,card,ht,congrArg (fun x => t*x) card,
    congrArg (fun x => t*x) xs,congrArg (fun x => t*x) dsize]

end EJRPrepaid
open EJRPrepaid EJRThree Finset

theorem ejr_no_fixed_high_purchases (t : ℕ) (ht : 3≤t) :
    ∃ (n : ℕ) (S D : Finset (Fin n)) (F : Finset (Finset (Fin n))),
      0<n ∧ n=2*(t*t) ∧ D ⊆ S ∧ F.card=2 ∧
      (∀ G ∈ F, G ⊆ S ∧ (t+1)*n=G.card*(t*2)) ∧
      (∀ J ⊆ S \ D, ∃ L, works S D J F ∅ 2 t L) ∧
      ¬ ∃ P ⊆ F, afford S D 2 P ∧ ∃ L, ∀ J ⊆ rest S D P, works S D J F P 2 t L := by
  classical
  let n := 2*(t*t)
  have room : 2*(t+1)+(t*t-1)≤n := by
    unfold n
    have v : 1 ≤ t*t := by nlinarith
    nlinarith [show t*t-1+1=t*t by omega]
  have hn : 0<n := by omega
  obtain ⟨D,_,d⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin n)))
    (n:=2*(t+1)) (by simp; omega)
  obtain ⟨A,ad,ac⟩ := exists_subset_card_eq (s:=D) (n:=t+1) (by omega)
  let B := D \ A
  have bd : B ⊆ D := sdiff_subset
  have ab : Disjoint A B := by
    refine disjoint_left.mpr (fun i ia ib => ?_)
    exact (mem_sdiff.mp ib).2 ia
  have bc : B.card=t+1 := by
    have := card_sdiff_add_card_eq_card ad
    unfold B
    omega
  have fit : t*t-1 ≤ ((univ : Finset (Fin n)) \ D).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨X,xs,xc⟩ := exists_subset_card_eq fit
  have xd : Disjoint X D := disjoint_left.mpr (fun i ix => (mem_sdiff.mp (xs ix)).2)
  have x : X.card+1=t*t := by have : 1 ≤ t*t := by nlinarith
                              omega
  let S := X ∪ D
  let F : Finset (Finset (Fin n)) := {X ∪ A,X ∪ B}
  have ds : D ⊆ S := subset_union_right
  have sd : S \ D=X := by
    ext i
    have v : i ∈ X → i ∉ D := fun ix => disjoint_left.mp xd ix
    simp only [S,mem_sdiff,mem_union]
    tauto
  have size : F.card=2 := by
    obtain ⟨i,ia⟩ := card_pos.mp (show 0<A.card by omega)
    have ne : X ∪ A ≠ X ∪ B := by
      intro e
      have h : i ∈ X ∪ A := mem_union.mpr (.inr ia)
      rw [e] at h
      rcases mem_union.mp h with u|u
      · exact disjoint_left.mp xd u (ad ia)
      exact disjoint_left.mp ab ia u
    simp [F,ne]
  have big (H : Finset (Fin n)) (hd : H ⊆ D) (hc : H.card=t+1) :
      X ∪ H ⊆ S ∧ (t+1)*n=(X ∪ H).card*(t*2) := by
    refine ⟨union_subset_union (Subset.refl X) hd,?_⟩
    rw [card_union_of_disjoint (Disjoint.mono_right hd xd),hc]
    unfold n
    linarith only [congrArg (fun j => t*j) x]
  have h (G) (g : G ∈ F) : G ⊆ S ∧ (t+1)*n=G.card*(t*2) := by
    simp only [F,mem_insert,mem_singleton] at g
    rcases g with rfl|rfl
    · exact big A ad ac
    exact big B bd bc
  refine ⟨n,S,D,F,hn,rfl,ds,size,h,?_,frozenGap ht rfl x ad bd ab sd ds d⟩
  apply EJRPrepaid.small hn (by omega) ds (fun G g => ⟨(h G g).1,(h G g).2.le⟩)
  rw [sd]
  unfold n
  omega
