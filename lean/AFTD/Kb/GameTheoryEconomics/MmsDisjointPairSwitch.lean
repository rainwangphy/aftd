import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsPairReserveBound
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsAdjacentPrivateReserve

/-!
# mms_disjoint_pair_switch

Topic: fair_division   Node: 71a928e59dec

Provenance: helper lemma. Transfer lemma for mms_three_label_reserve in OP-4106, IN-2706. The example 76969 shows where the proof uses disjointness of A and B. See state/campaigns/subadditive_half_mms/branches.md.

Let A and B be disjoint finite supports of monotone self-dual rules X and Y. There are two further supports C_t with monotone self-dual rules Z_t indexed by a Boolean, disjoint from each other. X and Y can each win outside both C supports. Assume each of X and Y, paired with Z_false, has the following property for any three disjoint tests. Some test admits two allocations of disjoint wins for the pair with disjoint occupied traces on the test. Then for some fixed t, every family of four disjoint tests has a test with two allocations of three disjoint wins for X,Y,Z_t whose occupied unions have disjoint traces on it.
-/

namespace MmsFork
open Finset MmsAnchor MmsBranch
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {x y z u : Player α} {D E : Fin 4 → Finset α}

def pair (x z : Player α) (K : Finset α) :=
  ∃ S T A B, x.W S ∧ z.W T ∧ Disjoint S T ∧ x.W A ∧ z.W B ∧ Disjoint A B ∧
    Disjoint ((S ∪ T) ∩ K) (A ∪ B)

def tri (x y z : Player α) (K : Finset α) :=
  ∃ S T U L M N, pack x y z S T U ∧ pack x y z L M N ∧
    Disjoint ((S ∪ T ∪ U) ∩ K) (L ∪ M ∪ N)

lemma two (d : Pairwise fun i j => Disjoint (D i) (D j))
    (p : ¬ bad x z) : ∃ i j, i ≠ j ∧ pair x z (D i) ∧ pair x z (D j) := by
  have single (i : Fin 4) : ∃ j, j ≠ i ∧ pair x z (D j) := by
    by_contra! b
    have ex : ∀ i : Fin 4, ∃ f : Fin 3 → Fin 4, Function.Injective f ∧ ∀ a, f a ≠ i :=
      by exact fun i => ⟨i.succAbove,Fin.succAbove_right_injective,Fin.succAbove_ne i⟩
    obtain ⟨f,inj,g⟩ := ex i
    exact p ⟨fun a => D (f a),fun _ _ n => d (inj.ne n),fun a S T U V h k l q r s v =>
      b _ (g a) ⟨S,T,U,V,h,k,l,q,r,s,v⟩⟩
  obtain ⟨i,_,h⟩ := single 0
  obtain ⟨j,n,g⟩ := single i
  exact ⟨j,i,n,g,h⟩

lemma four (d : Pairwise fun i j => Disjoint (D i) (D j)) (p : ¬ bad x z)
    (q : ¬ bad y z) (u : Player α) :
    ∃ i j, pair x z (D i) ∧ pair y z (D j) ∧ u.W (u.C \ (D i ∪ D j)) := by
  obtain ⟨a,b,n,v,w⟩ := two d p
  obtain ⟨c,e,m,r,s⟩ := two d q
  have h (i j k l : Fin 4) (a : pair x z (D i)) (b : pair x z (D j))
      (c : pair y z (D k)) (e : pair y z (D l))
      (ij : i ≠ j) (il : i ≠ l) (kj : k ≠ j) (kl : k ≠ l) :
      ∃ i j, pair x z (D i) ∧ pair y z (D j) ∧ u.W (u.C \ (D i ∪ D j)) := by
    by_cases t : u.W (D i ∪ D k)
    · refine ⟨j,l,b,e,avoid u (fun q => clash u t q ?_)⟩
      exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨d ij,d il⟩,
        disjoint_union_right.mpr ⟨d kj,d kl⟩⟩
    exact ⟨i,k,a,c,avoid u t⟩
  by_cases r₁ : a = e ∨ c = b
  · exact h a b e c v w s r n (by grind) (by grind) m.symm
  exact h a b c e v w r s n (by grind) (by grind) m

lemma couple (d : Pairwise fun i j => Disjoint (E i) (E j)) (u : Player α)
    (xw : Fin 4 → Prop) (yw : Fin 4 → Prop)
    (h : ∀ i, ¬ u.W (E i) → xw i ∨ yw i) :
    (∃ i j, i ≠ j ∧ xw i ∧ xw j) ∨ (∃ i j, i ≠ j ∧ yw i ∧ yw j) := by
  by_contra! b
  have l : ∃ i : Fin 4, ∀ j, j ≠ i → ¬ u.W (E j) := by
    by_cases a : ∃ i, u.W (E i)
    · obtain ⟨i,v⟩ := a
      exact ⟨i,fun j n w => clash u w v (d n)⟩
    exact ⟨0,fun j _ g => a ⟨j,g⟩⟩
  have ex : ∀ i : Fin 4, ∃ j k l : Fin 4, j ≠ i ∧ k ≠ i ∧ l ≠ i ∧ j ≠ k ∧ k ≠ l ∧ j ≠ l := by decide
  obtain ⟨i,v⟩ := l
  obtain ⟨j,k,t,a,r,e,m,n,f⟩ := ex i
  have a₁ := h j (v j a)
  have a₂ := h k (v k r)
  have a₃ := h t (v t e)
  grind

lemma link {K A B : Finset α}
    (p : pair y z K) (d : Disjoint x.C y.C)
    (s : x.W A) (t : x.W B) (v : Disjoint A z.C) (w : Disjoint B z.C)
    (l : Disjoint (A ∩ K) B) : tri x y z K := by
  obtain ⟨P,Q,R,T,a,b,c,e,f,g,h⟩ := p
  refine ⟨_,_,_,_,_,_,
    ⟨(mms_self_dual_local x.dual _).mpr s,(mms_self_dual_local y.dual _).mpr a,
      (mms_self_dual_local z.dual _).mpr b,?_,?_,?_⟩,
    ⟨(mms_self_dual_local x.dual _).mpr t,(mms_self_dual_local y.dual _).mpr e,
      (mms_self_dual_local z.dual _).mpr f,?_,?_,?_⟩,?_⟩
  all_goals
    simp only [disjoint_left,mem_inter,mem_union] at d v w l c g h ⊢
    grind

lemma tri.turn {K : Finset α} (h : tri y x z K) : tri x y z K := by
  obtain ⟨A,B,C,L,M,N,⟨a,b,c,d,e,f⟩,⟨g,k,l,p,q,r⟩,s⟩ := h
  refine ⟨B,A,C,M,L,N,⟨b,a,c,d.symm,f.symm,e.symm⟩,⟨k,g,l,p.symm,r.symm,q.symm⟩,?_⟩
  rwa [union_comm B A,union_comm M L]

lemma pass (d : Pairwise fun i j => Disjoint (D i) (D j))
    (e : Pairwise fun i j => Disjoint (E i) (E j))
    (p : ¬ bad x z) (q : ¬ bad y z) (xy : Disjoint x.C y.C) (zu : Disjoint z.C u.C)
    (a : x.W (x.C \ (z.C ∪ u.C))) (b : y.W (y.C \ (z.C ∪ u.C))) :
    (∃ j, tri x y z (D j)) ∨ (∃ j, tri x y u (E j)) := by
  obtain ⟨i,j,px,py,w⟩ := four d p q u
  let V := u.C \ (D i ∪ D j)
  let S := x.C \ (z.C ∪ u.C)
  let T := y.C \ (z.C ∪ u.C)
  by_contra! badBoth
  obtain ⟨gD,g⟩ := badBoth
  have charge (l) (n : ¬ u.W (E l)) :
      x.W (V ∪ (S ∩ E l)) ∨ y.W (V ∪ (T ∩ E l)) := by
    by_contra! k
    apply g l
    refine ⟨S,T,_,_,_,V,⟨a,b,avoid u n,?_,?_,?_⟩,
      ⟨avoid x k.1,avoid y k.2,w,?_,?_,?_⟩,?_⟩
    all_goals
      simp only [S,T,V,disjoint_left,mem_sdiff,mem_inter,mem_union] at xy ⊢
      grind
  rcases couple e u _ _ charge with ⟨k,l,r,c,f⟩|⟨k,l,r,c,f⟩
  · have h := e r
    refine gD j (link py xy c f ?_ ?_ ?_)
    all_goals
      simp only [S,T,V,disjoint_left,mem_sdiff,mem_inter,mem_union] at h zu ⊢
      grind
  · have h := e r
    refine gD i (tri.turn (link px xy.symm c f ?_ ?_ ?_))
    all_goals
      simp only [S,T,V,disjoint_left,mem_sdiff,mem_inter,mem_union] at h zu ⊢
      grind

end
end MmsFork

theorem mms_disjoint_pair_switch {α : Type} [DecidableEq α]
    (A B : Finset α) (C : Bool → Finset α)
    (X Y : Finset α → Prop) (Z : Bool → Finset α → Prop) :
    mms_self_dual A X → mms_self_dual B Y → (∀ t, mms_self_dual (C t) (Z t)) →
    Disjoint A B → Disjoint (C false) (C true) →
    X (A \ (C false ∪ C true)) → Y (B \ (C false ∪ C true)) →
    (∀ L ∈ ({X,Y} : Set (Finset α → Prop)), ∀ D : Fin 3 → Finset α,
      (Pairwise fun i j => Disjoint (D i) (D j)) →
      ∃ j S T U V, L S ∧ Z false T ∧ Disjoint S T ∧ L U ∧ Z false V ∧ Disjoint U V ∧
        Disjoint ((S ∪ T) ∩ D j) (U ∪ V)) →
    ∃ t, ∀ D : Fin 4 → Finset α, (Pairwise fun i j => Disjoint (D i) (D j)) →
      ∃ j S T U L M N,
        (X S ∧ Y T ∧ Z t U ∧ Disjoint S T ∧ Disjoint T U ∧ Disjoint U S) ∧
        (X L ∧ Y M ∧ Z t N ∧ Disjoint L M ∧ Disjoint M N ∧ Disjoint N L) ∧
        Disjoint ((S ∪ T ∪ U) ∩ D j) (L ∪ M ∪ N) := by
  intro a b c xy zu p q h
  let x : MmsAnchor.Player α := ⟨A,X,a⟩
  let y : MmsAnchor.Player α := ⟨B,Y,b⟩
  let z (t) : MmsAnchor.Player α := ⟨C t,Z t,c t⟩
  have r (l : MmsAnchor.Player α) (m : l.W ∈ ({X,Y} : Set (Finset α → Prop))) :
      ¬ MmsBranch.bad l (z false) := by
    rintro ⟨D,bad⟩
    obtain ⟨j,S,T,U,V,e,f,g,i,k,w,t⟩ := h l.W m D bad.dis
    exact bad.meet j S T U V e f g i k w t
  change ∃ t, ∀ D : Fin 4 → Finset α, (Pairwise fun i j => Disjoint (D i) (D j)) →
    ∃ j, MmsFork.tri x y (z t) (D j)
  by_contra! fail
  obtain ⟨D,d,e⟩ := fail false
  obtain ⟨E,f,g⟩ := fail true
  rcases MmsFork.pass (u:=z true) d f (r x (by simp [x])) (r y (by simp [y])) xy zu p q with
    ⟨j,h⟩|⟨j,h⟩
  · exact e j h
  exact g j h
