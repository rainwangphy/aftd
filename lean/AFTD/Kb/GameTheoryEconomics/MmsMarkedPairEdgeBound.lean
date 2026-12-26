import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsPairReserveBound
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsAdjacentPrivateReserve

/-!
# mms_marked_pair_edge_bound

Topic: fair_division   Node: 7b3e2d3af409

Provenance: helper lemma. OP-4106, IN-2838, session 1 of subadditive_half_mms_five. Compare arXiv:2502.05141 Lemma 3 and arXiv:2612.31277 §4. Compare mms_pair_reserve_bound for three disjoint self-dual rules. Here each test is avoidance of a whole mark, and the five marks are common. Experiments 80313, 80328.

Consider two finite rows of pairwise disjoint classes within each row, with monotone self-dual rules on the classes. Fix five pairwise disjoint marked sets. Count any collection of pairs across the rows for which at least four marks each prevent the two rules from winning disjointly outside that mark. Three times the number of pairs is at most twice the total number of labels in both rows.
-/

namespace MmsMarks
open Finset MmsAnchor
open scoped Classical
noncomputable section
variable {α β γ : Type} [DecidableEq α]
variable {x y z u : Player α} {D : Fin 5 → Finset α} {a b c d m n : Fin 5}

def Miss (D : Fin 5 → Finset α) (x y : Player α) (a : Fin 5) :=
  ∀ S T, x.W S → y.W T → Disjoint S T → Disjoint S (D a) → Disjoint T (D a) → False

def Edge (D : Fin 5 → Finset α) (x y : Player α) :=
  ∃ m, ∀ a, a ≠ m → Miss D x y a

theorem Edge.rev (e : Edge D x y) : Edge D y x := by
  obtain ⟨m,w⟩ := e
  exact ⟨m,fun a h S T s t st sd td => w a h T S t s st.symm td sd⟩

def Arc (D : Fin 5 → Finset α) (x y : Player α) (a b : Fin 5) :=
  y.W (D a ∪ (x.C ∩ D b))

theorem transfer (dD : Pairwise fun i j => Disjoint (D i) (D j))
    (h : Miss D x y a) (g : Miss D x z b) (ab : a ≠ b) (yz : Disjoint y.C z.C) :
    Arc D x y a b ∨ Arc D x z b a := by
  by_contra! no
  let S := y.C \ (D a ∪ (x.C ∩ D b))
  let T := z.C \ (D b ∪ (x.C ∩ D a))
  have lift {p : Player α} {A : Finset α} {i : Fin 5}
      (w : Miss D x p i) (s : p.W A) (d : Disjoint A (D i)) :
      x.W (x.C ∩ (D i ∪ A)) := by
    apply (mms_self_dual_local x.dual _).mpr
    by_contra l
    exact w _ A (MmsBranch.avoid x l) s
      (Disjoint.mono_right subset_union_right sdiff_disjoint)
      (Disjoint.mono_right subset_union_left sdiff_disjoint) d
  have q : x.W (x.C ∩ (D a ∪ S)) := lift h (MmsBranch.avoid y no.1)
    (Disjoint.mono_right subset_union_left sdiff_disjoint)
  have r : x.W (x.C ∩ (D b ∪ T)) := lift g (MmsBranch.avoid z no.2)
    (Disjoint.mono_right subset_union_left sdiff_disjoint)
  apply clash x q r
  apply disjoint_left.mpr
  intro v hv hw
  obtain ⟨vx,v1⟩ := mem_inter.mp hv
  rcases mem_union.mp v1 with va|vs <;>
    rcases mem_union.mp (mem_inter.mp hw).2 with vb|vt
  · exact disjoint_left.mp (dD ab) va vb
  · exact (mem_sdiff.mp vt).2 (mem_union_right _ (mem_inter.mpr ⟨vx,va⟩))
  · exact (mem_sdiff.mp vs).2 (mem_union_right _ (mem_inter.mpr ⟨vx,vb⟩))
  · exact disjoint_left.mp yz (mem_sdiff.mp vs).1 (mem_sdiff.mp vt).1

def Pay (D : Fin 5 → Finset α) (x : Player α) (a b : Fin 5) := x.W (D a ∪ D b)
theorem Arc.pay (h : Arc D x y a b) : Pay D y a b :=
  y.dual.1 _ _ (union_subset_union (Subset.refl _) inter_subset_right) h

theorem Pay.rev (h : Pay D y a b) : Pay D y b a := by
  unfold Pay at *
  rw [union_comm]
  exact h

theorem Pay.apart (dD : Pairwise fun i j => Disjoint (D i) (D j))
    (h : Pay D x a b) (g : Pay D x c d) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) : False :=
  clash x h g (disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨dD ac,dD ad⟩,disjoint_union_right.mpr ⟨dD bc,dD bd⟩⟩)

theorem same (dD : Pairwise fun i j => Disjoint (D i) (D j))
    (h : ∀ i, i ≠ m → Miss D x y i) (g : ∀ i, i ≠ n → Miss D x z i)
    (yz : Disjoint y.C z.C) : m = n := by
  by_contra mn
  have all (i j : Fin 5) (ij : i ≠ j) : Pay D y i j ∨ Pay D z i j := by
    by_cases e : i = m ∨ j = n
    · have jm : j ≠ m := by rcases e with e|e <;> grind
      have i' : i ≠ n := by rcases e with e|e <;> grind
      exact (transfer dD (h j jm) (g i i') ij.symm yz).imp
        (fun p => p.pay.rev) (fun p => p.pay)
    exact (transfer dD (h i (not_or.mp e).1) (g j (not_or.mp e).2) ij yz).imp
      (fun p => p.pay) (fun p => p.pay.rev)
  have opp (a b c d : Fin 5) (ab : a ≠ b) (cd : c ≠ d) (ac : a ≠ c) (ad : a ≠ d)
      (bc : b ≠ c) (bd : b ≠ d) : Pay D y a b ↔ ¬ Pay D y c d := by
    constructor
    · exact fun p q => p.apart dD q ac ad bc bd
    · intro n
      have t := (all c d cd).resolve_left n
      exact (all a b ab).resolve_right (fun p => p.apart dD t ac ad bc bd)
  have t := opp 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have u := opp 2 3 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have v := opp 4 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have w := opp 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r := opp 3 4 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [t,u,v,w] at r
  tauto

theorem four (m : Fin 5) : ∃ a b c d : Fin 5, a ≠ m ∧ b ≠ m ∧ c ≠ m ∧ d ≠ m ∧
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  fin_cases m
  · exact ⟨1,2,3,4,by decide⟩
  · exact ⟨0,2,3,4,by decide⟩
  · exact ⟨0,1,3,4,by decide⟩
  · exact ⟨0,1,2,4,by decide⟩
  · exact ⟨0,1,2,3,by decide⟩

theorem few (dD : Pairwise fun i j => Disjoint (D i) (D j))
    (h : Edge D x y) (g : Edge D x z) (f : Edge D x u)
    (yz : Disjoint y.C z.C) (yu : Disjoint y.C u.C) (zu : Disjoint z.C u.C) : False := by
  obtain ⟨m,p⟩ := h
  obtain ⟨n,q⟩ := g
  obtain ⟨l,r⟩ := f
  have mm := same dD p q yz
  subst n
  have ml := same dD p r yu
  subst l
  obtain ⟨a,b,c,d,am,bm,cm,dm,ab,ac,ad,bc,bd,cd⟩ := four m
  have opp {v w : Player α} (pv : ∀ i, i ≠ m → Miss D x v i)
      (pw : ∀ i, i ≠ m → Miss D x w i) (vw : Disjoint v.C w.C) :
      Pay D v a b ↔ ¬ Pay D w a b := by
    constructor
    · intro i j
      rcases transfer dD (pv c cm) (pw d dm) cd vw with s | t
      · exact i.apart dD s.pay ac ad bc bd
      · exact j.apart dD t.pay.rev ac ad bc bd
    · intro i
      rcases transfer dD (pv a am) (pw b bm) ab vw with s | t
      · exact s.pay
      · exact (i t.pay.rev).elim
  have s := opp p q yz
  have t := opp p r yu
  have w := opp q r zu
  tauto

theorem path (dD : Pairwise fun i j => Disjoint (D i) (D j))
    (h : Edge D x y) (g : Edge D x z) (f : Edge D z u)
    (yz : Disjoint y.C z.C) (xu : Disjoint x.C u.C) : False := by
  obtain ⟨m,p⟩ := h
  obtain ⟨n,q⟩ := g
  obtain ⟨l,r⟩ := f
  have mm := same dD p q yz
  subst n
  obtain ⟨a,b,c,d,am,bm,cm,dm,ab,ac,ad,bc,bd,cd⟩ := four m
  have get {i j k} (w : Arc D x z i j) (ik : i ≠ k) (jk : j ≠ k) (kl : k ≠ l) :
      Pay D u k i := by
    by_contra no
    apply r k kl _ _ w (MmsBranch.avoid u no)
    · apply disjoint_union_left.mpr
      exact ⟨Disjoint.mono_left subset_union_right sdiff_disjoint.symm,
        Disjoint.mono inter_subset_left sdiff_subset xu⟩
    · exact disjoint_union_left.mpr ⟨dD ik,Disjoint.mono_left inter_subset_right (dD jk)⟩
    · exact Disjoint.mono_right subset_union_left sdiff_disjoint
  have leaf {i j : Fin 5} (im : i ≠ m) (jm : j ≠ m) (ij : i ≠ j) :
      Pay D y i j := by
    by_contra no
    have w := (transfer dD (p i im) (q j jm) ij yz).resolve_left (fun s => no s.pay)
    have t := (transfer dD (p j jm) (q i im) ij.symm yz).resolve_left (fun s => no s.pay.rev)
    let S := (univ : Finset (Fin 5)) \ {i,j,l}
    have many : 1 < S.card := by
      have b : ({i,j,l} : Finset (Fin 5)).card ≤ 3 :=
        (card_insert_le ..).trans (Nat.succ_le_succ (by simpa using card_insert_le j ({l} : Finset (Fin 5))))
      simp only [S,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      omega
    obtain ⟨k,v,hk,hv,kv⟩ := one_lt_card_iff.mp many
    simp [S] at hk hv
    exact (get t (Ne.symm hk.1) (Ne.symm hk.2.1) hk.2.2).apart dD
      (get w (Ne.symm hv.2.1) (Ne.symm hv.1) hv.2.2) kv hk.2.1 (Ne.symm hv.1) ij
  exact (leaf am bm ab).apart dD (leaf cm dm cd) ac ad bc bd

def fee (n : ℕ) := if n ≤ 1 then 2 else 1

theorem budget (dD : Pairwise fun i j => Disjoint (D i) (D j))
    (Y : β → Player α) (A : Finset β) (d : Pairwise fun i j => Disjoint (Y i).C (Y j).C)
    (h : ∀ i ∈ A, Edge D x (Y i)) : ∑ _i ∈ A, fee A.card ≤ 2 := by
  have low : A.card ≤ 2 := by
    by_contra! big
    obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := two_lt_card_iff.mp big
    exact few dD (h i hi) (h j hj) (h k hk) (d ij) (d ik) (d jk)
  simp only [sum_const,smul_eq_mul,fee]
  split <;> omega

theorem count [Fintype β] [Fintype γ]
    (dD : Pairwise fun i j => Disjoint (D i) (D j))
    (X : β → Player α) (Y : γ → Player α)
    (s : β → Finset γ) (t : γ → Finset β) (e : ∀ i j, j ∈ s i ↔ i ∈ t j)
    (a : Pairwise fun i j => Disjoint (X i).C (X j).C)
    (b : Pairwise fun i j => Disjoint (Y i).C (Y j).C)
    (h : ∀ i, ∀ j ∈ s i, Edge D (X i) (Y j)) :
    3 * (∑ i, (s i).card) ≤ 2 * (Fintype.card β + Fintype.card γ) := by
  have g (j) (i) (p : i ∈ t j) : Edge D (Y j) (X i) := (h i j ((e i j).mpr p)).rev
  let f (i : β) (_j : γ) := fee (s i).card
  let k (_i : β) (j : γ) := fee (t j).card
  have bound (i) (j) (ij : j ∈ s i) : 3 ≤ f i j + k i j := by
    by_cases v : (s i).card ≤ 1
    · unfold f k fee
      split_ifs <;> omega
    by_cases w : (t j).card ≤ 1
    · unfold f k fee
      split_ifs; omega
    obtain ⟨l,il,lj⟩ := exists_mem_ne (lt_of_not_ge v) j
    obtain ⟨r,jr,ri⟩ := exists_mem_ne (lt_of_not_ge w) i
    exact (path dD (h i l il) (h i j ij) (g j r jr) (b lj) (a ri.symm)).elim
  have sw : ∑ i, ∑ j ∈ s i, k i j = ∑ j, ∑ i ∈ t j, k i j := by
    calc
      _ = ∑ i, ∑ j, if j ∈ s i then k i j else 0 := by simp
      _ = _ := by
        rw [sum_comm]
        simp_rw [e]
        simp
  calc
    _ = ∑ i, ∑ _j ∈ s i, (3 : ℕ) := by simp [mul_sum,mul_comm]
    _ ≤ ∑ i, ∑ j ∈ s i, (f i j + k i j) :=
      sum_le_sum fun i _ => sum_le_sum fun j ij => bound i j ij
    _ = (∑ i, ∑ j ∈ s i, f i j) + ∑ j, ∑ i ∈ t j, k i j := by
      simp only [sum_add_distrib,sw]
    _ ≤ (∑ _i : β, (2 : ℕ)) + ∑ _j : γ, (2 : ℕ) :=
      Nat.add_le_add (sum_le_sum fun i _ => budget dD Y (s i) b (h i))
        (sum_le_sum fun j _ => budget dD X (t j) a (g j))
    _ = _ := by simp [add_mul,mul_comm]

end
end MmsMarks

open Finset MmsAnchor

theorem mms_marked_pair_edge_bound {α β γ : Type} [DecidableEq α] [Fintype β] [Fintype γ]
    (A : β → Finset α) (B : γ → Finset α) (D : Fin 5 → Finset α)
    (X : β → Finset α → Prop) (Y : γ → Finset α → Prop)
    (s : β → Finset γ)
    (a : Pairwise fun i j => Disjoint (A i) (A j))
    (b : Pairwise fun i j => Disjoint (B i) (B j))
    (d : Pairwise fun i j => Disjoint (D i) (D j))
    (c : ∀ i, mms_self_dual (A i) (X i)) (e : ∀ j, mms_self_dual (B j) (Y j))
    (h : ∀ i, ∀ j ∈ s i, ∃ m : Fin 5, ∀ k, k ≠ m →
      ∀ S T, X i S → Y j T → Disjoint S T → Disjoint S (D k) → Disjoint T (D k) → False) :
    3 * (∑ i, (s i).card) ≤ 2 * (Fintype.card β + Fintype.card γ) := by
  classical
  let x (i) : Player α := ⟨A i,X i,c i⟩
  let y (j) : Player α := ⟨B j,Y j,e j⟩
  let t (j) := univ.filter fun i => j ∈ s i
  exact MmsMarks.count d x y s t (by simp [t]) a b h
