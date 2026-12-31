import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidOfSeedAlternative
import AFTD.Kb.GameTheoryEconomics.EjrGridNoPromo
import AFTD.Kb.GameTheoryEconomics.EjrVariantSlotBound
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidSpareGlue
import AFTD.Kb.GameTheoryEconomics.EjrAdaptiveLinkedRepairs
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ejr_variant_grid_obstruction

Topic: social_choice   Node: 8076d9239e6c

Provenance: helper lemma. IN-3637, OP-22, arXiv:2007.01795 §7.1 Question 2. Obstruction to the sufficient condition in ejr_prepaid_of_seed_alternative. Experiment 95145 checks the numerical parameters. The ranking problem remains open.

For some positive quota q and 16q voters there are sets of voters D contained in S and a family of demands in S. Each demand has size 5q/4 and contains q/4+1 seeds. At t=4, a=16 and w=4q neither alternative of EJRFork.choice holds.
-/

namespace EJRVariant
open Finset EJRPrepaid EJRThree EJRFork
set_option maxHeartbeats 1600000
abbrev Label := Fin 96
abbrev Half := {s : Finset Label // s.card = 48}
noncomputable scoped instance (priority := high) finiteHalf : Fintype Half := Fintype.ofFinite _
abbrev Tag := Fin 12 ⊕ Fin 16 ⊕ Fin 9 ⊕ Unit ⊕ Half
abbrev Pick := Fin 12 × Fin 16 × (Fin 9 ⊕ Label)
def row (i : Fin 12) : Tag := .inl i
def col (j : Fin 16) : Tag := .inr (.inl j)
def aux (k : Fin 9) : Tag := .inr (.inr (.inl k))
def core : Tag := .inr (.inr (.inr (.inl ())))
def test (s : Half) : Tag := .inr (.inr (.inr (.inr s)))
def mass (H : ℕ) : Tag → ℕ
  | .inl _ => 24*H+63
  | .inr (.inl _) => 7*H+17
  | .inr (.inr (.inl _)) => 4*H
  | .inr (.inr (.inr (.inl _))) => 3*H
  | .inr (.inr (.inr (.inr _))) => 32
def seeded : Tag → Bool
  | .inr (.inl _) => true
  | _ => false
def takes (u : Pick) : Tag → Bool
  | .inl i => decide (i=u.1)
  | .inr (.inl j) => decide (j=u.2.1)
  | .inr (.inr (.inl k)) => decide (u.2.2 = .inl k)
  | .inr (.inr (.inr (.inl _))) => u.2.2.isRight
  | .inr (.inr (.inr (.inr s))) =>
    match u.2.2 with
    | .inl _ => false
    | .inr l => decide (l ∈ s.val)

lemma splitSum (f : Tag → ℕ) :
    (∑ p, f p) = (∑ i, f (row i)) + ((∑ j, f (col j)) +
      ((∑ k, f (aux k)) + (f core + ∑ s, f (test s)))) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, row, col, aux, core, test]

lemma halfsum (l : Label) (H : ℕ) (hh : H = 16*Fintype.card Half) :
    (∑ s : Half, if l ∈ s.val then 32 else 0) = H := by
  let swap (s : Half) : Half := ⟨s.valᶜ,by rw [card_compl,s.property]; simp [Label]⟩
  have inv (s : Half) : swap (swap s) = s := by ext; simp [swap]
  have e : (∑ s : Half, if l ∈ s.val then 32 else 0) =
      ∑ s : Half, if l ∈ s.val then 0 else 32 := by
    refine sum_bij' (fun s _ => swap s) (fun s _ => swap s)
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (fun s _ => inv s) (fun s _ => inv s) ?_
    intro s _
    by_cases h : l ∈ s.val <;> simp [swap,h]
  have both : (∑ s : Half, if l ∈ s.val then 32 else 0) +
      (∑ s : Half, if l ∈ s.val then 0 else 32) = Fintype.card Half * 32 := by
    rw [← sum_add_distrib]
    have z (s : Half) : (if l ∈ s.val then 32 else 0) + (if l ∈ s.val then 0 else 32) = 32 := by
      split <;> rfl
    simp only [z,sum_const,card_univ,smul_eq_mul]
  omega

lemma allMass {H : ℕ} (hh : H = 16*Fintype.card Half) :
    (∑ p, mass H p) = 441*H+1028 := by
  rw [splitSum]
  simp only [row,col,aux,core,test,mass,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  omega

lemma oneMass {H : ℕ} (hh : H = 16*Fintype.card Half) (u : Pick) :
    (∑ p, if takes u p then mass H p else 0) = 35*H+80 := by
  rw [splitSum]
  rcases u with ⟨i,j,k|l⟩
  · simp [row,col,aux,test,core,takes,mass,eq_comm]
    omega
  · simp [row,col,aux,test,core,takes,mass,halfsum l H hh]
    omega

lemma seedMass (H : ℕ) (u : Pick) :
    (∑ p, if takes u p ∧ seeded p then mass H p else 0) = 7*H+17 := by
  rw [splitSum]
  simp [row,col,aux,test,core,takes,seeded,mass]
end EJRVariant

namespace EJRVariant
open Finset EJRPrepaid EJRThree EJRFork
set_option maxHeartbeats 1600000
variable {n H : ℕ} {V : Tag → Finset (Fin n)}
noncomputable def gather (V : Tag → Finset (Fin n)) (b : Tag → Bool) :=
  (univ.filter fun p => b p).biUnion V
noncomputable def people (V : Tag → Finset (Fin n)) := univ.biUnion V
noncomputable def seeds (V : Tag → Finset (Fin n)) := gather V seeded
noncomputable def claims (V : Tag → Finset (Fin n)) := univ.image fun u => gather V (takes u)
structure Good (V : Tag → Finset (Fin n)) (H : ℕ) : Prop where
  size : ∀ p, (V p).card = mass H p
  sep : ∀ p q, p ≠ q → Disjoint (V p) (V q)

lemma realize (bound : (∑ p, mass H p) ≤ n) : ∃ V : Tag → Finset (Fin n), Good V H := by
  let T := (p : Tag) × Fin (mass H p)
  have h : Fintype.card T ≤ Fintype.card (Fin n) := by
    simpa only [T,Fintype.card_sigma,Fintype.card_fin] using bound
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  refine ⟨fun p => univ.image (fun j : Fin (mass H p) => f ⟨p,j⟩),?_,?_⟩
  · intro p
    have e : Function.Injective (fun j : Fin (mass H p) => f ⟨p,j⟩) := by
      intro i j h
      exact eq_of_heq (Sigma.mk.inj (f.injective h)).2
    rw [card_image_of_injective _ e,card_univ,Fintype.card_fin]
  intro p q ne
  apply disjoint_left.mpr
  intro i u v
  obtain ⟨x,_,rfl⟩ := mem_image.mp u
  obtain ⟨y,_,eq⟩ := mem_image.mp v
  exact ne (congrArg Sigma.fst (f.injective eq.symm))

lemma Good.mem (g : Good V H) (p : Tag) {i} (hi : i ∈ V p) (b : Tag → Bool) :
    i ∈ gather V b ↔ b p := by
  constructor
  · intro h
    obtain ⟨q,qb,iq⟩ := mem_biUnion.mp h
    have e : p = q := Classical.byContradiction fun ne => disjoint_left.mp (g.sep p q ne) hi iq
    subst q
    exact (mem_filter.mp qb).2
  exact fun h => mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,h⟩,hi⟩

lemma Good.sum (g : Good V H) (b : Tag → Bool) (c : Fin n → ℕ) :
    (∑ i ∈ gather V b, c i) = ∑ p, if b p then ∑ i ∈ V p, c i else 0 := by
  unfold gather
  rw [sum_biUnion (show Set.PairwiseDisjoint _ V from fun x _ y _ => g.sep x y),sum_filter]

lemma Good.card (g : Good V H) (b : Tag → Bool) :
    (gather V b).card = ∑ p, if b p then mass H p else 0 := by
  simpa only [sum_const,smul_eq_mul,mul_one,g.size] using g.sum b (fun _ => 1)

lemma within (V : Tag → Finset (Fin n)) (b : Tag → Bool) :
    gather V b ⊆ people V := by
  intro i hi
  obtain ⟨p,_,ip⟩ := mem_biUnion.mp hi
  exact mem_biUnion.mpr ⟨p,mem_univ _,ip⟩

lemma Good.inter (g : Good V H) (u : Pick) :
    (gather V (takes u) ∩ seeds V).card = 7*H+17 := by
  have eq : gather V (takes u) ∩ seeds V = gather V (fun p => takes u p && seeded p) := by
    ext i
    constructor
    · intro h
      obtain ⟨x,y⟩ := mem_inter.mp h
      obtain ⟨p,_,ip⟩ := mem_biUnion.mp x
      rw [g.mem p ip,Bool.and_eq_true]
      exact ⟨(g.mem p ip _).mp x,(g.mem p ip _).mp y⟩
    intro h
    obtain ⟨p,_,ip⟩ := mem_biUnion.mp h
    rw [g.mem p ip,Bool.and_eq_true] at h
    exact mem_inter.mpr ⟨(g.mem p ip _).mpr h.1,(g.mem p ip _).mpr h.2⟩
  rw [eq,g.card]
  simpa only [Bool.and_eq_true] using seedMass H u
end EJRVariant

namespace EJRVariant
open Finset EJRPrepaid EJRThree EJRFork
set_option maxHeartbeats 1400000
variable {n H : ℕ} {V : Tag → Finset (Fin n)} {M : Blocks n}

structure Degrees (d : Tag → ℕ) (L H : ℕ) : Prop where
  rows : ∑ i, d (row i) = L
  cols : ∑ i, d (col i) = L
  other : (∑ i, d (aux i)) + d core = L
  sub : ∀ s, d (test s) ≤ d core
  total : (∑ s, d (test s)*32) = d core*H
  unused : ∃ U : Finset Label, U.card ≤ L ∧ ∀ s : Half, Disjoint s.val U → d (test s) = 0

lemma Good.counts (g : Good V H) (hh : H = 16*Fintype.card Half)
    (ins : inside (claims V) M) :
    ∃ d, Degrees d M.length H ∧ ∀ p, ∀ i ∈ V p, deg M i = d p := by
  induction M with
  | nil =>
    refine ⟨fun _ => 0,⟨by simp,by simp,by simp,by simp,by simp,⟨∅,by simp⟩⟩,?_⟩
    simp [EJRThree.nil]
  | cons G M ih =>
    obtain ⟨d,r,eq⟩ := ih (fun W w => ins W (List.mem_cons_of_mem _ w))
    obtain ⟨u,_,rfl⟩ := mem_image.mp (ins G (by simp))
    refine ⟨fun p => d p + if takes u p then 1 else 0,?_,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_⟩
      · simp only [sum_add_distrib,r.rows]
        simp [row,takes]
      · simp only [sum_add_distrib,r.cols]
        simp [col,takes]
      · have z := r.other
        rcases u with ⟨i,j,k|l⟩ <;>
          simp [sum_add_distrib,aux,takes,core] at z ⊢ <;> omega
      · intro s
        have z := r.sub s
        rcases u with ⟨i,j,k|l⟩
        · simpa [takes,test,core] using z
        · simp [takes,test,core] at z ⊢
          split <;> omega
      · simp only [add_mul,sum_add_distrib,r.total]
        rcases u with ⟨i,j,k|l⟩
        · simp [test,takes,core]
        · simp [test,takes,core,ite_mul,halfsum l H hh]
      · obtain ⟨U,le,miss⟩ := r.unused
        rcases u with ⟨i,j,k|l⟩
        · refine ⟨U,by simp; omega,fun s h => ?_⟩
          rw [miss s h]
          simp [test,takes]
        · refine ⟨insert l U,(card_insert_le _ _).trans (Nat.succ_le_succ le),fun s h => ?_⟩
          have no : l ∉ s.val := fun z => disjoint_left.mp h z (mem_insert_self _ _)
          rw [miss s (h.mono_right (subset_insert _ _))]
          simp [test,takes,no]
    intro p i ip
    rw [more,eq p i ip]
    simp only [g.mem p ip]
end EJRVariant

namespace EJRVariant
open Finset
set_option maxHeartbeats 1600000

lemma testSum (f : Half → ℕ) :
    (∑ l : Label, ∑ s : Half, if l ∈ s.val then f s else 0) = 48*(∑ s, f s) := by
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_ite_mem,univ_inter,sum_const,smul_eq_mul,s.property]

lemma specialPrice {H K h U : ℕ} (hh : H = 16*Fintype.card Half)
    (cap : h ≤ 4) (v p : Half → ℕ) (c : ℕ)
    (sub : ∀ s, v s ≤ h) (total : (∑ s, v s*32) = h*H)
    (pc : c ≤ 3*H*K) (pp : ∀ s, p s ≤ 32*K)
    (fee : ∀ l : Label, U ≤ c + ∑ s : Half, if l ∈ s.val then p s else 0) :
    U ≤ 4*H*K ∧
    (12-h)*U ≤ (4-h)*c + (∑ s, (4-v s)*p s) + 28*H*K := by
  have all := sum_le_sum (s:=univ) (fun l _ => fee l)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul,testSum] at all
  have avg : 2*U ≤ 2*c + ∑ s, p s := by omega
  have full : (∑ _s : Half, 32*K) = 2*H*K := by
    rw [sum_const,card_univ,smul_eq_mul,hh]
    ring
  have paid := sum_le_sum (s:=univ) (fun s _ => pp s)
  rw [full] at paid
  have up : U ≤ 4*H*K := by linarith only [avg,paid,pc]
  refine ⟨up,?_⟩
  have saved : 4*(∑ s, p s) ≤ (∑ s, (4-v s)*p s) + h*H*K := by
    rw [← total,sum_mul,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun s _ => ?_
    have vs := Nat.sub_add_cancel ((sub s).trans cap)
    linarith only [congrArg (fun z => z*p s) vs,Nat.mul_le_mul_left (v s) (pp s)]
  have add := Nat.sub_add_cancel cap
  have eq : 12-h = 8+(4-h) := by omega
  rw [eq,add_mul]
  have step : (4-h)*U ≤ (4-h)*c + (4-h)*H*K := by
    have e : U ≤ c + H*K := by linarith only [paid,avg]
    simpa only [mul_add,mul_assoc] using Nat.mul_le_mul_left (4-h) e
  linarith only [step,avg,saved,pc,congrArg (fun z => z*H*K) add]
end EJRVariant

namespace EJRVariant
open Finset EJRThree EJRPrepaid EJRFork
set_option maxHeartbeats 1200000
variable {n H K : ℕ} {V : Tag → Finset (Fin n)} {M : Blocks n}
  {c r : Fin n → ℕ} {d : Tag → ℕ}

def capacity (K : ℕ) (p : Tag) := if seeded p then K*5 else K*4
def rems (d : Tag → ℕ) (p : Tag) := if seeded p then 3-d p else 4-d p
def bills (K : ℕ) (V : Tag → Finset (Fin n)) (r : Fin n → ℕ) (p : Tag) :=
  ∑ i ∈ V p, (capacity K p - r i)
def prices (V : Tag → Finset (Fin n)) (c : Fin n → ℕ) (p : Tag) :=
  ∑ i ∈ V p, c i

structure Ledger (V : Tag → Finset (Fin n)) (K : ℕ) (M : Blocks n)
    (c r : Fin n → ℕ) (d : Tag → ℕ) : Prop where
  atTag : ∀ p, ∀ i ∈ V p, deg M i = d p
  loc : ∀ i ∈ people V,
                         let h := initial (seeds V) M i
                         let b := jr (rest (people V) (seeds V) ∅) i
                         c i ≤ K ∧ r i ≤ K*(1+h) ∧ r i+c i*(4+1-h-b)+K*b ≤ K*(1+4)
  pay : ∀ G ∈ claims V, (∀ i ∈ G, initial (seeds V) M i ≤ 4) →
    K*n ≤ (∑ i ∈ G, c i)*16

lemma cellSub (p : Tag) : V p ⊆ people V :=
  fun _ h => mem_biUnion.mpr ⟨p,mem_univ _,h⟩

lemma Ledger.localCost (e : Ledger V K M c r d) (g : Good V H) (p : Tag) {i} (ip : i ∈ V p) :
    r i + rems d p * c i ≤ capacity K p := by
  obtain ⟨_,_,z⟩ := e.loc i (cellSub p ip)
  have f := cellSub p ip
  have q : i ∈ seeds V ↔ seeded p := g.mem p ip seeded
  by_cases hp : seeded p = true
  · have hi := q.mpr hp
    simp [initial,bonus,hi,rest,jr,e.atTag p i ip] at z
    have eq : 5-(2+d p) = 3-d p := by omega
    rw [eq] at z
    simpa [capacity,rems,hp,mul_comm (c i)] using z
  have hi := mt q.mp hp
  simp [initial,bonus,hi,rest,jr,f,e.atTag p i ip] at z
  have eq : 5-d p-1 = 4-d p := by omega
  rw [eq,mul_comm (c i)] at z
  simp only [capacity,rems,if_neg hp]
  omega

lemma Ledger.room (e : Ledger V K M c r d) (g : Good V H) (p : Tag) :
    rems d p * prices V c p ≤ bills K V r p := by
  unfold prices bills
  rw [mul_sum]
  exact sum_le_sum fun i ip => by have := e.localCost g p ip; omega

lemma Ledger.maxFee (e : Ledger V K M c r d) (g : Good V H) (p : Tag) :
    prices V c p ≤ mass H p*K := by
  unfold prices
  rw [← g.size,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun i ip => (e.loc i (cellSub p ip)).1

lemma Ledger.total (e : Ledger V K M c r d) (g : Good V H) :
    (∑ i ∈ people V, r i) + (∑ p, bills K V r p) =
      K*(4*(people V).card+(seeds V).card) := by
  have pw : Set.PairwiseDisjoint (↑(univ : Finset Tag)) V := fun x _ y _ => g.sep x y
  have pc : (people V).card = ∑ p, (V p).card := card_biUnion pw
  have sc : (seeds V).card = ∑ p, if seeded p then (V p).card else 0 := by
    simp only [seeds,g.card,g.size]
  rw [pc,sc,show (∑ i ∈ people V, r i) = ∑ p, ∑ i ∈ V p, r i from sum_biUnion pw,
    ← sum_add_distrib,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  unfold bills
  rw [← sum_add_distrib]
  have f (i) (ip : i ∈ V p) : r i + (capacity K p - r i) = capacity K p := by
    have h := e.localCost g p ip
    omega
  rw [sum_congr rfl f,sum_const,smul_eq_mul]
  unfold capacity
  split <;> ring

lemma Ledger.emptyLoss (e : Ledger V K M c r d) (g : Good V H)
    (s : Half) (zero : d (test s) = 0) :
    96*K ≤ ∑ p, bills K V r p := by
  refine le_trans ?_ (single_le_sum (f:=bills K V r) (fun _ _ => Nat.zero_le _) (mem_univ (test s)))
  have eq : (∑ _i ∈ V (test s), 3*K) = 96*K := by
    rw [sum_const,smul_eq_mul,g.size]
    change 32*(3*K) = _
    ring
  rw [← eq]
  refine sum_le_sum fun i ip => ?_
  have ns : i ∉ seeds V := fun h => Bool.false_ne_true ((g.mem (test s) ip seeded).mp h)
  have low := (e.loc i (cellSub _ ip)).2.1
  simp [initial,bonus,ns,e.atTag _ i ip,zero] at low
  change 3*K ≤ K*4 - r i
  omega
end EJRVariant

namespace EJRVariant
open Finset EJRThree EJRPrepaid EJRFork
set_option maxHeartbeats 1600000
variable {n H K : ℕ} {V : Tag → Finset (Fin n)} {M : Blocks n}
  {c r : Fin n → ℕ} {d : Tag → ℕ}

lemma Ledger.ask (e : Ledger V K M c r d) (g : Good V H) (hn : n = 16*(28*H+64))
    (u : Pick) (lo : ∀ p, takes u p → (if seeded p then 2 else 0) + d p ≤ 4) :
    K*(28*H+64) ≤ ∑ p, if takes u p then prices V c p else 0 := by
  have inF : gather V (takes u) ∈ claims V := mem_image.mpr ⟨u,mem_univ _,rfl⟩
  have z := e.pay _ inF (by
    intro i hi
    obtain ⟨p,h,ip⟩ := mem_biUnion.mp hi
    have se : i ∈ seeds V ↔ seeded p := g.mem p ip _
    simpa only [initial,bonus,e.atTag p i ip,se] using lo p (mem_filter.mp h).2)
  rw [g.sum] at z
  unfold prices
  linarith only [z,congrArg (fun a => K*a) hn]

lemma Ledger.short (e : Ledger V K M c r d) (g : Good V H)
    (hh : H = 16*Fintype.card Half) (hn : n = 16*(28*H+64))
    (a : Degrees d M.length H) (hl : M.length < 48) :
    (48-M.length)*(K*(28*H+64)) ≤ (∑ p, bills K V r p) + 28*H*K := by
  let P := prices V c
  let R (p) := rems d p * P p
  have room : ∑ p, R p ≤ ∑ p, bills K V r p := sum_le_sum (fun p _ => e.room g p)
  refine le_trans ?_ (Nat.add_le_add_right room _)
  rw [splitSum]
  let X i := P (row i)
  let Y j := P (col j)
  let Z k := P (aux k)
  have f (k) : Z k ≤ 4*H*K := e.maxFee g (aux k)
  have reg : ∀ i j k, d (row i) ≤ 4 → d (col j) ≤ 2 → d (aux k) ≤ 4 →
      K*(28*H+64) ≤ X i+Y j+Z k := by
    intro i j k ir jc ka
    have b := e.ask g hn (i,j,.inl k) (by
      rintro (i'|j'|k'|u|s) <;> simp [takes,seeded]
      · rintro rfl; exact ir
      · rintro rfl; unfold col at jc; omega
      · rintro rfl; exact ka)
    rw [splitSum] at b
    simpa [takes,add_assoc,P,X,Y,Z,row,col,aux,test,core] using b
  have sp : ∀ i j, d (row i) ≤ 4 → d (col j) ≤ 2 → d core ≤ 4 →
      ∃ b : ℕ, b ≤ 4*H*K ∧ K*(28*H+64) ≤ X i+Y j+b ∧
        (12-d core)*b ≤ R core + (∑ s, R (test s)) + 28*H*K := by
    intro i j ir jc ca
    let U := K*(28*H+64) - (X i+Y j)
    have get (l : Label) : U ≤ P core + ∑ s : Half, if l ∈ s.val then P (test s) else 0 := by
      have b := e.ask g hn (i,j,.inr l) (by
        rintro (i'|j'|k'|⟨⟩|s) <;> simp [takes,seeded]
        · rintro rfl; exact ir
        · rintro rfl; unfold col at jc; omega
        · exact ca
        · intro _; exact (a.sub s).trans ca)
      rw [splitSum] at b
      unfold U
      apply Nat.sub_le_iff_le_add'.mpr
      simpa [takes,X,Y,P,core,row,col,test,aux,add_assoc] using b
    have hz := specialPrice hh ca (fun s => d (test s)) (fun s => P (test s))
      (P core) a.sub a.total (e.maxFee g core) (fun s => e.maxFee g (test s)) get
    exact ⟨U,hz.1,by unfold U; omega,hz.2⟩
  have z := ejr_variant_slot_bound hl (fun i => d (row i)) (fun j => d (col j))
    (fun k => d (aux k)) a.rows a.cols a.other X Y Z (R core + ∑ s, R (test s)) f reg sp
  simpa only [R,rems,seeded,row,col,aux,X,Y,Z,Bool.false_eq_true,if_false,if_true,add_assoc] using z
end EJRVariant

namespace EJRVariant
open Finset EJRThree EJRPrepaid EJRFork
set_option maxHeartbeats 1800000
variable {n H K : ℕ} {V : Tag → Finset (Fin n)} {M : Blocks n}
  {c r : Fin n → ℕ} {d : Tag → ℕ}

lemma Ledger.long (e : Ledger V K M c r d) (g : Good V H)
    (a : Degrees d M.length H)
    (sp : (spare (seeds V) M 4).card*16 < 4*(28*H+64)) : 48 ≤ M.length := by
  have enough (j : Fin 16) : 3 ≤ d (col j) := by
    by_contra! bad
    have sub : V (col j) ⊆ spare (seeds V) M 4 := by
      intro i hi
      have si : i ∈ seeds V := (g.mem (col j) hi seeded).mpr rfl
      refine mem_filter.mpr ⟨si,?_⟩
      simp [initial,bonus,si,e.atTag (col j) i hi]
      omega
    have b := card_le_card sub
    rw [g.size] at b
    change 7*H+17 ≤ _ at b
    omega
  have z := sum_le_sum (s:=univ) (fun j _ => enough j)
  rw [a.cols,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at z
  exact z

lemma Degrees.skip {L : ℕ} (a : Degrees d L H) (lt : L ≤ 48) :
    ∃ s : Half, d (test s) = 0 := by
  obtain ⟨U,b,miss⟩ := a.unused
  have big : 48 ≤ Uᶜ.card := by rw [card_compl]; simp only [Label,Fintype.card_fin]; omega
  obtain ⟨t,st,nt⟩ := exists_subset_card_eq big
  exact ⟨⟨t,nt⟩,miss _ (disjoint_left.mpr fun _ h => mem_compl.mp (st h))⟩

lemma contradictionCost {S D R B L u v : ℕ}
    (k : 0 < K) (size : S = 441*H+1028) (hn : n = 16*(28*H+64))
    (total : R + B = K*(4*S+D))
    (cash : K*(4*(L*n+(D+S)*16)+u) ≤ 4*R*16 + K*v)
    (which : (u = 4*(4*(28*H+64)) ∧ v = 0) ∨ (u=0 ∧ v=3*n ∧ 48 ≤ L))
    (short : L < 48 → (48-L)*(K*(28*H+64)) ≤ B + 28*H*K)
    (skip : L ≤ 48 → 96*K ≤ B) : False := by
  subst n
  subst S
  by_cases small : L < 48
  · obtain ⟨rfl,rfl⟩ := which.resolve_right (fun p => small.not_ge p.2.2)
    have eq := congrArg (fun x => x*(K*(28*H+64))) (Nat.sub_add_cancel small.le)
    linarith only [cash,total,short small,eq,k]
  have eq : 48 ≤ L := le_of_not_gt small
  have poor : K*(4*(L*(16*(28*H+64))+(D+(441*H+1028))*16)) ≤
      4*R*16 + K*(3*(16*(28*H+64))) := by
    rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl,_⟩
    · exact le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
        (cash.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.zero_le _)) _))
    simpa only [add_zero] using cash
  rcases eq.eq_or_lt with h|h
  · subst L
    linarith only [total,poor,k,skip le_rfl]
  have more := Nat.mul_le_mul_right (K*(28*H+64)) (show 49 ≤ L from h)
  linarith only [total,poor,k,more,Nat.zero_le (K*H), Nat.zero_le B]

lemma Good.impossible (g : Good V H) (hh : H = 16*Fintype.card Half)
    (hn : n = 16*(28*H+64)) {u v z : ℕ}
    (which : (u = 4*(4*(28*H+64)) ∧ v = 0) ∨ (u=0 ∧ v=3*n ∧ z=4*(28*H+64))) :
    ¬account (people V) (seeds V) (claims V) 16 4 u v z := by
  rintro ⟨P,K,M,c,r,k,sub,aff,ins,_,loc,cash,pay,sp⟩
  have sm (G) (f : G ∈ claims V) : 16*(G \ seeds V).card < n := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp f
    have z := card_sdiff_add_card_inter (gather V (takes x)) (seeds V)
    rw [g.inter,g.card,oneMass hh] at z
    omega
  have no : P = ∅ := by
    apply ejr_grid_no_promo (X:=(claims V).image fun G => G \ seeds V)
      (Y:=(claims V).image fun G => G ∩ seeds V) _ _ _ sub aff
    · intro B b
      obtain ⟨G,f,rfl⟩ := mem_image.mp b
      exact sm G f
    · intro C cc
      obtain ⟨G,_,rfl⟩ := mem_image.mp cc
      exact inter_subset_right
    intro G f
    exact ⟨_,mem_image_of_mem _ f,_,mem_image_of_mem _ f,(sdiff_union_inter G (seeds V)).symm⟩
  subst P
  obtain ⟨d,a,eq⟩ := g.counts hh ins
  have e : Ledger V K M c r d := ⟨eq,loc,pay⟩
  have sz : (people V).card = 441*H+1028 := by
    unfold people
    rw [card_biUnion (show Set.PairwiseDisjoint _ V from fun x _ y _ => g.sep x y)]
    simpa only [g.size] using allMass hh
  refine contradictionCost k sz hn (e.total g) cash ?_ (e.short g hh hn a) ?_
  · rcases which with t|⟨t,w,rfl⟩
    · exact Or.inl t
    exact Or.inr ⟨t,w,e.long g a (sp (by omega))⟩
  intro lt
  obtain ⟨s,skip⟩ := a.skip lt
  exact e.emptyLoss g s skip
end EJRVariant

open EJRVariant Finset

theorem ejr_variant_grid_obstruction :
    ∃ (q : ℕ) (_ : 0 < q) (S D : Finset (Fin (16*q))) (F : Finset (Finset (Fin (16*q)))),
    D ⊆ S ∧ (∀ G ∈ F, G ⊆ S ∧ 4*G.card=5*q ∧ (G ∩ D).card*4=q+4) ∧
      ¬EJRFork.choice S D F 16 4 (4*q) := by
  classical
  let H := 16*Fintype.card Half
  have hh : H = 16*Fintype.card Half := rfl
  have pos : 0 < H := by
    have hu : 48 ≤ (univ : Finset Label).card := by rw [card_univ,Fintype.card_fin]; decide
    obtain ⟨s,_,e⟩ := exists_subset_card_eq hu
    have hs : 0 < Fintype.card Half := Fintype.card_pos_iff.mpr ⟨⟨s,e⟩⟩
    omega
  let q := 28*H+64
  have bd : (∑ p, mass H p) ≤ 16*q := by rw [allMass hh]; unfold q; omega
  obtain ⟨V,g⟩ := realize bd
  refine ⟨q,by unfold q; omega,people V,seeds V,claims V,within V seeded,?_,?_⟩
  · intro G f
    obtain ⟨x,_,rfl⟩ := mem_image.mp f
    refine ⟨within V _,?_⟩
    rw [g.inter,g.card,oneMass hh]
    unfold q
    omega
  rintro (ok|ok)
  · exact (g.impossible hh rfl (Or.inl ⟨rfl,rfl⟩)) ok
  exact (g.impossible hh rfl (Or.inr ⟨rfl,rfl,rfl⟩)) ok
