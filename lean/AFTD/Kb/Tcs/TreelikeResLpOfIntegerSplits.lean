import AFTD.Prelude
import AFTD.Kb.Tcs.ResTree
import AFTD.Kb.Tcs.ResLineSize
import AFTD.Kb.Tcs.ResTreeRootSizeLe
import AFTD.Kb.Tcs.ResLineSizePos
import AFTD.Kb.Tcs.ResTreeEmptyInput
import AFTD.Kb.Tcs.CnfSatisfiable
import AFTD.Kb.Tcs.CnfLit
import AFTD.Kb.Tcs.LinIneq
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.CnfClauseToLin
import AFTD.Kb.Tcs.CnfLitDecidableEq

/-!
# treelike_res_lp_of_integer_splits

Topic: proof_complexity   Node: 5a2fd88f0365

Provenance: helper lemma. OP-4386, IN-3352. Based on the rounding simulation in arXiv:2612.38111, Sections 2.3 and 3.2. Explicit treelike bound for the KB line size.

Suppose a single natural exponent d suffices for every positive dimension n, integer coefficient vector a and integer b to derive the disjunction a·x ≥ b or −a·x ≥ 1−b by res_tree false from the empty CNF with size at most (res_line_size of the singleton a·x ≥ b plus 2)^d. Then there is a single natural exponent e such that, for every n and unsatisfiable CNF F on Fin n, any res_tree true refutation of F of size s yields a res_tree false refutation of F of size at most (s+2)^e. Both refutations end in the singleton 0 ≥ 1.
-/

namespace TreeLift
open Finset
abbrev Atom (n : ℕ) := (Fin n → ℚ) × ℚ
abbrev Line (n : ℕ) := Finset (Atom n)
abbrev Form (n : ℕ) := List (List (CnfLit (Fin n)))
variable {n : ℕ} {F : Form n} {s : ℕ} {D : Line n}

lemma costMono {E : Line n} (h : D ⊆ E) : res_line_size D ≤ res_line_size E := by
  unfold res_line_size
  exact Nat.add_le_add_left (sum_le_sum_of_subset h) _

lemma costUnion (D E : Line n) : res_line_size (D ∪ E) ≤ res_line_size D + res_line_size E := by
  unfold res_line_size
  have aux (f : Atom n → ℕ) : 1 + ∑ i ∈ D ∪ E, f i ≤
      (1 + ∑ i ∈ D, f i) + (1 + ∑ i ∈ E, f i) := by
    have h := sum_union_inter (s₁:=D) (s₂:=E) (f:=f)
    omega
  apply aux

lemma costCard (D : Line n) : D.card ≤ res_line_size D := by
  unfold res_line_size
  calc
    _ = ∑ _f ∈ D, (1 : ℕ) := by simp
    _ ≤ _ := Nat.le_add_left_of_le (sum_le_sum fun _ _ => by omega)

lemma transfer (h : res_tree false n [] D s) : res_tree false n F D s := by
  induction h with
  | input C h => cases h
  | lower i => exact res_tree.lower i
  | upper i => exact res_tree.upper i
  | boolean i => exact res_tree.boolean i
  | integer h => cases h
  | weaken Γ f s d ih => exact res_tree.weaken Γ f s ih
  | remove Γ b hb s d ih => exact res_tree.remove Γ b hb s ih
  | combine Γ k hk f w hw s d ih => exact res_tree.combine Γ k hk f w hw s ih
  | round h => cases h

lemma pad (Γ : Line n) (h : res_tree false n F D s) :
    ∃ t, res_tree false n F (Γ ∪ D) t ∧
      t ≤ s + Γ.card * (res_line_size Γ + res_line_size D) := by
  induction Γ using Finset.induction_on with
  | empty => exact ⟨s, by simpa using h, by simp⟩
  | @insert f Γ hf ih =>
    obtain ⟨t,d,ht⟩ := ih
    rw [Finset.insert_union, card_insert_of_notMem hf]
    refine ⟨_,res_tree.weaken _ f _ d,?_⟩
    have hold := costMono (Finset.subset_insert f Γ)
    have hnew : res_line_size (insert f (Γ ∪ D)) ≤
        res_line_size (insert f Γ) + res_line_size D := by
      rw [← Finset.insert_union]
      exact costUnion _ _
    have hc := Nat.mul_le_mul_left Γ.card (Nat.add_le_add_right hold (res_line_size D))
    rw [Nat.add_mul,one_mul]
    omega

def pos (a : Fin n → ℤ) (b : ℤ) : Atom n := (fun j => (a j : ℚ), (b : ℚ))
def neg (a : Fin n → ℤ) (b : ℤ) : Atom n := (fun j => -(a j : ℚ), 1 - (b : ℚ))

lemma close (Γ : Line n) (a : Fin n → ℤ) (b : ℚ) {l r : ℕ}
    (h : res_tree false n F (insert (fun j => (a j : ℚ), b) Γ) l)
    (k : res_tree false n F (insert (neg a ⌈b⌉) Γ) r) :
    res_tree false n F Γ (res_line_size Γ +
      (res_line_size (insert (0,1) Γ) + (l+r))) := by
  let f : Fin 2 → Atom n := ![(fun j => (a j : ℚ), b), neg a ⌈b⌉]
  let w : ℚ := (b + (1 - (⌈b⌉ : ℚ)))⁻¹
  have hp : 0 < b + (1 - (⌈b⌉ : ℚ)) := by linarith [Int.ceil_lt_add_one b]
  have hw : 0 ≤ w := inv_nonneg.mpr hp.le
  have sum : (∑ i : Fin 2, w • f i) = (0,1) := by
    rw [Fin.sum_univ_two]
    apply Prod.ext
    · ext i
      simp [f,neg]
    · change w*b + w*(1-(⌈b⌉ : ℚ)) = 1
      rw [← mul_add]
      exact inv_mul_cancel₀ hp.ne'
  have premises (i : Fin 2) : res_tree false n F (insert (f i) Γ) (![l,r] i) := by
    fin_cases i
    · exact h
    · exact k
  have p := res_tree.combine Γ 2 (by decide) f (fun _ => w) (fun _ => hw) ![l,r] premises
  rw [sum,Fin.sum_univ_two] at p
  exact res_tree.remove Γ 1 (by norm_num) _ p

end TreeLift
namespace TreeLift
open Finset
variable {n : ℕ} {F : Form n} {s N P : ℕ} {D : Line n}

def Local (n N P : ℕ) := ∀ a b, res_line_size (n:=n) {pos a b} ≤ N →
  ∃ t ≤ P, res_tree false n [] {pos a b,neg a b} t

def budget (P : ℕ) := 8 * (P+1)^2

lemma sizeConst (n : ℕ) : res_line_size (n:=n) {(0,1)} = 4 := by
  simp [res_line_size]

lemma oneStep (spl : Local n N P) (np : N ≤ P) (Γ : Line n)
    (a : Fin n → ℤ) (b : ℚ)
    (small : res_line_size (insert (pos a ⌈b⌉) Γ) ≤ N)
    (old : res_line_size (insert (fun j => (a j : ℚ), b) Γ) ≤ N)
    (h : res_tree false n F (insert (fun j => (a j : ℚ), b) Γ) s) :
    ∃ t, res_tree false n F (insert (pos a ⌈b⌉) Γ) t ∧ t ≤ s + budget P := by
  let u := pos a ⌈b⌉
  let v := neg a ⌈b⌉
  let f : Atom n := (fun j => (a j : ℚ), b)
  let Δ := insert u Γ
  have root : res_line_size Δ ≤ P := small.trans np
  have cg := (costMono (subset_insert u Γ)).trans root
  have card := (costCard _).trans cg
  have pu : res_line_size {u} ≤ N :=
    (costMono (singleton_subset_iff.mpr (mem_insert_self _ _))).trans small
  obtain ⟨w,wp,hw⟩ := spl _ _ pu
  have pair : res_line_size {u,v} ≤ P := (res_tree_root_size_le hw).trans wp
  obtain ⟨r,hr,cr⟩ := pad Γ (transfer (F:=F) hw)
  have right : res_tree false n F (insert v Δ) r := by
    convert hr using 1
    ext i
    simp [Δ,u,v]
    tauto
  have left : res_tree false n F (insert f Δ) (res_line_size (insert f Δ)+s) := by
    unfold Δ
    rw [insert_comm]
    exact res_tree.weaken _ u _ h
  refine ⟨_,close Δ a b left right,?_⟩
  have cl : res_line_size (insert f Δ) ≤ P+P := by
    have e : insert f Δ = {u} ∪ insert f Γ := by
      ext i
      simp [Δ]
    rw [e]
    exact (costUnion _ _).trans (Nat.add_le_add (pu.trans np) (old.trans np))
  have cc : res_line_size (insert (0,1) Δ) ≤ 4+P := by
    have e : insert (0,1) Δ = {(0,1)} ∪ Δ := by simp
    rw [e]
    exact (costUnion _ _).trans (Nat.add_le_add (sizeConst n).le root)
  have cr' : r ≤ P + P * (P+P) :=
    cr.trans (Nat.add_le_add wp (Nat.mul_le_mul card (Nat.add_le_add cg pair)))
  unfold budget
  nlinarith only [root,cc,cl,cr',Nat.zero_le P,Nat.zero_le (P^2)]

lemma cover (P s : ℕ) : s ≤ s * budget P :=
  Nat.le_mul_of_pos_right _ (by unfold budget; positivity)

lemma transform (spl : Local n N P) (np : N ≤ P) (h : res_tree true n F D s)
    (hs : s ≤ N) : ∃ t, res_tree false n F D t ∧ t ≤ s * budget P := by
  induction h with
  | input C h => exact ⟨_,res_tree.input C h,cover _ _⟩
  | lower i => exact ⟨_,res_tree.lower i,cover _ _⟩
  | upper i => exact ⟨_,res_tree.upper i,cover _ _⟩
  | boolean i => exact ⟨_,res_tree.boolean i,cover _ _⟩
  | integer _ a b =>
    have e : (b : ℚ) + 1 = ((b+1 : ℤ) : ℚ) := by simp
    have f : -(b : ℚ) = 1 - ((b+1 : ℤ) : ℚ) := by push_cast; ring
    rw [e,f] at hs ⊢
    have sub : res_line_size {pos a (b+1)} ≤ N :=
      (costMono (singleton_subset_iff.mpr (mem_insert_self _ _))).trans hs
    obtain ⟨t,ct,d⟩ := spl _ _ sub
    refine ⟨t,transfer d,ct.trans ?_⟩
    exact le_trans (show P ≤ budget P by unfold budget; nlinarith)
      (Nat.le_mul_of_pos_left _ (res_line_size_pos _))
  | weaken Γ f s d ih =>
    obtain ⟨t,p,ct⟩ := ih (by omega)
    refine ⟨_,res_tree.weaken _ f _ p,?_⟩
    rw [Nat.add_mul]
    exact Nat.add_le_add (cover _ _) ct
  | remove Γ b hb s d ih =>
    obtain ⟨t,p,ct⟩ := ih (by omega)
    refine ⟨_,res_tree.remove _ b hb _ p,?_⟩
    rw [Nat.add_mul]
    exact Nat.add_le_add (cover _ _) ct
  | combine Γ k hk f w hw s d ih =>
    have cs (i : Fin k) : s i ≤ N :=
      (single_le_sum (f:=s) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
        (le_trans (Nat.le_add_left _ _) hs)
    choose t p ct using fun i => ih i (cs i)
    refine ⟨_,res_tree.combine _ _ hk f w hw t p,?_⟩
    rw [Nat.add_mul,Finset.sum_mul]
    exact Nat.add_le_add (cover _ _) (sum_le_sum (fun i _ => ct i))
  | round _ Γ a b s d ih =>
    obtain ⟨t,p,ct⟩ := ih (by omega)
    obtain ⟨w,q,cw⟩ := oneStep spl np Γ a b ((Nat.le_add_right _ _).trans hs)
      ((res_tree_root_size_le d).trans (by omega)) p
    refine ⟨w,q,cw.trans ?_⟩
    rw [Nat.add_mul,add_comm]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (res_line_size_pos _)) ct

end TreeLift

open TreeLift

/-- Polynomial treelike derivations of integer splits from the empty CNF in positive dimensions suffice for polynomial treelike simulation of refutations. The size hypothesis charges just the first inequality of the split. -/
theorem treelike_res_lp_of_integer_splits
    (h : ∃ d : ℕ, ∀ n : ℕ, 0 < n → ∀ (a : Fin n → ℤ) (b : ℤ), ∃ t,
      res_tree false n [] {(fun j => (a j : ℚ), (b : ℚ)), (fun j => -(a j : ℚ), 1 - (b : ℚ))} t ∧
      t ≤ (res_line_size (n:=n) {(fun j => (a j : ℚ), (b : ℚ))} + 2)^d) :
    ∃ d : ℕ, ∀ (n : ℕ) (F : List (List (CnfLit (Fin n)))) (s : ℕ),
      ¬ CnfSatisfiable F → res_tree true n F {(0, 1)} s →
      ∃ t : ℕ, res_tree false n F {(0, 1)} t ∧ t ≤ (s + 2) ^ d := by
  obtain ⟨d,hd⟩ := h
  refine ⟨1+(d+1)*7,?_⟩
  intro n F s bad proof
  let P := (s+2)^(d+1)
  have pl : s+2 ≤ P := Nat.le_self_pow (by omega) _
  have ps : 2 ≤ P := by omega
  have finish : s * budget P ≤ (s+2)^(1+(d+1)*7) := by
    rw [pow_add,pow_one,pow_mul]
    refine Nat.mul_le_mul (by omega) ?_
    change budget P ≤ P^7
    calc
      _ ≤ P^3 * (P^2)^2 := by
        have e : 8 ≤ P^3 := by simpa using Nat.pow_le_pow_left ps 3
        exact Nat.mul_le_mul e (Nat.pow_le_pow_left (by nlinarith : P+1 ≤ P^2) 2)
      _ = P^7 := by ring
  by_cases hn : 0 < n
  · have loc : Local n s P := by
      intro a b le
      obtain ⟨t,ht,c⟩ := hd n hn a b
      refine ⟨t,c.trans ?_,ht⟩
      exact (Nat.pow_le_pow_left (Nat.add_le_add_right le 2) d).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    obtain ⟨t,p,c⟩ := transform loc (by omega) proof le_rfl
    exact ⟨t,p,c.trans finish⟩
  · have none : [] ∈ F := by
      by_contra miss
      apply bad
      refine ⟨fun _ => true,?_⟩
      intro A ha
      cases A with
      | nil => exact (miss ha).elim
      | cons l L =>
        cases l with
        | pos i | neg i => exact (hn (Nat.zero_lt_of_lt i.isLt)).elim
    exact ⟨_,res_tree_empty_input false none,
      (res_tree_root_size_le proof).trans ((cover P s).trans finish)⟩
