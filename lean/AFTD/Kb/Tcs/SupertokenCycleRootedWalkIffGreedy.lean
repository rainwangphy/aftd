import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenCycleSignedDispatch
import AFTD.Kb.Tcs.SupertokenCycleSignedDispatchGreedy
import AFTD.Kb.Tcs.SupertokenGraphOneVacancyTwoLayerReduction
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# supertoken_cycle_rooted_walk_iff_greedy

Topic: graphs   Node: eb24f9240eb7

Provenance: original. Related work: OP-1169. Independent routing argument for arXiv:2611.06275, Conjecture 4.5. Related to experiments 73644, 73646 and 73647. Uses the path exchange idea from supertoken_walk_exchange_after_meeting on integer lifts.

For any n ≥ 2, k labelled tokens, root r on the n-cycle, vertices X and Y of SupertokenRooted.region k r and natural length L, the induced rooted graph has a walk of exactly L single-token moves from X to Y if and only if there are a list of L pairs of source site and unit direction s in {1,−1} and initial integer displacements d with d(j)−d(i) ≤ 2n−2 for every ordered pair of labels i,j such that supertoken_cycle_signed_dispatch in greedy mode succeeds. Dispatch starts at the sites of X, ends at those of Y with zero displacements, and respects capacities of two away from r and three at r at every step including all intermediate configurations. Each step moves one label maximizing s times remaining displacement at the specified source by s modulo n and subtracts s from that label’s remaining displacement.
-/

namespace LiftDispatch
open Finset Fin.CommRing
set_option maxHeartbeats 2100000
variable {n k : ℕ} [NeZero n] {c : Fin n → ℕ} {y x : Fin k → Fin n}
  {d : Fin k → ℤ} {w : List (Fin n × ℤ)}

def energy (d : Fin k → ℤ) : ℤ := ∑ i, d i ^ 2

lemma lower (i j : Fin k) (hij : i ≠ j) (a : ℤ) (ha : 0 < a) (hd : d i + a < d j) :
    energy (shift d i j a) < energy d := by
  have diff : energy (shift d i j a) - energy d =
      ∑ l ∈ ({i,j} : Finset (Fin k)), ((shift d i j a l)^2 - (d l)^2) := by
    unfold energy
    rw [← sum_sub_distrib]
    symm
    refine sum_subset (subset_univ _) ?_
    intro l _ hl
    simp only [mem_insert,mem_singleton,not_or] at hl
    simp [shift,hl.1,hl.2]
  rw [sum_pair hij] at diff
  simp [shift,hij.symm] at diff
  nlinarith only [diff,mul_pos ha (sub_pos.mpr hd)]

lemma normalize (hn : 2 ≤ n) (h : supertoken_cycle_signed_dispatch c y false w x d) :
    ∃ e : Fin k → ℤ, (∀ i j, e j - e i ≤ (2:ℤ)*n - 2) ∧
      supertoken_cycle_signed_dispatch c y false w x e := by
  classical
  let P (a : ℕ) := ∃ e : Fin k → ℤ, supertoken_cycle_signed_dispatch c y false w x e ∧
    (energy e).toNat = a
  have ex : ∃ a, P a := ⟨_,d,h,rfl⟩
  obtain ⟨e,he,heq⟩ := Nat.find_spec ex
  refine ⟨e,?_,he⟩
  intro i j
  by_contra! hd
  have hij : i ≠ j := by intro h; subst j; omega
  let g : ℤ := ((x i - x j).val : ℤ)
  have hg : 0 ≤ g := by unfold g; omega
  have hn' : g < (n:ℤ) := by unfold g; exact_mod_cast (x i - x j).isLt
  have hp : x i = x j + (g : Fin n) := by simp [g]
  have a := slide i j hij he g hg hp (by omega)
  have hq : (x ∘ Equiv.swap i j) i = (x ∘ Equiv.swap i j) j + ((n-g:ℤ) : Fin n) := by
    simp only [Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
    rw [Int.cast_sub,Int.cast_natCast,Fin.natCast_self,hp]
    abel
  have b := slide i j hij a (n-g) (by omega) hq (by
    simp [shift,hij.symm]; omega)
  have hs : shift (shift e i j g) i j ((n:ℤ)-g) = shift e i j n := by
    funext l
    by_cases h : l = i
    · subst l; simp [shift]
    by_cases h' : l = j
    · subst l; simp [shift,hij.symm]
    simp [shift,h,h']
  have hx : x ∘ Equiv.swap i j ∘ Equiv.swap i j = x := by funext l; simp
  rw [hs,show (x ∘ Equiv.swap i j) ∘ Equiv.swap i j = x from hx] at b
  have hc := Nat.find_min' ex (show P (energy (shift e i j n)).toNat from ⟨_,b,rfl⟩)
  have ht := lower (d:=e) i j hij n (by omega) (by omega)
  have h0 : 0 ≤ energy (shift e i j n) := sum_nonneg fun l _ => sq_nonneg _
  omega
end LiftDispatch

namespace LiftDispatch
open SimpleGraph Finset Fin.CommRing Function SupertokenRooted
set_option maxHeartbeats 2000000
variable {n k : ℕ} [NeZero n] {r : Fin n}

abbrev capacity (r : Fin n) (v : Fin n) := 2 + if v = r then 1 else 0
abbrev room (r : Fin n) (x : Fin k → Fin n) :=
  ∀ v, (univ.filter fun i => x i = v).card ≤ capacity r v

abbrev boardGraph (r : Fin n) (k : ℕ) :=
  (supertoken_graph (cycleGraph n) k 3).induce (region k r)

lemma direction (hn : 2 ≤ n) (u v : Fin n) :
    (cycleGraph n).Adj u v ↔ ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ v = u + (s : Fin n) := by
  rw [cycleGraph_adj']
  have one : (1 : Fin n).val = 1 := by
    simp [Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < n)]
  constructor
  · rintro (h|h)
    · have hh : u - v = 1 := Fin.ext (h.trans one.symm)
      refine ⟨-1,Or.inr rfl,?_⟩
      rw [sub_eq_iff_eq_add.mp hh]
      simp [add_comm,add_left_comm,add_assoc]
    have hh : v - u = 1 := Fin.ext (h.trans one.symm)
    exact ⟨1,Or.inl rfl,by simpa [add_comm] using sub_eq_iff_eq_add.mp hh⟩
  rintro ⟨s,hs,rfl⟩
  rcases hs with rfl|rfl
  · right; simpa using one
  left; simpa using one

lemma get {x : Fin k → Fin n} {y : Fin k → Fin n} {d : Fin k → ℤ}
    {w : List (Fin n × ℤ)} {g : Bool} (h : supertoken_cycle_signed_dispatch (capacity r) y g w x d) :
    room r x := by
  cases w with
  | nil => rw [supertoken_cycle_signed_dispatch] at h; exact h.2.2
  | cons a _ => obtain ⟨v,s⟩ := a; rw [supertoken_cycle_signed_dispatch] at h; exact h.1

def make (r : Fin n) (x : Fin k → Fin n) (h : room r x) : region k r :=
  ⟨⟨x,fun v => (h v).trans (by unfold capacity; split <;> decide)⟩,h⟩

lemma read (hn : 2 ≤ n) {X Y : region k r} (p : (boardGraph r k).Walk X Y) :
    ∃ (w : List (Fin n × ℤ)) (d : Fin k → ℤ), w.length = p.length ∧
      supertoken_cycle_signed_dispatch (capacity r) Y.val.val false w X.val.val d := by
  induction p with
  | @nil X => exact ⟨[],0,rfl,by rw [supertoken_cycle_signed_dispatch]; exact ⟨rfl,rfl,X.property⟩⟩
  | @cons X Z Y h p ih =>
    obtain ⟨w,d,hw,hd⟩ := ih
    obtain ⟨i,ha,he⟩ := h
    obtain ⟨s,hs,hv⟩ := (direction hn (X.val.val i) (Z.val.val i)).mp ha
    refine ⟨(X.val.val i,s)::w,update d i (d i+s),by rw [List.length_cons,hw]; rfl,?_⟩
    rw [supertoken_cycle_signed_dispatch]
    refine ⟨X.property,hs,i,rfl,by simp,?_⟩
    have hx : update X.val.val i (X.val.val i + (s:Fin n)) = Z.val.val := by
      funext l
      by_cases hl : l=i
      · subst l; simp [hv]
      rw [update_of_ne hl]
      exact he l hl
    simpa [hx] using hd

lemma write (hn : 2 ≤ n) {X Y : region k r} {w : List (Fin n × ℤ)} {d : Fin k → ℤ}
    (h : supertoken_cycle_signed_dispatch (capacity r) Y.val.val true w X.val.val d) :
    ∃ p : (boardGraph r k).Walk X Y, p.length = w.length := by
  induction w generalizing X d with
  | nil =>
    rw [supertoken_cycle_signed_dispatch] at h
    have he : X = Y := Subtype.ext (Subtype.ext h.1)
    subst Y
    exact ⟨Walk.nil,rfl⟩
  | cons a w ih =>
    obtain ⟨v,s⟩ := a
    rw [supertoken_cycle_signed_dispatch] at h
    obtain ⟨hx,hs,i,hi,_,rest⟩ := h
    let Z := make r _ (get rest)
    obtain ⟨p,hp⟩ := ih (X:=Z) rest
    have he : (boardGraph r k).Adj X Z := by
      refine ⟨i,(direction hn (X.val.val i) (Z.val.val i)).mpr ⟨s,hs,?_⟩,?_⟩
      · change update X.val.val i (v+(s:Fin n)) i = _
        rw [update_self,hi]
      intro l hl
      exact (update_of_ne hl _ _).symm
    exact ⟨Walk.cons he p,by simp [hp]⟩
end LiftDispatch
open SimpleGraph SupertokenRooted Fin.CommRing

theorem supertoken_cycle_rooted_walk_iff_greedy {n k : ℕ} [NeZero n]
    (hn : 2 ≤ n) {r : Fin n} (X Y : SupertokenRooted.region k r) (L : ℕ) :
    (∃ p : ((supertoken_graph (cycleGraph n) k 3).induce
      (SupertokenRooted.region k r)).Walk X Y, p.length = L) ↔
    ∃ (w : List (Fin n × ℤ)) (d : Fin k → ℤ), w.length = L ∧
      (∀ i j, d j - d i ≤ (2:ℤ)*n - 2) ∧
      supertoken_cycle_signed_dispatch (fun v => 2 + if v = r then 1 else 0)
        Y.val.val true w X.val.val d := by
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨w,d,hw,hd⟩ := LiftDispatch.read hn (r:=r) p
    obtain ⟨e,hb,he⟩ := LiftDispatch.normalize hn hd
    exact ⟨w,e,hw,hb,(supertoken_cycle_signed_dispatch_greedy _ _ _ _ _).mp he⟩
  rintro ⟨w,d,rfl,_,h⟩
  exact LiftDispatch.write hn h
