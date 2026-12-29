import AFTD.Prelude
import AFTD.Kb.Tcs.WengerGraph
import AFTD.Kb.Tcs.SimpleGraphCycleOfInjectiveSequence
import AFTD.Kb.Tcs.WengerDisjointRowSwitches
import AFTD.Kb.Tcs.CyclicRowSwitchAssembly
import AFTD.Kb.Tcs.WengerCoarseTour
import AFTD.Kb.Tcs.WengerTranslateAssembly
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# wenger_extension_row_cycles

Topic: graphs   Node: 325b15129c66

Provenance: original. Related work: OP-4398, arXiv:2612.38329 Conjecture 1 and Theorems 1.1 and 1.2. Compare the uniform short range and the theorem for sufficiently large fields in a fixed dimension.

For any type F in any universe with instances Field F and Fintype F, any explicit natural number p, an instance CharP F p, and an explicit hypothesis hp that p is prime, assume separately hp3 that 3 ≤ p and hq that p^2 ≤ Fintype.card F. For any natural numbers n and k with the four separate hypotheses hn that 1 ≤ n, hnp that n+1 < p, hk that (1+2*(p-1))*p < k, and hu that k ≤ (Fintype.card F)^(n+1), there exist a vertex a in the sum of two copies of (Fin (n+1) → F) and a walk w from a to a in wengerGraph n F such that w.IsCycle and w.length = 2*k.
-/

namespace WGPorts
open WGCoarse WGSlot
open scoped Fin.NatCast
variable {F : Type*} [Field F] {n p r : ℕ} [Fact p.Prime]

lemma idx_eq (j : Fin p) : nextIdx j = j+1 := by
  have h : nextIdx j=((j.val+1:ℕ) : Fin p) := Fin.ext rfl
  rw [h,Nat.cast_succ,Fin.cast_val_eq_self]

def point (x : Fin (n+1) → F) : Fin (n+1) → F :=
  Fin.cons (α := fun _ => F) (x 0) (fun j => x 0 * x j.castSucc - x j.succ)

lemma injPoint : Function.Injective (point (n := n) (F := F)) := by
  intro x y eq
  have h : x 0=y 0 := by simpa [point] using congrFun eq 0
  funext j
  induction j using Fin.induction with
  | zero => exact h
  | succ j ih =>
    simpa [point,h,ih] using congrFun eq j.succ

def vertex (port : WGSlot.Pos r p ≃ (Fin (n+1) → F)) (x : WGSlot.V r p) :
    (Fin (n+1) → F) ⊕ (Fin (n+1) → F) :=
  if x.2 then .inl (point (port x.1)) else .inr (port x.1)

omit [Fact p.Prime] in
lemma injVertex (port : WGSlot.Pos r p ≃ (Fin (n+1) → F)) : Function.Injective (vertex port) := by
  rintro ⟨x,_|_⟩ ⟨y,_|_⟩ h <;> simp [vertex] at h
  · rw [h]
  · rw [port.injective (injPoint h)]

def Rel (port : WGSlot.Pos r p ≃ (Fin (n+1) → F)) (x y : WGSlot.V r p) :=
  (wengerGraph n F).Adj (vertex port x) (vertex port y)

omit [Fact p.Prime] in
lemma adj (port : WGSlot.Pos r p ≃ (Fin (n+1) → F)) (x y : WGSlot.Pos r p) (c : F)
    (h : port y = jump c (port x)) : Rel port (x,true) (y,false) := by
  change (wengerGraph n F).Adj (.inl (point (port x))) (.inr (port y))
  intro j
  rw [h]
  simp [point,jump,v,pow_succ]
  ring

lemma chord (x y z : Fin (n+1) → F)
    (h : jump 1 y=jump 2 x) (e : jump 1 z=y) :
    z=jump (-1) (jump 1 x) := by
  have lv (c : F) (a : Fin (n+1) → F) : jump c a 0=a 0+c := by simp [jump,v]
  have zz : z 0=x 0 := by
    have eq := congrFun h 0
    rw [← e,lv,lv,lv] at eq
    linear_combination eq
  have yy : y 0=x 0+1 := by rw [← e,lv,zz]
  rw [jump,jump,yy,← e] at h
  simp only [jump,one_smul,zz,two_smul] at h
  rw [jump,lv,jump,one_smul,neg_one_smul]
  calc
    z = z+v n (x 0)+v n (x 0+1)-v n (x 0)-v n (x 0+1) := by abel
    _ = _ := by rw [h]; abel

lemma realize (l : Layout p (jump (n := n) (1:F))
      (fun x y => ∃ c : F, jump 1 y = jump c x)
      (fun x y => jump 1 y = jump 2 x))
    (hp : 3 ≤ p) [Fintype F] (k : ℕ) (hk : (1+2*(p-1))*p < k) (hu : k ≤ Fintype.card F^(n+1)) :
    ∃ (a : (Fin (n+1) → F) ⊕ (Fin (n+1) → F)) (w : (wengerGraph n F).Walk a a),
      w.IsCycle ∧ w.length = 2*k := by
  classical
  obtain ⟨r,port,B,s,count,step,unique,rows,link,mark,conn⟩ := l
  let b (a : B) := a.val
  let M (a : B) := ∀ i, jump (1:F) (port (b a (i+1))) = jump 2 (port (b a i))
  have moveone (x : WGSlot.Pos r p) : port (WGSlot.move x 1) = jump 1 (port x) := by
    obtain ⟨x,i⟩ := x
    simpa only [idx_eq,WGSlot.move] using step x i
  have data : WGSlot.Data b M (Rel port) := by
    refine ⟨hp,fun e => SimpleGraph.Adj.symm e,?_,?_,?_,?_,?_,?_⟩
    · intro x
      exact SimpleGraph.Adj.symm (adj port x x 0 (by simp [jump]))
    · intro x
      exact adj port x _ 1 (moveone x)
    · intro a i
      obtain ⟨c,hc⟩ := link a.val a.property i
      rw [idx_eq] at hc
      exact adj port _ _ c ((moveone _).trans hc)
    · intro a ma i
      let y := b a (i+1)
      have back : jump 1 (port (WGSlot.move y (-1))) = port y := by
        rw [← moveone]
        simp [WGSlot.move]
      apply adj port _ _ (-1)
      rw [moveone]
      exact chord _ _ _ (ma i) back
    · intro a i j
      exact rows a.val a.property i j
    · intro a c i j e
      exact Subtype.ext (unique a.val a.property c.val c.property i j e).1
  have tr (Q : Fin r → Prop) (h : ∀ a i j, Q (b a i).1 → Q (b a j).1) :
      ∀ x y, Q x → Q y :=
    conn Q (fun a ha => h ⟨a,ha⟩)
  have all (x : Fin r) : ∃ a, M a ∧ ∃ i, (b a i).1=x := by
    obtain ⟨a,ha,e,m⟩ := mark x
    refine ⟨⟨a,ha⟩,fun i => ?_,e⟩
    simpa only [b,idx_eq] using (m i).2
  have size : r*p=Fintype.card F^(n+1) := by
    simpa [WGSlot.Pos,Fintype.card_fun] using Fintype.card_congr port
  obtain ⟨f,cl,inj,ok⟩ := cyclic_row_switch_assembly b M _ data
    (by rwa [Fintype.card_coe]) tr all k hk (by rwa [size])
  have long : 3 ≤ 2*k := by nlinarith [Nat.zero_le (2*(p-1)*p)]
  exact ⟨vertex port (f 0), simple_graph_cycle_of_injective_sequence _
    (vertex port ∘ f) (2*k) long (fun i hi => (ok i hi).2) (by simp [cl])
    (fun _ hi _ hj e => inj hi hj (injVertex port e))⟩

end WGPorts

theorem wenger_extension_row_cycles (F : Type*) [Field F] [Fintype F] (p : ℕ)
    [CharP F p] (hp : p.Prime) (hp3 : 3 ≤ p) (hq : p^2 ≤ Fintype.card F)
    (n k : ℕ) (hn : 1 ≤ n) (hnp : n+1 < p)
    (hk : (1+2*(p-1))*p < k) (hu : k ≤ Fintype.card F^(n+1)) :
    ∃ (a : (Fin (n+1) → F) ⊕ (Fin (n+1) → F)) (w : (wengerGraph n F).Walk a a),
      w.IsCycle ∧ w.length = 2*k := by
  have : Fact p.Prime := ⟨hp⟩
  exact WGPorts.realize (wenger_disjoint_row_switches F p hp3 hq n hn hnp) hp3 k hk hu
