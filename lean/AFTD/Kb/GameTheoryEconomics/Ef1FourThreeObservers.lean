import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourCompatibleMajorities
import AFTD.Kb.GameTheoryEconomics.Ef1FourNestedReservations
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ef1_four_three_observers

Topic: fair_division   Node: 9d674fca54c6

Provenance: original. Related work: Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. Three arbitrary observers and four slots with every slot included in the EF1 comparisons. This gives the case of an indifferent fourth agent. It does not impose a predetermined reservation. Compare https://arxiv.org/abs/2608.04340, which allows one deletion from each side.

Let m be any natural number. Given three arbitrary real-valued set functions on subsets of m items, there is a partition into four indexed bundles, possibly empty, and an injection assigning each of the three observers one bundle. Each observer compares favorably against every bundle, including the unassigned one, either immediately or after erasing a single item in the union of the two bundles from both. The item may depend on the observer and on the rival bundle.
-/

namespace EfTag
open EfBox EfWalk Finset

variable {m : ℕ}
set_option maxHeartbeats 1500000

def ghost (p : Board (m+7)) : Board (m+7) :=
  fun g => if g.val < m then none else p g

/-- In the final seven positions both rows have two candidates away
from the outer cut. Translating by an odd offset exchanges the rows. -/
lemma end_rows (m i : ℕ) :
    (∃ a b : ℕ, a < m+7 ∧ b < m+7 ∧ a ≠ i ∧ b ≠ i ∧ a ≠ b ∧
      (m ≤ a ∧ LeftRow i a) ∧ (m ≤ b ∧ LeftRow i b)) ∧
    (∃ a b : ℕ, a < m+7 ∧ b < m+7 ∧ a ≠ i ∧ b ≠ i ∧ a ≠ b ∧
      (m ≤ a ∧ ¬LeftRow i a) ∧ (m ≤ b ∧ ¬LeftRow i b)) := by
  by_cases h : i ≤ m+2
  · by_cases e : m % 2 = 0
    · exact ⟨⟨m+4,m+6,by unfold LeftRow; omega⟩,⟨m+3,m+5,by unfold LeftRow; omega⟩⟩
    exact ⟨⟨m+3,m+5,by unfold LeftRow; omega⟩,⟨m+4,m+6,by unfold LeftRow; omega⟩⟩
  by_cases k : i = m+3
  · by_cases e : m % 2 = 0
    · exact ⟨⟨m+1,m+4,by unfold LeftRow; omega⟩,⟨m,m+5,by unfold LeftRow; omega⟩⟩
    exact ⟨⟨m,m+5,by unfold LeftRow; omega⟩,⟨m+1,m+4,by unfold LeftRow; omega⟩⟩
  by_cases e : m % 2 = 0
  · exact ⟨⟨m+1,m+3,by unfold LeftRow; omega⟩,⟨m,m+2,by unfold LeftRow; omega⟩⟩
  exact ⟨⟨m,m+2,by unfold LeftRow; omega⟩,⟨m+1,m+3,by unfold LeftRow; omega⟩⟩

lemma active (u v w : Tick) : Active (ghost (board (m+7) u v w)) := by
  obtain ⟨l,r⟩ := end_rows m u.1
  obtain ⟨g,gu,gv,gm,gl⟩ :=
    avoid (P := fun n => m ≤ n ∧ LeftRow u.1 n) v.1 l
  obtain ⟨h,hu,hw,hm,hr⟩ :=
    avoid (P := fun n => m ≤ n ∧ ¬LeftRow u.1 n) w.1 r
  have ng : ¬Hole u g.val := fun e => gu e.2.symm
  have nv : ¬Hole v g.val := fun e => gv e.2.symm
  have nh : ¬Hole u h.val := fun e => hu e.2.symm
  have nw : ¬Hole w h.val := fun e => hw e.2.symm
  refine ⟨g,h,(if g.val < v.1 then 0 else 1),(if h.val < w.1 then 2 else 3),?_,?_,?_,?_⟩
  · simp only [ghost,if_neg (not_lt_of_ge gm),board,if_neg ng,if_pos gl,place,if_neg nv]
  · simp only [ghost,if_neg (not_lt_of_ge hm),board,if_neg nh,if_neg hr,place,if_neg nw]
  · split <;> decide
  split <;> decide

abbrev Rank (m : ℕ) := ℝ ×ₗ Fin (Fintype.card (Finset (Fin (m+7)) × Finset (Fin (m+7))))

/-- The value of the real bundle comes first. Only dummy assignments
are used to break ties, so changes elsewhere in the real board do not
alter the rank of a fixed bundle. -/
noncomputable def score (v : Values m) (p : Board (m+7)) (i : Fin 3) (s : Col) : Rank m :=
  toLex (v i (bag (unpad p) s),key (ghost p) s)

lemma score_inj (v : Values m) {p : Board (m+7)} (hp : Active (ghost p)) (i : Fin 3) :
    Function.Injective (score v p i) := by
  intro s t e
  exact key_inj hp (congrArg (fun z : Rank m => (ofLex z).2) e)

lemma score_le {v : Values m} {p q : Board (m+7)} {i : Fin 3} {s t : Col}
    (h : score v p i s ≤ score v q i t) :
    v i (bag (unpad p) s) ≤ v i (bag (unpad q) t) :=
  Prod.Lex.monotone_fst (score v p i s) (score v q i t) h

lemma score_eq (v : Values m) {p q : Board (m+7)} (i : Fin 3) {s : Col}
    (hg : ghost p = ghost q) (hb : bag (unpad p) s = bag (unpad q) s) :
    score v p i s = score v q i s := by
  unfold score
  rw [hg,hb]

lemma ghost_rename (σ : Col → Col) (p : Board (m+7)) :
    ghost (rename σ p) = rename σ (ghost p) := by
  funext g
  by_cases h : g.val < m <;> simp [ghost,rename,h]

lemma bag_rename {n : ℕ} (σ : Col → Col) (inj : Function.Injective σ)
    (p : Board n) (s : Col) : bag (rename σ p) (σ s) = bag p s := by
  ext g
  rw [mem_bag,mem_bag]
  unfold rename
  cases p g <;> simp [inj.eq_iff]

lemma score_rename (v : Values m) (σ : Col → Col) (inj : Function.Injective σ)
    (perm : ∀ x, σ (mate x) = mate (σ x)) (p : Board (m+7)) (i : Fin 3) (s : Col) :
    score v (rename σ p) i (σ s) = score v p i s := by
  have real : unpad (rename σ p) = rename σ (unpad p) := rfl
  unfold score key
  rw [real,bag_rename σ inj,ghost_rename,bag_rename σ inj,← perm,bag_rename σ inj]

end EfTag

namespace EfPoll
open EfWalk EfBox Finset
set_option maxHeartbeats 1500000
variable {m : ℕ} {α : Type} [LinearOrder α]
namespace ThreeMoves
variable {e : Rule m α} {p : Board m} {x y z : Fin m} {a b c d u : Col}

/-- A voter who changes favorites must leave or enter the changed slot. -/
lemma retain {i : Fin 3} (hx : p x = none) (t : Top e p i a)
    (r : Top e (put p x b) i c) (ab : a ≠ b) (cb : c ≠ b) : a = c := by
  apply e.inj p i
  refine le_antisymm ?_ (t c)
  rw [← put_rate e i hx ab, ← put_rate e i hx cb]
  exact r a

/-- Under distinct initial votes, adding to the unused slot makes it
the majority choice. Adding elsewhere cannot make it the majority. -/
lemma starts (hp : (pending p).card = 3) (hx : p x = none)
    {f : Fin 3 → Col} (inj : Function.Injective f) (hf : ∀ i, Top e p i (f i))
    (hd : ∀ i, f i ≠ d) (ad : a ≠ d) :
    Win e (put p x d) d ∧ ∃ u, Win e (put p x a) u ∧ u ≠ d := by
  have win (s : Col) : ∃ t, Win e (put p x s) t :=
    win_two e (by rw [put_size hx, hp])
  constructor
  · obtain ⟨s,hs⟩ := win d
    by_cases sd : s = d
    · subst s
      exact hs
    obtain ⟨i,j,ij,hi,hj⟩ := hs
    have ei := retain hx (hf i) hi (hd i) sd
    have ej := retain hx (hf j) hj (hd j) sd
    exact (ij (inj (ei.trans ej.symm))).elim
  obtain ⟨s,hs⟩ := win a
  refine ⟨s,hs,?_⟩
  intro sd
  subst s
  obtain ⟨i,j,ij,hi,hj⟩ := hs
  by_cases ia : f i = a
  · have ja : f j ≠ a := fun ja => ij (inj (ia.trans ja.symm))
    exact hd j (retain hx (hf j) hj ja ad.symm)
  exact hd i (retain hx (hf i) hi ia ad.symm)

/-- When all three other slots get one item, each rival may have its
own new item erased separately. -/
lemma untouched {i : Fin 3} (t : Top e p i c)
    (hx : p x = none) (hy : p y = none) (hz : p z = none)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    Accept e.v (put (put (put p x a) y b) z d) i c := by
  intro s
  by_cases sa : s = a
  · subst s
    rw [swap p xy a b, swap (put p y b) xz a d]
    apply approve (away (away hy yz.symm b hz) xz d (away hy xy b hx))
    rw [put_bag (away hy yz.symm b hz) ad, put_bag (away hy yz.symm b hz) cd,
      put_bag hy ab, put_bag hy bc.symm]
    exact e.weak (t a)
  by_cases sb : s = b
  · subst s
    rw [swap (put p x a) yz b d]
    apply approve (away (away hx xz.symm a hz) yz d (away hx xy.symm a hy))
    rw [put_bag (away hx xz.symm a hz) bd, put_bag (away hx xz.symm a hz) cd,
      put_bag hx ab.symm, put_bag hx ac.symm]
    exact e.weak (t b)
  apply approve (away (away hx xy.symm a hy) yz.symm b (away hx xz.symm a hz))
  rw [put_bag (away hx xy.symm a hy) sb, put_bag (away hx xy.symm a hy) bc.symm,
    put_bag hx sa, put_bag hx ac.symm]
  exact e.weak (t s)

lemma cover : ∀ a b c d u : Col, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    u ≠ a → u ≠ d → u = b ∨ u = c := by
  decide +kernel

/-- Complete the first two moves by sending the last item to the
unvoted slot d. The c-voter can keep c, while d is popular. Thus
neither of the other two slots can be popular. -/
lemma corner {i : Fin 3} (hp : (pending p).card = 3) (tc : Top e p i c)
    (hx : p x = none) (hy : p y = none) (hz : p z = none)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (wu : Win e (put p x a) u) (ud : u ≠ d) (wd : Win e (put p z d) d) :
    (u = b ∨ u = c) ∧
      ∃ j, Win e (put (put p x a) y b) j ∧ (j = c ∨ j = d) := by
  let F := put (put (put p x a) y b) z d
  have hy' := away hx xy.symm a hy
  have hz' := away hx xz.symm a hz
  have hz'' := away hy' yz.symm b hz'
  have cp : Complete F := complete (by
    rw [show F = put (put (put p x a) y b) z d from rfl, put_size hz'', put_size hy',
      put_size hx, hp])
  have pc : Accept e.v F i c := untouched tc hx hy hz xy xz yz ab ac ad bc bd cd
  have pd : Pop e.v F d := by
    unfold F
    rw [swap (put p x a) yz b d, swap p xz a d]
    exact wd.two (away hz xz d hx) (away hz yz d hy) xy ad.symm bd.symm ab
  have restricts {j : Col} (w : Pop e.v F j) : j = c ∨ j = d := by
    by_cases jd : j = d
    · exact Or.inr jd
    exact Or.inl ((block e.lost cp jd w pd pc).resolve_right cd).symm
  constructor
  · refine cover a b c d u ab ac ad bc bd cd ?_ ud
    intro ua
    subst u
    exact (restricts (wu.two hy' hz' yz ab ad bd)).elim ac ad
  obtain ⟨j,wj⟩ := win_one e
    (p := put (put p x a) y b) (by rw [put_size hy', put_size hx, hp])
  exact ⟨j,wj,restricts (wj.one hz'' d)⟩

/-- Each changed slot points to one of the other two. A mutual pair
violates compatibility. The only remaining diagrams are the two
oriented three-cycles, forcing the three complementary labels. -/
lemma cycle {β : Type} {a b c d u v w j k l : β}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (hu : u = b ∨ u = c) (hv : v = c ∨ v = a) (hw : w = a ∨ w = b)
    (hj : j = c ∨ j = d) (hk : k = a ∨ k = d) (hl : l = b ∨ l = d)
    (uv : u ≠ v → j = u ∨ j = v)
    (vw : v ≠ w → k = v ∨ k = w)
    (wu : w ≠ u → l = w ∨ l = u) :
    j = c ∧ k = a ∧ l = b := by
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> rcases hw with rfl|rfl <;> grind

end ThreeMoves

lemma win_three (e : Rule m α) {p : Board m} (hp : (pending p).card = 3) :
    ∃ a, Win e p a := by
  by_contra no
  choose f hf using top_exists e p
  have inj := inject_if_none no f hf
  obtain ⟨d,hd⟩ := unused f
  obtain ⟨x,y,z,xy,xz,yz,eq⟩ := card_eq_three.mp hp
  have hx : p x = none := mem_pending.mp (by rw [eq]; simp)
  have hy : p y = none := mem_pending.mp (by rw [eq]; simp)
  have hz : p z = none := mem_pending.mp (by rw [eq]; simp)
  let a := f 0
  let b := f 1
  let c := f 2
  have ab : a ≠ b := inj.ne (by decide : (0 : Fin 3) ≠ 1)
  have ac : a ≠ c := inj.ne (by decide : (0 : Fin 3) ≠ 2)
  have bc : b ≠ c := inj.ne (by decide : (1 : Fin 3) ≠ 2)
  have ad : a ≠ d := hd 0
  have bd : b ≠ d := hd 1
  have cd : c ≠ d := hd 2
  obtain ⟨xd,u,wu,ud⟩ := ThreeMoves.starts hp hx inj hf hd ad
  obtain ⟨yd,v,wv,vd⟩ := ThreeMoves.starts hp hy inj hf hd bd
  obtain ⟨zd,w,ww,wd⟩ := ThreeMoves.starts hp hz inj hf hd cd
  obtain ⟨hu,j,wj,hj⟩ := ThreeMoves.corner hp (hf 2) hx hy hz xy xz yz
    ab ac ad bc bd cd wu ud zd
  obtain ⟨hv,k,wk,hk⟩ := ThreeMoves.corner hp (hf 0) hy hz hx yz xy.symm xz.symm
    bc ab.symm bd ac.symm cd ad wv vd xd
  obtain ⟨hw,l,wl,hl⟩ := ThreeMoves.corner hp (hf 1) hz hx hy xz.symm yz.symm xy
    ac.symm bc.symm cd ab ad bd ww wd yd
  obtain ⟨ej,ek,el⟩ := ThreeMoves.cycle ab ac ad bc bd cd hu hv hw hj hk hl
    (ef1_four_compatible_majorities hp hx hy xy wu wv wj)
    (ef1_four_compatible_majorities hp hy hz yz wv ww wk)
    (ef1_four_compatible_majorities hp hz hx xz.symm ww wu wl)
  subst j
  subst k
  subst l
  let F := put (put (put p x a) y b) z c
  have hy' := away hx xy.symm a hy
  have hz' := away hy' yz.symm b (away hx xz.symm a hz)
  have cp : Complete F := complete (by
    rw [show F = put (put (put p x a) y b) z c from rfl, put_size hz', put_size hy',
      put_size hx, hp])
  have pc : Pop e.v F c := wj.one hz' c
  have pa : Pop e.v F a := by
    unfold F
    rw [swap p xy a b, swap (put p y b) xz a c]
    exact wk.one (away (away hy yz.symm b hz) xz c (away hy xy b hx)) a
  have pb : Pop e.v F b := by
    unfold F
    rw [swap (put p x a) yz b c, swap p xz a c]
    exact wl.one (away (away hz xz c hx) xy.symm a (away hz yz c hy)) b
  exact (two_only e.lost cp ab pa pb pc).elim ac.symm bc.symm

end EfPoll

namespace EfPoll
open EfWalk EfBox Finset
open EfSeats (Many)
set_option maxHeartbeats 1200000
variable {m : ℕ} {α : Type} [LinearOrder α] {e : Rule m α}
  {p : Board m} {x y z : Fin m} {a b c d s t u : Col}

lemma win_le_three (e : Rule m α) (hp : (pending p).card ≤ 3) : ∃ a, Win e p a := by
  interval_cases hh : (pending p).card
  · exact win_zero e (complete hh)
  · exact win_one e hh
  · exact win_two e hh
  exact win_three e hh

/-- Three different labels on the last three boards imply that
the penultimate insertion is into the original majority slot. -/
lemma demote (hy : p y = none) (hx : put p y t x = none)
    (cp : Complete (put (put p y t) x s)) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (wa : Win e (put (put p y t) x s) a) (wb : Win e (put p y t) b)
    (wc : Win e p c) : t = c := by
  have xy : x ≠ y := by rintro rfl; rw [put_here] at hx; cases hx
  have xx : p x = none := (put_there xy (p := p) (a := t)).symm.trans hx
  rcases wc.dest wb hy bc.symm with h|h
  · exact h
  subst t
  rcases wb.dest wa hx ab.symm with h|h
  · subst s
    exact (ac (wa.fixed wc ((put_bag hx ab).trans (put_bag hy ab))
      ((put_bag hx bc.symm).trans (put_bag hy bc.symm)))).elim
  subst s
  have pc := wc.two hy xx xy.symm bc.symm ac.symm ab.symm
  exact ((two_only e.lost cp ab wa.pop (wb.one hx a) pc).elim ac.symm bc.symm).elim

/-- If the two-pending board has two distinct weak majorities
the other one remains acceptable in the final board. -/
lemma double_top (hy : p y = none) (hx : put p y t x = none)
    (cp : Complete (put (put p y t) x s)) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d)
    (wa : Win e (put (put p y t) x s) a) (wb : Win e (put p y t) b)
    (wc : Win e p c)
    (wd : Many (fun i => ∀ k, e.v i (bag p k) ≤ e.v i (bag p d))) : False := by
  have tc := demote hy hx cp ab ac bc wa wb wc
  subst c
  have xy : x ≠ y := by rintro rfl; rw [put_here] at hx; cases hx
  have xx : p x = none := (put_there xy (p := p) (a := t)).symm.trans hx
  have ds : d ≠ s := by rcases wb.dest wa hx ab.symm with l|l <;> subst s; exact bd.symm; exact ad.symm
  have ts : t ≠ s := by rcases wb.dest wa hx ab.symm with l|l <;> subst s; exact bc.symm; exact ac.symm
  obtain ⟨i,_,_,hi,_⟩ := wd
  have pd := weak_two hi hy xx xy.symm cd.symm ds ts
  exact (block e.lost cp ab wa.pop (wb.one hx s) pd).elim ad.symm bd.symm

lemma no_chain (hp : (pending p).card = 3) (hz : p z = none) (hy : put p z u y = none)
    (hx : put (put p z u) y t x = none) (cp : Complete (put (put (put p z u) y t) x s))
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d)
    (wa : Win e (put (put (put p z u) y t) x s) a)
    (wb : Win e (put (put p z u) y t) b) (wc : Win e (put p z u) c) (wd : Win e p d) :
    False := by
  have tc := demote hy hx cp ab ac bc wa wb wc
  subst t
  have yz : y ≠ z := by rintro rfl; rw [put_here] at hy; cases hy
  have yy : p y = none := (put_there yz (p := p) (a := u)).symm.trans hy
  rcases wd.dest wc hz cd.symm with h|h
  · subst u
    obtain ⟨l,wl⟩ := win_two e (p := put p y c) (by rw [put_size yy,hp])
    rcases wd.step wl yy cd.symm with dl|dl
    · subst l
      exact (ef1_four_compatible_majorities hp hz yy yz.symm wc wl wb cd).elim bc bd
    subst l
    rw [swap p yz.symm] at wb
    exact (wl.step wb (away yy yz.symm _ hz) cd).elim bc bd
  subst u
  exact bd (wb.fixed wd ((put_bag hy bc).trans (put_bag hz bc))
    ((put_bag hy cd.symm).trans (put_bag hz cd.symm)))

end EfPoll

namespace EfTag
open EfBox EfWalk Finset
open EfSeats (Many)
open EfPoll (Rule Lost Win Accept put)
set_option maxHeartbeats 1200000
variable {m : ℕ} {v : Values m} {p q : Board (m+7)}

noncomputable def fixed (lost : Lost v) (hp : Active (ghost p)) : Rule m (Rank m) where
  v := v
  rate r i s := toLex (v i (bag r s),key (ghost p) s)
  inj r i := fun _ _ h => key_inj hp (congrArg (fun z : Rank m => (ofLex z).2) h)
  localize {r s i t} h := by rw [h]
  weak h := Prod.Lex.monotone_fst _ _ h
  lost := lost

def Elect (v : Values m) (p : Board (m+7)) (a : Col) :=
  Many (fun i => ∀ b, score v p i b ≤ score v p i a)

lemma Elect.weak {a : Col} (w : Elect v p a) :
    Many (fun i => ∀ b, v i (bag (unpad p) b) ≤ v i (bag (unpad p) a)) :=
  Many.mono w fun _ t _ => score_le (t _)

lemma Elect.read {a : Col} (h : Elect v q a) (lost : Lost v)
    (hp : Active (ghost p)) (eq : ghost q = ghost p) : Win (fixed lost hp) (unpad q) a := by
  unfold Elect score at h
  rw [eq] at h
  exact h

lemma elect_exists (lost : Lost v) (hp : Active (ghost p)) (size : (pending p).card ≤ 3) :
    ∃ a, Elect v p a :=
  EfPoll.win_le_three (fixed lost hp) ((unpad_pending p).trans size)

lemma elect_unique (lost : Lost v) (hp : Active (ghost p)) {a b : Col}
    (h : Elect v p a) (k : Elect v p b) : a = b :=
  (h.read lost hp rfl).unique (k.read lost hp rfl)

lemma pick (lost : Lost v) : ∃ L : Board (m+7) → Col,
    ∀ p, Active (ghost p) → (pending p).card ≤ 3 → Elect v p (L p) := by
  have h (p : Board (m+7)) :
      ∃ a, Active (ghost p) → (pending p).card ≤ 3 → Elect v p a := by
    by_cases act : Active (ghost p)
    · by_cases card : (pending p).card ≤ 3
      · obtain ⟨a,ha⟩ := elect_exists lost act card
        exact ⟨a,fun _ _ => ha⟩
      exact ⟨0,fun _ e => (card e).elim⟩
    exact ⟨0,fun e => (act e).elim⟩
  choose L ok using h
  exact ⟨L,ok⟩

lemma map_elect (lost : Lost v) (L : Board (m+7) → Col)
    (ok : ∀ p, Active (ghost p) → (pending p).card ≤ 3 → Elect v p (L p))
    (σ : Col → Col) (inj : Function.Injective σ) (perm : ∀ x, σ (mate x) = mate (σ x))
    (p : Board (m+7)) (hp : Active (ghost p)) (sz : (pending p).card ≤ 3)
    (hq : Active (ghost (rename σ p))) (size : (pending (rename σ p)).card ≤ 3) :
    L (rename σ p) = σ (L p) := by
  apply elect_unique lost hq (ok _ hq size)
  apply Many.mono (ok p hp sz)
  intro i t b
  obtain ⟨a,rfl⟩ := Finite.surjective_of_injective inj b
  rw [score_rename v σ inj perm,score_rename v σ inj perm]
  exact t a

lemma glue (lost : Lost v) (L : Board (m+7) → Col)
    (ok : ∀ p, Active (ghost p) → (pending p).card ≤ 3 → Elect v p (L p)) :
    Boundary (m+7) (paint L) := by
  constructor
  · intro u w
    unfold paint
    rw [board_outer]
    apply map_elect lost L ok outer flip_outer (by decide +kernel) _ (active _ _ _) (pending_bound _ _ _ _)
    · rw [← board_outer]
      exact active _ _ _
    rw [← board_outer]
    exact pending_bound _ _ _ _
  · intro u w
    unfold paint
    rw [board_first]
    apply map_elect lost L ok first flip_first (by decide +kernel) _ (active _ _ _) (pending_bound _ _ _ _)
    · rw [← board_first]
      exact active _ _ _
    rw [← board_first]
    exact pending_bound _ _ _ _
  intro u w
  unfold paint
  rw [board_second]
  apply map_elect lost L ok second flip_second (by decide +kernel) _ (active _ _ _) (pending_bound _ _ _ _)
  · rw [← board_second]
    exact active _ _ _
  rw [← board_second]
  exact pending_bound _ _ _ _

end EfTag

namespace EfTag
open EfBox EfWalk Finset
open EfSeats (Many)
open EfPoll (Rule Lost Win Accept put Pop)
set_option maxHeartbeats 1800000
variable {n m : ℕ} {v : Values m} {p q : Board (m+7)}

lemma grow (ext : Extends p q) (act : Active (ghost q)) : Active (ghost p) := by
  have f (g : Fin (m+7)) (a : Col) (h : ghost q g = some a) : ghost p g = some a := by
    unfold ghost at *
    split at h
    · cases h
    rename_i h'
    rw [if_neg h']
    exact ext g a h
  obtain ⟨g,h,a,b,e,d,ha,hb⟩ := act
  exact ⟨g,h,a,b,f _ _ e,f _ _ d,ha,hb⟩

lemma peel {r s : Board n} (ext : Extends r s)
    (count : (pending s).card = (pending r).card + 1) :
    ∃ g a, s g = none ∧ r = put s g a := by
  obtain ⟨g,hg,ng⟩ := exists_mem_notMem_of_card_lt_card (show (pending r).card < (pending s).card by omega)
  have sg := mem_pending.mp hg
  obtain ⟨a,ha⟩ : ∃ a, r g = some a := by
    cases e : r g with
    | none => exact (ng (mem_pending.mpr e)).elim
    | some a => exact ⟨a,rfl⟩
  have ee : Extends r (put s g a) := by
    intro x b e
    by_cases h : x = g
    · subst x
      rw [EfPoll.put_here] at e
      exact ha.trans e
    exact ext x b ((EfPoll.put_there h).symm.trans e)
  refine ⟨g,a,sg,?_⟩
  by_contra ne
  have h := ee.fewer ne
  rw [EfPoll.put_size sg] at h
  omega

lemma hop (ext : Extends p q) (count : (pending q).card = (pending p).card + 1) :
    unpad p = unpad q ∨ (ghost p = ghost q ∧
      ∃ g a, unpad q g = none ∧ unpad p = put (unpad q) g a) := by
  obtain ⟨g,a,hg,rfl⟩ := peel ext count
  by_cases h : g.val < m
  · right
    let x : Fin m := ⟨g.val,h⟩
    have ex : padIndex x = g := Fin.ext rfl
    constructor
    · funext y
      by_cases yg : y = g
      · subst y; simp [ghost,h]
      simp [ghost,EfPoll.put_there yg]
    refine ⟨x,a,by rw [unpad,ex]; exact hg,?_⟩
    funext y
    by_cases yx : y = x
    · subst y; rw [unpad,ex,EfPoll.put_here,EfPoll.put_here]
    have yg : padIndex y ≠ g := fun e => yx (Fin.ext (congrArg (fun j : Fin (m+7) => j.val) e))
    rw [unpad, EfPoll.put_there yg,EfPoll.put_there yx]
    rfl
  left
  funext y
  have ne : padIndex y ≠ g := fun e => h (show g.val < m by rw [← e]; exact y.isLt)
  exact EfPoll.put_there ne

lemma voted {a : Col} (w : Elect v q a) (ext : Extends p q)
    (count : (pending q).card = (pending p).card + 1) :
    Pop v (unpad p) a := by
  rcases hop ext count with e|⟨_,g,b,hg,e⟩
  · rw [e]
    exact Many.mono w.weak fun _ h s => .inl (h s)
  rw [e]
  exact Many.mono w.weak fun i h s => EfPoll.approve hg b _ _ _ _ (h s)

lemma no_flag {F P Q R : Board (m+7)} {a b c d : Col}
    (lost : Lost v) (act : Active (ghost R))
    (cf : Complete F) (fp : Extends F P) (pq : Extends P Q) (qr : Extends Q R)
    (hp : (pending P).card = 1) (hq : (pending Q).card = 2) (hr : (pending R).card = 3)
    (wa : Elect v F a) (wb : Elect v P b) (wc : Elect v Q c) (wd : Elect v R d)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    False := by
  have cp : Complete (unpad F) := fun g => cf (padIndex g)
  have cfp : (pending P).card = (pending F).card + 1 := by rw [hp,no_pending cf]
  have cpq : (pending Q).card = (pending P).card + 1 := by rw [hp,hq]
  have pa : Pop v (unpad F) a := Many.mono wa.weak fun _ h s => .inl (h s)
  have pb := voted wb fp cfp
  have ban : ¬ Pop v (unpad F) c :=
    fun pc => (EfPoll.two_only lost cp ab pa pb pc).elim ac.symm bc.symm
  rcases hop fp cfp with eq|⟨gf,x,s,hx,ef⟩
  · apply ban
    rw [eq]
    exact voted wc pq cpq
  rcases hop pq cpq with eq|⟨gp,y,t,hy,ep⟩
  · apply ban
    rw [ef,eq]
    rw [eq] at hx
    exact Many.mono wc.weak fun _ h k => EfPoll.approve hx s _ _ _ _ (h k)
  have aq := grow qr act
  have A := wa.read lost aq (gf.trans gp)
  have B := wb.read lost aq gp
  have C := wc.read lost aq rfl
  rw [ef,ep] at A cp
  rw [ep] at hx B
  rcases hop qr (by rw [hr,hq]) with eq|⟨gq,z,u,hz,eq⟩
  · have D := wd.weak
    rw [← eq] at D
    exact EfPoll.double_top hy hx cp ab ac bc ad bd cd A B C D
  have D := wd.read lost aq gq.symm
  rw [eq] at A B C cp hy hx
  have n : (pending (unpad R)).card = 3 := by
    have h := no_pending cp
    rw [EfPoll.put_size hx,EfPoll.put_size hy,EfPoll.put_size hz] at h
    have up := unpad_pending R
    have h₁ := card_pos.mpr ⟨_,mem_pending.mpr hx⟩
    rw [EfPoll.put_size hy,EfPoll.put_size hz] at h₁
    omega
  exact EfPoll.no_chain n hz hy hx cp ab ac bc ad bd cd A B C D

lemma possible (v : Values m) : ¬ Lost v := by
  intro lost
  obtain ⟨L,ok⟩ := pick lost
  obtain ⟨i,j,k,hd⟩ := live_cube (m := m+7) (by omega) L (glue lost L ok)
  obtain ⟨F,P,Q,cf,fp,pq,qr,hp,hq,hr,h⟩ := degree_witness L i j k hd
  have act := active (m := m) (bar i) (bar j) (bar k)
  have aq := grow qr act
  have ap := grow pq aq
  apply h
  unfold full
  apply if_neg
  rintro ⟨ab,ac,ad,bc,bd,cd⟩
  exact no_flag lost act cf fp pq qr hp hq hr
    (ok _ (grow fp ap) (by rw [no_pending cf]; decide)) (ok _ ap (by omega))
    (ok _ aq (by omega)) (ok _ act hr.le) ab ac ad bc bd cd

end EfTag

open Finset in
theorem ef1_four_three_observers {m : ℕ} (v : Fin 3 → Finset (Fin m) → ℝ) :
    ∃ A : Fin 4 → Finset (Fin m), (∀ g, ∃! s, g ∈ A s) ∧
      ∃ f : Fin 3 → Fin 4, Function.Injective f ∧ ∀ i j,
      v i (A j) ≤ v i (A (f i)) ∨
        ∃ g ∈ A (f i) ∪ A j, v i ((A j).erase g) ≤ v i ((A (f i)).erase g) := by
  classical
  have h := EfTag.possible v
  unfold EfPoll.Lost at h
  push Not at h
  obtain ⟨p,cp,f,hf,ok⟩ := h
  refine ⟨EfWalk.bag p,?_,f,hf,ok⟩
  intro g
  obtain ⟨s,hs⟩ := cp g
  exact ⟨s,EfWalk.mem_bag.mpr hs,fun t ht => Option.some.inj ((EfWalk.mem_bag.mp ht).symm.trans hs)⟩
