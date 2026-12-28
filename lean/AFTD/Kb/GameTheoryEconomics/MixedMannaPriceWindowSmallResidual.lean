import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaSupportedIsEfficient
import AFTD.Kb.GameTheoryEconomics.MixedMannaEf1PairAtEveryFloor
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaIsPo

/-!
# mixed_manna_price_window_small_residual

Topic: fair_division   Node: 705c5d365719

Provenance: helper lemma. OP-13, arXiv:1807.10684. Constructive step for mixed_manna_price_window. Aggregate residual case of the price path. Experiments 85310 and 85323 distinguish aggregate bounds from individual bounds.

For three additive real rows on a finite set of items, suppose that at each of four corners every item goes to a maximizing agent. Good g moves from 2 to 0 when the first bit changes, chore c from 2 to 1 when the second bit changes, and all other owners stay fixed. Assume 2 values c negatively and at 00 agent 0 still envies 1 after every single deletion. Let Rᵢ be the sum of absolute values in row i over items other than g,c, and let d be the sum of the values of g,c in row 0. Assume R₁ < −v₁(c). If d ≤ 0 require R₀ ≤ −v₀(c) and R₂ < v₂(g). If d > 0 require only R₂ < −v₂(c) in addition to the condition on R₁. Then some complete EF1 Pareto-optimal allocation gives agents 0,1,2 at least their own utilities at corners 00,11,10 respectively. No common signs or further envy pattern are required.
-/

set_option maxHeartbeats 1800000
namespace MannaWalk
open Finset MixedManna MannaSplit MannaWindow
variable {m : ℕ}
abbrev V (m : ℕ) := Fin 3 → Fin m → ℝ
abbrev Agent := Fin 3

def mul (a : Agent) (w : ℝ) (i : Agent) := if i = a then w else (1 : ℝ)
def top (v : V m) (s : Finset (Fin m)) (B : Assignment m) (a : Agent) (w : ℝ) :=
  ∀ t ∈ s, ∀ i, mul a w i * v i t ≤ mul a w (B t) * v (B t) t

theorem eraseFail (v : V m) (B : Assignment m) (i j : Agent)
    (h : fails v B i j) (t : Fin m) :
    (∑ x ∈ (allocation_bundle B i).erase t, v i x) <
    ∑ x ∈ (allocation_bundle B j).erase t, v i x := by
  by_cases mem : t ∈ allocation_bundle B i ∪ allocation_bundle B j
  · exact h.2 t mem
  simp only [mem_union,not_or] at mem
  rw [erase_eq_of_notMem mem.1,erase_eq_of_notMem mem.2]
  exact h.1

theorem opposite (v : V m) (s : Finset (Fin m)) (B : Assignment m)
    (a b : Agent) (ab : a ≠ b)
    (hin : ∀ t, B t = a ∨ B t = b → t ∈ s)
    (w : ℝ) (hw : 1 ≤ w) (ht : top v s B a w) (fail : fails v B a b)
    (t : Fin m) (i : Agent) : ¬ fails v (Function.update B t i) b a := by
  intro contra
  have bad := eraseFail v B a b fail t
  have h := eraseFail v _ b a contra t
  have same (j : Agent) :
      (allocation_bundle (Function.update B t i) j).erase t =
        (allocation_bundle B j).erase t := by
    ext x
    by_cases hx : x = t <;> simp [hx,allocation_bundle]
  rw [same,same] at h
  have cross (u z : Agent) (hu : u = a ∨ u = b) :
      mul a w z * (∑ x ∈ (allocation_bundle B u).erase t, v z x) ≤
      mul a w u * ∑ x ∈ (allocation_bundle B u).erase t, v u x := by
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun x hx => ?_
    have e : B x = u := (mem_filter.mp (mem_erase.mp hx).2).2
    simpa only [e] using ht x (hin x (e.symm ▸ hu)) z
  have c0 := cross a b (Or.inl rfl)
  have c1 := cross b a (Or.inr rfl)
  simp only [mul,if_neg ab.symm,one_mul,ite_true] at c0 c1
  exact (not_lt_of_ge c0) (((mul_lt_mul_of_pos_left bad (by linarith : 0 < w)).trans_le c1).trans h)

theorem step (v : V m) (s : Finset (Fin m)) (B : Assignment m)
    (a b : Agent) (ab : a ≠ b)
    (hin : ∀ t, B t = a ∨ B t = b → t ∈ s)
    (w : ℝ) (hw : 1 ≤ w) (ht : top v s B a w) (fail : fails v B a b) :
    ∃ (C : Assignment m) (r : ℝ), w ≤ r ∧ top v s C a r ∧
      (∀ t, t ∉ s → C t = B t) ∧
      value v B a a < value v C a a ∧ ¬ fails v C b a := by
  classical
  let J := (univ : Finset Agent).erase a
  have hn : J.Nonempty := ⟨b,mem_erase.mpr ⟨ab.symm,mem_univ _⟩⟩
  choose k hk best using fun t => exists_max_image J (fun i => v i t) hn
  have kn (t) : k t ≠ a := (mem_erase.mp (hk t)).1
  let u (t) := v (k t) t
  have ge (t) (i) (hi : i ≠ a) : v i t ≤ u t :=
    best t i (mem_erase.mpr ⟨hi,mem_univ _⟩)
  have eq (t) (hs : t ∈ s) (ne : B t ≠ a) : u t = v (B t) t := by
    apply le_antisymm _ (ge t _ ne)
    simpa [mul,kn t,ne,u] using ht t hs (k t)
  let E := s.filter fun t => (B t ≠ a ∧ 0 < v a t) ∨ (B t = a ∧ v a t < 0)
  have ne : E.Nonempty := by
    by_contra e
    have bad : ∀ t ∈ s, ¬ ((B t ≠ a ∧ 0 < v a t) ∨ (B t = a ∧ v a t < 0)) :=
      fun t hs h => e ⟨t,mem_filter.mpr ⟨hs,h⟩⟩
    have l : 0 ≤ value v B a a := by
      refine sum_nonneg fun t h => ?_
      have et : B t = a := (mem_filter.mp h).2
      exact le_of_not_gt fun z => bad t (hin _ (Or.inl et)) (Or.inr ⟨et,z⟩)
    have r : value v B a b ≤ 0 := by
      refine sum_nonpos fun t h => ?_
      have et : B t = b := (mem_filter.mp h).2
      exact le_of_not_gt fun z => bad t (hin _ (Or.inr et))
        (Or.inl ⟨et.trans_ne ab.symm,z⟩)
    exact (not_lt_of_ge (r.trans l)) fail.1
  obtain ⟨x,hx,first⟩ := exists_min_image E (fun t => u t / v a t) ne
  obtain ⟨xs,move⟩ := mem_filter.mp hx
  let r := u x / v a x
  have wr : w ≤ r := by
    rcases move with ⟨h,hp⟩|⟨h,hp⟩
    · apply (le_div_iff₀ hp).mpr
      rw [eq x xs h]
      simpa [mul,h] using ht x xs a
    · apply (le_div_iff_of_neg hp).mpr
      simpa [u,mul,h,kn x] using ht x xs (k x)
  have atR : top v s B a r := by
    intro t hs i
    by_cases e : B t = a
    · rw [e]
      by_cases ia : i = a
      · rw [ia]
      simp [mul,ia]
      by_cases neg : v a t < 0
      · exact (ge t i ia).trans ((le_div_iff_of_neg neg).mp
          (first t (mem_filter.mpr ⟨hs,Or.inr ⟨e,neg⟩⟩)))
      exact le_trans (by simpa [mul,e,ia] using ht t hs i : v i t ≤ w * v a t)
        (mul_le_mul_of_nonneg_right wr (le_of_not_gt neg))
    · by_cases ia : i = a
      · subst i
        simp [mul,e]
        by_cases pos : 0 < v a t
        · rw [← eq t hs e]
          exact (le_div_iff₀ pos).mp (first t (mem_filter.mpr ⟨hs,Or.inl ⟨e,pos⟩⟩))
        exact (mul_le_mul_of_nonpos_right wr (le_of_not_gt pos)).trans
          (by simpa [mul,e] using ht t hs a)
      simpa [mul,e,ia] using ht t hs i
  let j := if B x = a then k x else a
  have tie : mul a r j * v j x = mul a r (B x) * v (B x) x := by
    have ax : v a x ≠ 0 := by rcases move with h|h; exact h.2.ne'; exact h.2.ne
    have td : r * v a x = u x := div_mul_cancel₀ _ ax
    by_cases h : B x = a
    · simpa [mul,j,h,kn x,u] using td.symm
    · simpa [mul,j,h] using td.trans (eq x xs h)
  refine ⟨Function.update B x j,r,wr,?_,?_,?_,opposite v s B a b ab hin w hw ht fail x j⟩
  · intro t hs i
    by_cases tx : t = x
    · subst t
      rw [Function.update_self,tie]
      exact atR x xs i
    rw [Function.update_of_ne tx]
    exact atR t hs i
  · exact fun t h => Function.update_of_ne (show t ≠ x from fun e => h (e.symm ▸ xs)) _ _
  · rw [change_owner,mute_value]
    rcases move with ⟨h,hp⟩|⟨h,hp⟩ <;> simp [j,h,kn x] <;> linarith

theorem cross (v : V m) (s : Finset (Fin m)) (A : Assignment m)
    (a b : Agent) (ab : a ≠ b)
    (hin : ∀ t, A t = a ∨ A t = b → t ∈ s)
    (ht : ∀ t ∈ s, ∀ i, v i t ≤ v (A t) t) (bad : fails v A a b) :
    ∃ (B : Assignment m) (w : ℝ), 1 ≤ w ∧ top v s B a w ∧
      (∀ t, t ∉ s → B t = A t) ∧ value v A a a < value v B a a ∧
      ¬ fails v B a b ∧ ¬ fails v B b a := by
  classical
  let T := univ.filter fun B : Assignment m =>
    (∃ w, 1 ≤ w ∧ top v s B a w) ∧ (∀ t, t ∉ s → B t = A t) ∧ fails v B a b
  have ha : A ∈ T := by
    refine mem_filter.mpr ⟨mem_univ _,⟨1,le_rfl,?_⟩,fun _ _ => rfl,bad⟩
    intro t h i
    simpa [mul] using ht t h i
  obtain ⟨B,hB,greatest⟩ := exists_max_image T (fun B => value v B a a) ⟨A,ha⟩
  obtain ⟨⟨w,hw,htop⟩,fixed,hf⟩ := (mem_filter.mp hB).2
  have inside (t) (h : B t = a ∨ B t = b) : t ∈ s := by
    by_contra no
    rw [fixed _ no] at h
    exact no (hin _ h)
  obtain ⟨C,r,wr,best,stay,up,ok⟩ := step v s B a b ab inside w hw htop hf
  have fixC : ∀ t, t ∉ s → C t = A t := fun t e => (stay t e).trans (fixed t e)
  refine ⟨C,r,hw.trans wr,best,fixC,(greatest A ha).trans_lt up,?_,ok⟩
  intro fail
  exact up.not_ge (greatest C (mem_filter.mpr ⟨mem_univ _,⟨r,hw.trans wr,best⟩,fixC,fail⟩))
end MannaWalk
namespace MannaWalk
open Finset MixedManna MannaSplit MannaWindow
variable {m : ℕ}

noncomputable def pooled (v : V m) (g c : Fin m) (i : Agent) (t : Fin m) :=
  if t = g ∨ t = c then (v i g + v i c) / 2 else v i t

theorem pooled_value (v : V m) (g c : Fin m) (ne : g ≠ c) (B : Assignment m)
    (held : B g = B c) (i j : Agent) :
    value (pooled v g c) B i j = value v B i j := by
  let d := (v i c - v i g)/2
  have eq (t) : pooled v g c i t = v i t +
      (if t = g then d else 0) - (if t = c then d else 0) := by
    by_cases e : t = g
    · subst t; simp [pooled,ne,d]; ring
    by_cases f : t = c
    · subst t; simp [pooled,ne.symm,d]; ring
    simp [pooled,e,f]
  unfold value
  simp only [eq,sum_sub_distrib,sum_add_distrib,sum_ite_eq']
  simp [allocation_bundle,held]

def veto (v : V m) (g c : Fin m) (B : Assignment m) :=
  ∀ i (S : Finset (Fin m)), c ∈ S → g ∉ S → (∑ t ∈ S, v i t) < value v B i i

theorem away (v : V m) (g c : Fin m) (ne : g ≠ c) (B : Assignment m)
    (held : B g = B c) (i j : Agent)
    (hi : i ≠ B c) (hj : j ≠ B c) (f : fails v B i j) :
    fails (pooled v g c) B i j := by
  refine ⟨by rw [pooled_value _ _ _ ne _ held,pooled_value _ _ _ ne _ held]; exact f.1,?_⟩
  have same (k : Agent) (h : k ≠ B c) (x) :
      (∑ t ∈ (allocation_bundle B k).erase x, pooled v g c i t) =
        ∑ t ∈ (allocation_bundle B k).erase x, v i t := by
    refine sum_congr rfl fun t ht => ?_
    have e : B t = k := (mem_filter.mp (mem_erase.mp ht).2).2
    have tc : t ≠ c := by rintro rfl; exact h e.symm
    have tg : t ≠ g := by rintro rfl; exact h (e.symm.trans held)
    simp [pooled,tg,tc]
  intro x hx
  rw [same i hi,same j hj]
  exact f.2 x hx

theorem finish (v : V m) (g c : Fin m) (A : Corners m) (cell : MannaWindow.cell v g c A)
    (B : Assignment m) (held : B g = B c) (safe : veto v g c B)
    (po : efficient (pooled v g c) B)
    (pair : ∀ i j, i ≠ B c → j ≠ B c → ¬ fails v B i j)
    (h0 : value v (A false false) 0 0 ≤ value v B 0 0) :
    rescue v A := by
  have ne := cell.1
  refine ⟨B,?_,?_,h0,?_,?_⟩
  · intro i j
    by_contra! h
    have f : fails v B i j := h
    have diff : i ≠ j := by rintro rfl; exact lt_irrefl _ f.1
    by_cases hj : j = B c
    · have gj : B g = j := held.trans hj.symm
      have hg : g ∉ allocation_bundle B i := by simp [allocation_bundle,gj,diff.symm]
      have cp : c ∈ allocation_bundle B j := by simp [allocation_bundle,hj]
      have e := safe i ((allocation_bundle B j).erase g) (mem_erase.mpr ⟨ne.symm,cp⟩)
        (notMem_erase _ _)
      have r := eraseFail _ _ _ _ f g
      rw [erase_eq_of_notMem hg] at r
      exact r.not_ge e.le
    by_cases hi : i = B c
    · have cj : c ∉ allocation_bundle B j := by simp [allocation_bundle,Ne.symm hj]
      have ci : c ∈ allocation_bundle B i := by simp [allocation_bundle,hi]
      have gj : g ∉ allocation_bundle B j := by simp [allocation_bundle,held,Ne.symm hj]
      have e := safe i (insert c (allocation_bundle B j)) (mem_insert_self _ _)
        (by simp [ne,gj])
      rw [sum_insert cj] at e
      have r := eraseFail _ _ _ _ f c
      rw [erase_eq_of_notMem cj,sum_erase_eq_sub ci] at r
      unfold value at e
      linarith only [r,e]
    exact pair _ _ hi hj f
  · rintro ⟨C,h,i,k⟩
    have same : C g = C c := by
      by_contra bad
      exact (safe (C c) (allocation_bundle C (C c)) (by simp [allocation_bundle])
        (by simp [allocation_bundle,bad])).not_ge (h _)
    apply po
    refine ⟨C,fun j => ?_,i,?_⟩
    · rw [pooled_value _ _ _ ne _ held,pooled_value _ _ _ ne _ same]
      exact h j
    rw [pooled_value _ _ _ ne _ held,pooled_value _ _ _ ne _ same]
    exact k
  · exact (safe 1 (allocation_bundle (A true true) 1)
      (by simp [allocation_bundle,cell.2.2.1])
      (by simp [allocation_bundle,cell.2.1])).le
  · exact (safe 2 (allocation_bundle (A true false) 2)
      (by simp [allocation_bundle,cell.2.2.1])
      (by simp [allocation_bundle,cell.2.1])).le
theorem lowRoute (v : V m) (g c : Fin m) (A : Corners m) (hc : cell v g c A)
    (bad : fails v (A false false) 0 1)
    (d : v 0 g + v 0 c ≤ 0) :
    ∃ (B : Assignment m), B g = 2 ∧ B c = 2 ∧
      value v (A false false) 0 0 < value v B 0 0 ∧
      efficient (pooled v g c) B ∧
      (∀ i j, i ≠ B c → j ≠ B c → ¬ fails v B i j) := by
  let s := (univ.erase g).erase c
  have ag : A false false g = 2 := hc.2.1 false false
  have ac : A false false c = 2 := hc.2.2.1 false false
  have inside (t) (h : A false false t = 0 ∨ A false false t = 1) : t ∈ s := by
    have ng : t ≠ g := by rintro rfl; simp [ag] at h
    have nc : t ≠ c := by rintro rfl; simp [ac] at h
    simp [s,nc,ng]
  obtain ⟨B,w,hw,hbest,stay,inc,h01,h10⟩ := cross v s (A false false) 0 1
    (by decide) inside (fun t _ i => hc.2.2.2.2 false false t i) bad
  have bg := (stay g (by simp [s])).trans ag
  have bc := (stay c (by simp [s])).trans ac
  refine ⟨B,bg,bc,inc,?_,?_⟩
  · apply mixed_manna_supported_is_efficient
    refine ⟨mul 0 w,fun i => by unfold mul; split <;> linarith,?_⟩
    intro t i
    have pg : v i g ≤ v 2 g := ag ▸ hc.2.2.2.2 false false g i
    have pc : v i c ≤ v 2 c := ac ▸ hc.2.2.2.2 false false c i
    have eq : mul 0 w i * ((v i g + v i c)/2) ≤
        mul 0 w 2 * ((v 2 g + v 2 c)/2) := by
      by_cases h : i = 0
      · subst i
        simp [mul]
        linarith only [pg,pc,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw) d]
      simp [mul,h]
      linarith only [pg,pc]
    by_cases e : t = g ∨ t = c
    · have ht : B t = 2 := e.elim (fun he => he.symm ▸ bg) (fun he => he.symm ▸ bc)
      simpa only [pooled,if_pos e,ht] using eq
    simp only [pooled,if_neg e]
    exact hbest t (by simp [s]; tauto) i
  · intro i j hi hj f
    rw [bc] at hi hj
    have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ f.1
    have dich : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
    rcases dich with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h01 f
    exact h10 f

abbrev sw := Equiv.swap (0 : Fin 3) 2

theorem reg (u : V m) :
    ∃ B : Assignment m, (∀ D, value u D 0 0 ≤ value u B 0 0) ∧ efficient u B ∧
      ∀ i j, i ≠ 0 → j ≠ 0 → ¬ fails u B i j := by
  classical
  let v : V m := fun i => u (sw i)
  obtain ⟨A,_,best⟩ := exists_max_image (univ : Finset (Assignment m))
    (fun A => value v A 2 2) ⟨fun _ => 0,mem_univ _⟩
  obtain ⟨C,hc,po,_,fair⟩ := mixed_manna_ef1_pair_at_every_floor m v _
    ⟨A,le_refl (value v A 2 2)⟩
  let B := sw ∘ C
  have inv (i) : sw (sw i) = i := Equiv.swap_apply_self _ _ _
  have fib (D : Assignment m) (i) :
      allocation_bundle (sw ∘ D) (sw i) = allocation_bundle D i := by
    ext x
    simp [allocation_bundle]
  have cv (D : Assignment m) (i j) :
      value v (sw ∘ D) (sw i) (sw j) = value u D i j := by
    unfold value
    rw [fib]
    simp [v,inv]
  have back : sw ∘ B = C := funext fun i => inv _
  have sc (i j) : value v C (sw i) (sw j) = value u B i j := by
    rw [← back]; exact cv B i j
  have eq : sw 0 = 2 := Equiv.swap_apply_left _ _
  refine ⟨B,?_,?_,?_⟩
  · intro D
    rw [← cv,← sc,eq]
    exact (best _ (mem_univ _)).trans hc
  · change efficient v C at po
    rintro ⟨D,h,i,k⟩
    apply po
    refine ⟨sw ∘ D,?_,sw i,?_⟩
    · intro j
      obtain ⟨z,rfl⟩ := sw.surjective j
      rw [sc,cv]
      exact h z
    rw [sc,cv]
    exact k
  · intro i j hi hj f
    have bi : sw i ≠ 2 := fun h => hi (sw.injective (h.trans eq.symm))
    have bj : sw j ≠ 2 := fun h => hj (sw.injective (h.trans eq.symm))
    rcases fair _ _ bi bj with h|⟨x,_hx,h⟩
    · rw [sc,sc] at h
      exact f.1.not_ge h
    have fiber (k) : allocation_bundle C (sw k) = allocation_bundle B k := by
      rw [← back]; exact fib B k
    rw [fiber,fiber] at h
    have hs : v (sw i) = u i := by simp [v,inv]
    rw [hs] at h
    exact (eraseFail _ _ _ _ f x).not_ge h
theorem highRoute (v : V m) (g c : Fin m) (A : Corners m) (hc : cell v g c A)
    (q : v 2 c < 0) (d : 0 < v 0 g + v 0 c) :
    ∃ (B : Assignment m), B g = 0 ∧ B c = 0 ∧
      value v (A false false) 0 0 ≤ value v B 0 0 ∧
      efficient (pooled v g c) B ∧
      (∀ i j, i ≠ B c → j ≠ B c → ¬ fails v B i j) ∧
      ∀ S : Finset (Fin m), c ∈ S → g ∉ S → (∑ t ∈ S, v 0 t) < value v B 0 0 := by
  let u := pooled v g c
  obtain ⟨B,best,po,pair⟩ := reg u
  have own (t) (ht : 0 < u 0 t) : B t = 0 := by
    by_contra h
    have b := best (Function.update B t 0)
    rw [change_owner,mute_value,if_neg h,if_pos rfl] at b
    linarith
  have bg : B g = 0 := own _ (by simp [u,pooled]; linarith)
  have bc : B c = 0 := own _ (by simp [u,pooled]; linarith)
  have held := bg.trans bc.symm
  have better (D : Assignment m) (fixed : D g = D c) : value v D 0 0 ≤ value v B 0 0 := by
    rw [← pooled_value _ _ _ hc.1 _ fixed,← pooled_value _ _ _ hc.1 _ held]
    exact best D
  refine ⟨B,bg,bc,better _ (by simp [hc.2.1,hc.2.2.1]),po,?_,?_⟩
  · intro i j hi hj h
    exact pair i j (bc ▸ hi) (bc ▸ hj) (away v g c hc.1 B held i j hi hj h)
  intro S hs hg
  let D := fun t => if t ∈ insert g S then (0 : Agent) else 1
  have fixD : D g = D c := by simp [D,hs]
  have b := better D fixD
  have f : allocation_bundle D 0 = insert g S := by
    ext t
    simp [allocation_bundle,D]; tauto
  have eq : value v D 0 0 = v 0 g + ∑ t ∈ S, v 0 t := by
    unfold value; rw [f,sum_insert hg]
  have pg : 0 < v 0 g := by
    have hh := hc.2.2.2.2 false false c 0
    rw [hc.2.2.1] at hh
    simp at hh
    linarith
  linarith only [pg,eq,b]

noncomputable def spread (v : V m) (g c : Fin m) (i : Agent) :=
  ∑ t ∈ (univ.erase g).erase c, |v i t|

theorem range_le (v : V m) (g c : Fin m) (i : Agent) (S D : Finset (Fin m))
    (ne : g ≠ c) (cs : c ∈ S) (gs : g ∉ S) (fixD : g ∈ D ↔ c ∈ D) :
    (∑ t ∈ S, v i t) - (∑ t ∈ D, v i t) ≤
      spread v g c i + (if c ∈ D then -v i g else v i c) := by
  let f := fun t => (if t ∈ S then v i t else 0) - (if t ∈ D then v i t else 0)
  have le : ∑ t ∈ (univ.erase g).erase c, f t ≤ spread v g c i := by
    refine sum_le_sum fun t _ => ?_
    unfold f
    have h := le_abs_self (v i t)
    have l := neg_le_abs (v i t)
    split <;> split <;> linarith
  have sub : (∑ t ∈ S, v i t) - (∑ t ∈ D, v i t) = ∑ t, f t := by
    simp [f,sum_sub_distrib,-sum_filter]
  rw [sub,← sum_erase_add _ f (mem_univ g),← sum_erase_add _ f
    (mem_erase.mpr ⟨ne.symm,mem_univ _⟩ : c ∈ univ.erase g)]
  by_cases h : c ∈ D
  · have eg := fixD.mpr h
    simp only [if_pos h]
    have fg : f g = -v i g := by simp [f,gs,eg]
    have fc : f c = 0 := by simp [f,cs,h]
    linarith only [le,fg,fc]
  have eg : g ∉ D := mt fixD.mp h
  have fg : f g = 0 := by simp [f,gs,eg]
  have fc : f c = v i c := by simp [f,cs,h]
  rw [if_neg h]
  linarith only [le,fg,fc]
end MannaWalk

open MannaWalk Finset MixedManna MannaSplit MannaWindow

theorem mixed_manna_price_window_small_residual (m : ℕ) (v : V m)
    (g c : Fin m) (A : Corners m) (hc : cell v g c A)
    (q : v 2 c < 0) (bad : fails v (A false false) 0 1)
    (a : v 0 g + v 0 c ≤ 0 → spread v g c 0 ≤ -v 0 c)
    (b : spread v g c 1 < -v 1 c)
    (h : spread v g c 2 < if v 0 g + v 0 c ≤ 0 then v 2 g else -v 2 c) :
    rescue v A := by
  by_cases d : v 0 g + v 0 c ≤ 0
  · rw [if_pos d] at h
    obtain ⟨B,bg,bc,up,po,pair⟩ := lowRoute v g c A hc bad d
    refine MannaWalk.finish v g c A hc B (bg.trans bc.symm) ?_ po pair up.le
    intro i S cs gs
    have le := range_le v g c i S (allocation_bundle B i) hc.1 cs gs
      (by simp [allocation_bundle,bg,bc])
    fin_cases i
    · have lx := range_le v g c 0 S (allocation_bundle (A false false) 0) hc.1 cs gs
        (by simp [allocation_bundle,hc.2.1,hc.2.2.1])
      rw [if_neg (by simp [allocation_bundle,hc.2.2.1])] at lx
      change (∑ t ∈ S, v 0 t) < value v B 0 0
      unfold value at up ⊢
      linarith only [lx,a d,up]
    · rw [if_neg (by simp [allocation_bundle,bc])] at le
      unfold value
      exact sub_neg.mp (le.trans_lt (show spread v g c 1 + v 1 c < 0 by linarith only [b]))
    rw [if_pos (by simp [allocation_bundle,bc])] at le
    unfold value
    exact sub_neg.mp (le.trans_lt (show spread v g c 2 + -v 2 g < 0 by linarith only [h]))
  rw [if_neg d] at h
  obtain ⟨B,bg,bc,up,po,pair,good⟩ := highRoute v g c A hc q (lt_of_not_ge d)
  refine MannaWalk.finish v g c A hc B (bg.trans bc.symm) ?_ po pair up
  intro i S cs gs
  have le := range_le v g c i S (allocation_bundle B i) hc.1 cs gs
    (by simp [allocation_bundle,bg,bc])
  fin_cases i
  · exact good S cs gs
  · rw [if_neg (by simp [allocation_bundle,bc])] at le
    unfold value
    exact sub_neg.mp (le.trans_lt (show spread v g c 1 + v 1 c < 0 by linarith only [b]))
  rw [if_neg (by simp [allocation_bundle,bc])] at le
  unfold value
  exact sub_neg.mp (le.trans_lt (show spread v g c 2 + v 2 c < 0 by linarith only [h]))
