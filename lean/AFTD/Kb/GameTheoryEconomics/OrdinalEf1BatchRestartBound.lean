import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchRecourseBounds
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchRecourse
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchRule
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1PairLottery
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchNeighbors
import AFTD.Kb.GameTheoryEconomics.IsEqualMarginalLottery
import AFTD.Kb.GameTheoryEconomics.AllocationDist

/-!
# ordinal_ef1_batch_restart_bound

Topic: fair_division   Node: 64287194abec

Provenance: helper lemma. OP-4259, IN-2622. Original partial upper bound for the proposed batch lottery problem. The reallocation metric comes from https://arxiv.org/abs/2612.18859 §2. Theorem 3 there studies deterministic repair. Compare the distributional sensitivity of matchings in https://arxiv.org/abs/2009.04556 .

Let h and m be natural numbers with h positive. For every positive integer L, the batch lottery recourse for h edits of m goods is at most m/L + (2L−1)h. It is also at most 2√(2hm) + h. The rule has the prescribed marginal and consecutive-pair guarantees, including for odd m.
-/

open Finset
set_option maxHeartbeats 1400000
namespace BatchRestart
open scoped Fin.CommRing
abbrev Perm (m : ℕ) := Equiv.Perm (Fin m)
abbrev Tag (m L : ℕ) := Fin m → Fin L
abbrev Word (m : ℕ) := Fin m → Fin 2

variable {m L h : ℕ} [NeZero L]

def pos (π : Perm m) (g : Fin m) := (π.symm g).val

lemma earlier (π : Perm m) (g : Fin m) : pos π g < m := (π.symm g).isLt
lemma unique (π : Perm m) {x y : Fin m} (h : pos π x = pos π y) : x = y :=
  π.symm.injective (Fin.ext h)
@[simp] lemma pos_π (π : Perm m) (i : Fin m) : pos π (π i) = i.val := by simp [pos]

def run (π : Perm m) (s : Tag m L) (x : Fin m) : Finset (Fin m) :=
  univ.filter fun y => pos π y ≤ pos π x ∧
    ∀ z, pos π y < pos π z → pos π z ≤ pos π x → s z ≠ 0

lemma mem (π : Perm m) (s : Tag m L) (x y : Fin m) :
    y ∈ run π s x ↔ pos π y ≤ pos π x ∧
      ∀ z, pos π y < pos π z → pos π z ≤ pos π x → s z ≠ 0 := by
  simp [run]

lemma self (π : Perm m) (s : Tag m L) (x : Fin m) : x ∈ run π s x := by
  rw [mem]
  exact ⟨le_rfl,fun _ a b => False.elim (a.not_ge b)⟩

lemma bump (π : Perm m) (s : Tag m L) {x y : Fin m}
    (next : pos π y = pos π x + 1) (no : s y ≠ 0) :
    (run π s y).card = (run π s x).card + 1 := by
  have eq : run π s y = insert y (run π s x) := by
    ext a
    rw [mem,mem_insert,mem]
    constructor
    · rintro ⟨u,v⟩
      by_cases e : pos π a = pos π y
      · exact Or.inl (unique π e)
      exact Or.inr ⟨by omega,fun z l r => v z l (by omega)⟩
    rintro (rfl|⟨u,v⟩)
    · exact (mem π s a a).mp (self π s a)
    refine ⟨by omega,fun z l r => ?_⟩
    by_cases e : pos π z = pos π y
    · rwa [unique π e]
    exact v z l (by omega)
  rw [eq,card_insert_of_notMem]
  intro h
  have := ((mem π s x y).mp h).1
  omega

-- A prefix with no recent edits has the same final run in both orders.
def Clean (π : Perm m) (s : Tag m L) (D : Finset (Fin m)) (x : Fin m) : Prop :=
  ∀ d ∈ D, d ∉ run π s x

lemma stable {π σ : Perm m} {s : Tag m L} {D : Finset (Fin m)} {x : Fin m}
    (order : ∀ u ∉ D, ∀ v ∉ D, pos π u < pos π v ↔ pos σ u < pos σ v)
    (a : Clean π s D x) (b : Clean σ s D x) :
    run π s x ⊆ run σ s x := by
  intro y hy
  have hx : x ∉ D := fun h => a x h (self π s x)
  have out : y ∉ D := fun h => a y h hy
  obtain ⟨le,no⟩ := (mem π s x y).mp hy
  refine (mem σ s x y).mpr ⟨le_of_not_gt (fun w => le.not_gt ((order x hx y out).mpr w)),?_⟩
  intro z yz zx bad
  let A := univ.filter fun t => pos σ y < pos σ t ∧ pos σ t ≤ pos σ x ∧ s t = 0
  have nz : A.Nonempty := ⟨z,mem_filter.mpr ⟨mem_univ _,yz,zx,bad⟩⟩
  obtain ⟨w,hw,big⟩ := exists_max_image A (pos σ) nz
  obtain ⟨_,yw,wx,mk⟩ := mem_filter.mp hw
  have inside : w ∈ run σ s x := (mem σ s x w).mpr
    ⟨wx, fun t wt tx zero => wt.not_ge (big t (mem_filter.mpr
      ⟨mem_univ _,yw.trans wt,tx,zero⟩))⟩
  have wo : w ∉ D := fun h => b w h inside
  exact no w ((order y out w wo).mpr yw)
    (le_of_not_gt (fun h => wx.not_gt ((order x hx w wo).mp h))) mk

def raw (π : Perm m) (s : Tag m L) (x : Fin m) : Fin 2 :=
  ((run π s x).card : Fin 2)

def alloc (π : Perm m) (s : Tag m L) (v : Fin 2) (x : Fin m) : Fin 2 :=
  let j : Fin m := ⟨pos π x - pos π x % 2, lt_of_le_of_lt (Nat.sub_le _ _) (earlier π x)⟩
  raw π s (π j) + ((pos π x % 2 : ℕ) : Fin 2) + v

lemma split (π : Perm m) (s : Tag m L) (v : Fin 2) (i : ℕ) (h : 2*i+1 < m) :
    alloc π s v (π ⟨2*i,by omega⟩) ≠ alloc π s v (π ⟨2*i+1,h⟩) := by
  have e : (2*i+1)%2=1 := by omega
  have f : (2*i)%2=0 := by omega
  simp [alloc,e,f]

lemma unmarked (π : Perm m) (s : Tag m L) (v : Fin 2) (x : Fin m) (h : s x ≠ 0) :
    alloc π s v x = raw π s x + v := by
  let j : Fin m := ⟨pos π x - pos π x % 2,lt_of_le_of_lt (Nat.sub_le _ _) (earlier π x)⟩
  change raw π s (π j) + ((pos π x % 2 : ℕ) : Fin 2) + v = _
  have ej : pos π (π j) = pos π x - pos π x % 2 := pos_π π j
  by_cases e : pos π x % 2 = 0
  · have eq : π j = x := unique π (by omega)
    simp [eq,e]
  have a : pos π x % 2 = 1 := by omega
  have b := bump π s (x:=π j) (y:=x) (by omega) h
  simp [a,raw,b]

lemma unchanged {π σ : Perm m} {s : Tag m L} {D : Finset (Fin m)} {x : Fin m}
    (order : ∀ u ∉ D, ∀ v ∉ D, pos π u < pos π v ↔ pos σ u < pos σ v)
    (a : Clean π s D x) (b : Clean σ s D x) (v : Fin 2) (h : s x ≠ 0) :
    alloc π s v x = alloc σ s v x := by
  have eq : run π s x = run σ s x := Subset.antisymm (stable order a b)
    (stable (fun u hu w hw => (order u hu w hw).symm) b a)
  rw [unmarked π s v x h,unmarked σ s v x h,raw,raw,eq]

def gap (π : Perm m) (d : Fin m) (s : Tag m L) (x : Fin m) :=
  d ∈ run π s x ∧ d ≠ x

-- Turn the endpoint into the first marked good strictly following d.
def encode (p : Tag m L × Fin m) : Tag m L × Fin L :=
  (Function.update p.1 p.2 0,p.1 p.2)

lemma before {π : Perm m} {d : Fin m} {s : Tag m L} {x : Fin m} (h : gap π d s x) :
    pos π d < pos π x :=
  lt_of_le_of_ne ((mem π s x d).mp h.1).1 (fun e => h.2 (unique π e))

lemma first {π : Perm m} {d : Fin m} {s t : Tag m L} {x y : Fin m}
    (a : gap π d s x) (b : gap π d t y) (e : encode (s,x) = encode (t,y)) :
    pos π x ≤ pos π y := by
  by_contra! bad
  have ne : y ≠ x := fun h => bad.ne (congrArg (pos π) h)
  have z := congrArg (fun u => u.1 y) e
  simp [encode,Function.update_of_ne ne] at z
  exact ((mem π s x d).mp a.1).2 y (before b) bad.le z

lemma encode_inj {π : Perm m} {d : Fin m} {s t : Tag m L} {x y : Fin m}
    (a : gap π d s x) (b : gap π d t y) (e : encode (s,x) = encode (t,y)) :
    (s,x)=(t,y) := by
  have xy := unique π (le_antisymm (first a b e) (first b a e.symm))
  subst y
  have st := congrArg (fun u => Function.update u.1 x u.2) e
  simpa [encode,Function.update_idem] using st

noncomputable def avg {A : Type} [Fintype A] (f : A → ℝ) :=
  (∑ a, f a) / (Fintype.card A : ℝ)

open scoped Classical in
lemma gap_sum (π : Perm m) (d : Fin m) :
    (∑ s : Tag m L, ∑ x, if gap π d s x then (1:ℝ) else 0) ≤
    (Fintype.card (Tag m L) : ℝ) * ((L:ℝ)-1) := by
  let E := univ.filter fun p : Tag m L × Fin m => gap π d p.1 p.2
  have h : E.card ≤ (univ ×ˢ (univ.erase (0:Fin L)) : Finset (Tag m L × Fin L)).card := by
    apply card_le_card_of_injOn encode
    · rintro ⟨s,x⟩ hp
      have a : gap π d s x := (mem_filter.mp hp).2
      exact mem_product.mpr ⟨mem_univ _,mem_erase.mpr
        ⟨((mem π s x d).mp a.1).2 x (before a) le_rfl,mem_univ _⟩⟩
    · rintro ⟨s,x⟩ ha ⟨t,y⟩ hb e
      exact encode_inj (π:=π) (d:=d) (mem_filter.mp ha).2 (mem_filter.mp hb).2 e
  rw [card_product,card_erase_of_mem (mem_univ _),card_univ,card_univ,Fintype.card_fin] at h
  have h' : (E.card:ℝ) ≤ (Fintype.card (Tag m L):ℝ)*((L:ℝ)-1) := by
    have hh := Nat.cast_le (α:=ℝ) |>.mpr h
    rw [Nat.cast_mul,Nat.cast_sub (NeZero.one_le),Nat.cast_one] at hh
    exact hh
  simpa only [E,← sum_boole,Fintype.sum_prod_type] using h'

lemma reset_sum (x : Fin m) :
    (∑ s : Tag m L, if s x = 0 then (1:ℝ) else 0) ≤
    (Fintype.card (Tag m L):ℝ) / L := by
  let E := univ.filter fun s : Tag m L => s x = 0
  have h : (E ×ˢ (univ : Finset (Fin L))).card ≤ (univ : Finset (Tag m L)).card := by
    apply card_le_card_of_injOn (fun p => Function.update p.1 x p.2)
    · intro a _
      exact mem_univ _
    · rintro ⟨s,u⟩ a ⟨t,v⟩ b e
      have hs : s x = 0 := (mem_filter.mp (mem_product.mp a).1).2
      have ht : t x = 0 := (mem_filter.mp (mem_product.mp b).1).2
      have ev := congrFun e x
      simp only [Function.update_self] at ev
      have st : s=t := by
        funext y
        by_cases yx : y=x
        · simp [yx,hs,ht]
        simpa only [Function.update_of_ne yx] using congrFun e y
      exact Prod.ext st ev
  rw [card_product,card_univ,card_univ,Fintype.card_fin] at h
  rw [sum_boole,le_div_iff₀ (by exact_mod_cast NeZero.pos L : (0:ℝ)<L)]
  exact_mod_cast h

open scoped Classical in
lemma charge {π σ : Perm m} {D : Finset (Fin m)}
    (order : ∀ u ∉ D, ∀ v ∉ D, pos π u < pos π v ↔ pos σ u < pos σ v)
    (s : Tag m L) (v : Fin 2) :
    (allocation_dist (alloc π s v) (alloc σ s v) : ℝ) ≤
    (∑ x, if s x = 0 then (1:ℝ) else 0) + D.card +
    ∑ d ∈ D, ∑ x, ((if gap π d s x then (1:ℝ) else 0) +
      (if gap σ d s x then (1:ℝ) else 0)) := by
  have clean (ρ : Perm m) (x : Fin m) (hx : x ∉ D)
      (none : ∀ d ∈ D, ¬gap ρ d s x) : Clean ρ s D x := by
    intro d hd yes
    exact none d hd ⟨yes,fun e => hx (e ▸ hd)⟩
  have card : (D.card:ℝ) = ∑ x, if x ∈ D then (1:ℝ) else 0 := by simp
  rw [allocation_dist,hammingDist,←sum_boole,card,sum_comm (s:=D),←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro x _
  let f := fun d => (if gap π d s x then (1:ℝ) else 0) + (if gap σ d s x then (1:ℝ) else 0)
  have nn (d) (_ : d ∈ D) : 0 ≤ f d := by unfold f; split_ifs <;> norm_num
  have pos := sum_nonneg nn
  by_cases mk : s x = 0
  · split_ifs <;> linarith
  by_cases xd : x ∈ D
  · split_ifs <;> linarith
  by_cases no : ∀ d ∈ D, ¬ gap π d s x ∧ ¬ gap σ d s x
  · have e := unchanged order (clean π x xd fun d hd => (no d hd).1)
      (clean σ x xd fun d hd => (no d hd).2) v mk
    simpa [e,mk,xd,f] using pos
  push Not at no
  obtain ⟨d,hd,bad⟩ := no
  have one : 1 ≤ f d := by
    unfold f
    split_ifs <;> norm_num
    tauto
  have step := one.trans (single_le_sum nn hd)
  split_ifs <;> linarith

noncomputable def bound (m h L : ℕ) := (m:ℝ)/L + (2*(L:ℝ)-1)*h

lemma sum_cost {π σ : Perm m} (near : ordinal_ef1_batch_neighbors h π σ) (v : Fin 2) :
    (∑ s : Tag m L, (allocation_dist (alloc π s v) (alloc σ s v) : ℝ)) ≤
    (Fintype.card (Tag m L) : ℝ) * bound m h L := by
  classical
  obtain ⟨D,sz,order⟩ := near
  let n := (Fintype.card (Tag m L) : ℝ)
  have pn : 0 ≤ n := Nat.cast_nonneg _
  have hl : (1:ℝ) ≤ L := by exact_mod_cast NeZero.one_le (n:=L)
  have reset : (∑ s : Tag m L, ∑ x, if s x = 0 then (1:ℝ) else 0) ≤ (m:ℝ)*(n/L) := by
    rw [sum_comm]
    simpa [n] using sum_le_sum (s:=univ) (fun x (_ : x ∈ (univ : Finset (Fin m))) => reset_sum (L:=L) x)
  have holes : (∑ s : Tag m L, ∑ d ∈ D, ∑ x,
      ((if gap π d s x then (1:ℝ) else 0) + (if gap σ d s x then (1:ℝ) else 0))) ≤
      (D.card:ℝ)*(n*(L-1) + n*(L-1)) := by
    rw [sum_comm]
    simp only [sum_add_distrib]
    have a := sum_le_sum (s:=D) (fun d _ => add_le_add
      (gap_sum (L:=L) π d) (gap_sum (L:=L) σ d))
    simpa only [sum_const,nsmul_eq_mul,sum_add_distrib,n] using a
  apply le_trans (sum_le_sum (s:=univ) (fun s _ => charge (π:=π) (σ:=σ) (D:=D) order s v))
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
  apply le_trans (add_le_add (add_le_add reset (le_refl _)) holes)
  change (m:ℝ)*(n/L) + n*D.card + D.card*(n*(L-1) + n*(L-1)) ≤ n * bound m h L
  have hc : (D.card : ℝ) ≤ h := by exact_mod_cast sz
  unfold bound
  have r := mul_le_mul_of_nonneg_left hc (mul_nonneg pn (show (0:ℝ) ≤ 2*L-1 by linarith))
  simp only [div_eq_mul_inv]
  linarith only [r]

abbrev Seed (m L : ℕ) := Tag m L × Fin 2

def draw (π : Perm m) (p : Seed m L) := alloc π p.1 p.2

noncomputable def law (L : ℕ) [NeZero L] (π : Perm m) (a : Word m) :=
  avg fun p : Seed m L => if draw π p = a then 1 else 0

noncomputable def joint (L : ℕ) [NeZero L] (π σ : Perm m) (a b : Word m) :=
  avg fun p : Seed m L => if draw π p = a ∧ draw σ p = b then 1 else 0

lemma card_pos : (0:ℝ) < Fintype.card (Seed m L) := by
  exact_mod_cast Fintype.card_pos

lemma law_sum (π : Perm m) : ∑ a, law L π a = 1 := by
  unfold law avg
  rw [←sum_div,sum_comm]
  simp only [sum_ite_eq,mem_univ,if_true,sum_const,card_univ,nsmul_eq_mul,mul_one]
  exact div_self card_pos.ne'

lemma fair (π : Perm m) (g : Fin m) (i : Fin 2) :
    (∑ a, if a g = i then law L π a else 0) = 1 / (2:ℝ) := by
  have t (s : Tag m L) : (∑ v : Fin 2, if draw π (s,v) g = i then (1:ℝ) else 0) = 1 := by
    let j : Fin m := ⟨pos π g - pos π g % 2,lt_of_le_of_lt (Nat.sub_le _ _) (earlier π g)⟩
    let r := raw π s (π j) + ((pos π g % 2 : ℕ) : Fin 2)
    change (∑ v : Fin 2, if r + v = i then (1:ℝ) else 0) = 1
    have iff (v) : r + v = i ↔ i - r = v := by exact (sub_eq_iff_eq_add'.trans eq_comm).symm
    simp [iff]
  rw [←sum_filter]
  unfold law avg
  rw [←sum_div,sum_comm]
  simp only [sum_ite_eq,mem_filter,mem_univ,true_and,Fintype.sum_prod_type,t,
    sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  have h' : (0:ℝ) < Fintype.card (Tag m L) := by exact_mod_cast Fintype.card_pos
  field_simp

lemma valid (π : Perm m) : ordinal_ef1_pair_lottery π (law L π) := by
  refine ⟨⟨?_,law_sum _⟩,fair π,?_⟩
  · intro a
    unfold law avg
    positivity
  · intro a pa i hi
    by_contra e
    have off (p : Seed m L) : draw π p ≠ a := by
      rintro rfl
      exact split π p.1 p.2 i hi e
    simp [law,avg,off] at pa

lemma one_row (π σ : Perm m) (a : Word m) :
    ∑ b, joint L π σ a b = law L π a := by
  unfold joint avg law
  rw [←sum_div,sum_comm]
  congr 1
  apply sum_congr rfl
  intro p _
  by_cases e : draw π p = a <;> simp [e]

lemma one_col (π σ : Perm m) (b : Word m) :
    ∑ a, joint L π σ a b = law L σ b := by
  unfold joint avg law
  rw [←sum_div,sum_comm]
  congr 1
  apply sum_congr rfl
  intro p _
  by_cases e : draw σ p = b <;> simp [e]

lemma cost_equation (π σ : Perm m) (f : Word m → Word m → ℝ) :
    (∑ a, ∑ b, joint L π σ a b * f a b) =
    avg fun p : Seed m L => f (draw π p) (draw σ p) := by
  unfold joint avg
  simp only [div_mul_eq_mul_div,←sum_div,sum_mul]
  congr 1
  have pick (a : Word m) (p : Seed m L) :
      (∑ b, (if draw π p = a ∧ draw σ p = b then (1:ℝ) else 0)*f a b) =
      if draw π p = a then f a (draw σ p) else 0 := by
    by_cases e : draw π p = a <;> simp [e,ite_mul]
  simp_rw [sum_comm (s:=univ (α:=Word m)) (t:=univ (α:=Seed m L)),pick]
  simp

lemma feasible (h m L : ℕ) [NeZero L] : ordinal_ef1_batch_rule h (bound m h L) (law (m:=m) L) := by
  refine ⟨valid,fun π σ near => ⟨joint L π σ,?_,one_row π σ,one_col π σ,?_⟩⟩
  · intro a b
    unfold joint avg
    positivity
  · rw [cost_equation (L:=L) π σ (fun a b => (allocation_dist a b:ℝ))]
    unfold avg
    rw [div_le_iff₀ card_pos,Fintype.sum_prod_type,sum_comm]
    apply le_trans (sum_le_sum (s:=univ) (fun v _ => sum_cost (L:=L) near v))
    simp [Fintype.card_prod,Seed]
    linarith

lemma upper (h m L : ℕ) [NeZero L] :
    ordinal_ef1_batch_recourse h m ≤ bound m h L := by
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro r ⟨μ,hμ⟩
    exact PairRecourse.zero_le hμ
  exact ⟨_, feasible h m L⟩
end BatchRestart

theorem ordinal_ef1_batch_restart_bound (h m : ℕ) (hh : 0 < h) :
    (∀ L : ℕ, 0 < L →
      ordinal_ef1_batch_recourse h m ≤ (m:ℝ)/L + (2*(L:ℝ)-1)*h) ∧
    ordinal_ef1_batch_recourse h m ≤ 2*Real.sqrt (2*(h:ℝ)*m) + h := by
  constructor
  · intro L pos
    have : NeZero L := ⟨pos.ne'⟩
    exact BatchRestart.upper h m L
  by_cases mz : m = 0
  · subst m
    have q := BatchRestart.upper h 0 1
    norm_num [BatchRestart.bound] at q ⊢
    exact q
  let x := Real.sqrt (2*(h:ℝ)*m)
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  have mp : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero mz
  have xp : 0 < x := by unfold x; positivity
  let L := ⌈x/(2*h)⌉₊
  have lo : x/(2*h) ≤ (L:ℝ) := Nat.le_ceil _
  have hi : (L:ℝ) < x/(2*h)+1 := Nat.ceil_lt_add_one (by positivity)
  have lp : (0:ℝ) < L := lt_of_lt_of_le (by positivity) lo
  have : NeZero L := ⟨(show 0 < L by exact_mod_cast lp).ne'⟩
  refine (BatchRestart.upper h m L).trans ?_
  have low := (div_le_iff₀ (by positivity : (0:ℝ)<2*h)).mp lo
  have high := (lt_div_iff₀ (by positivity : (0:ℝ)<2*h)).mp
    (show (L:ℝ)-1 < x/(2*h) by linarith)
  have sq : x^2 = 2*(h:ℝ)*m := Real.sq_sqrt (by positivity)
  have first : (m:ℝ)/L ≤ x := by
    rw [div_le_iff₀ lp]
    apply le_of_mul_le_mul_left _ hp
    nlinarith [mul_le_mul_of_nonneg_left low xp.le]
  change (m:ℝ)/L + (2*(L:ℝ)-1)*h ≤ 2*x + h
  linarith
