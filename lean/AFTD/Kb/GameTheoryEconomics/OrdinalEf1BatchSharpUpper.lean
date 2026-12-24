import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchRecourseBounds
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchRecourse
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchRule
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchNeighbors
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1PairLottery
import AFTD.Kb.GameTheoryEconomics.AllocationDist
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.IsEqualMarginalLottery
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ordinal_ef1_batch_sharp_upper

Topic: fair_division   Node: 15eeeec0b965

Provenance: original. Related work: OP-4259, IN-2688. The repair question in arXiv:2612.18859, Section 2 and Theorem 3, concerns realized allocations. Here the replacement lottery has a fixed distribution. The previous ordinal_ef1_batch_restart_bound gave a larger upper constant. This construction develops the grid idea in sprint 1.

For every natural number h at least one and every real number a strictly greater than the square root of (h minus one half), for all sufficiently large natural numbers k, the ordinal EF1 batch recourse with edit budget h on 2k goods divided by the square root of 2k is at most a.
-/

open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000
namespace OrdinalEF1EvenGrid
noncomputable section
open scoped Classical Fin.CommRing
variable {m h n : ℕ} {R : ℝ}
abbrev Word (m : ℕ) := Fin m → Fin 2
abbrev Rank (m : ℕ) := Equiv.Perm (Fin m)
variable {A B : Type} [Fintype A] [Fintype B]

def mean (f : A → ℝ) := (∑ a, f a)/(Fintype.card A : ℝ)

lemma mu_le {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun a _ => h a)) (by positivity)

lemma mu_add (f g : A → ℝ) : mean (fun a => f a+g a) = mean f + mean g := by
  simp [mean,sum_add_distrib,add_div]

lemma mu_mul (c : ℝ) (f : A → ℝ) : mean (fun a => c*f a) = c * mean f := by
  simp only [mean,← mul_sum,mul_div_assoc]

lemma mu_sum {I : Type} (s : Finset I) (f : A → I → ℝ) :
    mean (fun a => ∑ i ∈ s, f a i) = ∑ i ∈ s, mean (fun a => f a i) := by
  unfold mean
  rw [← sum_div,sum_comm]

lemma mu_prod (f : A × B → ℝ) :
    mean f = mean (fun a => mean fun b => f (a,b)) := by
  simp only [mean,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,←sum_div]
  ring

lemma mu_const [Nonempty A] (x : ℝ) : mean (fun _ : A => x) = x := by
  have pos : 0 < (Fintype.card A:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [mean,sum_const,card_univ,nsmul_eq_mul]
  field_simp

lemma mu_rev (f : A → ℝ) (g : A → A) (inj : Function.Injective g) :
    mean (fun x => f (g x)) = mean f := by
  let e := Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj)
  exact congrArg (· / (Fintype.card A:ℝ)) (Equiv.sum_comp e f)

def pm (f : A → Word m) (a : Word m) := mean fun s => if f s = a then 1 else 0
def couple (f g : A → Word m) (a b : Word m) :=
  mean fun s => if f s = a ∧ g s = b then 1 else 0

lemma valid [Nonempty A] (π : Rank m) (f : A → Word m)
    (split : ∀ s (i : ℕ) (hi : 2*i+1 < m), f s (π ⟨2*i,by omega⟩) ≠ f s (π ⟨2*i+1,hi⟩))
    (fair : ∀ x i, mean (fun s => if f s x = i then 1 else 0) = 1/2) :
    ordinal_ef1_pair_lottery π (pm f) := by
  refine ⟨⟨fun a => ?_,?_⟩,?_,?_⟩
  · unfold pm mean; positivity
  · unfold pm
    rw [← mu_sum]
    simp [mu_const]
  · intro x i
    rw [← sum_filter]
    unfold pm
    rw [← mu_sum]
    simpa using fair x i
  intro a h i hi
  by_contra e
  have off (s : A) : f s ≠ a := by
    rintro rfl
    exact split s i hi e
  simp [pm,off,mu_const] at h

lemma row (f g : A → Word m) (a : Word m) :
    ∑ b, couple f g a b = pm f a := by
  unfold couple pm
  rw [← mu_sum]
  congr 1
  funext s
  by_cases e : f s = a <;> simp [e]

lemma col (f g : A → Word m) (b : Word m) :
    ∑ a, couple f g a b = pm g b := by
  unfold couple pm
  rw [← mu_sum]
  congr 1
  funext s
  by_cases e : g s = b <;> simp [e]

lemma coupled_cost (f g : A → Word m) (d : Word m → Word m → ℝ) :
    (∑ a, ∑ b, couple f g a b * d a b) = mean fun s => d (f s) (g s) := by
  have e (a b) : couple f g a b * d a b =
      mean (fun s => d a b * (if f s = a ∧ g s = b then 1 else 0)) := by
    rw [mu_mul,mul_comm]
    rfl
  simp_rw [e,←mu_sum]
  congr 1
  funext s
  simp [mul_ite,ite_and]

lemma lawBound [Nonempty A] (draw : Rank m → A → Word m)
    (lot : ∀ π, ordinal_ef1_pair_lottery π (pm (draw π)))
    (shift : ∀ π σ, ordinal_ef1_batch_neighbors h π σ →
      ∃ f g : A → Word m, pm f = pm (draw π) ∧ pm g = pm (draw σ) ∧
        mean (fun s => (allocation_dist (f s) (g s):ℝ)) ≤ R) :
    ordinal_ef1_batch_recourse h m ≤ R := by
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro r ⟨μ,hμ⟩
    exact PairRecourse.zero_le hμ
  refine ⟨fun π => pm (draw π),lot,?_⟩
  intro π σ near
  obtain ⟨f,g,u,v,b⟩ := shift π σ near
  refine ⟨couple f g,?_,?_,?_,?_⟩
  · intro a b
    unfold couple mean; positivity
  · intro a
    rw [row,u]
  · intro x
    rw [col,v]
  rw [coupled_cost f g (fun a b => (allocation_dist a b:ℝ))]
  exact b

lemma mu_swap (f : A → B → ℝ) : mean (fun a => mean (fun b => f a b)) =
    mean (fun b => mean (fun a => f a b)) := by
  unfold mean
  rw [←sum_div,←sum_div,sum_comm]
  ring

lemma roll [Nonempty A] [NeZero n] (pick : A → Fin n)
    (rot : ∀ k : Fin n, ∃ g : A → A, Function.Injective g ∧ ∀ a, pick (g a) = pick a + k)
    (f : Fin n → ℝ) : mean (fun a => f (pick a)) = mean f := by
  have inv (k : Fin n) : mean (fun a => f (pick a + k)) = mean (fun a => f (pick a)) := by
    obtain ⟨g,i,h⟩ := rot k
    simpa only [h] using mu_rev (fun a => f (pick a)) g i
  have loc (a) : mean (fun k => f (pick a + k)) = mean f :=
    mu_rev f (pick a + ·) (add_right_injective _)
  have sw := mu_swap (fun a k => f (pick a + k))
  simpa only [loc,inv,mu_const] using sw.symm

abbrev Offset {n : ℕ} (b : Fin n → ℕ) := ∀ i, Fin (b i)
abbrev Paint (n l : ℕ) := Fin n × Fin l → Fin 2
abbrev Seed {n : ℕ} (b : Fin n → ℕ) (l : ℕ) := Offset b × Paint n l

variable {l : ℕ} {b : Fin n → ℕ} [∀ i, NeZero (b i)]

lemma coord (i : Fin n) (f : Fin (b i) → ℝ) :
    mean (fun o : Offset b => f (o i)) = mean f := by
  apply roll (fun o : Offset b => o i) _ f
  intro k
  let a : Offset b := Function.update (fun j => (0:Fin (b j))) i k
  refine ⟨(· + a),add_left_injective _,?_⟩
  intro o
  simp [a]

lemma balanced (p : Fin n × Fin l) (v t : Fin 2) :
    mean (fun a : Paint n l => if a p + v = t then 1 else 0) = 1/2 := by
  let f := fun x : Fin 2 => if x + v = t then (1:ℝ) else 0
  have u : mean (fun a : Paint n l => f (a p)) = mean f := by
    refine roll (fun a : Paint n l => a p) ?_ f
    intro k
    exact ⟨(· + fun _ => k),add_left_injective _,fun _ => rfl⟩
  refine u.trans ?_
  have e (x) : x + v = t ↔ t-v = x := sub_eq_iff_eq_add.trans eq_comm |>.symm
  simp [mean,f,e]

lemma diff (p q : Fin n × Fin l) (v w : Fin 2) (pq : p ≠ q) :
    mean (fun a : Paint n l => if a p + v ≠ a q + w then 1 else 0) = 1/2 := by
  let f := fun a : Paint n l => if a p + v ≠ a q + w then (1:ℝ) else 0
  let k : Paint n l := fun x => if x = p then 1 else 0
  have e (a) : f a + f (a+k) = 1 := by
    simp only [f,Pi.add_apply,k,if_true,if_neg pq.symm,add_zero]
    have t : ∀ x y : Fin 2, (if x ≠ y then (1:ℝ) else 0) + (if x+1 ≠ y then 1 else 0) = 1 := by
      intro x y
      fin_cases x <;> fin_cases y <;> norm_num <;> decide
    rw [add_right_comm (a p) 1 v]
    exact t _ _
  have v := mu_add f (fun a => f (a+k))
  rw [mu_rev f (·+k) (add_left_injective _)] at v
  simp_rw [e,mu_const] at v
  change mean f = _
  linarith

def grid (β x o : ℕ) := (x/2 + o)/β

def key [NeZero l] (b : Fin n → ℕ) (o : Offset b) (d : Fin n → ℕ)
    (i : Fin n) (x : ℕ) : Fin n × Fin l :=
  (i,(grid (b i) x ((o i).val+d i) : Fin l))

def sample [NeZero l] (b : Fin n → ℕ) (bin : ℕ → Fin n)
    (d : Fin n → ℕ) (φ : Offset b → Fin n × Fin l → Fin 2)
    (π : Rank m) (s : Seed b l) (g : Fin m) : Fin 2 :=
  let x := (π.symm g).val
  let p := key (l:=l) b s.1 d (bin x) x
  s.2 p + (φ s.1 p + (x : Fin 2))

def draw [NeZero l] (b : Fin n → ℕ) (bin : ℕ → Fin n) (π : Rank m) (s : Seed b l) : Word m :=
  sample b bin (fun _ => 0) (fun _ _ => 0) π s

lemma draw_valid [NeZero l] (bin : ℕ → Fin n)
    (pairs : ∀ i, 2*i+1 < m → bin (2*i) = bin (2*i+1)) (π : Rank m) :
    ordinal_ef1_pair_lottery π (pm (draw (l:=l) b bin π)) := by
  apply valid
  · intro s i hi
    have g : (2*i+1)/2=2*i/2 := by omega
    simp only [draw,sample,Equiv.symm_apply_apply,zero_add]
    have same : key (l:=l) b s.1 (fun _ => 0) (bin (2*i)) (2*i) =
        key b s.1 (fun _ => 0) (bin (2*i+1)) (2*i+1) := by
      rw [pairs i hi]
      simp only [key,grid,g]
    rw [same]
    intro q
    have e := add_left_cancel q
    rw [Nat.cast_add,Nat.cast_one] at e
    exact one_ne_zero (α:=Fin 2) (add_left_cancel ((e.symm.trans (add_zero _).symm)))
  intro x i
  rw [mu_prod]
  unfold draw sample
  simp only [balanced,mu_const]

variable [NeZero l]

lemma shift_law (π : Rank m) (bin : ℕ → Fin n)
    (d : Fin n → ℕ) (φ : Offset b → Fin n × Fin l → Fin 2) :
    pm (sample b bin d φ π) = pm (draw (l:=l) b bin π) := by
  let add : Offset b := fun i => d i
  let carry (o : Offset b) (i : Fin n) := ((o i).val+d i)/(b i)
  let ψ (o : Offset b) (p : Fin n × Fin l) : Fin n × Fin l :=
    (p.1,p.2+(carry o p.1 : Fin l))
  let g (s : Seed b l) : Seed b l :=
    (s.1+add,fun p => s.2 (ψ s.1 p) + φ s.1 (ψ s.1 p))
  have inj : Function.Injective g := by
    rintro ⟨o,a⟩ ⟨o',a'⟩ h
    have oo : o = o' := add_right_cancel (show o+add = o'+add from congrArg Prod.fst h)
    subst o'
    suffices a=a' by rw [this]
    funext p
    let q : Fin n × Fin l := (p.1,p.2-(carry o p.1 : Fin l))
    have pq : ψ o q = p := by simp [q,ψ]
    have e : a (ψ o q)+φ o (ψ o q) = a' (ψ o q)+φ o (ψ o q) :=
      congrFun (congrArg Prod.snd h) q
    rw [pq] at e
    exact add_right_cancel e
  have keyeq (o : Offset b) (i) (x) :
      ψ o (key b (o+add) (fun _ => 0) i x) = key b o d i x := by
    have v : ((o+add) i).val = ((o i).val+d i) % b i := by
      change ((o i).val + ((d i : ℕ) : Fin (b i)).val) % b i = _
      rw [Fin.val_natCast,Nat.add_mod_mod]
    have q : grid (b i) x ((o i).val+d i) =
        grid (b i) x ((o+add) i).val + carry o i := by
      let a := (o i).val+d i
      have e := Nat.mod_add_div a (b i)
      have pos : 0 < b i := NeZero.pos _
      rw [grid,grid,v]
      change (x/2 + a) / b i = (x/2+a%b i)/b i+a/b i
      rw [show x/2+a = x/2+a%b i+b i*(a/b i) by omega,Nat.add_mul_div_left _ _ pos]
    simp only [key,ψ,add_zero,q,Nat.cast_add]
  have eq (s : Seed b l) : draw b bin π (g s) = sample b bin d φ π s := by
    funext x
    simp only [g,draw,sample,keyeq,zero_add,add_assoc]
  funext a
  unfold pm
  simpa only [eq] using mu_rev (fun s => if draw b bin π s = a then (1:ℝ) else 0) g inj

def pen (x y : Fin 2) : ℝ := if x ≠ y then 1 else 0

omit [NeZero l] in
lemma paint_eq (p q : Fin n × Fin l) (v w : Fin 2) (pq : p = q) :
    mean (fun a : Paint n l => pen (a p + v) (a q + w)) = pen v w := by
  subst q
  simp [pen,mu_const]

omit [NeZero l] in
lemma paint_cost (p q : Fin n × Fin l) (v w : Fin 2) :
    mean (fun a : Paint n l => pen (a p + v) (a q + w)) ≤
      (if p≠q then (1:ℝ)/2 else 0) + pen v w := by
  by_cases c : p=q
  · rw [paint_eq _ _ _ _ c,if_neg (not_not.mpr c),zero_add]
  rw [if_pos c]
  unfold pen
  rw [diff _ _ _ _ c]
  split <;> norm_num

lemma grid_ne {a v β t : ℕ} (pos : 0 < β) (av : a ≤ v) (tv : v ≤ a+t) :
    (univ.filter fun o : Fin β => (a+o.val)/β ≠ (v+o.val)/β).card ≤ t := by
  let : NeZero β := ⟨pos.ne'⟩
  let f (o : Fin β) := (a+o.val)%β
  have inj : Function.Injective f := by
    intro x y e
    have w (o : Fin β) : ((a : Fin β)+o).val = f o := by
      change (a%β+o.val)%β = _
      rw [Nat.mod_add_mod]
    exact add_left_cancel (show (a : Fin β)+x = (a : Fin β)+y from
      Fin.ext ((w x).trans (e.trans (w y).symm)))
  apply le_trans (b:=(Ico (β-t) β).card)
  · apply card_le_card_of_injOn f _ inj.injOn
    intro o m
    have neq := (mem_filter.mp m).2
    apply mem_Ico.mpr
    refine ⟨?_,Nat.mod_lt _ pos⟩
    dsimp [f]
    by_contra! lt
    have e := Nat.mod_add_div (a+o.val) β
    have lo := Nat.div_le_div_right (c:=β) (Nat.add_le_add_right av o.val)
    have hi : (v+o.val)/β < (a+o.val)/β + 1 := by
      rw [Nat.div_lt_iff_lt_mul pos,Nat.succ_mul,mul_comm ((a+o.val)/β)]
      omega
    omega
  rw [Nat.card_Ico]
  omega

def tax (J K : ℕ) : ℝ := if J ≠ K then 1/2 else 0

lemma grid_mean {a v β t : ℕ} (pos : 0 < β) (av : a ≤ v+t) (tv : v ≤ a+t) :
    mean (fun o : Fin β => tax ((a+o.val)/β) ((v+o.val)/β)) ≤ t/(2*(β:ℝ)) := by
  have c : (univ.filter fun o : Fin β => (a+o.val)/β ≠ (v+o.val)/β).card ≤ t := by
    rcases le_total a v with l|r
    · exact grid_ne pos l tv
    simpa only [ne_comm] using grid_ne pos r av
  have bp : 0 < (β:ℝ) := by exact_mod_cast pos
  unfold mean tax
  rw [←sum_filter,sum_const,nsmul_eq_mul,Fintype.card_fin]
  field_simp
  linarith [show ((univ.filter fun o : Fin β => (a+o.val)/β ≠ (v+o.val)/β).card:ℝ) ≤ t by exact_mod_cast c]

def miss (B : ℕ) (r : ℕ) := min r (B-r)

lemma mean_miss {β : ℕ} [NeZero β] (even : β%2=0) (q : ℕ) :
    mean (fun o : Fin β => (2:ℝ)*miss β ((q+o.val)%β)) = (β:ℝ)/2 := by
  let f := fun i : Fin β => (2:ℝ)*miss β i.val
  have change : mean (fun o : Fin β => (2:ℝ)*miss β ((q+o.val)%β)) = mean f := by
    simpa only [f,Fin.val_add,Fin.val_natCast,Nat.mod_add_mod] using
      mu_rev f ((q:Fin β)+·) (add_right_injective _)
  rw [change]
  have p := NeZero.pos β
  let k : Fin β := ⟨β/2,by omega⟩
  have two (i : Fin β) : f i + f (i+k) = β := by
    have v : (i+k).val = (i.val+β/2)%β := rfl
    have z : miss β i.val + miss β (i+k).val = β/2 := by
      rw [v]
      unfold miss
      by_cases e : i.val+β/2 < β
      · rw [Nat.mod_eq_of_lt e]
        omega
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    have zz : 2*miss β i.val + 2*miss β (i+k).val = β := by omega
    unfold f
    exact_mod_cast zz
  have v := mu_add f (fun i => f (i+k))
  rw [mu_rev f (·+k) (add_left_injective _)] at v
  simp_rw [two,mu_const] at v
  linarith

def sign (P : Prop) [Decidable P] : Fin 2 := if P then 1 else 0

def code (β o e j : ℕ) := sign (((e+1)/2+o+β/2)/β ≤ j)

def err (β o e x : ℕ) := pen (code β o e (grid β x o)) (sign (e < x))

lemma round_len (β a : ℕ) (pos : 0 < β) (even : β%2=0) :
    let z := ((a+β/2)/β)*β
    max a z - min a z = miss β (a%β) := by
  have g := Nat.mod_add_div a β
  have small := Nat.mod_lt a pos
  have e : (a+β/2)/β = (a%β+β/2)/β+a/β := by
    rw [show a+β/2=a%β+β/2+β*(a/β) by omega,Nat.add_mul_div_left _ _ pos]
  dsimp only
  rw [e,add_mul,Nat.mul_comm (a/β)]
  unfold miss
  by_cases h : a%β+β/2 < β
  · rw [Nat.div_eq_of_lt h,zero_mul]
    omega
  rw [Nat.div_eq_of_lt_le (k:=1) (by simpa using le_of_not_gt h)
    (by rw [show 1+1=2 by rfl];omega),one_mul]
  omega

lemma dirty_event {β : ℕ} [NeZero β] (even : β%2=0) (e : ℕ)
    (L : Finset (Fin m)) (rank : Fin m → ℕ) (inj : Function.Injective rank)
    (out : ∀ g ∈ L, rank g ≠ e) :
    (∑ g ∈ L, mean fun o : Fin β => err β o.val e (rank g)) ≤ (β:ℝ)/2 := by
  have pos := NeZero.pos β
  rw [← mu_sum,← mean_miss even ((e+1)/2)]
  apply mu_le
  intro o
  let a := (e+1)/2+o.val
  let z := ((a+β/2)/β)*β
  let c := 2*min a z
  let d := 2*max a z
  have eq : (Ico c d).card = 2*miss β (a%β) := by
    rw [Nat.card_Ico,←round_len β a pos even]
    dsimp only [c,d,z]
    omega
  let P := fun g => code β o.val e (grid β (rank g) o.val) ≠ sign (e < rank g)
  have bound : (L.filter P).card ≤ (Ico c d).card := by
    refine card_le_card_of_injOn (fun g => rank g + 2*o.val) ?_
      (fun _ _ _ _ u => inj (Nat.add_right_cancel u))
    intro g mg
    obtain ⟨gl,ne⟩ := mem_filter.mp mg
    have val := out g gl
    change sign ((a+β/2)/β ≤ (rank g/2+o.val)/β) ≠ sign (e < rank g) at ne
    have equiv : ((a+β/2)/β ≤ (rank g/2+o.val)/β) ↔ z ≤ rank g/2+o.val :=
      Nat.le_div_iff_mul_le pos
    rw [show sign ((a+β/2)/β ≤ (rank g/2+o.val)/β) =
          sign (z ≤ rank g/2+o.val) by simp [sign,equiv]] at ne
    have av : a = (e+1)/2+o.val := rfl
    apply mem_Ico.mpr
    dsimp only [c,d]
    unfold sign at ne
    split_ifs at ne <;> first | contradiction | omega
  change (∑ g ∈ L, if P g then (1:ℝ) else 0) ≤ 2*↑(miss β (a%β))
  rw [sum_boole]
  rw [eq] at bound
  exact_mod_cast bound


variable {c : ℕ}

structure Layout (b : Fin n → ℕ) (c m : ℕ) where
  bin : ℕ → Fin n
  start : Fin n → ℕ
  pair : ∀ i, 2*i+1 < m → bin (2*i) = bin (2*i+1)
  sorted : ∀ x < m, ∀ y < m, x < y → bin x ≤ bin y
  exactBin : ∀ x < m, ∀ i, bin x = i ↔ start i ≤ x ∧ x < start i + 4*c*b i

omit [∀ i, NeZero (b i)] in
lemma arrange [NeZero n] (room : m ≤ ∑ i, 4*c*b i) : Nonempty (Layout b c m) := by
  let v := fun j => if h : j<n then 4*c*b ⟨j,h⟩ else 0
  let F := fun i => ∑ j ∈ range i, v j
  have mn : Monotone F := fun _ _ e => sum_le_sum_of_subset_of_nonneg (range_mono e)
    (fun _ _ _ => Nat.zero_le _)
  have last : m ≤ F n := by
    dsimp [F]
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [v] using room
  have step (i : Fin n) : F (i.val+1) = F i.val + 4*c*b i := by
    simp [F,sum_range_succ,v,i.isLt]
  have even (j) : F j % 2 = 0 := by
    induction j with
    | zero => simp [F]
    | succ j ih =>
      change (∑ i ∈ range (j+1), v i)%2 = 0
      rw [sum_range_succ,Nat.add_mod]
      change (F j % 2 + v j % 2)%2 = 0
      rw [ih]
      unfold v
      split <;> simp [Nat.mul_mod]
  have ex (x) (hx : x < m) : ∃ j, x < F j := ⟨n,hx.trans_le last⟩
  have point (x : ℕ) : ∃ i : Fin n, x < m → F i.val ≤ x ∧ x < F (i.val+1) := by
    by_cases e : x < m
    · let j := Nat.find (ex x e)
      have u : x < F j := Nat.find_spec (ex x e)
      have low : 0 < j := Nat.pos_of_ne_zero (by intro w; rw [w] at u; simp [F] at u)
      have top : j ≤ n := Nat.find_min' (ex x e) (e.trans_le last)
      refine ⟨⟨j-1,by omega⟩,fun _ => ?_⟩
      have no : ¬ x < F (j-1) := Nat.find_min (ex x e) (by change j-1 < j;omega)
      simpa only [Nat.sub_add_cancel low] using And.intro (le_of_not_gt no) u
    exact ⟨0,fun k => (e k).elim⟩
  choose f hf using point
  have key (x) (hx : x < m) (i : Fin n) :
      f x = i ↔ F i.val ≤ x ∧ x < F i.val + 4*c*b i := by
    rw [← step]
    constructor
    · rintro rfl
      exact hf x hx
    rintro ⟨l,r⟩
    have t := hf x hx
    rcases lt_trichotomy (f x) i with g|g|g
    · have z := mn (show (f x).val+1 ≤ i.val from g)
      omega
    · exact g
    have z := mn (show i.val+1 ≤ (f x).val from g)
    omega
  refine ⟨⟨f,fun i => F i.val,?_,?_,key⟩⟩
  · intro i hi
    have a := hf (2*i+1) hi
    apply (key _ (by omega) _).mpr
    rw [←step]
    have e := even (f (2*i+1)).val
    omega
  intro x hx y hy xy
  by_contra! g
  have z := mn (show (f y).val+1 ≤ (f x).val from g)
  have a := hf x hx
  have d := hf y hy
  omega

def pos (π : Rank m) (g : Fin m) := (π.symm g).val
lemma small (π : Rank m) (g : Fin m) : pos π g < m := (π.symm g).isLt
lemma unique (π : Rank m) : Function.Injective (pos π) :=
  fun _ _ h => π.symm.injective (Fin.ext h)
def before (π : Rank m) (D : Finset (Fin m)) (g : Fin m) :=
  (D.filter fun d => pos π d < pos π g).card

lemma decomposition (π : Rank m) (D : Finset (Fin m)) (g : Fin m) :
    pos π g = ((univ \ D).filter fun d => pos π d < pos π g).card + before π D g := by
  let F := fun d => pos π d < pos π g
  have cut : ((univ \ D).filter F) ∪ (D.filter F) = univ.filter F := by
    rw [←filter_union]
    ext x
    simp
  have dis : Disjoint ((univ \ D).filter F) (D.filter F) := by
    rw [disjoint_left];simp;tauto
  have total : (univ.filter F).card = pos π g := by
    have e : (univ.filter F).image (pos π) = range (pos π g) := by
      ext x
      simp only [mem_image,mem_filter,mem_univ,true_and,F,mem_range]
      constructor
      · rintro ⟨d,a,rfl⟩;exact a
      intro lt
      have xm := lt.trans (small π g)
      exact ⟨π ⟨x,xm⟩,by simpa [pos] using lt,by simp [pos]⟩
    rw [← card_image_of_injective _ (unique π),e,card_range]
  rw [←cut,card_union_of_disjoint dis] at total
  exact total.symm

def Agrees (π σ : Rank m) (D : Finset (Fin m)) :=
  ∀ x ∉ D, ∀ y ∉ D, pos π x < pos π y ↔ pos σ x < pos σ y

lemma displacement {π σ : Rank m} {D : Finset (Fin m)} (ord : Agrees π σ D)
    (g) (g0 : g ∉ D) : pos π g + before σ D g = pos σ g + before π D g := by
  have e : ((univ \ D).filter fun d => pos π d < pos π g) =
      ((univ \ D).filter fun d => pos σ d < pos σ g) :=
    filter_congr fun d y => ord _ (mem_sdiff.mp y).2 _ g0
  have a := decomposition π D g
  have a' := decomposition σ D g
  rw [e] at a
  omega

variable {π σ : Rank m} {D : Finset (Fin m)}

lemma close (ord : Agrees π σ D) (sz : D.card ≤ h) (g) (g0 : g ∉ D) :
    pos π g ≤ pos σ g + h ∧ pos σ g ≤ pos π g + h := by
  have eq := displacement ord g g0
  have a : before π D g ≤ h := (card_filter_le _ _).trans sz
  have v : before σ D g ≤ h := (card_filter_le _ _).trans sz
  omega

def home (P : Layout b c m) (π : Rank m) (g : Fin m) := P.bin (pos π g)
def ev (P : Layout b c m) (π : Rank m) (D : Finset (Fin m)) (i : Fin n) :=
  D.filter fun d => home P π d = i
def prev (P : Layout b c m) (π : Rank m) (D : Finset (Fin m)) (i : Fin n) :=
  (D.filter fun d => home P π d < i).card

variable (P : Layout b c m)

omit [∀ i, NeZero (b i)] in
lemma pre (g) (i) (eq : home P π g = i) :
    before π D g = prev P π D i + ((ev P π D i).filter (fun d => pos π d < pos π g)).card := by
  have sub (d : Fin m) : home P π d < i → pos π d < pos π g := by
    intro u
    by_contra! l
    rcases l.eq_or_lt with e|e
    · rw [← unique _ e,eq] at u
      exact lt_irrefl _ u
    have a : home P π g ≤ home P π d := P.sorted _ (small π g) _ (small π d) e
    exact not_le.mpr u (eq ▸ a)
  have u : D.filter (fun d => pos π d < pos π g) =
      (D.filter (fun d => home P π d < i)) ∪
      ((ev P π D i).filter fun d => pos π d < pos π g) := by
    ext d
    simp only [ev,mem_union,mem_filter]
    constructor
    · rintro ⟨dm,l⟩
      have a : home P π d ≤ home P π g := P.sorted _ (small π d) _ (small π g) l
      rw [eq] at a
      rcases a.eq_or_lt with v|v
      · exact Or.inr ⟨⟨dm,v⟩,l⟩
      exact Or.inl ⟨dm,v⟩
    rintro (⟨d1,d2⟩|⟨⟨d1,_⟩,d2⟩)
    · exact ⟨d1,sub _ d2⟩
    exact ⟨d1,d2⟩
  unfold before prev
  rw [u,card_union_of_disjoint]
  rw [disjoint_left]
  intro d x y
  exact (mem_filter.mp x).2.ne (mem_filter.mp (mem_filter.mp y).1).2

def stay (π σ : Rank m) (D : Finset (Fin m)) (i : Fin n) :=
  (univ \ D).filter fun g => home P π g = i ∧ home P σ g = i

omit [∀ i, NeZero (b i)] in
lemma capacity (i : Fin n) (L : Finset (Fin m)) (inside : ∀ g ∈ L, home P π g = i) :
    L.card ≤ 4*c*b i ∧ (L.filter fun g => pos π g%2=1).card ≤ 2*c*b i := by
  have cover (g) (hg : g ∈ L) := (P.exactBin _ (small π g) i).mp (inside g hg)
  constructor
  · refine le_trans (b:=(Ico (P.start i) (P.start i+4*c*b i)).card)
      (card_le_card_of_injOn (pos π) (fun g hg => mem_Ico.mpr (cover g hg)) (unique π).injOn) ?_
    rw [Nat.card_Ico,Nat.add_sub_cancel_left]
  refine le_trans (b:=(range (2*c*b i)).card) ?_ (card_range _).le
  apply card_le_card_of_injOn (fun g => (pos π g-P.start i)/2)
  · intro g hg
    have a := cover g (mem_filter.mp hg).1
    apply mem_range.mpr
    change (pos π g-P.start i)/2 < 2*c*b i
    have w : 4*c*b i = 2*(2*c*b i) := by ring
    omega
  intro x hx y hy eq
  have a := cover x (mem_filter.mp hx).1
  have u := cover y (mem_filter.mp hy).1
  have k := (mem_filter.mp hx).2
  have v := (mem_filter.mp hy).2
  apply unique π
  dsimp only at eq
  omega

omit [∀ i, NeZero (b i)] in
lemma lost (ord : Agrees π σ D) (sz : D.card ≤ h) (i : Fin n) :
    (((univ \ D).filter fun g => home P π g = i) \ stay P π σ D i).card ≤ 2*h := by
  let a := P.start i
  let z := a+4*c*b i
  let F := Ico a (a+h) ∪ Ico (z-h) z
  refine le_trans (b:=F.card) (card_le_card_of_injOn (pos π) ?_ (unique π).injOn) ?_
  · intro g hg
    obtain ⟨u,v⟩ := mem_sdiff.mp hg
    obtain ⟨ng,e⟩ := mem_filter.mp u
    have w : home P σ g ≠ i := fun b => v (mem_filter.mpr ⟨ng,e,b⟩)
    have k : a ≤ pos π g ∧ pos π g < z := (P.exactBin _ (small π g) i).mp e
    have r : ¬ (a ≤ pos σ g ∧ pos σ g < z) := mt (P.exactBin _ (small σ g) i).mpr w
    have t := close ord sz g (mem_sdiff.mp ng).2
    change pos π g ∈ F
    simp only [F,mem_union,mem_Ico]
    omega
  unfold F
  refine card_union_le _ _ |>.trans ?_
  rw [Nat.card_Ico,Nat.card_Ico]
  omega

def changes (π σ : Rank m) (D : Finset (Fin m)) (i : Fin n) :=
  (ev P π D i).card + (ev P σ D i).card

def shift (π σ : Rank m) (D : Finset (Fin m)) (i : Fin n) :=
  if changes P π σ D i = 0 then (prev P σ D i + prev P π D i % 2)/2 else 0

def off2 (π σ : Rank m) (D : Finset (Fin m)) (i : Fin n) :=
  if changes P π σ D i = 0 then (prev P π D i + prev P π D i % 2)/2 else 0

def phase (π : Rank m) (D : Finset (Fin m)) (o : Offset b) (p : Fin n × Fin l) :=
  (prev P π D p.1 : Fin 2) +
    ∑ d ∈ ev P π D p.1, code (b p.1) (o p.1).val (pos π d) p.2.val

def item (π : Rank m) (D : Finset (Fin m)) (d : Fin n → ℕ) (s : Seed b l) :=
  sample b P.bin d (phase P π D) π s

def itemCost (π σ : Rank m) (D : Finset (Fin m)) (l : ℕ) [NeZero l] (g : Fin m) :=
  mean (fun s : Seed b l => pen (item P π D (shift P π σ D) s g) (item P σ D (off2 P π σ D) s g))

def error (P : Layout b c m) (π : Rank m) (D : Finset (Fin m))
    (i : Fin n) (g : Fin m) (o : Offset b) :=
  ∑ d ∈ ev P π D i, err (b i) (o i).val (pos π d) (pos π g)

lemma one_event (i : Fin n) (even : b i % 2 = 0)
    (L : Finset (Fin m)) (fresh : ∀ g ∈ L, g ∉ D) :
    (∑ g ∈ L, mean (error P π D i g)) ≤ (ev P π D i).card * (b i:ℝ) / 2 := by
  unfold error
  simp_rw [mu_sum]
  rw [sum_comm]
  have eq : ((ev P π D i).card:ℝ)*(b i:ℝ)/2 =
      ∑ _d ∈ ev P π D i, (b i:ℝ)/2 := by rw [sum_const,nsmul_eq_mul,mul_div_assoc]
  rw [eq]
  apply sum_le_sum
  intro d hd
  have cl : ∀ g ∈ L, pos π g ≠ pos π d := by
    intro g hg eq
    exact fresh g hg ((unique _ eq).symm ▸ (mem_filter.mp hd).1)
  have each (g) : mean (fun o : Offset b => err (b i) (o i).val (pos π d) (pos π g)) =
      mean (fun o : Fin (b i) => err (b i) o.val (pos π d) (pos π g)) :=
    coord i (fun o => err (b i) o.val (pos π d) (pos π g))
  simp_rw [each]
  exact dirty_event even _ _ _ (unique _) cl

lemma triangle_fin (v w z : Fin 2) : pen v w ≤ pen v z + pen w z := by
  unfold pen
  split_ifs <;> norm_num
  grind

lemma subcost {I : Type} (E : Finset I) (f g : I → Fin 2) (a b : Fin 2) :
    pen ((a + ∑ i ∈ E, f i)+b) ((a + ∑ i ∈ E, g i)+b) ≤
        ∑ i ∈ E, pen (f i) (g i) := by
  by_cases z : ∀ i ∈ E, f i = g i
  · rw [sum_congr rfl z]
    have p (i) (hi : i ∈ E) : pen (f i) (g i) = 0 := by simp [pen,z i hi]
    rw [sum_eq_zero p]
    simp [pen]
  push Not at z
  obtain ⟨i,e,d⟩ := z
  have nn (j) (_ : j ∈ E) : 0 ≤ pen (f j) (g j) := by unfold pen;split <;> norm_num
  apply le_trans _ (single_le_sum nn e)
  rw [show pen (f i) (g i) = 1 by simp [pen,d]]
  unfold pen
  split <;> norm_num

def wanted (π : Rank m) (D : Finset (Fin m)) (g : Fin m) : Fin 2 :=
  (before π D g : Fin 2) + (pos π g : Fin 2)

lemma target (ord : Agrees π σ D) (g) (g0 : g ∉ D) : wanted π D g = wanted σ D g := by
  have z := displacement ord g g0
  unfold wanted
  apply Fin.ext
  rw [←Nat.cast_add,←Nat.cast_add,Fin.val_natCast,Fin.val_natCast]
  omega

lemma agent {i : Fin n} {g : Fin m} (ig : home P π g = i)
    (o : Offset b) (d : Fin n → ℕ) (live : d i = 0 ∨ ev P π D i = ∅)
    (large : m + b i ≤ l) :
    pen (phase P π D o (key (l:=l) b o d i (pos π g)) + (pos π g : Fin 2)) (wanted π D g)
      ≤ error P π D i g o := by
  have sf : (↑((ev P π D i).filter fun d => pos π d < pos π g).card : Fin 2) =
      ∑ w ∈ ev P π D i, sign (pos π w < pos π g) := by simp only [sign,sum_boole]
  have h : wanted π D g =
      ((prev P π D i:Fin 2)+(∑ w ∈ ev P π D i, sign (pos π w < pos π g)))+(pos π g:Fin 2) := by
    rw [wanted,pre P _ i ig,Nat.cast_add,sf]
  rw [h]
  rcases live with z|z
  · have u : grid (b i) (pos π g) (o i).val < l := by
      have g1 := small π g
      have k := (o i).isLt
      apply lt_of_le_of_lt (Nat.div_le_self _ _)
      omega
    simp only [phase,key,z,add_zero,Fin.val_natCast,Nat.mod_eq_of_lt u]
    exact subcost _ _ _ _ _
  simp [phase,key,z,error,pen]


omit [∀ i, NeZero (b i)] in
lemma paint_bound (i : Fin n) (x y : ℕ) (d e : Fin n → ℕ)
    (o : Offset b) (v w z : Fin 2) :
    mean (fun a : Paint n l =>
      pen (a (key b o d i x)+v) (a (key b o e i y)+w)) ≤
    tax ((x/2+d i+(o i).val)/b i) ((y/2+e i+(o i).val)/b i) + pen v z + pen w z := by
  apply le_trans (paint_cost _ _ _ _)
  rw [add_assoc]
  refine add_le_add ?_ (triangle_fin v w z)
  by_cases eq : (x/2+d i+(o i).val)/b i = (y/2+e i+(o i).val)/b i
  · have ke : key (l:=l) b o d i x = key b o e i y := by
      unfold key grid
      rw [show x/2+((o i).val+d i)=x/2+d i+(o i).val by omega,
          show y/2+((o i).val+e i)=y/2+e i+(o i).val by omega,eq]
    rw [if_neg (not_not.mpr ke)]
    unfold tax
    split <;> norm_num
  rw [tax,if_pos eq]
  split <;> norm_num

lemma unit (π σ : Rank m) (D : Finset (Fin m)) (l : ℕ) [NeZero l] (g : Fin m) :
    itemCost P π σ D l g ≤ 1 := by
  unfold itemCost
  apply le_trans _ (mu_const (A:=Seed b l) 1).le
  apply mu_le
  intro s
  unfold pen
  split <;> norm_num

lemma rate (ord : Agrees π σ D) (i : Fin n) (g : Fin m)
    (inside : g ∈ stay P π σ D i) (long : m + b i ≤ l) (t : ℕ)
    (u : pos π g/2 + shift P π σ D i ≤ pos σ g/2 + off2 P π σ D i + t)
    (v : pos σ g/2 + off2 P π σ D i ≤ pos π g/2 + shift P π σ D i + t) :
    itemCost P π σ D l g ≤ t/(2*(b i:ℝ)) +
        mean (error P π D i g) + mean (error P σ D i g) := by
  obtain ⟨ng,ix,iy⟩ := mem_filter.mp inside
  let f := shift P π σ D
  let r := off2 P π σ D
  have left : f i=0 ∨ ev P π D i = ∅ := by
    unfold f shift changes
    split
    · right;apply card_eq_zero.mp;omega
    exact Or.inl rfl
  have right : r i=0 ∨ ev P σ D i = ∅ := by
    unfold r off2 changes
    split
    · right;apply card_eq_zero.mp;omega
    exact Or.inl rfl
  let price (o : Fin (b i)) := tax ((pos π g/2+f i+o.val)/b i) ((pos σ g/2+r i+o.val)/b i)
  have cap : mean (fun o : Offset b => price (o i)) ≤ t/(2*(b i:ℝ)) :=
    (coord i price).le.trans (grid_mean (NeZero.pos _) u v)
  apply le_trans _ (add_le_add_left (add_le_add_left cap _) _)
  rw [←mu_add,←mu_add,itemCost,mu_prod]
  apply mu_le
  intro o
  have x := agent P ix o f left long
  have y := agent P iy o r right long
  rw [← target ord g (mem_sdiff.mp ng).2] at y
  change mean (fun a : Paint n l => pen
    (a (key b o f (home P π g) (pos π g)) +
      (phase P π D o (key b o f (home P π g) (pos π g)) + (pos π g:Fin 2)))
    (a (key b o r (home P σ g) (pos σ g)) +
      (phase P σ D o (key b o r (home P σ g) (pos σ g)) + (pos σ g:Fin 2)))) ≤ _
  rw [ix,iy]
  exact (paint_bound i _ _ f r o _ _ (wanted π D g)).trans (add_le_add (add_le_add le_rfl x) y)

def run (π σ : Rank m) (D : Finset (Fin m)) (i : Fin n) :=
  if prev P π D i = prev P σ D i then (0:ℝ) else c

lemma bin_cost (ord : Agrees π σ D) (sz : D.card ≤ h)
    (i : Fin n) (even : b i % 2 = 0) (long : m+b i ≤ l) :
    (∑ g ∈ stay P π σ D i, itemCost P π σ D l g) ≤ run P π σ D i +
      (changes P π σ D i:ℝ)*(2*c*h+(b i:ℝ)/2) := by
  let L := stay P π σ D i
  have ng (g) (m : g ∈ L) : g ∉ D := (mem_sdiff.mp (mem_filter.mp m).1).2
  have hx (g) (m : g ∈ L) : home P π g = i := (mem_filter.mp m).2.1
  have hy (g) (m : g ∈ L) : home P σ g = i := (mem_filter.mp m).2.2
  obtain ⟨large,small⟩ := capacity P i L hx
  have plus : 0 < (b i:ℝ) := by exact_mod_cast NeZero.pos (b i)
  have cr : 0 ≤ (c:ℝ) := by positivity
  have h0 : 0 ≤ run P π σ D i := by unfold run;split <;> positivity
  by_cases clean : changes P π σ D i = 0
  · have x0 : ev P π D i = ∅ := card_eq_zero.mp (by unfold changes at clean;omega)
    have y0 : ev P σ D i = ∅ := card_eq_zero.mp (by unfold changes at clean;omega)
    let paid (g) := if prev P π D i = prev P σ D i then (0:ℕ) else pos π g%2
    have point (g) (a : g ∈ L) : itemCost P π σ D l g ≤
        if prev P π D i = prev P σ D i then 0 else
          if pos π g%2=1 then (1:ℝ)/(2*(b i:ℝ)) else 0 := by
      have diff := displacement ord g (ng g a)
      rw [pre P g i (hx g a),pre P g i (hy g a),x0,y0] at diff
      simp only [filter_empty,card_empty,add_zero] at diff
      have d := rate P ord i g a long (paid g)
        (by simp only [shift,off2,clean,if_true,paid];split <;> omega)
        (by simp only [shift,off2,clean,if_true,paid];split <;> omega)
      unfold error at d
      simp only [x0,y0,sum_empty,mu_const,add_zero] at d
      split
      · rename_i e
        simpa [paid,e] using d
      rename_i ne
      split
      · rename_i t
        simpa [paid,ne,t] using d
      rename_i t
      have z : pos π g % 2 = 0 := by omega
      simpa [paid,ne,z] using d
    refine (sum_le_sum point).trans ?_
    rw [clean,Nat.cast_zero,zero_mul,add_zero]
    unfold run
    split
    · simp
    rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    have q : ((L.filter fun g => pos π g%2=1).card:ℝ) ≤ 2*c*(b i:ℝ) := by exact_mod_cast small
    linarith
  have point (g) (a : g ∈ L) : itemCost P π σ D l g ≤
      (h:ℝ)/(2*(b i:ℝ))+mean (error P π D i g) + mean (error P σ D i g) := by
    have q := close ord sz g (ng g a)
    exact rate P ord i g a long h (by simp only [shift,off2,if_neg clean];omega)
      (by simp only [shift,off2,if_neg clean];omega)
  refine (sum_le_sum point).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
  have count : (L.card:ℝ) ≤ 4*c*(b i:ℝ) := by exact_mod_cast large
  have cap : (L.card:ℝ)*(h/(2*(b i:ℝ))) ≤ 2*c*(h:ℝ) := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right count (Nat.cast_nonneg (α:=ℝ) h)]
  have pay : 2*c*(h:ℝ) ≤ (changes P π σ D i:ℝ)*(2*c*h) :=
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr clean)
  have old := one_event P (π:=π) i even L ng
  have new := one_event P (π:=σ) i even L ng
  unfold changes at *
  push_cast at pay ⊢
  linarith only [old,new,h0,cap,pay]

def fee (c h b : ℕ) : ℝ := 2*c*h+(b:ℝ)/2

lemma sum_item (ord : Agrees π σ D) (sz : D.card ≤ h)
    (even : ∀ i, b i % 2 = 0) (long : ∀ i, m+b i ≤ l) :
    (∑ g, itemCost P π σ D l g) ≤
      (∑ i, run P π σ D i) + (∑ i, (changes P π σ D i:ℝ)*fee c h (b i)) +
        2*(h:ℝ)*n + h := by
  let V := itemCost P π σ D l
  have unit_sum (s : Finset (Fin m)) (k : ℕ) (u : s.card ≤ k) : (∑ g ∈ s, V g) ≤ k := by
    refine (sum_le_sum (s:=s) (fun g _ => unit P π σ D l g)).trans ?_
    simpa using (Nat.cast_le.mpr u : (s.card:ℝ) ≤ k)
  have row (i) :
      (∑ g ∈ (univ \ D).filter (fun g => home P π g = i), V g) ≤
        run P π σ D i + (changes P π σ D i:ℝ)*fee c h (b i) + 2*h := by
    have sub : stay P π σ D i ⊆ (univ \ D).filter (fun g => home P π g = i) := by
      intro g a
      obtain ⟨t,k,_⟩ := mem_filter.mp a
      exact mem_filter.mpr ⟨t,k⟩
    rw [←sum_sdiff sub,add_comm]
    exact add_le_add (bin_cost P ord sz i (even i) (long i)) (by
      simpa using unit_sum _ _ (lost P ord sz i))
  have bound := sum_le_sum (s:=univ) (fun i _ => row i)
  rw [sum_fiberwise,sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul] at bound
  change (∑ g, V g) ≤ _
  rw [← sum_sdiff (subset_univ D)]
  linarith only [bound,unit_sum D h sz]

lemma estimate (even : ∀ i, b i % 2 = 0)
    (lead : ∀ π σ (D : Finset (Fin m)), D.card ≤ h →
      (∑ i, run P π σ D i) + (∑ i, (changes P π σ D i:ℝ)*fee c h (b i)) ≤ R) :
    ordinal_ef1_batch_recourse h m ≤ R+2*(h:ℝ)*n+h := by
  let L := m + (∑ i, b i) + 1
  let : NeZero L := ⟨by dsimp [L];omega⟩
  have long (i) : m+b i ≤ L := by
    have q : b i ≤ ∑ j, b j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    dsimp [L];omega
  apply lawBound (draw (l:=L) b P.bin) (draw_valid P.bin P.pair)
  rintro π σ ⟨D,sz,agree⟩
  let f := item (l:=L) P π D (shift P π σ D)
  let g := item (l:=L) P σ D (off2 P π σ D)
  refine ⟨f,g,shift_law π P.bin _ _,shift_law σ P.bin _ _,?_⟩
  have val (s : Seed b L) :
      (allocation_dist (f s) (g s):ℝ) = ∑ x, pen (f s x) (g s x) := by
    unfold allocation_dist hammingDist pen
    rw [sum_boole]
  simp_rw [val,mu_sum]
  exact (sum_item P (π:=π) (σ:=σ) agree sz even long).trans
    (add_le_add_left (add_le_add_left (lead π σ D sz) _) _)

def width (c w : ℕ) (i : Fin n) := 2*c*min w (min (i.val+1) (n-i.val))

lemma full (h w : ℕ) (hp : 0 < h) :
    8*(2*h-1)*c^2*w^2 ≤ ∑ i : Fin (2*h*w), 4*c*width c w i := by
  let n := 2*h*w
  let level (i : Fin n) := min w (min (i.val+1) (n-i.val))
  let f := fun (i : Fin n) (j : ℕ) => if j ≤ i.val ∧ j+i.val < n then 1 else (0:ℕ)
  have val (i : Fin n) : level i = ∑ j ∈ range w, f i j := by
    have e : (range w).filter (fun j => j ≤ i.val ∧ j+i.val < n) = range (level i) := by
      ext j
      simp only [mem_filter,mem_range,level]
      omega
    unfold f
    rw [←sum_filter,e,sum_const,card_range,smul_eq_mul,mul_one]
  have size : 2*w ≤ n := by
    dsimp [n]
    exact Nat.mul_le_mul_right _ (by omega)
  have num (j : ℕ) (hj : j ∈ range w) : (∑ i : Fin n, f i j) + j*2 = n := by
    rw [mem_range] at hj
    have eq : (univ.filter (fun i : Fin n => j ≤ i.val ∧ j+i.val < n)).image Fin.val =
        Ico j (n-j) := by
      ext x
      simp only [mem_image,mem_filter,mem_univ,true_and,mem_Ico]
      constructor
      · rintro ⟨i,p,rfl⟩
        omega
      intro k
      exact ⟨⟨x,by omega⟩,by dsimp;omega,rfl⟩
    unfold f
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one,
        ←card_image_of_injective _ Fin.val_injective,eq,Nat.card_Ico]
    omega
  have area : (∑ i : Fin n, level i) + w*(w-1) = w*n := by
    simp_rw [val]
    rw [sum_comm,← sum_range_id_mul_two, sum_mul, ←sum_add_distrib]
    rw [sum_congr rfl num,sum_const,card_range,smul_eq_mul]
  have cap : (2*h-1)*w^2 ≤ ∑ i : Fin n, level i := by
    dsimp only [n] at area
    have u : 2*h-1+1 = 2*h := by omega
    have t := congrArg (fun z : ℕ => z*w^2) u
    have e := Nat.mul_le_mul_left w (Nat.sub_le w 1)
    nlinarith only [e,t,area]
  change _ ≤ ∑ i : Fin n, 4*c*(2*c*level i)
  rw [←mul_sum,←mul_sum]
  exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left (4*c) (Nat.mul_le_mul_left (2*c) cap))

omit [∀ i, NeZero (b i)] in
lemma runs (i j : Fin n) (lt : i ≤ j)
    (rangeD : ∀ k, changes P π σ D k ≠ 0 → i ≤ k ∧ k ≤ j) :
    (∑ k,run P π σ D k) ≤ ((j.val:ℝ)-i.val)*c := by
  have loc (d) (e : d ∈ D) (τ : Rank m) (mem : τ=π ∨ τ=σ) :
      i ≤ home P τ d ∧ home P τ d ≤ j := by
    have u : 0 < (ev P τ D (home P τ d)).card :=
      card_pos.mpr ⟨d,mem_filter.mpr ⟨e,rfl⟩⟩
    apply rangeD
    unfold changes
    rcases mem with rfl|rfl <;> omega
  let K := Ioc i j
  have cut (k : Fin n) (hk : k ∉ K) : run P π σ D k = 0 := by
    have side := mt mem_Ioc.mpr hk
    unfold run
    apply if_pos
    by_cases a : k ≤ i
    · unfold prev
      rw [filter_eq_empty_iff.mpr (fun d e => not_lt.mpr (a.trans (loc d e π (.inl rfl)).1)),
          filter_eq_empty_iff.mpr (fun d e => not_lt.mpr (a.trans (loc d e σ (.inr rfl)).1))]
    have b : j < k := by omega
    unfold prev
    rw [filter_true_of_mem (fun d e => lt_of_le_of_lt (loc d e π (.inl rfl)).2 b),
        filter_true_of_mem (fun d e => lt_of_le_of_lt (loc d e σ (.inr rfl)).2 b)]
  rw [← sum_subset (subset_univ K) (fun k _ hk => cut _ hk)]
  have b (k) : run P π σ D k ≤ c := by unfold run;split <;> simp
  apply le_trans (sum_le_sum (s:=K) (fun k _ => b k))
  dsimp [K]
  rw [sum_const,nsmul_eq_mul,Fin.card_Ioc,Nat.cast_sub (Fin.le_def.mp lt)]

omit [∀ i, NeZero (b i)] in
lemma top_cost {w : ℕ} (nval : n=2*h*w) (hp : 1 ≤ h)
    (wide : ∀ i, b i = width c w i) (π σ : Rank m) (D : Finset (Fin m)) (sz : D.card ≤ h) :
    (∑ i, run P π σ D i) + (∑ i, (changes P π σ D i:ℝ)*fee c h (b i)) ≤
      2*(2*(h:ℝ)-1)*w*c + 2*c + 4*c*h^2 := by
  classical
  let cnt := changes P π σ D
  have tot : (∑ i, (cnt i:ℝ)) ≤ 2*h := by
    have t (τ : Rank m) : (∑ i, (ev P τ D i).card) = D.card := by
      simpa [ev] using sum_card_fiberwise_eq_card_filter D univ (home P τ)
    have e : (∑ i, cnt i) ≤ 2*h := by
      unfold cnt changes
      rw [sum_add_distrib,t,t]
      omega
    exact_mod_cast e
  let A := (2*(c:ℝ)*h+(c:ℝ)*w)
  let slip := fun i => (cnt i:ℝ) * (A - fee c h (b i))
  have value (i : Fin n) : fee c h (b i) =
      2*(c:ℝ)*h+(c:ℝ)*(min w (min (i.val+1) (n-i.val)):ℕ) := by
    rw [wide,width,fee,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have pay (i : Fin n) : 0 ≤ A - fee c h (b i) := by
    rw [value]
    have z : ((min w (min (i.val+1) (n-i.val)):ℕ):ℝ) ≤ w := by exact_mod_cast min_le_left _ _
    exact sub_nonneg.mpr (add_le_add_right (mul_le_mul_of_nonneg_left z (by positivity)) _)
  have nn (i) (_ : i ∈ univ) : 0 ≤ slip i := mul_nonneg (Nat.cast_nonneg _) (pay i)
  have cap : (∑ i, (cnt i:ℝ)*fee c h (b i)) + (∑ i, slip i) ≤ 2*h*A := by
    rw [← sum_add_distrib]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right tot (by unfold A;positivity))
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    unfold slip
    exact le_of_eq (by ring)
  have q : 2 ≤ 2*(h:ℝ) := by exact_mod_cast (show 2 ≤ 2*h by omega)
  have wt : 0 ≤ (2*(h:ℝ)-2)*c*w := by
    exact mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
  let E := univ.filter fun i => cnt i ≠ 0
  by_cases ne : E.Nonempty
  · let i := E.min' ne
    let j := E.max' ne
    have mi : i ∈ E := min'_mem E ne
    have mj : j ∈ E := max'_mem E ne
    have ij : i ≤ j := le_max' E _ mi
    have use := runs P (π:=π) (σ:=σ) (D:=D) i j ij (by
      intro k g
      have e : k ∈ E := mem_filter.mpr ⟨mem_univ _,g⟩
      exact ⟨min'_le E k e,le_max' E k e⟩)
    by_cases same : i=j
    · rw [same,sub_self,zero_mul] at use
      unfold A at cap
      linarith only [use,cap,sum_nonneg nn,wt,Nat.cast_nonneg (α:=ℝ) c]
    have each (k) (hk : k ∈ E) : A-fee c h (b k) ≤ slip k :=
      le_mul_of_one_le_left (pay k)
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hk).2)
    have spent : slip i + slip j ≤ ∑ k, slip k := by
      have a := sum_le_sum_of_subset_of_nonneg (f:=slip) (subset_univ {i,j}) (fun k e _ => nn k e)
      simpa [same] using a
    have save := (add_le_add (each i mi) (each j mj)).trans spent
    rw [value,value] at save
    have x : ((min w (min (i.val+1) (n-i.val)):ℕ):ℝ) ≤ i.val+1 := by
      exact_mod_cast ((min_le_right _ _).trans (min_le_left _ _))
    have y : ((min w (min (j.val+1) (n-j.val)):ℕ):ℝ) ≤ (n:ℝ)-j.val := by
      rw [← Nat.cast_sub j.isLt.le]
      exact_mod_cast ((min_le_right _ _).trans (min_le_right _ _))
    have nv : (n:ℝ)=2*h*(w:ℝ) := by exact_mod_cast nval
    unfold A at cap save
    linarith only [save,cap,use,mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α:=ℝ) c),
      mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) c),
      congrArg (fun z : ℝ => z*c) nv,Nat.cast_nonneg (α:=ℝ) c]
  have empty (i) : changes P π σ D i = 0 :=
    Classical.byContradiction fun g => ne ⟨i,mem_filter.mpr ⟨mem_univ _,g⟩⟩
  have nil (i) : run P π σ D i = 0 := by
    have a (d) (g : d ∈ D) : False := by
      have u : 0 < (ev P π D (home P π d)).card := card_pos.mpr ⟨d,mem_filter.mpr ⟨g,rfl⟩⟩
      have b := empty (home P π d)
      unfold changes at b
      omega
    have z : D = ∅ := eq_empty_iff_forall_notMem.mpr a
    simp [run,prev,z]
  simp_rw [nil,empty,Nat.cast_zero,zero_mul,sum_const_zero]
  nlinarith [show 0 ≤ (2*(h:ℝ)-1)*w*c by
    exact mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity),
    Nat.cast_nonneg (α:=ℝ) c,show 0 ≤ (c:ℝ)*h^2 by positivity]

lemma finite (h w c m : ℕ) (hp : 1 ≤ h) (wp : 0 < w) (cp : 0 < c)
    (room : m ≤ 8*(2*h-1)*c^2*w^2) :
    ordinal_ef1_batch_recourse h m ≤
      2*(2*(h:ℝ)-1)*w*c + (2+4*(h:ℝ)^2)*c + (4*(h:ℝ)^2*w+h) := by
  let n := 2*h*w
  let : NeZero n := ⟨by dsimp [n]; positivity⟩
  let b : Fin n → ℕ := width c w
  have pos (i : Fin n) : 0 < b i := by
    have u : 0 < n-i.val := by omega
    dsimp [b,width]
    positivity
  let : ∀ i, NeZero (b i) := fun i => ⟨(pos i).ne'⟩
  obtain ⟨P⟩ := arrange (b:=b) (c:=c) (room.trans (full h w hp))
  have even (i : Fin n) : b i%2 = 0 := by simp [b,width,Nat.mul_mod]
  refine (estimate P even (top_cost P rfl hp (w:=w) (fun _ => rfl))).trans ?_
  dsimp [n]
  push_cast
  exact le_of_eq (by ring)

lemma scale (h : ℕ) (hp : 1 ≤ h) :
    0 < √(8*(2*(h:ℝ)-1)) ∧
    √((h:ℝ)-1/2) * √(8*(2*(h:ℝ)-1)) = 2*(2*(h:ℝ)-1) := by
  have q : (1:ℝ) ≤ h := by exact_mod_cast hp
  have a : 0 ≤ (h:ℝ)-1/2 := by linarith
  constructor
  · exact Real.sqrt_pos_of_pos (by linarith)
  rw [←Real.sqrt_mul a,show ((h:ℝ)-1/2)*(8*(2*h-1))=(2*(2*h-1))^2 by ring,
      Real.sqrt_sq (by linarith)]

open Filter Topology

lemma above (hp : 1 ≤ h) (a : ℝ) (ha : √((h:ℝ)-1/2) < a) :
    ∀ᶠ k : ℕ in atTop,
       ordinal_ef1_batch_recourse h (2*k) / √(2*(k:ℝ)) ≤ a := by
  let B := √((h:ℝ)-1/2)
  let Y := √(8*(2*(h:ℝ)-1))
  let E := 2+4*(h:ℝ)^2
  let s := (a+B)/2
  have y : 0 < Y := (scale h hp).1
  have e : B*Y = 2*(2*(h:ℝ)-1) := (scale h hp).2
  have q : B < a := ha
  have bs : B < s := by dsimp [s];linarith
  have sa : s < a := by dsimp [s];linarith
  have sp : 0 < s := lt_of_le_of_lt (Real.sqrt_nonneg _) bs
  obtain ⟨w,hw⟩ := exists_nat_gt (E/((s-B)*Y))
  have wp : 0 < w := by
    have ep : 0 < E := by dsimp [E]; positivity
    have t := lt_trans (div_pos ep (mul_pos (sub_pos.mpr bs) y)) hw
    exact_mod_cast t
  have low := (div_lt_iff₀ (mul_pos (sub_pos.mpr bs) y)).mp hw
  have v : 0 < Y*w := mul_pos y (by positivity)
  let F := 4*(h:ℝ)^2*w+h
  have lim : Tendsto (fun k : ℕ => √(k:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  let M := (s*(Y*w)+F)/(a-s)
  filter_upwards [eventually_ge_atTop 1,lim.eventually (eventually_ge_atTop M)] with k hk hM
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k from hk)
  let x := √(2*(k:ℝ))
  have xp : 0 < x := Real.sqrt_pos_of_pos (by positivity)
  have limit : s*(Y*w)+F ≤ x*(a-s) := by
    apply (div_le_iff₀ (sub_pos.mpr sa)).mp
    exact hM.trans (Real.sqrt_le_sqrt (by linarith))
  let c := ⌈x/(Y*w)⌉₊
  have cp : 0 < c := Nat.ceil_pos.mpr (div_pos xp v)
  have cover : x ≤ c*(Y*w) := (div_le_iff₀ v).mp (Nat.le_ceil _)
  have endc : (c:ℝ)*(Y*w) ≤ x+Y*w := by
    have r : (c:ℝ) < x/(Y*w)+1 := Nat.ceil_lt_add_one (div_pos xp v).le
    have l := (lt_div_iff₀ v).mp (show (c:ℝ)-1 < x/(Y*w) by linarith)
    linarith
  have room : 2*k ≤ 8*(2*h-1)*c^2*w^2 := by
    have h1 : (1:ℝ) ≤ h := by exact_mod_cast hp
    have sq := pow_le_pow_left₀ xp.le cover 2
    have x2 : x^2=2*(k:ℝ) := Real.sq_sqrt (by positivity)
    have y2 : Y^2=8*(2*(h:ℝ)-1) := Real.sq_sqrt (by linarith)
    rw [x2,mul_pow,mul_pow,y2] at sq
    have z : 2*(k:ℝ) ≤ 8*(2*(h:ℝ)-1)*c^2*w^2 := by linarith
    have cv : (((2*h-1:ℕ):ℝ)) = 2*h-1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl
    rw [←cv] at z
    exact_mod_cast z
  rw [div_le_iff₀ xp]
  refine (finite h w c (2*k) hp wp cp room).trans ?_
  change 2*(2*(h:ℝ)-1)*w*c + E*c + F ≤ a*x
  rw [←e]
  linarith only [limit,mul_le_mul_of_nonneg_left endc sp.le,
    mul_le_mul_of_nonneg_right low.le (Nat.cast_nonneg (α:=ℝ) c)]

end
end OrdinalEF1EvenGrid
open Filter Topology

theorem ordinal_ef1_batch_sharp_upper :
    ∀ h : ℕ, 1 ≤ h → ∀ a : ℝ, Real.sqrt ((h:ℝ)-1/2) < a →
      ∀ᶠ k : ℕ in Filter.atTop,
        ordinal_ef1_batch_recourse h (2*k) / Real.sqrt (2*(k:ℝ)) ≤ a := by
  intro h hp a ha
  exact OrdinalEF1EvenGrid.above hp a ha
