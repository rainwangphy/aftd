import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_transitive_chart_count

Topic: combinatorics   Node: 097e80f7bc1b

Provenance: helper lemma. IN-3731, helper for ulam_anticode_conjecture. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 §6 Problem 2. Obstruction to a point-transitive design counterexample to ulam_no_drop_projection_gain. Experiments 97567, 97569, 97571 and the argument in multipivot.md.

Partition n>1 symbols into t≥3 ordered cells in several ways, with sizes fixed by cell and with intersections in every corresponding cell. If the relabelings preserving the collection act transitively on the symbols and the family of all refining words is an inclusion-maximal Ulam anticode of diameter at most n−t, there are more than n partitions. This excludes a single orbit under a regular group.
-/

namespace UChart
open UBound Finset
variable {n t : ℕ}
abbrev Chart (n t : ℕ) := Fin n → Fin t

def part (c : Chart n t) (i : Fin t) := univ.filter fun x => c x = i

def Follows (c : Chart n t) (w : Word n) := ∀ x y, c x < c y → pos w x < pos w y

def Family (C : Finset (Chart n t)) : Fam n := univ.filter fun w =>
  ∃ c ∈ C, ∀ x y, c x < c y → pos w x < pos w y

lemma belongs {C : Finset (Chart n t)} {w : Word n} :
    w ∈ Family C ↔ ∃ c ∈ C, Follows c w := by
  simp [Family,Follows]

lemma order_of_positions {n : ℕ} (f : Fin n → ℕ) (inj : Function.Injective f) :
    ∃ w : Word n, ∀ x y, pos w x < pos w y ↔ f x < f y := by
  let r (x : Fin n) := univ.filter fun y => f y < f x
  have bound (x : Fin n) : (r x).card < n := by
    have le : r x ⊂ univ := (ssubset_iff_of_subset (subset_univ _)).mpr
      ⟨x,mem_univ _,by simp [r]⟩
    simpa using card_lt_card le
  let g (x : Fin n) : Fin n := ⟨(r x).card, bound x⟩
  have strict {x y : Fin n} (h : f x < f y) : g x < g y := by
    have sub : r x ⊆ r y := fun _ hm => mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp hm).2.trans h⟩
    exact card_lt_card ((ssubset_iff_of_subset sub).mpr
      ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩,by simp [r]⟩)
  have gi : Function.Injective g := by
    intro x y eq
    rcases lt_trichotomy (f x) (f y) with h|h|h
    · exact ((strict h).ne eq).elim
    · exact inj h
    · exact ((strict h).ne eq.symm).elim
  refine ⟨(Equiv.ofBijective g (Finite.injective_iff_bijective.mp gi)).symm,?_⟩
  intro x y
  change g x < g y ↔ _
  refine ⟨fun h => lt_of_not_ge (fun le => ?_),strict⟩
  rcases le.eq_or_lt with e|e
  · exact h.ne (congrArg g (inj e.symm))
  · exact (strict e).not_ge h.le



lemma realizing (r : Fin n → ℕ) :
    ∃ w : Word n, ∀ x y, r x < r y → pos w x < pos w y := by
  have sep (a b i j : ℕ) (hi : i < n) (h : a < b) : a*n+i < b*n+j := by
    have h' := Nat.mul_le_mul_right n (show a+1 ≤ b from h)
    simp only [Nat.succ_mul] at h'
    omega
  let f (x : Fin n) := r x*n+x.val
  have inc {x y : Fin n} (h : r x < r y) : f x < f y :=
    sep _ _ _ _ x.isLt h
  have inj : Function.Injective f := by
    intro i j eq
    rcases lt_trichotomy (r i) (r j) with h|h|h
    · exact ((inc h).ne eq).elim
    · unfold f at eq
      rw [h] at eq
      exact Fin.ext (Nat.add_left_cancel eq)
    · exact ((inc h).ne eq.symm).elim
  obtain ⟨w,hw⟩ := order_of_positions f inj
  exact ⟨w,fun x y h => (hw x y).mpr (inc h)⟩

-- At the first disagreement the smaller block has already been exhausted in the other chart.
lemma unique {c b : Chart n t} {w : Word n} (h : Follows c w) (g : Follows b w)
    (sz : ∀ i, (part c i).card = (part b i).card) : c = b := by
  by_contra ne
  have bad : (univ.filter fun x => c x ≠ b x).Nonempty := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp ne
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  obtain ⟨x,hx,hfirst⟩ := Finset.exists_min_image _ (pos w) bad
  have prev (y : Fin n) (hy : pos w y < pos w x) : c y = b y := by
    by_contra hne
    exact hy.not_ge (hfirst y (mem_filter.mpr ⟨mem_univ _,hne⟩))
  have impossible (d e : Chart n t) (ge : Follows e w)
      (same : ∀ y, pos w y < pos w x → d y = e y)
      (cardeq : (part d (d x)).card = (part e (d x)).card)
      (lt : d x < e x) : False := by
    have sub : part e (d x) ⊆ part d (d x) := by
      intro y hy
      have ey : e y = d x := (mem_filter.mp hy).2
      have p := ge y x (ey.trans_lt lt)
      exact mem_filter.mpr ⟨mem_univ _,(same y p).trans ey⟩
    have eq := eq_of_subset_of_card_le sub cardeq.le
    have mem : x ∈ part e (d x) := by
      rw [eq]
      exact mem_filter.mpr ⟨mem_univ _,rfl⟩
    exact lt.ne (mem_filter.mp mem).2.symm
  rcases lt_or_gt_of_ne (mem_filter.mp hx).2 with lt|gt
  · exact impossible c b g prev (sz _) lt
  · exact impossible b c h (fun y hy => (prev y hy).symm) (sz _).symm gt

lemma force {C : Finset (Chart n t)} {c : Chart n t} {w : Word n}
    (sz : ∀ b ∈ C, ∀ i, (part c i).card = (part b i).card)
    (hw : Follows c w)
    (maximal : ∀ a ∉ Family C, ¬ Anti (insert a (Family C)) (n-t))
    (ok : Anti (Family C) (n-t))
    (good : ∀ b ∈ C, ∃ s : Fin t → Fin n, (∀ i, b (s i) = i) ∧
      StrictMono (fun i => pos w (s i))) : c ∈ C := by
  have matchWord (v : Word n) (hv : v ∈ Family C) : UBound.dist w v univ ≤ n - t := by
    obtain ⟨b,hb,hv'⟩ := belongs.mp hv
    obtain ⟨s,hs,inc⟩ := good b hb
    have inc' : StrictMono (fun i => pos v (s i)) := by
      intro i j hij
      exact hv' (s i) (s j) (by rw [hs,hs]; exact hij)
    have inj : Function.Injective s := fun i j e =>
      (hs i).symm.trans ((congrArg b e).trans (hs j))
    have agree : Same w v (univ.image s) := by
      intro x hx y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact inc.lt_iff_lt.trans inc'.lt_iff_lt.symm
    have bound := dist_le (U := univ \ (univ.image s)) (S:=univ) (agree.mono (by simp))
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ inj,
      card_univ,card_univ,Fintype.card_fin,Fintype.card_fin] at bound
    exact bound
  have mem : w ∈ Family C := by
    by_contra absent
    apply maximal w absent
    intro a ha e he
    have bound : UBound.dist a e univ ≤ n - t := by
      rcases mem_insert.mp ha with rfl|ha'
      · rcases mem_insert.mp he with rfl|he'
        · have self := dist_le (U:=∅) (S:=univ) (a:=e) (b:=e)
            (Same.refl e (univ \ ∅))
          exact self.trans (by simp)
        · exact matchWord e he'
      · rcases mem_insert.mp he with rfl|he'
        · rw [dist_symm]
          exact matchWord a ha'
        · exact dist_of_lcs (ok a ha' e he')
    rw [dist_univ] at bound
    omega
  obtain ⟨b,hb,gb⟩ := belongs.mp mem
  rw [unique hw gb (sz b hb)]
  exact hb

lemma balance {C : Finset (Chart n t)}
    (tr : ∀ x y : Fin n, ∃ ρ : Word n, ρ x = y ∧ ∀ c ∈ C, c ∘ ρ.symm ∈ C)
    (i : Fin t) (x y : Fin n) :
    (C.filter (fun c => c x = i)).card = (C.filter (fun c => c y = i)).card := by
  have one (u v : Fin n) :
      (C.filter (fun c => c u = i)).card ≤ (C.filter (fun c => c v = i)).card := by
    obtain ⟨ρ,rfl,hρ⟩ := tr u v
    apply card_le_card_of_injOn (fun c : Chart n t => c ∘ ρ.symm)
    · intro c hc
      obtain ⟨mem,eq⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨hρ c mem,by simpa using eq⟩
    intro c _ b _ eq
    funext z
    simpa using congrFun eq (ρ z)
  exact le_antisymm (one x y) (one y x)

lemma large {C : Finset (Chart n t)} {a : Chart n t} (hn : 1 < n) (ha : a ∈ C)
    (sz : ∀ b ∈ C, ∀ i, (part a i).card = (part b i).card)
    (hit : ∀ b ∈ C, ∀ i, ∃ x, a x = i ∧ b x = i)
    (bal : ∀ (i : Fin t) (x y : Fin n),
      (C.filter (fun c => c x = i)).card = (C.filter (fun c => c y = i)).card)
    (i : Fin t) : n < (part a i).card * (part a i).card := by
  obtain ⟨y,_,_⟩ := hit a ha i
  let m := (C.filter fun c => c y = i).card
  let k := (part a i).card
  have hc : 0 < C.card := card_pos.mpr ⟨a,ha⟩
  have inc (S : Pool n) :
      (∑ b ∈ C, (S.filter fun x => b x = i).card) = S.card * m := by
    calc
      _ = ∑ x ∈ S, (C.filter fun b => b x = i).card := by
        simp only [card_filter]
        exact sum_comm
      _ = ∑ _x ∈ S, m := sum_congr rfl (fun x _ => bal i x y)
      _ = _ := by simp
  have whole : n * m = C.card * k := by
    calc
      n * m = ∑ b ∈ C, (part b i).card := by
        simpa only [part,card_univ,Fintype.card_fin] using (inc univ).symm
      _ = ∑ _b ∈ C, k := sum_congr rfl (fun b hb => (sz b hb i).symm)
      _ = _ := by simp
  let f (b : Chart n t) := ((part a i).filter fun x => b x = i).card
  have lower (b : Chart n t) (hb : b ∈ C) : 1 ≤ f b := by
    obtain ⟨x,ax,bx⟩ := hit b hb i
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ax⟩,bx⟩⟩
  have scale : n * (k * m) = C.card * (k*k) := by
    rw [mul_left_comm n k m,whole]
    ring
  have weak : C.card ≤ k * m := by
    calc
      _ = ∑ _b ∈ C, 1 := by simp
      _ ≤ ∑ b ∈ C, f b := sum_le_sum lower
      _ = _ := inc (part a i)
  have sq : n ≤ k*k := by
    apply Nat.le_of_mul_le_mul_left _ hc
    rw [← scale,mul_comm C.card n]
    exact Nat.mul_le_mul_left _ weak
  have two : 1 < k := by
    by_contra! h
    have := Nat.mul_le_mul h h
    omega
  have self : f a = k := by
    unfold f k part
    simp only [filter_filter,and_self]
  have strong : C.card < k * m := by
    calc
      _ = ∑ _b ∈ C, 1 := by simp
      _ < ∑ b ∈ C, f b := sum_lt_sum lower ⟨a,ha,self.symm ▸ two⟩
      _ = _ := inc (part a i)
  have strict : C.card * n < C.card * (k*k) := by
    rw [← scale,mul_comm C.card n]
    exact Nat.mul_lt_mul_of_pos_left strong (by omega)
  exact Nat.lt_of_mul_lt_mul_left strict

lemma swap_size (c : Chart n t) (x y : Fin n) (i : Fin t) :
    (part (c ∘ Equiv.swap x y) i).card = (part c i).card :=
  Finset.card_equiv (Equiv.swap x y) (fun z => by simp [part])

variable {C : Finset (Chart n t)} {a : Chart n t} {x y z : Fin n}

structure Legal (C : Finset (Chart n t)) : Prop where
  sizes : ∀ a ∈ C, ∀ b ∈ C, ∀ i, (part a i).card = (part b i).card
  meet : ∀ a ∈ C, ∀ b ∈ C, ∀ i, ∃ x, a x = i ∧ b x = i
  maximal : ∀ a ∉ Family C, ¬ Anti (insert a (Family C)) (n-t)
  ok : Anti (Family C) (n-t)

def exchange (a : Chart n t) (x y : Fin n) : Chart n t := a ∘ Equiv.swap x y

@[simp] lemma first (a : Chart n t) (x y : Fin n) : exchange a x y x = a y := by
  simp [exchange]
@[simp] lemma second (a : Chart n t) (x y : Fin n) : exchange a x y y = a x := by
  simp [exchange]
lemma away {w : Fin n} (l : w ≠ x) (r : w ≠ y) : exchange a x y w = a w := by
  simp [exchange,Equiv.swap_apply_of_ne_of_ne l r]
lemma reverse (a : Chart n t) (x y : Fin n) : exchange (exchange a x y) y x = a := by
  funext u
  simp [exchange,Equiv.swap_comm y x]

def Only (a b : Chart n t) (x : Fin n) : Prop :=
  ∀ z, a z = a x → b z = a x → z = x

def Off (c : Chart n t) (r : Fin n → ℕ) (x : Fin n) : Prop :=
  ∀ u v, u ≠ x → v ≠ x → c u < c v → r u < r v

lemma pick {b : Chart n t} {r : Fin n → ℕ} (meet : ∀ i, ∃ u, a u = i ∧ b u = i)
    (off : Off a r x) (ne : ¬ Only a b x) :
    ∃ s : Fin t → Fin n, (∀ i, b (s i) = i) ∧ StrictMono (fun i => r (s i)) := by
  have h (i : Fin t) : ∃ u, a u = i ∧ b u = i ∧ u ≠ x := by
    by_cases e : i = a x
    · subst i
      by_contra! h
      exact ne h
    obtain ⟨u,p,q⟩ := meet i
    exact ⟨u,p,q,fun g => e (p.symm.trans (congrArg a g))⟩
  choose s p q l using h
  exact ⟨s,q,fun i j ij => off _ _ (l _) (l _) (by rw [p,p]; exact ij)⟩

lemma fixed {b : Chart n t} (h : Only a b x)
    (orig : ∀ i, ∃ u, a u = i ∧ b u = i) : b x = a x := by
  obtain ⟨u,s,t⟩ := orig (a x)
  rw [h u s t] at t
  exact t

lemma escape {b : Chart n t} (h : Only a b x) (ne : a x ≠ a y)
    (orig : ∀ i, ∃ u, a u = i ∧ b u = i)
    (meet : ∀ i, ∃ u, exchange a x y u = i ∧ b u = i) :
    ¬ Only (exchange a x y) b x := by
  intro h'
  have e := fixed h' meet
  rw [first] at e
  exact ne ((fixed h orig).symm.trans e)

lemma by_rank (legal : Legal C) (ha : a ∈ C) {r : Fin n → ℕ}
    (foll : ∀ u v, exchange a x y u < exchange a x y v → r u < r v)
    (good : ∀ b ∈ C, ∃ s : Fin t → Fin n, (∀ i, b (s i) = i) ∧ StrictMono (fun i => r (s i))) :
    exchange a x y ∈ C := by
  obtain ⟨w,cmp⟩ := realizing r
  refine force (w:=w) (fun b hb i => (swap_size a x y i).trans (legal.sizes a ha b hb i))
    (fun u v h => cmp _ _ (foll u v h)) legal.maximal legal.ok ?_
  intro b hb
  obtain ⟨s,h,l⟩ := good b hb
  exact ⟨s,h,fun i j ij => cmp _ _ (l ij)⟩

def Band (p q i d : ℕ) : Prop :=
  (i = 0 ∧ d ≤ p) ∨ (i = 1 ∧ p < d ∧ d ≤ q) ∨
  (i = 2 ∧ q < d ∧ d < 30) ∨ (3 ≤ i ∧ d = 10*i+5)

lemma rise {p q i j d e : ℕ} (pq : p < q) (lt : q < 30)
    (h : Band p q i d) (g : Band p q j e) (ij : i < j) : d < e := by
  unfold Band at h g
  omega

lemma step (legal : Legal C) (ha : a ∈ C) (hx : (a x).val = 1)
    (sides : ((a y).val = 0 ∧ (a z).val = 2) ∨ ((a y).val = 2 ∧ (a z).val = 0))
    (no : exchange a x y ∉ C) :
    exchange a x z ∉ C ∧ ∃ b ∈ C, Only a b x ∧ Only a b y := by
  have xy : x ≠ y := by rintro rfl; omega
  have xz : x ≠ z := by rintro rfl; omega
  have yz : y ≠ z := by rintro rfl; omega
  let r (u : Fin n) := if u = x then (if (a y).val = 0 then 8 else 22)
    else if u = y then (if (a y).val = 0 then 12 else 18)
    else if u = z then (if (a y).val = 0 then 22 else 8)
    else 10*(a u).val+5
  let p := if (a y).val = 0 then 7 else 9
  let q := if (a y).val = 0 then 19 else 23
  let p' := if (a y).val = 0 then 13 else 7
  let q' := if (a y).val = 0 then 23 else 17
  have props (u : Fin n) :
      Band 9 19 (exchange a x y u).val (r u) ∧
      (u ≠ x → Band 13 17 (a u).val (r u)) ∧
      (u ≠ y → Band p q (a u).val (r u)) ∧
      (u ≠ x → Band p' q' (exchange a x z u).val (r u)) := by
    by_cases ux : u = x
    · subst u
      simp only [first,r,if_pos rfl,p,q,p',q',Band,ne_eq,not_true_eq_false,false_implies,
        xy,not_false_eq_true,true_implies]
      split_ifs <;> (try simp only [and_true,true_and,true_or,or_true,false_or,or_false,false_and,and_false]) <;> omega
    by_cases uy : u = y
    · subst u
      simp only [second,away (a:=a) xy.symm yz,r,if_neg xy.symm,if_pos rfl,p,q,p',q',Band,
        ne_eq,not_true_eq_false,false_implies,xy.symm,not_false_eq_true,true_implies]
      split_ifs <;> (try simp only [and_true,true_and,true_or,or_true,false_or,or_false,false_and,and_false]) <;> omega
    by_cases uz : u = z
    · subst u
      simp only [second,away (a:=a) xz.symm yz.symm,r,if_neg xz.symm,if_neg yz.symm,
        if_pos rfl,p,q,p',q',Band]
      split_ifs <;> (try simp only [and_true,true_and,true_or,or_true,false_or,or_false,false_and,and_false]) <;> omega
    rw [away ux uy,away ux uz]
    simp only [r,if_neg ux,if_neg uy,if_neg uz,p,q,p',q',Band]
    split_ifs <;> (try simp only [and_true,true_and,true_or,or_true,false_or,or_false,false_and,and_false]) <;> omega
  have follow : ∀ u v, exchange a x y u < exchange a x y v → r u < r v :=
    fun u v h => rise (by decide) (by decide) (props u).1 (props v).1 h
  have ox : Off a r x := fun u v l k h =>
    rise (by decide) (by decide) ((props u).2.1 l) ((props v).2.1 k) h
  have oy : Off a r y := fun u v l k h =>
    rise (by unfold p q; split_ifs <;> decide) (by unfold q; split <;> decide)
      ((props u).2.2.1 l) ((props v).2.2.1 k) h
  have oz : Off (exchange a x z) r x := fun u v l k h =>
    rise (by unfold p' q'; split_ifs <;> decide) (by unfold q'; split <;> decide) ((props u).2.2.2 l) ((props v).2.2.2 k) h
  have bad := mt (by_rank legal ha follow) no
  have ex : ∃ b ∈ C, ¬ ∃ s : Fin t → Fin n, (∀ i, b (s i) = i) ∧
      StrictMono (fun i => r (s i)) := by
    by_contra! h
    exact bad h
  obtain ⟨b,hb,miss⟩ := ex
  have orig := legal.meet _ ha _ hb
  have uniq : Only a b x := by
    by_contra h
    exact miss (pick orig ox h)
  constructor
  · intro hz
    have alt := legal.meet _ hz _ hb
    exact miss (pick alt oz (escape uniq (by omega) orig alt))
  · refine ⟨b,hb,uniq,?_⟩
    by_contra h
    exact miss (pick orig oy h)

lemma prod_gt {u v : ℕ} (h : n < u*u) (g : n < v*v) : n < u*v := by
  rcases le_total u v with l|l
  · exact h.trans_le (Nat.mul_le_mul_left _ l)
  · exact g.trans_le (Nat.mul_le_mul_right _ l)

lemma force_both (legal : Legal C) (ha : a ∈ C) (hx : (a x).val = 1)
    {w : Fin n} (hw : (a w).val = 0) (allowed : exchange a x w ∈ C)
    (hz : (a z).val = 2) (hy : (a y).val = 0) :
    exchange (exchange a x z) z y ∈ C := by
  have right : exchange a x z ∈ C := by
    by_contra no
    exact (step legal ha hx (.inr ⟨hz,hw⟩) no).1 allowed
  have yx : y ≠ x := by rintro rfl; omega
  have yz : y ≠ z := by rintro rfl; omega
  have hz' : (exchange a x z z).val = 1 := by rw [second,hx]
  have hy' : (exchange a x z y).val = 0 := by rw [away yx yz,hy]
  have hx' : (exchange a x z x).val = 2 := by rw [first,hz]
  by_contra no
  apply (step legal right hz' (.inl ⟨hy',hx'⟩) no).1
  rwa [reverse]

def move (a : Chart n t) (x : Fin n) (p : Fin n × Fin n) :=
  exchange (exchange a x p.1) p.1 p.2

lemma distinguish {v w : Fin n} (hx : (a x).val = 1)
    (hz : (a z).val = 2) (hy : (a y).val = 0)
    (hv : (a v).val = 2) (hw : (a w).val = 0)
    (e : move a x (z,y) = move a x (v,w)) : (z,y) = (v,w) := by
  have yx : y ≠ x := by rintro rfl; omega
  have yz : y ≠ z := by rintro rfl; omega
  have zw : z ≠ w := by rintro rfl; omega
  have zx : z ≠ x := by rintro rfl; omega
  simp only [move] at e
  have zv : z = v := by
    by_contra g
    have h := congrFun e z
    rw [first,away yx yz,away g zw,away zx g] at h
    omega
  subst v
  have yw : y = w := by
    by_contra g
    have h := congrFun e y
    rw [second,second,away yz g,away yx yz] at h
    omega
  rw [yw]

lemma one_key {b : Chart n t} {i : Fin t} (h : Only a b x)
    (g : Only a b y) (u : a x = i) (v : a y = i)
    (meet : ∀ i, ∃ z, a z = i ∧ b z = i) : x = y := by
  have eq := u.trans v.symm
  exact g x eq ((fixed h meet).trans eq)

lemma count (legal : Legal C) (ha : a ∈ C) (ht : 3 ≤ t)
    (size : ∀ i, n < (part a i).card * (part a i).card) :
    n < C.card := by
  let l : Fin t := ⟨0,by omega⟩
  let m : Fin t := ⟨1,by omega⟩
  let r : Fin t := ⟨2,by omega⟩
  have left (u : Fin n) (h : u ∈ part a l) : (a u).val = 0 :=
    congrArg Fin.val (show a u = l from (mem_filter.mp h).2)
  have mid (u : Fin n) (h : u ∈ part a m) : (a u).val = 1 :=
    congrArg Fin.val (show a u = m from (mem_filter.mp h).2)
  have right (u : Fin n) (h : u ∈ part a r) : (a u).val = 2 :=
    congrArg Fin.val (show a u = r from (mem_filter.mp h).2)
  by_cases ex : ∃ x ∈ part a m, ∃ y ∈ part a l, exchange a x y ∈ C
  · obtain ⟨x,hx,w,hw,h⟩ := ex
    have bound : (part a r ×ˢ part a l).card ≤ C.card := by
      apply card_le_card_of_injOn (move a x)
      · intro p hp
        obtain ⟨hz,hy⟩ := mem_product.mp hp
        exact force_both legal ha (mid _ hx) (left _ hw) h (right _ hz) (left _ hy)
      rintro ⟨z,y⟩ hp ⟨v,b⟩ hq eq
      obtain ⟨hz,hy⟩ := mem_product.mp hp
      obtain ⟨hv,hb⟩ := mem_product.mp hq
      exact distinguish (mid _ hx) (right _ hz) (left _ hy) (right _ hv) (left _ hb) eq
    rw [card_product] at bound
    exact (prod_gt (size r) (size l)).trans_le bound
  obtain ⟨z,hz,_⟩ := legal.meet a ha a ha r
  have aux (p : Fin n × Fin n) (hp : p ∈ part a m ×ˢ part a l) :
      ∃ b ∈ C, Only a b p.1 ∧ Only a b p.2 := by
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    have no : exchange a p.1 p.2 ∉ C := fun g => ex ⟨_,hx,_,hy,g⟩
    exact (step legal ha (mid _ hx) (.inl ⟨left _ hy,congrArg Fin.val hz⟩) no).2
  haveI : Nonempty (Chart n t) := ⟨a⟩
  choose! f hf good using aux
  have bound : (part a m ×ˢ part a l).card ≤ C.card := by
    apply card_le_card_of_injOn f
    · exact fun p hp => hf p hp
    intro p hp q hq eq
    have u := good p hp
    have v := good q hq
    rw [← eq] at v
    have hb := legal.meet _ ha _ (hf p hp)
    obtain ⟨p1,p2⟩ := mem_product.mp hp
    obtain ⟨q1,q2⟩ := mem_product.mp hq
    exact Prod.ext (one_key u.1 v.1 (mem_filter.mp p1).2 (mem_filter.mp q1).2 hb)
      (one_key u.2 v.2 (mem_filter.mp p2).2 (mem_filter.mp q2).2 hb)
  rw [card_product] at bound
  exact (prod_gt (size m) (size l)).trans_le bound

end UChart

open UChart UBound Finset

theorem ulam_transitive_chart_count {n t : ℕ} (hn : 1 < n) (ht : 3 ≤ t)
    (C : Finset (Chart n t)) (nonempty : C.Nonempty)
    (sizes : ∀ a ∈ C, ∀ b ∈ C, ∀ i, (part a i).card = (part b i).card)
    (meet : ∀ a ∈ C, ∀ b ∈ C, ∀ i, ∃ x, a x = i ∧ b x = i)
    (trans : ∀ x y : Fin n, ∃ ρ : Word n, ρ x = y ∧ ∀ c ∈ C, c ∘ ρ.symm ∈ C)
    (ok : Anti (Family C) (n-t))
    (maximal : ∀ a ∉ Family C, ¬ Anti (insert a (Family C)) (n-t)) :
    n < C.card := by
  obtain ⟨a,ha⟩ := nonempty
  exact UChart.count ⟨sizes,meet,maximal,ok⟩ ha ht
    (large hn ha (sizes a ha) (meet a ha) (balance trans))
