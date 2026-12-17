import AFTD.Prelude
import AFTD.Kb.Tcs.NoClashTeachingPairsBound
import AFTD.Kb.Tcs.NoClashTeachingFiveLeTwentyFive
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.V

/-!
# no_clash_teaching_two_quadratic_bound

Topic: learning   Node: d5e65aa11846

Provenance: original. Related work: OP-3800, motivated by arXiv:2612.23478 Lemma 39 and Theorem 2, and arXiv:2612.21318 Proposition 2. These give lower bounds via teaching. Related extremal question in arXiv:2205.02792, Open Problem 2. Pad to two marks and count pairs with multiplicity. Delete the endpoints of a pair with multiplicity four using the triangle bound. On the remaining weighted graph merge vertices with multiplicity at most one. The support with all multiplicities at least two has a triangle-free graph of triples with no complete bipartite graph on two and three vertices by the sharp five-coordinate bound. Counting fixed-label slices also bounds degrees. Use a short cycle, path or star to subtract a nonnegative vector and induct on the support of the quadratic form.

A no-clash teaching map assigns each binary word in a class at most two coordinates, so that each two words differ on the union of their assignments. If the domain has size n≥3 and H admits such a map, then 8|H| + 4n ≤ 9n².
-/

open Finset
namespace NCWeight
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] (Q : X → X → ℝ)

def row (w : X → ℝ) (x : X) := ∑ y, Q x y * w y
def form (u w : X → ℝ) := ∑ x, u x * row Q w x

lemma symm (s : ∀ x y, Q x y=Q y x) (u w : X → ℝ) :
    form Q u w=form Q w u := by
  simp only [form,row,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [s y x];ring

lemma combine (u v w : X → ℝ) (r : ℝ) :
    form Q (fun x => u x + r*v x) w = form Q u w + r*form Q v w := by
  simp only [form,add_mul,mul_assoc,sum_add_distrib,mul_sum]

lemma expand (s : ∀ x y, Q x y=Q y x) (u v : X → ℝ) (r : ℝ) :
    form Q (fun x => u x+r*v x) (fun x => u x+r*v x) =
    form Q u u + 2*r*form Q v u + r^2*form Q v v := by
  rw [combine, symm Q s u, symm Q s v (fun x => _+_*_), combine,combine,symm Q s u v]
  ring

def delta (a : X) : X → ℝ := fun i => if a=i then 1 else 0
def diff (a b : X) : X → ℝ := fun i => delta a i - delta b i

lemma diff_value (a b : X) (w : X → ℝ) : form Q (diff a b) w = row Q w a - row Q w b := by
  simp [form,diff,delta,sub_mul,sum_sub_distrib]

lemma diff_square (a b : X) : form Q (diff a b) (diff a b) =
    Q a a - Q a b - (Q b a - Q b b) := by
  rw [diff_value]
  simp [row,diff,delta,mul_sub,sum_sub_distrib]

def Safe (S : Finset X) :=
  ∃ v : X → ℝ, (∀ i, 0 ≤ v i) ∧ (∀ i, v i ≠ 0 → i∈S) ∧ (∃ i, 0 < v i) ∧
    ∀ i∈S, row Q v i ≤ 0

def positive (w : X → ℝ) := univ.filter (fun i => 0 < w i)

lemma max_support (s : ∀ x y, Q x y=Q y x) (d : ∀ x,Q x x= -5)
    (safe : ∀ S : Finset X, S.Nonempty →
      (∀ a∈S,∀ b∈S, a≠b → -5 < Q a b) → Safe Q S)
    (w : X → ℝ) (nn : ∀ i, 0 ≤ w i) : form Q w w ≤ 0 := by
  suffices ∀ n : ℕ, ∀ u : X → ℝ, (∀ i, 0 ≤ u i) → (positive u).card ≤ n → form Q u u ≤ 0 from
    this _ w nn le_rfl
  intro n
  induction n with
  | zero =>
    intro u nu h
    have e : u = fun _ => 0 := by
      funext x
      have k : x ∉ positive u := by rw [card_eq_zero.mp (show (positive u).card = 0 by omega)];simp
      exact le_antisymm (not_lt.mp (fun l => k (mem_filter.mpr ⟨mem_univ _,l⟩))) (nu _)
    simp [e,form]
  | succ n ih =>
    intro u nu h
    let S := positive u
    have mem (x : X) : x∈S ↔ 0 < u x := by simp [S,positive]
    have smaller (x : X) (hx : x∈S) (v : X → ℝ) (nv : ∀ i, 0 ≤ v i)
        (e : v x=0) (sub : ∀ i, 0 < v i → i∈S) : form Q v v ≤ 0 := by
      apply ih v nv
      have z : positive v ⊆ S.erase x := by
        intro i hi
        have p := (mem_filter.mp hi).2
        exact mem_erase.mpr ⟨by rintro rfl; linarith,sub _ p⟩
      have j := card_le_card z
      rw [card_erase_of_mem hx] at j
      change S.card ≤ n+1 at h
      omega
    by_cases em : S.Nonempty
    · have move (a b : X) (ha : a∈S) (hb : b∈S) (ab : a≠b) (l : Q a b ≤ -5)
          (r : row Q u b ≤ row Q u a) : form Q u u ≤ 0 := by
        let y := fun i => u i+u b*diff a b i
        have yz : y b=0 := by simp [y,diff,delta,ab]
        have nz (i : X) : 0 ≤ y i := by
          by_cases q : i=b
          · rw [q,yz]
          simp only [y,diff,delta,if_neg (Ne.symm q),sub_zero]
          split <;> simp <;> linarith [nu i,nu b]
        have m := smaller b hb y nz yz (by
          intro i p
          by_cases q : i=a
          · exact q.symm ▸ ha
          by_cases k : i=b
          · exact k.symm ▸ hb
          exact (mem i).mpr (by simpa [y,diff,delta,Ne.symm q,Ne.symm k] using p))
        have f : 0 ≤ form Q (diff a b) u := by rw [diff_value];linarith
        have j : 0 ≤ form Q (diff a b) (diff a b) := by rw [diff_square,d,d,s b a];linarith
        unfold y at m
        rw [expand Q s] at m
        exact le_trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (nu b)) f))
          (le_trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) j)) m)
      by_cases small : ∃ a∈S,∃ b∈S,a≠b ∧ Q a b ≤ -5
      · obtain ⟨a,ha,b,hb,ab,l⟩ := small
        rcases le_total (row Q u b) (row Q u a) with v|v
        · exact move a b ha hb ab l v
        exact move b a hb ha (Ne.symm ab) (by rwa [s]) v
      obtain ⟨v,nv,sv,⟨j,vj⟩,r⟩ := safe S em (fun a ha b hb ab =>
        lt_of_not_ge (fun l => small ⟨a,ha,b,hb,ab,l⟩))
      let A := positive v
      obtain ⟨x,hx,m⟩ := exists_min_image A (fun i => u i / v i)
        ⟨j,mem_filter.mpr ⟨mem_univ _,vj⟩⟩
      have vx := (mem_filter.mp hx).2
      let t := u x / v x
      have tp : 0 ≤ t := div_nonneg (nu x) (nv x)
      let y := fun i => u i + (-t)*v i
      have nz (i : X) : 0 ≤ y i := by
        by_cases q : v i=0
        · simpa [y,q] using nu i
        have vi := lt_of_le_of_ne (nv i) (Ne.symm q)
        have f : t * v i ≤ u i := (le_div_iff₀ vi).mp (m i (mem_filter.mpr ⟨mem_univ _,vi⟩))
        unfold y;linarith
      have z := smaller x (sv _ vx.ne') y nz (by simp [y,t,div_mul_cancel₀ _ vx.ne']) (by
        intro i l
        apply (mem i).mpr
        unfold y at l
        nlinarith [mul_nonneg tp (nv i)])
      have b (f : X → ℝ) (nf : ∀ i,0≤f i) (cf : ∀ i, 0<f i → i∈S) : form Q v f ≤ 0 := by
        rw [symm Q s]
        apply sum_nonpos
        intro i _
        rcases (nf i).eq_or_lt with q|q
        · simp [←q]
        exact mul_nonpos_of_nonneg_of_nonpos (nf i) (r i (cf _ q))
      have bu := b u nu (fun i => (mem i).mpr)
      have by' := b y nz (by
        intro i l;apply (mem i).mpr;unfold y at l;nlinarith [mul_nonneg tp (nv i)])
      have e : u = fun i => y i + t*v i := by funext i; simp [y]
      have j : form Q v u = form Q v y + t*form Q v v := by
        calc
          _ = form Q u v := symm Q s _ _
          _ = form Q (fun i => y i+t*v i) v := by rw [← e]
          _ = _ := by rw [combine, symm Q s y]
      calc
        _ = form Q (fun i => y i+t*v i) (fun i => y i+t*v i) := by rw [←e]
        _ = form Q y y + t * form Q v u + t * form Q v y := by rw [expand Q s,j];ring
        _ ≤ 0 := add_nonpos (add_nonpos z (mul_nonpos_of_nonneg_of_nonpos tp bu))
          (mul_nonpos_of_nonneg_of_nonpos tp by')
    · exact ih _ nu (by change S.card ≤ _; rw [not_nonempty_iff_eq_empty.mp em];simp)
end
end NCWeight
open Finset
namespace NCWeight
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] {S : Finset X} {Q : X → X → ℝ} {A : X → X → Prop}

structure Local (Q : X → X → ℝ) (S : Finset X) (A : X → X → Prop) : Prop where
  rowval : ∀ x∈S, ∀ y∈S, Q x y=if x=y then -5 else if A x y then 3 else -1
  sym : ∀ {x y}, A x y → A y x
  irr : ∀ x, ¬ A x x
  tri : ∀ {x y z}, A x y → A y z → ¬ A x z
  small : ∀ {x y a b c}, x≠y → a≠b → a≠c → b≠c →
    A x a → A x b → A x c → A y a → A y b → ¬ A y c
  degree : ∀ x∈S, (S.filter (A x)).card≤5

lemma row_sum (g : Local Q S A) (F : Finset X) (sub : F ⊆ S) (x : X) (h : x∈S) :
    row Q (fun i => if i∈F then 1 else 0) x =
      4*((F.filter (A x)).card : ℝ) - (F.card : ℝ) - (if x∈F then 4 else 0) := by
  have e (i : X) (m : i∈F) : Q x i = (if A x i then 4 else 0) - 1 - (if x=i then 4 else 0) := by
    rw [g.rowval _ h _ (sub m)]
    by_cases b : x=i
    · subst i;simp [g.irr];norm_num
    by_cases z : A x i <;> norm_num [b,z]
  simp only [row,mul_ite,mul_one,mul_zero,←sum_filter]
  rw [show univ.filter (fun i => i∈F) = F by ext; simp,sum_congr rfl e,
    sum_sub_distrib,sum_sub_distrib,←sum_filter]
  simp [mul_comm]

lemma safe_block (g : Local Q S A) (F : Finset X) (sub : F⊆S) (big : 4 ≤ F.card)
    (inside : ∀ x∈F, (F.filter (A x)).card ≤ 2)
    (outside : ∀ x∈S, x∉F → (F.filter (A x)).card ≤ 1) : Safe Q S := by
  obtain ⟨a,m⟩ := card_pos.mp (show 0 < F.card by omega)
  refine ⟨fun i => if i∈F then 1 else 0, by intro i;dsimp;split <;> norm_num,
    fun i e => sub (by by_contra b; simp [b] at e),⟨a,by simp [m]⟩,?_⟩
  intro x h
  have br : 4 ≤ (F.card : ℝ) := by exact_mod_cast big
  rw [row_sum g F sub x h]
  split
  · rename_i b
    have : ((F.filter (A x)).card : ℝ) ≤ 2 := by exact_mod_cast inside x b
    linarith
  · rename_i b
    have : ((F.filter (A x)).card : ℝ) ≤ 1 := by exact_mod_cast outside x h b
    linarith

lemma safe_star (g : Local Q S A) (x : X) (h : x∈S)
    (leaf : ∀ y∈S, A x y → ∀ z∈S, A y z → z=x) : Safe Q S := by
  let F := S.filter (A x)
  have sub : F ⊆ S := filter_subset _ _
  have xn : x∉F := fun b => g.irr x (mem_filter.mp b).2
  let r := (F.card:ℝ)+1
  let v := fun i : X => (if i=x then r else 0) + 2*(if i∈F then (1:ℝ) else 0)
  have rp : 0 < r := by unfold r;positivity
  refine ⟨v,?_,?_,⟨x,by simpa [v,xn]⟩,?_⟩
  · intro i;unfold v;split_ifs <;> linarith
  · intro i e;by_contra n
    have a : i≠x := fun b => n (b.symm ▸ h)
    have b : i∉F := fun k => n (sub k)
    simp [v,a,b] at e
  intro i m
  have eq : row Q v i = Q i x * r + 2 * row Q (fun j => if j∈F then 1 else 0) i := by
    simp only [v,row,mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
    simp_rw [mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    split <;> ring
  rw [eq,row_sum g F sub i m,g.rowval _ m _ h]
  have f : (F.card : ℝ) ≤ 5 := by exact_mod_cast (show F.card ≤ 5 from g.degree x h)
  by_cases e : i=x
  · subst i
    have a : F.filter (A x) = F := filter_true_of_mem (fun i m => (mem_filter.mp m).2)
    simp [a,xn,r];linarith
  have emp : F.filter (A i) = ∅ := by
    refine eq_empty_of_forall_notMem fun y u => ?_
    obtain ⟨b,c⟩ := mem_filter.mp u
    have ax := (mem_filter.mp b).2
    exact e (leaf y (sub b) ax i m (g.sym c))
  rw [emp,card_empty,if_neg e]
  by_cases a : A i x
  · have b : i∈F := mem_filter.mpr ⟨m,g.sym a⟩
    simp only [a,b,ite_true,r,Nat.cast_zero]
    linarith
  have b : i∉F := fun m => a (g.sym (mem_filter.mp m).2)
  simp only [a,b,ite_false,r,Nat.cast_zero]
  linarith [Nat.cast_nonneg (α:=ℝ) F.card]

lemma force (g : Local Q S A) (no : ¬Safe Q S)
    (F : Finset X) (u : F⊆S) (b : 4 ≤ F.card)
    (p : ∀ x∈S, (F.filter (A x)).card ≤ 2) :
    ∃ x∈S, x∉F ∧ ∃ a∈F, ∃ b∈F, a≠b ∧ A x a ∧ A x b := by
  by_contra t
  apply no
  apply safe_block g F u b (fun x h => p x (u h))
  intro x hx n
  refine card_le_one.mpr ?_
  intro i m j l
  exact by_contra (fun ne => t ⟨x,hx,n,i,(mem_filter.mp m).1,j,(mem_filter.mp l).1,
    ne,(mem_filter.mp m).2,(mem_filter.mp l).2⟩)

lemma path_bound (g : Local Q S A) {x y z w : X} (a : A x y) (b : A z w) (v : X) :
    (({x,y,z,w} : Finset X).filter (A v)).card ≤ 2 := by
  have one (i j : X) (e : A i j) : (({i,j} : Finset X).filter (A v)).card≤1 := by
    refine card_le_one.mpr ?_
    intro l m k n
    obtain ⟨u,r⟩ := mem_filter.mp m
    obtain ⟨t,s⟩ := mem_filter.mp n
    simp only [mem_insert,mem_singleton] at u t
    rcases u with rfl|rfl <;> rcases t with rfl|rfl
    · rfl
    · exact (g.tri (g.sym r) s e).elim
    · exact (g.tri (g.sym s) r e).elim
    · rfl
  rw [show ({x,y,z,w} : Finset X)={x,y}∪{z,w} by ext;simp;tauto,filter_union]
  exact (card_union_le _ _).trans (Nat.add_le_add (one _ _ a) (one _ _ b))

lemma local_safe (g : Local Q S A) (ne : S.Nonempty) : Safe Q S := by
  by_contra bad
  have ban {x a b : X} (e : A x a) (f : A x b) : ¬A a b := g.tri (g.sym e) f
  have dist {x y : X} (h : A x y) : x≠y := by rintro rfl;exact g.irr _ h
  have four {a b c d : X} (ha : a∈S) (hb : b∈S) (hc : c∈S) (hd : d∈S)
      (ab : A a b) (bc : A b c) (cd : A c d) (ac : a≠c) (bd : b≠d) (ad : a≠d) :
      ∃ x∈S, x∉({a,b,c,d} : Finset X) ∧ (A x a ∧ A x c ∨ A x b ∧ A x d ∨ A x a ∧ A x d) := by
    have n : 4 ≤ ({a,b,c,d} : Finset X).card :=
      (card_eq_four.mpr ⟨a,b,c,d,dist ab,ac,ad,dist bc,bd,dist cd,rfl⟩).ge
    obtain ⟨x,h,t,i,m,j,l,z,r,s⟩ := force g bad {a,b,c,d} (by intro i m; simp at m; grind) n
      (fun x _ => path_bound g ab cd x)
    refine ⟨x,h,t,?_⟩
    have u := ban r s
    have v := ban s r
    simp only [mem_insert,mem_singleton] at m l
    grind
  have noc4 {a b c d : X} (ha : a∈S) (hb : b∈S) (hc : c∈S) (hd : d∈S)
      (ab : A a b) (bc : A b c) (cd : A c d) (da : A d a) (ac : a≠c) (bd : b≠d) : False := by
    obtain ⟨x,hx,n,e⟩ := four ha hb hc hd ab bc cd ac bd (dist (g.sym da))
    simp only [mem_insert,mem_singleton,not_or] at n
    rcases e with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
    · exact g.small ac bd (Ne.symm n.2.1) (Ne.symm n.2.2.2) ab (g.sym da) (g.sym u)
        (g.sym bc) cd (g.sym v)
    · exact g.small bd ac (Ne.symm n.1) (Ne.symm n.2.2.1) (g.sym ab) bc (g.sym u) da (g.sym cd) (g.sym v)
    exact ban v u da
  have noc5 {a b c d e : X} (ha : a∈S) (hb : b∈S) (hc : c∈S) (hd : d∈S) (he : e∈S)
      (ab : A a b) (bc : A b c) (cd : A c d) (de : A d e) (ea : A e a)
      (ac : a≠c) (bd : b≠d) (ad : a≠d) : False := by
    have n : 4 ≤ ({a,b,c,d,e} : Finset X).card := by
      apply le_trans _ (card_le_card (show ({a,b,c,d}:Finset X)⊆{a,b,c,d,e} by intro i m; simp at *; tauto))
      exact (card_eq_four.mpr ⟨a,b,c,d,dist ab,ac,ad,dist bc,bd,dist cd,rfl⟩).ge
    have small (x : X) (_ : x∈S) : (({a,b,c,d,e} : Finset X).filter (A x)).card≤2 := by
      by_contra! t
      obtain ⟨i,j,k,mi,mj,mk,ij,ik,jk⟩ := two_lt_card_iff.mp t
      obtain ⟨u,p⟩ := mem_filter.mp mi
      obtain ⟨v,q⟩ := mem_filter.mp mj
      obtain ⟨w,r⟩ := mem_filter.mp mk
      have := ban p q
      have := ban p r
      have := ban q r
      have := ban q p
      have := ban r p
      have := ban r q
      simp only [mem_insert,mem_singleton] at u v w
      grind
    obtain ⟨x,hx,t,i,m,j,l,z,r,s⟩ := force g bad {a,b,c,d,e} (by intro i m; simp at m; grind) n small
    have y := ban r s
    have y' := ban s r
    simp only [mem_insert,mem_singleton,not_or] at t m l
    have k {f g' h : X} (hf : f∈S) (hg : g'∈S) (hh : h∈S)
        (fg : A f g') (gh : A g' h) (xn : x≠g') (u : A x f) (v : A x h) (fh : f≠h) : False :=
      noc4 hx hf hg hh u fg gh (g.sym v) xn fh
    have := k ha hb hc ab bc t.2.1
    have := k hb hc hd bc cd t.2.2.1
    have := k hc hd he cd de t.2.2.2.1
    have := k hd he ha de ea t.2.2.2.2
    have := k he ha hb ea ab t.1
    grind
  have noPath {a b c d : X} (ha : a∈S) (hb : b∈S) (hc : c∈S) (hd : d∈S)
      (ab : A a b) (bc : A b c) (cd : A c d) (ac : a≠c) (bd : b≠d) : False := by
    have ad : a ≠ d := by rintro rfl;exact g.tri ab bc (g.sym cd)
    obtain ⟨x,hx,n,e⟩ := four ha hb hc hd ab bc cd ac bd ad
    simp only [mem_insert,mem_singleton,not_or] at n
    rcases e with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
    · exact noc4 hx ha hb hc u ab bc (g.sym v) n.2.1 ac
    · exact noc4 hx hb hc hd u bc cd (g.sym v) n.2.2.1 bd
    exact noc5 ha hb hc hd hx ab bc cd (g.sym v) u ac bd ad
  obtain ⟨x,hx,mx⟩ := exists_max_image S (fun i => (S.filter (A i)).card) ne
  apply bad
  apply safe_star g x hx
  intro y hy xy z hz yz
  by_contra zx
  have l : 1 < (S.filter (A x)).card := by
    apply lt_of_lt_of_le _ (mx y hy)
    exact one_lt_card.mpr ⟨x,mem_filter.mpr ⟨hx,g.sym xy⟩,z,mem_filter.mpr ⟨hz,yz⟩,(Ne.symm zx)⟩
  obtain ⟨w,m,n⟩ := exists_mem_ne l y
  obtain ⟨hw,xw⟩ := mem_filter.mp m
  exact noPath hw hx hy hz (g.sym xw) xy yz n (Ne.symm zx)
end
end NCWeight
open Finset
namespace NCPair
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X]

structure Scheme (X : Type*) where
  W : Finset (X → Bool)
  T : (X → Bool) → Finset X
  size : ∀ w∈W, (T w).card=2
  sep : ∀ v∈W, ∀ w∈W, v≠w → ∃ i, (i∈T v ∨ i∈T w) ∧ v i≠w i

namespace Scheme
variable (g : Scheme X)
def bag (U : Finset X) := g.W.filter (fun w => g.T w ⊆ U)
def val (x y : X) := (g.W.filter (fun w => g.T w = {x,y})).card
def tot (U : Finset X) := ∑ x∈U,∑ y∈U,g.val x y

lemma sym (x y : X) : g.val x y=g.val y x := by unfold val;rw [pair_comm]
@[simp] lemma diag (x : X) : g.val x x=0 := by
  apply card_eq_zero.mpr
  refine eq_empty_of_forall_notMem ?_
  intro w h
  obtain ⟨m,e⟩ := mem_filter.mp h
  have := g.size w m
  simp [e] at this

lemma twice (U : Finset X) : g.tot U=2*(g.bag U).card := by
  have c (w) (h : w∈g.W) : (∑ x∈U,∑ y∈U,if g.T w={x,y} then 1 else 0) =
      2*(if g.T w⊆U then 1 else 0) := by
    obtain ⟨a,b,n,e⟩ := card_eq_two.mp (g.size w h)
    have char (x y : X) : (if g.T w={x,y} then 1 else 0 : ℕ)=
        (if a=x then if b=y then 1 else 0 else 0) + (if b=x then if a=y then 1 else 0 else 0) := by
      have eq : g.T w={x,y} ↔ (a=x ∧ b=y) ∨ (b=x ∧ a=y) := by
        rw [e]
        constructor
        · intro r
          have f : a∈({x,y} : Finset X) := by rw [←r];simp
          have t : b∈({x,y} : Finset X) := by rw [←r];simp
          simp only [mem_insert,mem_singleton] at f t
          grind
        rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
        · rfl
        exact pair_comm _ _
      simp only [eq]
      split_ifs <;> grind
    simp_rw [char,sum_add_distrib]
    by_cases f : a∈U <;> by_cases t : b∈U <;>
      simp [e,sum_ite_irrel,f,t,insert_subset_iff]
  simp only [tot,bag,val,card_filter,mul_sum]
  rw [sum_comm (s:=U) (t:=U)]
  simp_rw [show ∀ y, (∑ x∈U,∑ w∈g.W,if g.T w={x,y} then 1 else 0)=
    ∑ w∈g.W,∑ x∈U,if g.T w={x,y} then 1 else 0 from fun y => sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun w h => sum_comm.trans (c w h)

lemma ins (x : X) (U : Finset X) (h : x∉U) :
    g.tot (insert x U) = g.tot U + 2*∑ y∈U,g.val x y := by
  simp only [tot,sum_insert h,g.diag,zero_add,sum_add_distrib]
  rw [sum_congr rfl (show ∀ y∈U,g.val y x=g.val x y from fun y _ => g.sym y x)]
  ring

lemma count (U D : Finset X) (guard : ∀ i∈U, i∉D → ∀ v∈g.W,∀ w∈g.W,v i=w i) :
    g.tot U ≤ 2*2^D.card := by
  rw [g.twice]
  apply Nat.mul_le_mul_left
  have bound : (g.bag U).card ≤ Fintype.card (↥D → Bool) := by
    rw [←card_univ]
    apply card_le_card_of_injOn D.restrict (fun _ _ => mem_univ _)
    intro v hv w hw eq
    obtain ⟨a,b⟩ := mem_filter.mp hv
    obtain ⟨c,d⟩ := mem_filter.mp hw
    by_contra ne
    obtain ⟨i,m,n⟩ := g.sep _ a _ c ne
    by_cases r : i∈D
    · exact n (congrFun eq ⟨i,r⟩)
    exact n (guard i (m.elim (@b i) (@d i)) r _ a _ c)
  simpa using bound

lemma cap (U : Finset X) : g.tot U ≤ 2*2^U.card :=
  g.count U U (fun _ m n => (n m).elim)

lemma cap5 (U : Finset X) (h : U.card=5) : g.tot U ≤ 50 := by
  rw [g.twice]
  have b := FiveTeach.puncture (g.W : Set (X → Bool)) g.T
    (fun w m => (g.size w m).le) (fun _ a _ b => g.sep _ a _ b) U h
  have l : (g.bag U).card ≤ 25 := by simpa [bag] using b
  omega

def slice (x : X) (b : Bool) : Scheme X where
  W := g.W.filter (fun w => w x=b)
  T := g.T
  size := fun w m => g.size w (mem_filter.mp m).1
  sep := fun v m w n => g.sep _ (mem_filter.mp m).1 _ (mem_filter.mp n).1

lemma slice_cap (x : X) (b : Bool) (U : Finset X) (h : x∈U) :
    (g.slice x b).tot U ≤ 2*2^(U.card-1) := by
  rw [←card_erase_of_mem h]
  apply count
  intro i m n v u w t
  have r : i=x := by by_contra p;exact n (mem_erase.mpr ⟨p,m⟩)
  rw [r]
  exact (mem_filter.mp u).2.trans (mem_filter.mp t).2.symm

lemma slice_sum (x : X) (b : Bool) (i j : X) :
    (g.slice x b).val i j + (g.slice x (!b)).val i j = g.val i j := by
  let F := g.W.filter (fun w => g.T w={i,j})
  have r (v : Bool) : (g.slice x v).val i j = (F.filter (fun w => w x=v)).card := by
    unfold val
    congr 1
    ext w
    constructor
    · intro m
      obtain ⟨a,r⟩ := mem_filter.mp m
      obtain ⟨u,t⟩ := mem_filter.mp (show w∈g.W.filter (fun w => w x=v) from a)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨u,r⟩,t⟩
    intro m
    obtain ⟨a,r⟩ := mem_filter.mp m
    obtain ⟨u,t⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨show w∈g.W.filter (fun w => w x=v) from mem_filter.mpr ⟨u,r⟩,t⟩
  rw [r,r]
  change _ = F.card
  rw [card_filter,card_filter,←sum_add_distrib]
  exact (sum_const_nat (m:=1) (fun w _ => by cases b <;> cases w x <;> decide)).trans (mul_one _)

lemma two (x y : X) (n : x≠y) :
    g.tot {x,y} = 2*g.val x y := by
  rw [g.ins _ _ (by simpa using n)]
  simp [tot]

lemma three {x y z : X} (a : x≠y) (b : x≠z) (c : y≠z) :
    g.tot {x,y,z} = 2*(g.val x y + g.val x z + g.val y z) := by
  rw [g.ins _ _ (by simp [a,b]),g.two _ _ c,sum_insert (by simpa using c),sum_singleton]
  ring

lemma four {x y z w : X} (a : x≠y) (b : x≠z) (c : x≠w) (d : y≠z) (e : y≠w) (f : z≠w) :
    g.tot {x,y,z,w} = 2*(g.val x y + g.val x z + g.val x w + g.val y z + g.val y w + g.val z w) := by
  rw [g.ins _ _ (by simp [a,b,c]),g.three d e f,sum_insert (by simp [d,e]),
    sum_insert (by simp [f]),sum_singleton]
  ring

lemma bound (x y : X) : g.val x y ≤ 4 := by
  by_cases a : x=y
  · simp [a]
  have h := g.cap {x,y}
  rw [g.two x y a,card_eq_two.mpr ⟨x,y,a,rfl⟩] at h
  omega

lemma tri {x y z : X} (a : x≠y) (b : x≠z) (c : y≠z) :
    g.val x y+g.val x z+g.val y z ≤ 8 := by
  have h := g.cap {x,y,z}
  rw [g.three a b c,card_eq_three.mpr ⟨x,y,z,a,b,c,rfl⟩] at h
  omega

lemma no_star {x a b c : X} (d : Bool)
    (xa : x≠a) (xb : x≠b) (xc : x≠c) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (m : g.val x a=3) (n : g.val x b=3) (o : g.val x c=3)
    (p : 2 ≤ g.val a b) (q : 2 ≤ g.val a c) (r : 2 ≤ g.val b c)
    (i : 2 ≤ (g.slice x d).val x a) (j : 2 ≤ (g.slice x d).val x b)
    (k : 2 ≤ (g.slice x d).val x c) : False := by
  let A := g.slice x d
  let B := g.slice x (!d)
  have leaf (u v : X) (e : x≠u) (f : x≠v) (l : u≠v) (fl : g.val x u=3)
      (hi : 2 ≤ g.val u v) (s : 2 ≤ A.val x u) (t : 2 ≤ A.val x v) :
      1 ≤ B.val x u ∧ 2 ≤ B.val u v := by
    have h := g.slice_cap x d {x,u,v} (by simp)
    rw [A.three e f l,card_eq_three.mpr ⟨x,u,v,e,f,l,rfl⟩] at h
    have s1 : A.val x u + B.val x u = g.val x u := g.slice_sum x d _ _
    have s2 : A.val u v + B.val u v = g.val u v := g.slice_sum x d _ _
    omega
  obtain ⟨ma,lab⟩ := leaf a b xa xb ab m p i j
  obtain ⟨mb,lbc⟩ := leaf b c xb xc bc n r j k
  obtain ⟨mc,lca⟩ := leaf c a xc xa ac.symm o (by rwa [g.sym]) k i
  rw [B.sym c a] at lca
  have h := g.slice_cap x (!d) {x,a,b,c} (by simp)
  rw [B.four xa xb xc ab ac bc,card_eq_four.mpr ⟨x,a,b,c,xa,xb,xc,ab,ac,bc,rfl⟩] at h
  omega

lemma degree (x : X) (U : Finset X) (l : ∀ y∈U,g.val x y=3)
    (h : ∀ a∈U,∀ b∈U, a≠b → 2 ≤ g.val a b) : U.card≤4 := by
  let F := fun d : Bool => U.filter fun y => 2 ≤ (g.slice x d).val x y
  have lo (d : Bool) : (F d).card ≤ 2 := by
    by_contra! t
    obtain ⟨a,b,c,i,j,k,ab,ac,bc⟩ := two_lt_card_iff.mp t
    obtain ⟨ia,ia'⟩ := mem_filter.mp i
    obtain ⟨jb,jb'⟩ := mem_filter.mp j
    obtain ⟨kc,kc'⟩ := mem_filter.mp k
    have ne (y : X) (m : y∈U) : x≠y := by rintro rfl; have := l _ m;simp at this
    exact g.no_star d (ne _ ia) (ne _ jb) (ne _ kc) ab ac bc (l _ ia) (l _ jb) (l _ kc)
      (h _ ia _ jb ab) (h _ ia _ kc ac) (h _ jb _ kc bc) ia' jb' kc'
  have sub : U ⊆ F false ∪ F true := by
    intro y m
    have r := g.slice_sum x false x y
    rw [Bool.not_false,l _ m] at r
    simp only [F,mem_union,mem_filter,m,true_and]
    omega
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (lo _) (lo _)))

lemma bip {x y a b c : X} (xy : x≠y) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (xa : g.val x a=3) (xb : g.val x b=3) (xc : g.val x c=3)
    (ya : g.val y a=3) (yb : g.val y b=3) (yc : g.val y c=3)
    (p : 2 ≤ g.val x y) (q : 2 ≤ g.val a b) (r : 2 ≤ g.val a c) (s : 2 ≤ g.val b c) :
    False := by
  have dist {i j : X} (h : g.val i j=3) : i≠j := by rintro rfl;simp at h
  have t := g.cap5 {x,y,a,b,c} (by
    rw [card_insert_of_notMem (by simp [xy,dist xa,dist xb,dist xc])]
    rw [card_eq_four.mpr ⟨y,a,b,c,dist ya,dist yb,dist yc,ab,ac,bc,rfl⟩])
  rw [g.ins _ _ (by simp [xy,dist xa,dist xb,dist xc]),
    g.four (dist ya) (dist yb) (dist yc) ab ac bc,
    sum_insert (by simp [dist ya,dist yb,dist yc]),sum_insert (by simp [ab,ac]),
    sum_insert (by simp [bc]),sum_singleton] at t
  omega

end Scheme
end
end NCPair
open Finset
namespace NCPair.Scheme
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] (g : Scheme X)

def quad (U : Finset X) (x y : X) : ℝ :=
  if x∈U ∧ y∈U then 4*(g.val x y : ℝ) - 9 + (if x=y then 4 else 0) else -5

@[simp] lemma diagQ (U : Finset X) (x : X) : g.quad U x x= -5 := by
  by_cases h : x∈U <;> norm_num [quad,h]

lemma symQ (U : Finset X) (x y : X) : g.quad U x y=g.quad U y x := by
  unfold quad
  rw [g.sym]
  simp only [and_comm,eq_comm]

lemma safe (U : Finset X) (h : ∀ x∈U,∀ y∈U,g.val x y≤3) (S : Finset X) (s : S.Nonempty)
    (l : ∀ x∈S,∀ y∈S, x≠y → -5 < g.quad U x y) : NCWeight.Safe (g.quad U) S := by
  let A := fun x y => x∈S ∧ y∈S ∧ g.val x y=3
  have dist {i j : X} (e : A i j) : i≠j := by rintro rfl; have := e.2.2;simp at this
  have lim (x : X) (hx : x∈S) (y : X) (hy : y∈S) (e : x≠y) :
      x∈U ∧ y∈U ∧ 2≤g.val x y ∧ g.val x y≤3 := by
    have k := l _ hx _ hy e
    unfold quad at k
    split at k
    · rename_i z
      refine ⟨z.1,z.2,?_,h _ z.1 _ z.2⟩
      by_contra! t
      have r : (g.val x y:ℝ) ≤ 1 := by exact_mod_cast (show g.val x y ≤ 1 by omega)
      linarith
    exact (lt_irrefl _ k).elim
  have r (x : X) (hx : x∈S) (y : X) (hy : y∈S) (e : x≠y) :=
    (lim x hx y hy e).2.2.1
  apply NCWeight.local_safe (A:=A) _ s
  constructor
  · intro x hx y hy
    by_cases e : x=y
    · subst y; simp
    obtain ⟨u,v,t,b⟩ := lim _ hx _ hy e
    have m : g.val x y=2 ∨ g.val x y=3 := by omega
    rcases m with m|m <;> norm_num [quad,u,v,e,A,hx,hy,m]
  · intro x y a;exact ⟨a.2.1,a.1,(g.sym y x).trans a.2.2⟩
  · intro x p;exact dist p rfl
  · intro x y z a b c
    have k := g.tri (dist a) (dist c) (dist b)
    rw [a.2.2,b.2.2,c.2.2] at k
    omega
  · intro x y a b c xy ab ac bc xa xb xc ya yb yc
    exact g.bip xy ab ac bc xa.2.2 xb.2.2 xc.2.2 ya.2.2 yb.2.2 yc.2.2
      (r _ xa.1 _ ya.1 xy) (r _ xa.2.1 _ xb.2.1 ab)
      (r _ xa.2.1 _ xc.2.1 ac) (r _ xb.2.1 _ xc.2.1 bc)
  intro x _
  have mem (p : X → Prop) (a : X) (h : a∈S.filter p) : a∈S ∧ p a := mem_filter.mp h
  refine le_trans (g.degree x _ ?_ ?_) (by decide)
  · intro y m;exact (mem (A x) _ m).2.2.2
  intro a ha b hb
  exact r _ (mem (A x) _ ha).1 _ (mem (A x) _ hb).1

lemma main (U : Finset X) (h : ∀ x∈U,∀ y∈U,g.val x y≤3) :
    4*g.tot U + 4*U.card ≤ 9*U.card^2 := by
  let w := fun i => if i∈U then (1:ℝ) else 0
  have k := NCWeight.max_support (g.quad U) (g.symQ U) (g.diagQ U) (g.safe U h)
    w (by intro i;unfold w;split <;> norm_num)
  have eq : NCWeight.form (g.quad U) w w =
      4*(g.tot U : ℝ) + 4*(U.card:ℝ) - 9*(U.card:ℝ)^2 := by
    simp only [NCWeight.form,NCWeight.row,w,ite_mul,one_mul,zero_mul,mul_ite,mul_one,mul_zero,
      ←sum_filter,show univ.filter (fun x => x∈U)=U by ext;simp]
    have row (x : X) (m : x∈U) : ∑ y∈U,g.quad U x y =
        4*∑ y∈U,(g.val x y:ℝ) - (U.card:ℝ)*9 + 4 := by
      rw [sum_congr rfl (show ∀ y∈U,g.quad U x y=
        4*(g.val x y : ℝ) - 9 + (if x=y then 4 else 0) from
          fun y j => by simp [quad,m,j]),sum_add_distrib,sum_sub_distrib,←mul_sum]
      simp [m]
    rw [sum_congr rfl row,sum_add_distrib,sum_sub_distrib,←mul_sum]
    simp only [sum_const,nsmul_eq_mul,tot,Nat.cast_sum]
    ring
  rw [eq] at k
  exact_mod_cast sub_nonpos.mp k

lemma delete (x y : X) (xy : x≠y) (large : g.val x y=4) (U : Finset X)
    (hx : x∉U) (hy : y∉U) :
    g.tot (insert x (insert y U)) ≤ g.tot U + 8*U.card + 8 := by
  rw [g.ins _ _ (by simp [xy,hx]),g.ins _ _ hy,sum_insert hy,large]
  have lim (z : X) (m : z∈U) : g.val x z + g.val y z ≤ 4 := by
    have u := g.tri xy (fun e => hx (e.symm ▸ m)) (fun e => hy (e.symm ▸ m))
    omega
  have k := sum_le_sum lim
  rw [sum_add_distrib,sum_const,smul_eq_mul] at k
  omega

lemma all (U : Finset X) (n : 3 ≤ U.card) : 4*g.tot U + 4*U.card ≤ 9*U.card^2 := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases lo : U.card ≤ 4
    · have z := g.cap U
      have : U.card=3 ∨ U.card=4 := by omega
      rcases this with a|a <;> rw [a] at z ⊢ <;> omega
    by_cases h : ∀ x∈U,∀ y∈U,g.val x y≤3
    · exact g.main U h
    push Not at h
    obtain ⟨x,hx,y,hy,v⟩ := h
    have w : g.val x y=4 := by have := g.bound x y;omega
    have xy : x≠y := by rintro rfl;simp at v
    let V := (U.erase x).erase y
    have ym : y∈U.erase x := mem_erase.mpr ⟨xy.symm,hy⟩
    have card : U.card=V.card+2 := by
      unfold V
      rw [card_erase_of_mem ym,card_erase_of_mem hx];omega
    have sub : V⊂U := ssubset_iff_of_subset ((erase_subset _ _).trans (erase_subset _ _)) |>.mpr
      ⟨x,hx,fun m => notMem_erase _ _ (mem_of_mem_erase m)⟩
    have a := ih V sub (by omega)
    have d := g.delete x y xy w V (fun m => notMem_erase _ _ (mem_of_mem_erase m)) (notMem_erase _ _)
    have j : insert x (insert y V)=U := by
      unfold V
      rw [insert_erase ym,insert_erase hx]
    rw [j] at d
    rw [card]
    nlinarith
end
end NCPair.Scheme

theorem no_clash_teaching_two_quadratic_bound {X : Type*} [Fintype X] (H : Set (X → Bool))
    (T : (X → Bool) → Finset X) (n : 3 ≤ Fintype.card X)
    (ht : ∀ h ∈ H, (T h).card ≤ 2)
    (hn : ∀ g ∈ H, ∀ h ∈ H, g ≠ h → ∃ x, (x ∈ T g ∨ x ∈ T h) ∧ g x ≠ h x) :
    8*H.ncard + 4*Fintype.card X ≤ 9*(Fintype.card X)^2 := by
  classical
  have key (h : X → Bool) : ∃ A : Finset X,h∈H → T h⊆A ∧ A.card=2 := by
    by_cases m : h∈H
    · obtain ⟨A,s,_,z⟩ := exists_subsuperset_card_eq (subset_univ _) (ht _ m)
        (by rw [card_univ];omega)
      exact ⟨A,fun _ => ⟨s,z⟩⟩
    exact ⟨∅,fun e => (m e).elim⟩
  choose V v using key
  let g : NCPair.Scheme X := ⟨H.toFinset,V,fun h m => (v h (Set.mem_toFinset.mp m)).2,by
    intro a ha b hb ne
    obtain ⟨x,u,d⟩ := hn _ (Set.mem_toFinset.mp ha) _ (Set.mem_toFinset.mp hb) ne
    exact ⟨x,u.imp (@(v a (Set.mem_toFinset.mp ha)).1 x) (@(v b (Set.mem_toFinset.mp hb)).1 x),d⟩⟩
  have h := g.all univ (by simpa using n)
  have r : g.bag univ = H.toFinset := by simp [NCPair.Scheme.bag,g]
  have k : H.toFinset.card = H.ncard := by rw [←Set.ncard_coe_finset,Set.coe_toFinset]
  rw [g.twice,r,k,card_univ] at h
  omega
