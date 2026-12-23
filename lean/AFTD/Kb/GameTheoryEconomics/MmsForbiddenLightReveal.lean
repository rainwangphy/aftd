import AFTD.Prelude

/-!
# mms_forbidden_light_reveal

Topic: fair_division   Node: 12cdfa5959ec

Provenance: helper lemma. OP-4106, session 4 of subadditive_half_mms. Derived here for the protected loss argument in state/campaigns/subadditive_half_mms/session4.md. Compare arXiv:2612.31277 §4, arXiv:1904.02595 and arXiv:2610.29044 on direct products and arXiv:2203.13379 on spread families.

There are r ≤ q+1 coordinates and q ≥ 100 symbols. A label specifies a coordinate and a symbol. R is a symmetric set of forbidden pairs of labels on different coordinates, listed in both orders. Every label has at most D forbidden partners. Let V consist of all words avoiding all pairs in R. Assume 1000D ≤ q and 8(D+1) log(q+1) ≤ q, with natural log. There is a property Q of a set of remaining coordinates and a family of words. It holds at the root with all coordinates and V and after any one coordinate and symbol are fixed, with this coordinate removed. Whenever Q holds and both sets are nonempty we can choose a remaining coordinate so every symbol slice has size at most 2/q times the parent size and satisfies Q with this coordinate removed. Each single-symbol slice of V has size at most 1.01/q times |V| and each two-symbol slice at different coordinates at most 4/q² times |V|.
-/

set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
namespace MmsNetwork
noncomputable section
open Finset Classical

variable {I : Type} [Fintype I] [DecidableEq I] {q : ℕ} [NeZero q]
abbrev Word (I : Type) (q : ℕ) := I → Fin q
abbrev Lists (I : Type) (q : ℕ) := I → Finset (Fin q)
abbrev Label (I : Type) (q : ℕ) := I × Fin q

structure Net (I : Type) (q : ℕ) (D : ℕ) where
  adj : I → Fin q → Finset (Label I q)
  sym : ∀ i a j b, (j,b) ∈ adj i a → (i,a) ∈ adj j b
  ne : ∀ i a j b, (j,b) ∈ adj i a → i ≠ j
  deg : ∀ i a, (adj i a).card ≤ D

def mass (G : Finset (Word I q)) : ℝ := G.card
def fiber (G : Finset (Word I q)) (i : I) (a : Fin q) := G.filter fun x => x i = a

lemma msmono {G H : Finset (Word I q)} (s : G ⊆ H) : mass G ≤ mass H := by
  unfold mass
  exact_mod_cast card_le_card s

lemma mpos (G : Finset (Word I q)) : 0 ≤ mass G := by unfold mass; positivity

lemma masssum (G : Finset (Word I q)) (i : I) :
    ∑ a, mass (fiber G i a) = mass G := by
  have s : G.card = ∑ a, (G.filter fun x => x i = a).card :=
    card_eq_sum_card_fiberwise (f := fun x : Word I q => x i) (fun _ _ => mem_univ _)
  unfold mass fiber
  exact_mod_cast s.symm

variable {D : ℕ}
namespace Net
variable (N : Net I q D)

def domain (S : Finset I) (B : Lists I q) (u : Word I q) :=
  univ.filter fun x : Word I q =>
    (∀ i, i ∉ S → x i = u i) ∧ (∀ i ∈ S, x i ∉ B i) ∧
      ∀ i ∈ S, ∀ j ∈ S, (j,x j) ∉ N.adj i (x i)

lemma mem_dom {S : Finset I} {B : Lists I q} {u x : Word I q} :
    x ∈ N.domain S B u ↔ (∀ i, i ∉ S → x i = u i) ∧ (∀ i ∈ S, x i ∉ B i) ∧
      ∀ i ∈ S, ∀ j ∈ S, (j,x j) ∉ N.adj i (x i) := by
  simp [domain]

lemma project (S : Finset I) (B : Lists I q) (u : Word I q)
    (i : I) (b : Fin q) :
    fiber (N.domain S B u) i b ⊆ N.domain (S.erase i) B (Function.update u i b) := by
  intro x hx
  obtain ⟨m,e⟩ := mem_filter.mp hx
  obtain ⟨f,g,h⟩ := N.mem_dom.mp m
  apply N.mem_dom.mpr
  refine ⟨?_,fun j hj => g _ (mem_of_mem_erase hj),
    fun j hj k hk => h _ (mem_of_mem_erase hj) _ (mem_of_mem_erase hk)⟩
  intro j hj
  by_cases ji : j=i
  · subst j
    simpa using e
  rw [Function.update_of_ne ji]
  exact f j (fun t => hj (mem_erase.mpr ⟨ji,t⟩))

lemma insert_bound (S : Finset I) (B : Lists I q) (u : Word I q)
    (i : I) (hi : i ∈ S) (a b : Fin q) (ha : a ∉ B i)
    (p : ℝ) (pos : 0 ≤ p)
    (h : ∀ j ∈ S.erase i, ∀ c,
      mass (fiber (N.domain (S.erase i) B (Function.update u i b)) j c) ≤
        p * mass (N.domain (S.erase i) B (Function.update u i b))) :
    (1-D*p) * mass (N.domain (S.erase i) B (Function.update u i b)) ≤
      mass (fiber (N.domain S B u) i a) := by
  let T := N.domain (S.erase i) B (Function.update u i b)
  let R := (N.adj i a).filter fun l => l.1 ∈ S.erase i
  let bad := R.biUnion fun l => fiber T l.1 l.2
  have ub : mass bad ≤ D * (p * mass T) := by
    have c : R.card ≤ D := (card_filter_le _ _).trans (N.deg i a)
    have r : mass bad ≤ ∑ l ∈ R, mass (fiber T l.1 l.2) := by
      unfold mass
      exact_mod_cast (card_biUnion_le (s:=R) (t:=fun l => fiber T l.1 l.2))
    have t := r.trans (sum_le_sum (fun l hl => h _ (mem_filter.mp hl).2 _))
    rw [sum_const,nsmul_eq_mul] at t
    exact t.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast c)
      (mul_nonneg pos (mpos _)))
  let f (x : Word I q) := Function.update x i a
  have old {x} (m : x ∈ T) : x i = b := by
    simpa using (N.mem_dom.mp m).1 i (notMem_erase _ _)
  have back {x} (m : x ∈ T) : Function.update (f x) i b = x := by
    rw [← old m]
    simp [f]
  have inj : Set.InjOn f (↑(T \ bad) : Set (Word I q)) := by
    intro x hx y hy e
    exact (back (mem_sdiff.mp hx).1).symm.trans
      ((congrArg (fun z => Function.update z i b) e).trans (back (mem_sdiff.mp hy).1))
  have maps : Set.MapsTo f (↑(T \ bad) : Set (Word I q)) (fiber (N.domain S B u) i a) := by
    intro x hx
    obtain ⟨m,no⟩ := mem_sdiff.mp hx
    obtain ⟨fix,left,legal⟩ := N.mem_dom.mp m
    have ok (j) (hj : j ∈ S) (ne : j ≠ i) : (j,x j) ∉ N.adj i a := by
      intro r
      apply no
      exact mem_biUnion.mpr ⟨(j,x j),mem_filter.mpr ⟨r,mem_erase.mpr ⟨ne,hj⟩⟩,
        mem_filter.mpr ⟨m,rfl⟩⟩
    refine mem_filter.mpr ⟨N.mem_dom.mpr ⟨?_,?_,?_⟩,Function.update_self _ _ _⟩
    · intro j hj
      have ne : j ≠ i := fun e => hj (e.symm ▸ hi)
      simpa only [f,Function.update_of_ne ne] using fix j (fun e => hj (mem_of_mem_erase e))
    · intro j hj
      by_cases ne : j = i
      · subst j; simpa only [f,Function.update_self] using ha
      simpa only [f,Function.update_of_ne ne] using left j (mem_erase.mpr ⟨ne,hj⟩)
    intro j hj k hk v
    have ne := N.ne _ _ _ _ v
    by_cases ji : j=i
    · subst j
      simp only [f,Function.update_self,Function.update_of_ne ne.symm] at v
      exact ok k hk ne.symm v
    by_cases ki : k=i
    · subst k
      simp only [f,Function.update_self,Function.update_of_ne ji] at v
      exact ok j hj ji (N.sym _ _ _ _ v)
    simp only [f,Function.update_of_ne ji,Function.update_of_ne ki] at v
    exact legal j (mem_erase.mpr ⟨ji,hj⟩) k (mem_erase.mpr ⟨ki,hk⟩) v
  have z : (T \ bad).card ≤ (fiber (N.domain S B u) i a).card :=
    card_le_card_of_injOn f maps inj
  have t : T.card ≤ (fiber (N.domain S B u) i a).card + bad.card :=
    Nat.sub_le_iff_le_add.mp ((le_card_sdiff bad T).trans z)
  have rl : mass T ≤ mass (fiber (N.domain S B u) i a) + mass bad := by
    unfold mass
    exact_mod_cast t
  change (1-D*p)*mass T ≤ _
  linarith only [rl,ub]


lemma fiber_bound (deg : 1000*D ≤ q) (S : Finset I) (B : Lists I q)
    (low : ∀ j ∈ S, 4*(B j).card ≤ q) (u : Word I q) (i : I) (hi : i ∈ S) (b : Fin q) :
    mass (fiber (N.domain S B u) i b) ≤ (2/(q:ℝ)) * mass (N.domain S B u) ∧
    998/1000 * ((q:ℝ) - (B i).card) * mass (N.domain (S.erase i) B (Function.update u i b)) ≤
      mass (N.domain S B u) := by
  induction S using Finset.strongInductionOn generalizing u i b with
  | _ S ih =>
    let G := N.domain S B u
    let T := N.domain (S.erase i) B (Function.update u i b)
    have pq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
    have f (j) (hj : j ∈ S.erase i) (c) :
        mass (fiber T j c) ≤ (2/(q:ℝ)) * mass T :=
      (ih _ (erase_ssubset hi) (fun k hk => low k (mem_of_mem_erase hk)) _ j hj c).1
    have coef : (998:ℝ)/1000 ≤ 1 - (D:ℝ) * (2/(q:ℝ)) := by
      have h : 1000*(D:ℝ) ≤ q := by exact_mod_cast deg
      field_simp
      linarith
    have a (z) (hz : z ∈ (B i)ᶜ) :
        (998:ℝ)/1000 * mass T ≤ mass (fiber G i z) :=
      (mul_le_mul_of_nonneg_right coef (mpos _)).trans
        (N.insert_bound S B u i hi z b (mem_compl.mp hz) _ (by positivity) f)
    have le := (sum_le_sum a).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => mpos _))
    rw [masssum,sum_const,nsmul_eq_mul,card_compl,Fintype.card_fin,
      Nat.cast_sub (by simpa using card_le_univ (B i))] at le
    have c : 998/1000 * ((q:ℝ) - (B i).card) * mass T ≤ mass G := by
      linarith only [le]
    refine ⟨(msmono (N.project _ _ _ _ _)).trans ?_,c⟩
    have little : 4*((B i).card:ℝ) ≤ q := by exact_mod_cast low i hi
    have enough : (q:ℝ)/2 ≤ 998/1000 * ((q:ℝ) - (B i).card) := by
      linarith only [little,pq]
    have z := (mul_le_mul_of_nonneg_right enough (mpos T)).trans c
    change mass T ≤ (2/(q:ℝ))*mass G
    field_simp
    linarith only [z]

def nextBan (B : Lists I q) (i : I) (a : Fin q) (j : I) :=
  B j ∪ (univ.filter fun b => (j,b) ∈ N.adj i a)

lemma child (S : Finset I) (B : Lists I q) (u : Word I q)
    (i : I) (hi : i ∈ S) (a : Fin q) (ha : a ∉ B i) :
    fiber (N.domain S B u) i a =
      N.domain (S.erase i) (N.nextBan B i a) (Function.update u i a) := by
  ext x
  constructor
  · intro h
    have r := N.mem_dom.mp (N.project S B u i a h)
    refine N.mem_dom.mpr ⟨r.1,?_,r.2.2⟩
    intro j hj m
    rcases mem_union.mp m with v|v
    · exact r.2.1 j hj v
    have z := (N.mem_dom.mp (mem_filter.mp h).1).2.2 i hi j (mem_of_mem_erase hj)
    rw [(mem_filter.mp h).2] at z
    exact z (mem_filter.mp v).2
  intro h
  obtain ⟨fix,left,legal⟩ := N.mem_dom.mp h
  have xi : x i = a := by simpa using fix i (notMem_erase _ _)
  have no (j) (hj : j ∈ S) (ne : j ≠ i) : (j,x j) ∉ N.adj i (x i) := by
    rw [xi]
    exact fun v => left _ (mem_erase.mpr ⟨ne,hj⟩)
      (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,v⟩))
  refine mem_filter.mpr ⟨N.mem_dom.mpr ⟨?_,?_,?_⟩,xi⟩
  · intro j hj
    have ne : j ≠ i := fun e => hj (e.symm ▸ hi)
    simpa only [Function.update_of_ne ne] using fix j (fun v => hj (mem_of_mem_erase v))
  · intro j hj
    by_cases e : j=i
    · rwa [e,xi]
    exact fun v => left _ (mem_erase.mpr ⟨e,hj⟩) (mem_union_left _ v)
  intro j hj k hk v
  have ne := N.ne _ _ _ _ v
  by_cases ji : j=i
  · subst j; exact no k hk ne.symm v
  by_cases ki : k=i
  · subst k; exact no j hj ji (N.sym _ _ _ _ v)
  exact legal _ (mem_erase.mpr ⟨ji,hj⟩) _ (mem_erase.mpr ⟨ki,hk⟩) v

lemma increment (S : Finset I) (i : I) (a : Fin q) :
    ∑ j ∈ S, (univ.filter fun b : Fin q => (j,b) ∈ N.adj i a).card ≤ D := by
  have e (j : I) :
      (univ.filter fun b : Fin q => (j,b) ∈ N.adj i a).card ≤
        ((N.adj i a).filter fun l => l.1 = j).card := by
    apply card_le_card_of_injOn (fun b => (j,b))
    · exact fun b hb => mem_filter.mpr ⟨(mem_filter.mp hb).2,rfl⟩
    exact fun _ _ _ _ h => (Prod.mk.inj h).2
  refine (sum_le_sum (s:=S) fun j _ => e j).trans ?_
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => Nat.zero_le _))
  rw [←card_eq_sum_card_fiberwise (f:=Prod.fst) (s:=N.adj i a) (t:=univ) (fun _ _ => mem_univ _)]
  exact N.deg i a


def price (D : ℕ) (m : ℕ) := Real.exp (m / (2*((D:ℝ)+1)))

lemma price_one : price D 0 = 1 := by simp [price]
lemma price_pos (m : ℕ) : 0 < price D m := Real.exp_pos _
lemma price_mono {m k : ℕ} (h : m ≤ k) : price D m ≤ price D k := by
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

lemma price_growth (m k : ℕ) (h : k ≤ D) :
    price D (m+k) ≤ price D m + price D m / ((D:ℝ)+1) * k := by
  let x := (k:ℝ)/(2*((D:ℝ)+1))
  have hx : 0 ≤ x := by unfold x; positivity
  have xm : x ≤ 1/2 := by
    have : (k:ℝ) ≤ D := by exact_mod_cast h
    unfold x
    field_simp
    linarith
  have e : Real.exp x ≤ 1 + 2*x := by
    have a : 1 - x ≤ (Real.exp x)⁻¹ := by
      rw [← Real.exp_neg]
      linarith only [Real.add_one_le_exp (-x)]
    have t : (1-x) * Real.exp x ≤ 1 := by
      simpa using mul_le_mul_of_nonneg_right a (Real.exp_pos x).le
    exact le_of_mul_le_mul_left (show (1-x) * Real.exp x ≤ (1-x)*(1+2*x) by
      nlinarith only [t,mul_nonneg hx (sub_nonneg.mpr xm)]) (by linarith)
  have add : price D (m+k) = price D m * Real.exp x := by
    simp [price,x,add_div,Real.exp_add]
  rw [add]
  apply le_trans (mul_le_mul_of_nonneg_left e (price_pos m).le)
  unfold x
  exact le_of_eq (by field_simp <;> ring)

def room (D : ℕ) (S : Finset I) (B : Lists I q) :=
  ∑ j ∈ S, price D (B j).card

lemma low (size : 8*((D:ℝ)+1)*Real.log ((q:ℝ)+1) ≤ q)
    {S : Finset I} {B : Lists I q} (cost : room D S B ≤ (q:ℝ)+1)
    (j) (hj : j ∈ S) : 4*(B j).card ≤ q := by
  have u := (single_le_sum (f:=fun k => price D (B k).card)
    (fun k _ => (price_pos _).le) hj).trans cost
  have v := Real.log_le_log (price_pos _) u
  rw [price,Real.log_exp] at v
  have w := (div_le_iff₀ (by positivity : 0 < 2*((D:ℝ)+1))).mp v
  exact_mod_cast (show (4:ℝ)*(B j).card ≤ q by linarith only [w,size])

lemma pay (S : Finset I) (B : Lists I q) (i : I) (hi : i ∈ S)
    (top : ∀ j ∈ S, (B j).card ≤ (B i).card) (a : Fin q) :
    room D (S.erase i) (N.nextBan B i a) ≤ room D S B := by
  let delta (j) := (univ.filter fun b : Fin q => (j,b) ∈ N.adj i a).card
  let w := price D (B i).card / ((D:ℝ)+1)
  have d : ∑ j ∈ S.erase i, delta j ≤ D := N.increment _ _ _
  have non : 0 ≤ w := div_nonneg (price_pos _).le (by positivity)
  have h (j) (hj : j ∈ S.erase i) :
      price D (N.nextBan B i a j).card ≤ price D (B j).card + w * (delta j:ℝ) := by
    have jle : delta j ≤ D := (single_le_sum (f:=delta) (fun _ _ => Nat.zero_le _) hj).trans d
    have v := price_growth (B j).card _ jle
    exact ((price_mono (D:=D) (card_union_le _ _)).trans v).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (price_mono (top j (mem_of_mem_erase hj))) (by positivity))
        (by positivity)))
  have le := sum_le_sum h
  rw [sum_add_distrib,←mul_sum,←Nat.cast_sum] at le
  refine le.trans ?_
  unfold room
  rw [←sum_erase_add _ _ hi]
  apply add_le_add le_rfl
  have k : ((∑ j ∈ S.erase i, delta j):ℝ) ≤ (D:ℝ) + 1 :=
    (show ((∑ j ∈ S.erase i, delta j):ℝ) ≤ D by exact_mod_cast d).trans (by linarith)
  rw [Nat.cast_sum]
  apply (mul_le_mul_of_nonneg_left k non).trans
  exact (div_mul_cancel₀ _ (by positivity : (D:ℝ)+1 ≠ 0)).le

def admissible (S : Finset I) (G : Finset (Word I q)) : Prop :=
  G = ∅ ∨ ∃ B u, room D S B ≤ (q:ℝ)+1 ∧ G = N.domain S B u

lemma next_step (deg : 1000*D ≤ q) (size : 8*((D:ℝ)+1)*Real.log ((q:ℝ)+1) ≤ q)
    (S : Finset I) (G : Finset (Word I q))
    (ready : N.admissible S G) (ns : S.Nonempty) (ng : G.Nonempty) :
    ∃ i ∈ S, ∀ a,
      mass (fiber G i a) ≤ (2/(q:ℝ)) * mass G ∧ N.admissible (S.erase i) (fiber G i a) := by
  obtain ⟨B,u,cost,rfl⟩ := ready.resolve_left ng.ne_empty
  obtain ⟨i,hi,max⟩ := exists_max_image S (fun i => (B i).card) ns
  refine ⟨i,hi,fun a => ⟨(N.fiber_bound deg S B (low size cost) u i hi a).1,?_⟩⟩
  by_cases bad : a ∈ B i
  · left
    apply eq_empty_of_forall_notMem
    intro x hx
    have h := (N.mem_dom.mp (mem_filter.mp hx).1).2.1 _ hi
    rw [(mem_filter.mp hx).2] at h
    exact h bad
  exact Or.inr ⟨_,_,(N.pay _ _ i hi max a).trans cost,N.child _ _ _ i hi a bad⟩

def allowed := N.domain univ (fun _ => ∅) (fun _ => 0)

lemma fresh (count : Fintype.card I ≤ q+1) :
    room D (univ : Finset I) (fun _ => (∅ : Finset (Fin q))) ≤ (q:ℝ)+1 := by
  simpa [room,price_one] using (show (Fintype.card I:ℝ) ≤ (q:ℝ)+1 by exact_mod_cast count)

lemma ready (count : Fintype.card I ≤ q+1) : N.admissible univ N.allowed :=
  Or.inr ⟨_,_,fresh count,rfl⟩

lemma ready_slice (count : Fintype.card I ≤ q+1) (i : I) (a : Fin q) :
    N.admissible (univ.erase i) (fiber N.allowed i a) := by
  exact Or.inr ⟨_,_,(N.pay univ (fun _ => ∅) i (mem_univ _) (by simp) a).trans (fresh count),
    N.child _ _ _ i (mem_univ _) a (notMem_empty _)⟩

end Net
end
end MmsNetwork


namespace MmsNetwork.Net
noncomputable section
open Finset Classical
variable {I : Type} [Fintype I] [DecidableEq I] {q D : ℕ} [NeZero q]
variable (N : Net I q D)

lemma star (deg : 1000*D ≤ q) (i : I) (a : Fin q) :
    mass (fiber N.allowed i a) ≤ (101/100)/(q:ℝ)*mass N.allowed ∧
    mass (fiber N.allowed i a) ≤ 2/(q:ℝ)*mass N.allowed := by
  let B : Lists I q := fun _ => ∅
  let u : Word I q := fun _ => 0
  have e := N.fiber_bound deg univ B (by simp [B]) u i (mem_univ _) a
  have w := msmono (N.project univ B u i a)
  have z := e.2
  simp only [B,card_empty,Nat.cast_zero,sub_zero] at z w
  refine ⟨?_,e.1⟩
  have pq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have np := mpos (fiber N.allowed i a)
  have h : 998/1000 * (q:ℝ) * mass (fiber N.allowed i a) ≤ mass N.allowed :=
    (mul_le_mul_of_nonneg_left w (by positivity)).trans z
  field_simp
  nlinarith only [h,mul_nonneg pq.le np]

lemma two (deg : 1000*D ≤ q) (i : I) (a : Fin q) (j : I) (b : Fin q) (ji : j ≠ i) :
    mass (fiber (fiber N.allowed i a) j b) ≤ 4/(q:ℝ)^2*mass N.allowed := by
  let B : Lists I q := fun _ => ∅
  let u : Word I q := fun _ => 0
  have pq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have c := N.child univ B u i (mem_univ _) a (notMem_empty _)
  have d := N.fiber_bound deg (univ.erase i) (N.nextBan B i a) (by
    intro k _
    have h := N.increment {k} i a
    rw [sum_singleton] at h
    simp only [nextBan,B,empty_union]
    omega) (Function.update u i a) j (mem_erase.mpr ⟨ji,mem_univ _⟩) b
  change fiber N.allowed i a = _ at c
  have e := d.1
  rw [←c] at e
  apply e.trans
  rw [show 4/(q:ℝ)^2 = 2/q*(2/q) by ring, mul_assoc]
  exact mul_le_mul_of_nonneg_left (N.star deg i a).2 (by positivity)
end
end MmsNetwork.Net

theorem mms_forbidden_light_reveal (r q D : ℕ) (hq : 100 ≤ q) (hr : r ≤ q+1)
    (deg : 1000*D ≤ q) (size : 8*((D:ℝ)+1)*Real.log ((q:ℝ)+1) ≤ q)
    (R : Finset ((Fin r × Fin q) × (Fin r × Fin q)))
    (sep : ∀ e ∈ R, e.1.1 ≠ e.2.1)
    (sym : ∀ e ∈ R, (e.2,e.1) ∈ R)
    (bound : ∀ l, (R.filter fun e => e.1 = l).card ≤ D)
    (V : Finset (Fin r → Fin q)) (valid : ∀ x, x ∈ V ↔ ∀ i j, ((i,x i),(j,x j)) ∉ R) :
    ∃ Q : Finset (Fin r) → Finset (Fin r → Fin q) → Prop,
      Q Finset.univ V ∧
      (∀ i a, Q (Finset.univ.erase i) (V.filter fun x => x i = a)) ∧
      (∀ S G, Q S G → S.Nonempty → G.Nonempty →
        ∃ i ∈ S, ∀ a, ((G.filter fun x => x i = a).card:ℝ) ≤ 2/q * G.card ∧
          Q (S.erase i) (G.filter fun x => x i = a)) ∧
      (∀ i a, ((V.filter fun x => x i = a).card:ℝ) ≤ (101/100)/q * V.card) ∧
      (∀ i a j b, j ≠ i →
        (((V.filter fun x => x i = a).filter fun x => x j = b).card:ℝ) ≤ 4/q^2 * V.card) := by
  classical
  haveI : NeZero q := ⟨by omega⟩
  let adj (i : Fin r) (a : Fin q) := Finset.univ.filter fun l => ((i,a),l) ∈ R
  have e (i a l) : l ∈ adj i a ↔ ((i,a),l) ∈ R := by simp [adj]
  let N : MmsNetwork.Net (Fin r) q D := {
    adj := adj
    sym := fun i a j b h => (e _ _ _).mpr (sym _ ((e _ _ _).mp h))
    ne := fun i a j b h => sep _ ((e _ _ _).mp h)
    deg := by
      intro i a
      refine le_trans ?_ (bound (i,a))
      apply Finset.card_le_card_of_injOn (fun l => ((i,a),l))
      · exact fun l hl => Finset.mem_filter.mpr ⟨(e _ _ _).mp hl,rfl⟩
      exact fun _ _ _ _ h => (Prod.mk.inj h).2
  }
  have eq : V = N.allowed := by
    ext x
    rw [valid]
    simp [MmsNetwork.Net.allowed,MmsNetwork.Net.domain,N,e]
  have count : Fintype.card (Fin r) ≤ q+1 := by simpa using hr
  rw [eq]
  exact ⟨N.admissible,N.ready count,N.ready_slice count,N.next_step deg size,
    fun i a => (N.star deg i a).1,N.two deg⟩
