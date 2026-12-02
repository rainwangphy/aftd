import AFTD.Prelude
import AFTD.Kb.Tcs.TwoCutEdgeBoundFromTerminalPartitionCharge
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.Tcs.DCutForcingMergesSharpEdgeBound
import AFTD.Kb.Tcs.DCutFullForcingCertificateImmuneAndDensity
import AFTD.Kb.Tcs.GraphIsDCut
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Weight

/-!
# two_immune_terminal_charge_from_weighted_simple_graph_bound

Topic: graphs   Node: 61756b3667e2

Provenance: helper lemma. Original reduction toward Question 1 of arXiv:2611.26556. https://arxiv.org/html/2611.26556v1

Take a 2-immune graph and a vertex labeling with k occupied labels for which no pair of occupied labels can be merged to save 30 in the doubled partition charge. Suppose every simple graph on k labels with a choice of at most one boosted direction per edge, in which each nontrivial two-coloring has a vertex of boosted crossing load at least three, satisfies 7e+4b≥15(k−1), where e counts edges and b counts boosts. Then the original partition charge is at least 6|V|+30(k−1).
-/

open Finset
namespace ImmunePacking2092
variable {I : Type*} [Fintype I]
def load (A : I → I → ℕ) (s : I → Bool) (x : I) := ∑ y, if s y ≠ s x then A x y else 0
def total (A : I → I → ℕ) := ∑ x, ∑ y, A x y
def mixed (s : I → Bool) := (∃ i, s i = true) ∧ (∃ i, s i = false)
def obstructs (A D : I → I → ℕ) := ∀ s : I → Bool, mixed s →
  ∃ x, 3 ≤ load (fun i j => A i j + D i j) s x
def blocks (A : I → I → ℕ) (s : I → Bool) (x y : I) :=
  load A s x = 2 ∧ s y ≠ s x ∧ 0 < A x y
instance (A : I → I → ℕ) (s : I → Bool) (x y : I) : Decidable (blocks A s x y) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem load_add (A D : I → I → ℕ) (s : I → Bool) (x : I) :
    load (fun i j => A i j+D i j) s x = load A s x + load D s x := by
  unfold load; rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro y _; split_ifs <;> simp

theorem one_block (A D : I → I → ℕ) (le : ∀ i j, D i j ≤ A i j) (imm : obstructs A D)
    (s : I → Bool) (nt : mixed s) (cut : ∀ x, load A s x ≤ 2) :
    1 ≤ ∑ i, ∑ j, (if blocks A s i j then D i j else 0) := by
  obtain ⟨x,h⟩ := imm s nt
  rw [load_add] at h
  have cap : load D s x ≤ load A s x := by
    unfold load; apply Finset.sum_le_sum; intro y _; split_ifs
    · exact le _ _
    · rfl
  have c := cut x
  have two : load A s x = 2 := by omega
  have pos : ∃ y, s y ≠ s x ∧ 0 < D x y := by
    by_contra! bad
    have z : load D s x = 0 := by
      unfold load; apply Finset.sum_eq_zero; intro y _
      by_cases opp : s y ≠ s x <;> simp [opp] <;> exact Nat.eq_zero_of_le_zero (bad y opp)
    omega
  obtain ⟨y,opp,pos⟩ := pos
  let F := fun i j => if blocks A s i j then D i j else 0
  have on : blocks A s x y := ⟨two,opp,pos.trans_le (le x y)⟩
  have h1 := Finset.single_le_sum (s := Finset.univ) (f := fun j => F x j) (fun i _ => Nat.zero_le _) (Finset.mem_univ y)
  have h2 := Finset.single_le_sum (s := Finset.univ) (f := fun i => ∑ j, F i j) (fun i _ => Nat.zero_le _) (Finset.mem_univ x)
  have xy : F x y = D x y := if_pos on
  change 1 ≤ ∑ i, ∑ j, F i j; omega

theorem packing (A D : I → I → ℕ) (le : ∀ i j, D i j ≤ A i j) (imm : obstructs A D)
    (t r : ℕ) (sh : Fin t → I → Bool) (nt : ∀ h, mixed (sh h))
    (cut : ∀ h x, load A (sh h) x ≤ 2)
    (freq : ∀ i j, (Finset.univ.filter (fun h => blocks A (sh h) i j)).card ≤ r) :
    t ≤ r*total D := by
  classical
  let F := fun h i j => if blocks A (sh h) i j then D i j else 0
  have low := Finset.sum_le_sum (s := Finset.univ) (f := fun _ : Fin t => 1)
    (g := fun h => ∑ i, ∑ j, F h i j) (fun h _ => one_block A D le imm (sh h) (nt h) (cut h))
  have up (i j : I) : (∑ h, F h i j) ≤ r*D i j := by
    have eq : (∑ h, F h i j) = (Finset.univ.filter (fun h => blocks A (sh h) i j)).card * D i j := by
      simp [F,← Finset.sum_filter]
    rw [eq]
    exact Nat.mul_le_mul_right _ (freq i j)
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => up i j))
  have swap : (∑ h, ∑ i, ∑ j, F h i j) = ∑ i, ∑ j, ∑ h, F h i j := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
  rw [swap] at low
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one] at low
  simp only [← Finset.mul_sum] at upper
  exact low.trans upper

def meets (n : ℕ) (A D : I → I → ℕ) := 30*(n-1) ≤ 7*total A+8*total D

theorem from_packing (n : ℕ) (A D : I → I → ℕ) (le : ∀ i j, D i j ≤ A i j) (imm : obstructs A D)
    (t r : ℕ) (sh : Fin t → I → Bool) (nt : ∀ h, mixed (sh h))
    (cut : ∀ h x, load A (sh h) x ≤ 2)
    (freq : ∀ i j, (Finset.univ.filter (fun h => blocks A (sh h) i j)).card ≤ r)
    (numerics : (r=0 ∧ 0<t) ∨ 0<r ∧ r*(30*(n-1)) ≤ r*(7*total A)+8*t) :
    meets n A D := by
  have h := packing A D le imm t r sh nt cut freq
  rcases numerics with ⟨rfl,ht⟩|⟨hr,ub⟩
  · simp at h; omega
  · have q := Nat.mul_le_mul_left 8 h
    have up : r*(30*(n-1)) ≤ r*(7*total A + 8*total D) := by
      rw [Nat.mul_add]; have e : 8*(r*total D) = r*(8*total D) := by ring
      omega
    exact Nat.le_of_mul_le_mul_left up hr

theorem transfer {J : Type*} [Fintype J] (e : J ≃ I) (A D : I → I → ℕ)
    (imm : obstructs A D) : obstructs (fun i j => A (e i) (e j)) (fun i j => D (e i) (e j)) := by
  intro s nt
  have mixed' : mixed (s ∘ e.symm) := by
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := nt
    exact ⟨⟨e i,by simpa⟩,⟨e j,by simpa⟩⟩
  obtain ⟨x,h⟩ := imm _ mixed'
  refine ⟨e.symm x,?_⟩
  unfold load at *
  rw [← e.sum_comp (fun y => if (s ∘ e.symm) y ≠ (s ∘ e.symm) x then A x y + D x y else 0)] at h
  simpa using h

theorem total_transfer {J : Type*} [Fintype J] (e : J ≃ I) (A : I → I → ℕ) :
    total (fun i j => A (e i) (e j)) = total A := by
  unfold total
  calc
    _ = ∑ x : J, ∑ y : I, A (e x) y := Finset.sum_congr rfl (fun x _ => e.sum_comp (A (e x)))
    _ = _ := e.sum_comp (fun x => ∑ y, A x y)
end ImmunePacking2092

open Finset
open scoped Classical
noncomputable section
namespace ImmuneQuotient2092
open ImmuneMerge2092
variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev classes (f : V → V) := Finset.univ.image f
def row (G : SimpleGraph V) (f : V → V) (x b : V) :=
  (cross G f x).filter (fun y => f y = b)
def ports (G : SimpleGraph V) (f : V → V) (a b : V) :=
  Finset.univ.filter (fun x => f x = a ∧ (row G f x b).Nonempty)
def mass (G : SimpleGraph V) (f : V → V) (a b : V) :=
  ∑ x ∈ ports G f a b, (row G f x b).card
def base (G : SimpleGraph V) (f : V → V) (a b : V) : ℕ :=
  if (ports G f a b).Nonempty then 1 else 0
def bonus (G : SimpleGraph V) (f : V → V) (a b : V) : ℕ :=
  if ∃ x, f x = a ∧ 2 ≤ (row G f x b).card then 1 else 0

theorem row_iff (G : SimpleGraph V) (f : V → V) {x y b : V} :
    y ∈ row G f x b ↔ G.Adj x y ∧ b ≠ f x ∧ f y = b := by
  simp [row,cross]; grind

theorem port_iff (G : SimpleGraph V) (f : V → V) {x a b : V} :
    x ∈ ports G f a b ↔ f x = a ∧ (row G f x b).Nonempty := by simp [ports]

theorem partners (G : SimpleGraph V) (f : V → V) {x a b : V} (hx : f x = a) :
    row G f x b ⊆ ports G f b a := by
  intro y hy
  obtain ⟨adj,ne,eq⟩ := (row_iff G f).mp hy
  exact (port_iff G f).mpr ⟨eq, x, (row_iff G f).mpr ⟨adj.symm,hx ▸ eq ▸ ne.symm,hx⟩⟩

theorem port_sym (G : SimpleGraph V) (f : V → V) (a b : V) :
    (ports G f a b).Nonempty → (ports G f b a).Nonempty := by
  rintro ⟨x,h⟩
  obtain ⟨xa,y,hy⟩ := (port_iff G f).mp h
  exact ⟨y,partners G f xa hy⟩

theorem base_sym (G : SimpleGraph V) (f : V → V) (a b : V) :
    base G f a b = base G f b a := by
  by_cases p : (ports G f a b).Nonempty
  · simp [base,p,port_sym G f a b p]
  · have q : ¬(ports G f b a).Nonempty := fun h => p (port_sym G f b a h)
    simp only [base,if_neg p,if_neg q]

theorem port_count (G : SimpleGraph V) (f : V → V) (a b : V) :
    base G f a b + bonus G f b a ≤ (ports G f a b).card := by
  unfold base bonus
  split_ifs with hp hw hw
  · obtain ⟨x,hx,c⟩ := hw
    exact c.trans (Finset.card_le_card (partners G f hx))
  · exact Finset.card_pos.mpr hp
  · obtain ⟨x,hx,c⟩ := hw
    have l := c.trans (Finset.card_le_card (partners G f hx)); omega
  · simp

theorem mass_count (G : SimpleGraph V) (f : V → V) (a b : V) :
    (ports G f a b).card + bonus G f a b ≤ mass G f a b := by
  have one (x : V) (hx : x ∈ ports G f a b) : 1 ≤ (row G f x b).card :=
    Finset.card_pos.mpr ((port_iff G f).mp hx).2
  unfold bonus mass
  split_ifs with h
  · obtain ⟨w,wa,large⟩ := h
    have wp := (port_iff G f).mpr ⟨wa,Finset.card_pos.mp (by omega : 0 < (row G f w b).card)⟩
    have low := Finset.sum_le_sum (s := ports G f a b)
      (f := fun x => 1+(if x=w then 1 else 0 : ℕ)) (g := fun x => (row G f x b).card) (by
        intro x hx; by_cases e : x=w
        · subst x; simpa using large
        · simpa [e] using one x hx)
    simpa [Finset.sum_add_distrib,wp] using low
  · simpa using Finset.sum_le_sum (s := ports G f a b) (f := fun _ => 1) (g := fun x => (row G f x b).card) one

theorem mass_as_sum (G : SimpleGraph V) (f : V → V) (a b : V) :
    mass G f a b = ∑ x, if f x = a then (row G f x b).card else 0 := by
  unfold mass ports
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : f x = a <;> by_cases p : (row G f x b).Nonempty <;>
    simp_all [Finset.not_nonempty_iff_eq_empty]

theorem ports_as_sum (G : SimpleGraph V) (f : V → V) (a b : V) :
    (ports G f a b).card = ∑ x, if f x = a then (if (row G f x b).Nonempty then 1 else 0 : ℕ) else 0 := by
  unfold ports
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl; intro x _; split_ifs <;> simp_all

theorem sum_classes (f : V → V) (F : V → ℕ) :
    ∑ a ∈ classes f, ∑ x, (if f x = a then F x else 0) = ∑ x, F x := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  have mem := Finset.mem_image_of_mem f (Finset.mem_univ x)
  simp [eq_comm,mem]

theorem row_colors (G : SimpleGraph V) (f : V → V) (x b : V) :
    (row G f x b).Nonempty ↔ b ∈ (colors G f x).erase (f x) := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨adj,ne,eq⟩ := (row_iff G f).mp hy
    exact Finset.mem_erase.mpr ⟨ne,eq ▸ Finset.mem_image_of_mem f
      (Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr adj))⟩
  · intro h
    obtain ⟨ne,ys⟩ := Finset.mem_erase.mp h
    obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp ys
    have ny : y ≠ x := fun e => ne (eq.symm.trans (congrArg f e))
    exact ⟨y,(row_iff G f).mpr ⟨(G.mem_neighborFinset _ _).mp ((Finset.mem_insert.mp hy).resolve_left ny),ne,eq⟩⟩

theorem total_mass (G : SimpleGraph V) (f : V → V) :
    (∑ a ∈ classes f, ∑ b ∈ classes f, mass G f a b) = crossing G f := by
  rw [Finset.sum_comm]
  simp_rw [mass_as_sum,sum_classes]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  exact (Finset.card_eq_sum_card_fiberwise (s := cross G f x) (t := classes f)
    (fun y _ => Finset.mem_image_of_mem f (Finset.mem_univ y))).symm

theorem total_ports (G : SimpleGraph V) (f : V → V) :
    (∑ a ∈ classes f, ∑ b ∈ classes f, (ports G f a b).card) + Fintype.card V = visible G f := by
  rw [Finset.sum_comm]
  simp_rw [ports_as_sum,sum_classes]
  rw [Finset.sum_comm]
  have shr (x : V) : (∑ b ∈ classes f, (if (row G f x b).Nonempty then 1 else 0 : ℕ))+1 =
      (colors G f x).card := by
    simp_rw [row_colors]
    rw [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr]
    · exact Finset.card_erase_add_one (Finset.mem_image_of_mem f (Finset.mem_insert_self _ _))
    · intro b hb
      obtain ⟨y,_,eq⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hb)
      exact Finset.mem_image.mpr ⟨y,Finset.mem_univ _,eq⟩
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => shr x)
  simpa [Finset.sum_add_distrib,visible] using h

theorem charge_bound (G : SimpleGraph V) (f : V → V) :
    6*Fintype.card V +
    (∑ a ∈ classes f, ∑ b ∈ classes f, (7*base G f a b+8*bonus G f a b)) ≤ weight G 2 f := by
  let C := classes f
  have loc (a b : V) : 7*base G f a b+bonus G f a b+7*bonus G f b a ≤
      mass G f a b+6*(ports G f a b).card := by
    have := port_count G f a b; have := mass_count G f a b; omega
  have l := Finset.sum_le_sum (s := C) (fun a _ => Finset.sum_le_sum (s := C) (fun b _ => loc a b))
  have sym : (∑ a ∈ C, ∑ b ∈ C, bonus G f b a) = ∑ a ∈ C, ∑ b ∈ C, bonus G f a b := Finset.sum_comm
  have m := total_mass G f; have p := total_ports G f
  change (∑ a ∈ C, ∑ b ∈ C, mass G f a b) = _ at m
  change (∑ a ∈ C, ∑ b ∈ C, (ports G f a b).card) + _ = _ at p
  change 6*Fintype.card V + (∑ a ∈ C, ∑ b ∈ C, _) ≤ (2-1)*crossing G f + 2*(2+1)*visible G f
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at l ⊢
  omega

def terminal (G : SimpleGraph V) (f : V → V) := ∀ a ∈ classes f, ∀ b ∈ classes f, a ≠ b →
  weight G 2 f < weight G 2 (merge a b ∘ f)+30

theorem no_triple (G : SimpleGraph V) (f : V → V) (stop : terminal G f) (x b : V) :
    (row G f x b).card ≤ 2 := by
  by_contra! large
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (by omega : 0 < (row G f x b).card)
  obtain ⟨_,ne,yb⟩ := (row_iff G f).mp hy
  have hit (z : V) (hz : z ∈ row G f x b) : G.Adj x z ∧ f z = b :=
    ⟨((row_iff G f).mp hz).1,((row_iff G f).mp hz).2.2⟩
  obtain ⟨c,v⟩ := direct_gain G f (f x) b ne.symm x rfl (row G f x b) hit ⟨y,hy⟩
  have st := stop (f x) (Finset.mem_image_of_mem f (Finset.mem_univ _)) b
    (yb ▸ Finset.mem_image_of_mem f (Finset.mem_univ y)) ne.symm
  unfold ImmuneMerge2092.weight at st; omega

theorem pair_gain (G : SimpleGraph V) (f : V → V) (a b : V) (ab : a ≠ b) :
    weight G 2 (merge a b ∘ f) + mass G f a b + mass G f b a +
      6*((ports G f a b).card+(ports G f b a).card) ≤ weight G 2 f := by
  let g := merge a b ∘ f
  have dis : Disjoint (ports G f a b) (ports G f b a) := by
    apply Finset.disjoint_left.mpr
    intro x xa xb
    exact ab (((port_iff G f).mp xa).1.symm.trans ((port_iff G f).mp xb).1)
  have touched {c e x : V} (h : x ∈ ports G f c e) : c ∈ colors G f x ∧ e ∈ colors G f x := by
    obtain ⟨eq,hit⟩ := (port_iff G f).mp h
    exact ⟨eq ▸ Finset.mem_image_of_mem f (Finset.mem_insert_self _ _),
      Finset.mem_of_mem_erase ((row_colors G f x e).mp hit)⟩
  have v := vis_gain G f a b ab (ports G f a b ∪ ports G f b a) (by
    intro x hx; rcases Finset.mem_union.mp hx with h|h
    · exact touched h
    · exact (touched h).symm)
  rw [Finset.card_union_of_disjoint dis] at v
  have lost {x c e : V} (xc : f x = c) (same : merge a b c = merge a b e) :
      row G f x e ⊆ cross G f x \ cross G g x := by
    intro y hy
    obtain ⟨old,ye⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_sdiff.mpr ⟨old,fun hn => (Finset.mem_filter.mp hn).2 ?_⟩
    simpa [g,Function.comp_def,xc,ye] using same.symm
  have single (x : V) : (cross G g x).card +
      (if f x = a then (row G f x b).card else 0) +
      (if f x = b then (row G f x a).card else 0) ≤ (cross G f x).card := by
    have eq := Finset.card_sdiff_add_card_eq_card (cross_sub G f (merge a b) x)
    change (cross G f x \ cross G g x).card + (cross G g x).card = (cross G f x).card at eq
    by_cases xa : f x=a
    · have xb : f x ≠ b := fun e => ab (xa.symm.trans e)
      have l := Finset.card_le_card (lost xa (show merge a b a = merge a b b by simp [merge]))
      simp only [if_pos xa,if_neg xb,add_zero]; omega
    · by_cases xb : f x=b
      · have l := Finset.card_le_card (lost xb (show merge a b b = merge a b a by simp [merge]))
        simp only [if_neg xa,if_pos xb,add_zero]; omega
      · simp only [if_neg xa,if_neg xb,add_zero]; omega
  have c := Finset.sum_le_sum (s := Finset.univ) (fun x _ => single x)
  simp only [Finset.sum_add_distrib,← mass_as_sum] at c
  change crossing G g + mass G f a b + mass G f b a ≤ crossing G f at c
  change visible G g + _ ≤ visible G f at v
  change (2-1)*crossing G g+2*(2+1)*visible G g+_+_+_ ≤ (2-1)*crossing G f+2*(2+1)*visible G f
  omega

theorem at_most_one_bonus (G : SimpleGraph V) (f : V → V) (stop : terminal G f)
    (a : V) (ha : a ∈ classes f) (b : V) (hb : b ∈ classes f) :
    bonus G f a b + bonus G f b a ≤ base G f a b := by
  have m1 := mass_count G f a b; have m2 := mass_count G f b a
  have p1 := port_count G f a b; have p2 := port_count G f b a
  rw [base_sym G f b a] at p2
  have good (c e : V) (h : ∃ x, f x = c ∧ 2 ≤ (row G f x e).card) :
      (ports G f c e).Nonempty ∧ c ≠ e := by
    obtain ⟨x,xc,big⟩ := h
    have ne := Finset.card_pos.mp (by omega : 0 < (row G f x e).card)
    obtain ⟨y,hy⟩ := ne
    exact ⟨⟨x,(port_iff G f).mpr ⟨xc,⟨y,hy⟩⟩⟩,xc ▸ ((row_iff G f).mp hy).2.1.symm⟩
  by_cases h1 : ∃ x, f x = a ∧ 2 ≤ (row G f x b).card
  · obtain ⟨p,ab⟩ := good a b h1
    by_cases h2 : ∃ x, f x = b ∧ 2 ≤ (row G f x a).card
    · have low := pair_gain G f a b ab
      have high := stop a ha b hb ab
      simp only [base,p,if_true,bonus,h1,h2] at m1 m2 p1 p2
      omega
    · simp [bonus,base,h1,h2,p]
  · by_cases h2 : ∃ x, f x = b ∧ 2 ≤ (row G f x a).card
    · have p := port_sym G f b a (good b a h2).1
      simp [bonus,base,h1,h2,p]
    · simp [bonus,h1,h2]

theorem dominant_load (G : SimpleGraph V) (f : V → V) (stop : terminal G f) (x b : V) :
    (row G f x b).card ≤ base G f (f x) b + bonus G f (f x) b := by
  have cap := no_triple G f stop x b
  by_cases ne : (row G f x b).Nonempty
  · have p : (ports G f (f x) b).Nonempty := ⟨x,(port_iff G f).mpr ⟨rfl,ne⟩⟩
    by_cases d : 2 ≤ (row G f x b).card
    · have h : ∃ y, f y = f x ∧ 2 ≤ (row G f y b).card := ⟨x,rfl,d⟩
      simpa [bonus,base,p,h] using cap
    · simp only [base,p,if_true]; omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

theorem quotient_obstruction (G : SimpleGraph V) (f : V → V) (stop : terminal G f)
    (imm : graph_is_d_immune G 2) (T : Finset V) (left : ∃ x, f x ∈ T)
    (right : ∃ x, f x ∉ T) : ∃ a ∈ classes f,
      3 ≤ ∑ b ∈ classes f, if ¬(b ∈ T ↔ a ∈ T) then base G f a b + bonus G f a b else 0 := by
  by_contra fail
  let S := Finset.univ.filter (fun x => f x ∈ T)
  have bound (x : V) : (opposite G S x).card ≤ 2 := by
    have eq := Finset.card_eq_sum_card_fiberwise (s := opposite G S x) (t := classes f)
      (fun y _ => Finset.mem_image_of_mem f (Finset.mem_univ y))
    have l : ∀ b ∈ classes f, ((opposite G S x).filter (fun y => f y = b)).card ≤
        (if ¬(b ∈ T ↔ f x ∈ T) then base G f (f x) b + bonus G f (f x) b else 0) := by
      intro b _
      by_cases opp : ¬(b ∈ T ↔ f x ∈ T)
      · rw [if_pos opp]
        apply le_trans _ (dominant_load G f stop x b)
        apply Finset.card_le_card; intro y hy
        obtain ⟨yh,yb⟩ := Finset.mem_filter.mp hy
        refine (row_iff G f).mpr ⟨(G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp yh).1,?_,yb⟩
        exact fun e => opp (e ▸ Iff.rfl)
      · rw [if_neg opp]
        suffices hh : (opposite G S x).filter (fun y => f y = b) = ∅ by simp [hh]
        apply Finset.eq_empty_iff_forall_notMem.mpr; intro y hy
        obtain ⟨yh,yb⟩ := Finset.mem_filter.mp hy
        have bad := (Finset.mem_filter.mp yh).2
        exact bad (by simpa [S,yb] using (not_not.mp opp))
    have le := Finset.sum_le_sum l
    have small : ¬3 ≤ ∑ b ∈ classes f, if ¬(b ∈ T ↔ f x ∈ T) then base G f (f x) b + bonus G f (f x) b else 0 :=
      fun h => fail ⟨f x,Finset.mem_image_of_mem f (Finset.mem_univ x),h⟩
    omega
  obtain ⟨u,hu⟩ := left; obtain ⟨v,hv⟩ := right
  apply imm
  refine ⟨S,⟨u,by simp [S,hu]⟩,⟨v,by simp [S,hv]⟩,?_,?_⟩
  · intro x hx
    have eq : opposite G S x = G.neighborFinset x \ S := by ext y; simp [opposite,hx]
    exact eq ▸ bound x
  · intro x hx
    have hn := Finset.mem_compl.mp hx
    have eq : opposite G S x = G.neighborFinset x ∩ S := by ext y; simp [opposite,hn]
    exact eq ▸ bound x
end ImmuneQuotient2092
end

open Finset
open scoped Classical
noncomputable section
namespace ImmuneQuotient2092
open ImmuneMerge2092 ImmunePacking2092
variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Cell (f : V → V) := ↥(classes f)
def A (G : SimpleGraph V) (f : V → V) (i j : Cell f) := base G f i.val j.val
def D (G : SimpleGraph V) (f : V → V) (i j : Cell f) := bonus G f i.val j.val

theorem quotient (G : SimpleGraph V) (f : V → V) (stop : terminal G f)
    (imm : graph_is_d_immune G 2) : obstructs (A G f) (D G f) := by
  intro s nt
  let T := ((Finset.univ.filter (fun c : Cell f => s c = true)).image Subtype.val)
  have mem (i : Cell f) : i.val ∈ T ↔ s i = true := by simp [T]
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := nt
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp i.property
  obtain ⟨y,_,hy⟩ := Finset.mem_image.mp j.property
  obtain ⟨u,hu,h⟩ := quotient_obstruction G f stop imm T ⟨x,hx ▸ (mem i).mpr hi⟩
    ⟨y,by rw [hy,mem]; simp [hj]⟩
  refine ⟨⟨u,hu⟩,?_⟩
  rw [← Finset.sum_attach] at h
  change 3 ≤ ∑ b ∈ (classes f).attach, if ¬(b.val ∈ T ↔ u ∈ T) then _ else 0 at h
  have cv (b : Cell f) : (¬(b.val ∈ T ↔ u ∈ T)) ↔ s b ≠ s ⟨u,hu⟩ := by
    rw [mem b,show u ∈ T ↔ s ⟨u,hu⟩ = true from mem ⟨u,hu⟩]
    cases s b <;> cases s ⟨u,hu⟩ <;> decide
  simp_rw [cv] at h
  simpa [load,A,D] using h

theorem symA (G : SimpleGraph V) (f : V → V) (i j : Cell f) : A G f i j = A G f j i :=
  base_sym G f _ _
theorem bitA (G : SimpleGraph V) (f : V → V) (i j : Cell f) : A G f i j ≤ 1 := by
  unfold A base; split <;> decide
theorem diagA (G : SimpleGraph V) (f : V → V) (i : Cell f) : A G f i i = 0 := by
  have no : ¬(ports G f i.val i.val).Nonempty := by
    rintro ⟨x,hx⟩
    obtain ⟨eq,y,hy⟩ := (port_iff G f).mp hx
    exact ((row_iff G f).mp hy).2.1 eq.symm
  simp [A,base,no]
theorem subD (G : SimpleGraph V) (f : V → V) (i j : Cell f) : D G f i j ≤ A G f i j := by
  unfold D A bonus base
  split_ifs with h1 h2 h2
  all_goals try decide
  obtain ⟨x,xi,large⟩ := h1
  exact False.elim (h2 ⟨x,(port_iff G f).mpr ⟨xi,Finset.card_pos.mp (by omega)⟩⟩)

theorem final_charge (G : SimpleGraph V) (f : V → V)
    (h : meets (classes f).card (A G f) (D G f)) :
    6*Fintype.card V + 30*((classes f).card-1) ≤ weight G 2 f := by
  have c := charge_bound G f
  have q (F : V → V → ℕ) :
      total (fun a b : Cell f => F a.val b.val) = ∑ a ∈ classes f, ∑ b ∈ classes f, F a b := by
    unfold total
    simp_rw [← Finset.sum_attach (classes f)]
    rfl
  unfold meets A D at h
  rw [q,q] at h
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at c
  omega
end ImmuneQuotient2092
end

open scoped Classical in
/-- A bound for oriented weighted simple graphs suffices for the terminal partition inequality. -/
theorem two_immune_terminal_charge_from_weighted_simple_graph_bound
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (imm : graph_is_d_immune G 2) (f : V → V)
    (terminal : ∀ a ∈ Finset.univ.image f, ∀ b ∈ Finset.univ.image f, a ≠ b →
      ImmuneMerge2092.weight G 2 f < ImmuneMerge2092.weight G 2 (ImmuneMerge2092.merge a b ∘ f) + 30)
    (density : let k := (Finset.univ.image f).card
      ∀ A D : Fin k → Fin k → ℕ, (∀ i j, A i j = A j i) → (∀ i j, A i j ≤ 1) →
        (∀ i, A i i = 0) → (∀ i j, D i j + D j i ≤ A i j) →
        (∀ s : Fin k → Bool, ((∃ i, s i = true) ∧ (∃ j, s j = false)) →
          ∃ i, 3 ≤ ∑ j, if s j ≠ s i then A i j + D i j else 0) →
        30*(k-1) ≤ 7*(∑ i, ∑ j, A i j) + 8*(∑ i, ∑ j, D i j)) :
    6*Fintype.card V + 30*((Finset.univ.image f).card - 1) ≤ ImmuneMerge2092.weight G 2 f := by
  classical
  let C := ImmuneQuotient2092.Cell f
  let k := (Finset.univ.image f).card
  have size : Fintype.card C=k := Fintype.card_coe _
  let e : Fin k ≃ C := (finCongr size.symm).trans (Fintype.equivFin C).symm
  let A := ImmuneQuotient2092.A G f
  let D := ImmuneQuotient2092.D G f
  have ob := ImmunePacking2092.transfer e A D (ImmuneQuotient2092.quotient G f terminal imm)
  have dir (i j : Fin k) : D (e i) (e j)+D (e j) (e i) ≤ A (e i) (e j) :=
    ImmuneQuotient2092.at_most_one_bonus G f terminal _ (e i).property _ (e j).property
  have l := density (fun i j => A (e i) (e j)) (fun i j => D (e i) (e j))
    (fun i j => ImmuneQuotient2092.symA G f (e i) (e j)) (fun i j => ImmuneQuotient2092.bitA G f (e i) (e j))
    (fun i => ImmuneQuotient2092.diagA G f (e i)) dir ob
  change 30*(k-1) ≤ 7*ImmunePacking2092.total (fun i j => A (e i) (e j)) +
    8*ImmunePacking2092.total (fun i j => D (e i) (e j)) at l
  rw [ImmunePacking2092.total_transfer,ImmunePacking2092.total_transfer] at l
  exact ImmuneQuotient2092.final_charge G f l
