import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056UnitLocatorSystematicTemplate
import AFTD.Kb.Tcs.Op1056HammingPowerFiniteAlphabetReduction
import AFTD.Kb.Tcs.Op1056EdistEqHammingDist
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Supp

/-!
# op1056_tight_penultimate_square_criterion

Topic: combinatorics   Node: 828414b4d0bc

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. Use all weight-one words and matchings on two-coordinate supports to block an entire information fibre while an interpolated packing attains the puncturing upper bound. In the other direction a bound on the distance sphere licenses projection of every maximal code.

Let n≥1 and let a be a list of n+2 natural alphabet sizes indexed from zero. Assume only the first n alphabet sizes are nondecreasing and at least two. Put B=sum_{i<n}(a(i)−1). Suppose a(n)=B+1 and a(n+1)≥2B+1. Then the square of the Cartesian product of the n+2 complete graphs of sizes a(i) is well-covered if and only if B+sum_{i<n}[(n−1−i)·(a(i)−1)] < a(n+1).
-/

namespace WCPSquare

abbrev info {n : ℕ} (a : Fin (n+2) → ℕ) (i : Fin n) := a i.castSucc.castSucc
abbrev check₁ {n : ℕ} (a : Fin (n+2) → ℕ) := a (Fin.last n).castSucc
abbrev check₂ {n : ℕ} (a : Fin (n+2) → ℕ) := a (Fin.last (n+1))
abbrev Word {n : ℕ} (a : Fin n → ℕ) := (i : Fin n) → Fin (a i)

def join {n : ℕ} (a : Fin (n+2) → ℕ) (x : Word (info a)) (v : Fin (check₁ a)) (w : Fin (check₂ a)) :
    Word a := Fin.lastCases w (Fin.lastCases v x)

def pre {n : ℕ} {a : Fin (n+2) → ℕ} (x : Word a) : Word (info a) := fun i => x i.castSucc.castSucc

@[simp] theorem pre_join {n : ℕ} {a : Fin (n+2) → ℕ} (x : Word (info a)) (v : Fin (check₁ a)) (w : Fin (check₂ a)) :
    pre (join a x v w)=x := by funext i; simp [pre,join]

theorem dist {n : ℕ} {a : Fin (n+2) → ℕ} (x y : Word a) :
    hammingDist x y=hammingDist (pre x) (pre y)+
      (if x (Fin.last n).castSucc=y (Fin.last n).castSucc then 0 else 1)+
      (if x (Fin.last (n+1))=y (Fin.last (n+1)) then 0 else 1) := by
  classical
  change hammingDist x y = hammingDist (fun i : Fin n => x i.castSucc.castSucc)
    (fun i : Fin n => y i.castSucc.castSucc)+_+_
  simp only [hammingDist,Finset.card_filter]
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  split_ifs <;> omega

theorem dist_join {n : ℕ} {a : Fin (n+2) → ℕ} (x y : Word (info a)) (v v' : Fin (check₁ a)) (w w' : Fin (check₂ a)) :
    hammingDist (join a x v w) (join a y v' w')=hammingDist x y+(if v=v' then 0 else 1)+(if w=w' then 0 else 1) := by
  rw [dist,pre_join,pre_join]; simp [join]

end WCPSquare

open WCPSquare in
theorem op1056_two_recursive_digits_square_packing (n : ℕ) (a : Fin (n+2) → ℕ) (hn : 1 ≤ n)
    (lo : ∀ i,2 ≤ info a i) (first : (∑ i,(info a i-1)) < check₁ a)
    (last : 2*(∑ i,(info a i-1))+1 ≤ check₂ a) :
    ∃ F : Word (info a) → Word a, (∀ x,pre (F x)=x) ∧ ∀ x y,x≠y → 2 < hammingDist (F x) (F y) := by
  classical
  let B := ∑ i,(info a i-1)
  have nB : n ≤ B := by
    calc _ = ∑ _ : Fin n,1 := by simp
         _ ≤ _ := Finset.sum_le_sum (fun i _ => show 1 ≤ info a i-1 by have := lo i; omega)
  obtain ⟨p,pp,lb,ub⟩ := Nat.exists_prime_lt_and_le_two_mul (B+1) (by omega)
  have odd := pp.odd_of_ne_two (by omega)
  obtain ⟨w,hw⟩ := odd
  have pq : p ≤ check₂ a := by change 2*B+1 ≤ _ at last; omega
  have size (i : Fin n) : info a i ≤ p := by
    have z : info a i-1 ≤ B := Finset.single_le_sum (f:=fun j => info a j-1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have cop (k : ℕ) (h : 1 ≤ k) (small : k < n+1+1) : Nat.Coprime k p := by
    apply Nat.Coprime.symm; apply pp.coprime_iff_not_dvd.mpr; intro dv; have := Nat.le_of_dvd h dv; omega
  obtain ⟨f,fit,sep⟩ := op1056_unit_locator_systematic_template n 1 p hn pp.two_le cop (info a) size
  let S (x : Word (info a)) := ∑ i,(x i).val
  have bound (x : Word (info a)) : S x ≤ B := Finset.sum_le_sum (fun i _ => show (x i).val ≤ info a i-1 by have := (x i).isLt; omega)
  let u (x : Word (info a)) : Fin (check₁ a) := ⟨S x,(bound x).trans_lt first⟩
  let v (x : Word (info a)) : Fin (check₂ a) := ⟨f 0 x,(fit _ _).trans_le pq⟩
  refine ⟨fun x => join a x (u x) (v x),fun x => pre_join _ _ _,?_⟩
  intro x y ne
  rw [dist_join]
  have h := sep x y ne
  have ag := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin n))) (fun i => x i=y i)
  change _+hammingDist x y=Finset.univ.card at ag
  simp only [Finset.card_univ,Fintype.card_fin] at ag
  change _+_+(if S x%p=S y%p then 1 else 0) < n at h
  rw [Nat.mod_eq_of_lt (by have := bound x; omega),Nat.mod_eq_of_lt (by have := bound y; omega)] at h
  by_cases hu : S x=S y <;> by_cases hv : f 0 x=f 0 y <;>
    simp only [Finset.card_filter,Fin.sum_univ_one,hu,hv,↓reduceIte] at h <;>
    simp only [u,v,Fin.mk.injEq,if_pos,if_neg,hu,hv,↓reduceIte] <;>
    first | omega | (rw [Finset.card_filter] at ag; omega)

open WCPSquare in
theorem op1056_blocked_square_information_fibre (n : ℕ) (a : Fin (n+2) → ℕ)
    (F : Word (info a) → Word a) (decode : ∀ x,pre (F x)=x)
    (far : ∀ x y,x≠y → 2 < hammingDist (F x) (F y))
    (zero : Word (info a)) (E : Finset (Word a))
    (sep : ∀ x∈E,∀ y∈E,x≠y → 2 < hammingDist x y)
    (miss : ∀ x∈E,pre x≠zero) (block : ∀ y : Word a,pre y=zero → ∃ x∈E,hammingDist y x ≤ 2) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) 2) := by
  classical
  let G := simple_graph_power (cartesian_product_complete_graphs a) 2
  have adj (x y : Word a) : G.Adj x y ↔ x≠y ∧ hammingDist x y ≤ 2 := by
    change (_ ∧ (cartesian_product_complete_graphs a).edist x y≤(2:ℕ∞)) ↔ _
    rw [op1056_edist_eq_hamming_dist]; norm_cast
  let S := Finset.univ.image F
  have ind : G.IsIndepSet (S : Set _) := by
    intro x hx y hy ne edge
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
    exact ((far _ _ (fun e => ne (congrArg F e))).not_ge) ((adj _ _).mp edge).2
  have ind' : G.IsIndepSet (E : Set _) := fun x hx y hy ne edge => (sep x hx y hy ne).not_ge ((adj _ _).mp edge).2
  obtain ⟨U,su,mu⟩ := Finite.exists_le_maximal (p:=fun T : Finset (Word a) => G.IsIndepSet (T : Set _)) ind
  obtain ⟨V,ev,mv⟩ := Finite.exists_le_maximal (p:=fun T : Finset (Word a) => G.IsIndepSet (T : Set _)) ind'
  have left : Fintype.card (Word (info a)) ≤ U.card := by
    have inj : Function.Injective F := fun x y eq => (decode x).symm.trans ((congrArg pre eq).trans (decode y))
    simpa [S,Finset.card_image_of_injective _ inj] using Finset.card_le_card su
  let g (x : V) := pre x.val
  have ig : Function.Injective g := by
    intro x y h; apply Subtype.ext; by_contra ne
    apply mv.prop x.property y.property ne ((adj _ _).mpr ⟨ne,?_⟩)
    change pre x.val=pre y.val at h
    rw [dist,h,hammingDist_self]; split_ifs <;> omega
  have skip : zero ∉ Set.range g := by
    rintro ⟨v,vz⟩
    obtain ⟨x,hx,near⟩ := block v.val vz
    have ne : v.val≠x := fun e => miss _ hx ((congrArg pre e).symm.trans vz)
    exact mv.prop v.property (ev hx) ne ((adj _ _).mpr ⟨ne,near⟩)
  have small : V.card < Fintype.card (Word (info a)) := by simpa using Fintype.card_lt_of_injective_of_notMem g ig skip
  intro wc; exact (ne_of_gt (small.trans_le left)) (wc U V mu mv)

namespace WCPSquareRows

abbrev W {n : ℕ} (b : Fin n → ℕ) := (i : Fin n) → Fin (b i)
abbrev S {n : ℕ} (b : Fin n → ℕ) := (i : Fin n) × Fin (b i-1)
abbrev P {n : ℕ} (b : Fin n → ℕ) := (i : Fin n) × ((Finset.Ioi i) × Fin (b i-1))

def root {n : ℕ} (b : Fin n → ℕ) (lo : ∀ i,2 ≤ b i) : W b := fun i => ⟨0,by have := lo i; omega⟩

def one {n : ℕ} (b : Fin n → ℕ) (lo : ∀ i,2 ≤ b i) (u : S b) : W b := fun i =>
  if hi : i=u.1 then ⟨u.2.val+1,by have := u.2.isLt; rw [hi]; omega⟩ else root b lo i

def supp {n : ℕ} {b : Fin n → ℕ} (u : P b) : Finset (Fin n) := {u.1,u.2.1.val}

def two {n : ℕ} (b : Fin n → ℕ) (lo : ∀ i,2 ≤ b i) (mono : Monotone b) (u : P b) : W b := fun i =>
  if hi : i∈supp u then ⟨u.2.2.val+1,by
    have h : u.1 ≤ i := by
      rcases Finset.mem_insert.mp hi with eq|mem
      · rw [eq]
      · rw [Finset.mem_singleton.mp mem]; exact (Finset.mem_Ioi.mp u.2.1.property).le
    have := mono h; have := u.2.2.isLt; omega⟩ else root b lo i

theorem s_card {n : ℕ} (b : Fin n → ℕ) : Fintype.card (S b)=∑ i,(b i-1) := by simp [S,Fintype.card_sigma]
theorem p_card {n : ℕ} (b : Fin n → ℕ) : Fintype.card (P b)=∑ i,(n-1-i.val)*(b i-1) := by
  simp only [P,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Fin.card_Ioi]

theorem one_dist {n : ℕ} (b : Fin n → ℕ) (lo : ∀ i,2 ≤ b i) (u : S b) :
    hammingDist (root b lo) (one b lo u)=1 := by
  classical
  have eq : Finset.univ.filter (fun i => root b lo i ≠ one b lo u i)={u.1} := by
    ext i
    by_cases h : i=u.1
    · simp [one,root,h,Fin.ext_iff]
    · simp [one,root,h,Fin.ext_iff,show i.val≠u.1.val from fun e => h (Fin.ext e)]
  simpa [hammingDist] using congrArg Finset.card eq

theorem one_inj {n : ℕ} (b : Fin n → ℕ) (lo : ∀ i,2 ≤ b i) : Function.Injective (one b lo) := by
  rintro ⟨i,u⟩ ⟨k,v⟩ eq
  have ik : i=k := by
    by_contra ne
    have z := congrArg Fin.val (congrFun eq i)
    simp [one,root,ne] at z
  subst k; have z := congrArg Fin.val (congrFun eq i)
  have e : u=v := by apply Fin.ext; simpa [one] using z
  subst v; rfl

theorem two_card {n : ℕ} {b : Fin n → ℕ} (u : P b) : (supp u).card=2 := by
  have lt := Finset.mem_Ioi.mp u.2.1.property
  simp [supp,lt.ne]

theorem two_dist {n : ℕ} (b : Fin n → ℕ) (lo : ∀ i,2 ≤ b i) (mono : Monotone b) (u : P b) :
    hammingDist (root b lo) (two b lo mono u)=2 := by
  classical
  have eq : Finset.univ.filter (fun i => root b lo i ≠ two b lo mono u i)=supp u := by
    ext i; by_cases h : i∈supp u <;> simp [two,root,h,Fin.ext_iff]
  simpa [hammingDist,two_card] using congrArg Finset.card eq

theorem two_far {n : ℕ} (b : Fin n → ℕ) (lo : ∀ i,2 ≤ b i) (mono : Monotone b) (x y : P b) (ne : x≠y) :
    2 ≤ hammingDist (two b lo mono x) (two b lo mono y) := by
  classical
  let D := Finset.univ.filter (fun i => two b lo mono x i ≠ two b lo mono y i)
  change 2 ≤ D.card
  by_cases eq : supp x=supp y
  · have xy : x.1=y.1 := by
      have lo₁ (z : P b) (i : Fin n) (h : i∈supp z) : z.1 ≤ i := by
        rcases Finset.mem_insert.mp h with e|v
        · rw [e]
        · rw [Finset.mem_singleton.mp v]; exact (Finset.mem_Ioi.mp z.2.1.property).le
      exact le_antisymm (lo₁ x _ (by rw [eq]; simp [supp])) (lo₁ y _ (by rw [←eq]; simp [supp]))
    have yz : x.2.1.val=y.2.1.val := by
      have h : x.2.1.val∈supp y := by rw [←eq]; simp [supp]
      rcases Finset.mem_insert.mp h with h|h
      · exact False.elim ((Finset.mem_Ioi.mp x.2.1.property).ne (xy.trans h.symm))
      · exact Finset.mem_singleton.mp h
    have nv : x.2.2.val≠y.2.2.val := by
      intro e
      obtain ⟨i,k,v⟩ := x; obtain ⟨i',k',v'⟩ := y
      dsimp only at xy yz e
      subst i'; have kz : k=k' := Subtype.ext yz; subst k'
      have hz : v=v' := Fin.ext e; subst v'; exact ne rfl
    have sub : supp x ⊆ D := by
      intro i h
      apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
      intro e
      have z := congrArg Fin.val e
      simp [two,h,show i∈supp y from eq ▸ h] at z; exact nv z
    simpa [two_card] using Finset.card_le_card sub
  · have absent (u v : P b) (diff : supp u≠supp v) : ∃ i,i∈supp u ∧ i∉supp v := by
      by_contra! no
      exact diff (Finset.eq_of_subset_of_card_le no (by rw [two_card,two_card]))
    obtain ⟨i,ix,iy⟩ := absent x y eq
    obtain ⟨k,ky,kx⟩ := absent y x (Ne.symm eq)
    have m (u v : P b) (k : Fin n) (hk : k∈supp u) (out : k∉supp v) : two b lo mono u k≠two b lo mono v k := by
      simp [two,root,hk,out,Fin.ext_iff]
    apply Finset.one_lt_card.mpr
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,m x y i ix iy⟩,
      k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm (m y x k ky kx)⟩,fun e => iy (e ▸ ky)⟩

end WCPSquareRows

open WCPSquare WCPSquareRows in
theorem op1056_tight_penultimate_square_obstruction (n : ℕ) (a : Fin (n+2) → ℕ) (hn : 1 ≤ n)
    (lo : ∀ i,2 ≤ info a i) (mono : Monotone (info a))
    (first : check₁ a=(∑ i,(info a i-1))+1)
    (lower : 2*(∑ i,(info a i-1))+1 ≤ check₂ a)
    (upper : check₂ a ≤ (∑ i,(info a i-1))+(∑ i : Fin n,(n-1-i.val)*(info a i-1))) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) 2) := by
  classical
  let b := info a
  let B := ∑ i,(b i-1)
  let q := check₂ a
  change check₁ a=B+1 at first
  change 2*B+1 ≤ q at lower
  have eqS : Fintype.card (S b)=B := s_card b
  have cap : q-B ≤ Fintype.card (P b) := by rw [p_card]; change q ≤ B+(∑ i : Fin n,(n-1-i.val)*(b i-1)) at upper; omega
  let U := (Fintype.equivFinOfCardEq eqS).symm
  let V (z : Fin (q-B)) := (Fintype.equivFin (P b)).symm (z.castLE cap)
  have injV : Function.Injective V := by
    intro x y eq; apply Fin.ext
    exact congrArg (fun z : Fin (Fintype.card (P b)) => z.val) ((Fintype.equivFin (P b)).symm.injective eq)
  let word (z : Fin q) := if hz : z.val < B then one b lo (U ⟨z.val,hz⟩) else
    two b lo mono (V ⟨z.val-B,by have := z.isLt; omega⟩)
  let digit (z : Fin q) : Fin (check₁ a) := ⟨if z.val<B then z.val+1 else 0,by split <;> omega⟩
  let F (z : Fin q) := join a (word z) (digit z) z
  have v₁ (z : Fin q) (hz : z.val<B) : hammingDist (root b lo) (word z)=1 := by
    simp only [word,dif_pos hz]; apply one_dist
  have v₂ (z : Fin q) (hz : ¬z.val<B) : hammingDist (root b lo) (word z)=2 := by
    simp only [word,dif_neg hz]; apply two_dist
  have vv (z : Fin q) : word z≠root b lo := by
    intro eq
    by_cases hz : z.val<B
    · have h := v₁ z hz; simp [eq] at h
    · have h := v₂ z hz; simp [eq] at h
  have split (z z' : Fin q) (hz : z.val<B) (hz' : ¬z'.val<B) : 2 < hammingDist (F z) (F z') := by
    have ww : word z≠word z' := by intro eq; have h := v₁ z hz; rw [eq,v₂ _ hz'] at h; omega
    have dg : digit z≠digit z' := by simp [digit,hz,hz',Fin.ext_iff]
    have ne : z≠z' := fun e => hz' (e ▸ hz)
    have h := hammingDist_pos.mpr ww
    change 2 < hammingDist (join a _ _ _) (join a _ _ _)
    rw [dist_join,if_neg dg,if_neg ne]; omega
  have far (z z' : Fin q) (ne : z≠z') : 2 < hammingDist (F z) (F z') := by
    by_cases hz : z.val<B
    · by_cases hz' : z'.val<B
      · have vals : z.val≠z'.val := fun h => ne (Fin.ext h)
        have dg : digit z≠digit z' := by simpa [digit,hz,hz',Fin.ext_iff] using vals
        have no : word z≠word z' := by
          simp only [word,dif_pos hz,dif_pos hz']; exact (one_inj _ _).ne (U.injective.ne (fun h => vals (congrArg (fun j : Fin B => j.val) h)))
        have h := hammingDist_pos.mpr no
        change 2 < hammingDist (join a _ _ _) (join a _ _ _)
        rw [dist_join,if_neg dg,if_neg ne]; omega
      · exact split z z' hz hz'
    · by_cases hz' : z'.val<B
      · rw [hammingDist_comm]; exact split z' z hz' hz
      · have d : 2 ≤ hammingDist (word z) (word z') := by
          simp only [word,dif_neg hz,dif_neg hz']
          apply two_far
          apply injV.ne
          intro eq; apply ne; apply Fin.ext; have e := congrArg Fin.val eq; dsimp only at e; omega
        change 2 < hammingDist (join a _ _ _) (join a _ _ _)
        rw [dist_join,if_neg ne]; omega
  obtain ⟨big,decode,large⟩ := op1056_two_recursive_digits_square_packing n a hn lo (show B < check₁ a by omega) lower
  let E := Finset.univ.image F
  apply op1056_blocked_square_information_fibre n a big decode large (root b lo) E
  · intro x hx y hy ne
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx; obtain ⟨z',_,rfl⟩ := Finset.mem_image.mp hy
    exact far z z' (fun e => ne (congrArg F e))
  · intro x hx; obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx; simpa [F] using vv z
  · intro y hy
    let v := y (Fin.last n).castSucc
    let w := y (Fin.last (n+1))
    have vs : v.val < check₁ a := v.isLt
    by_cases vz : v.val=0
    · refine ⟨F w,Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩,?_⟩
      rw [WCPSquare.dist,hy,show pre (F w)=word w from pre_join ..]
      have e : y (Fin.last (n+1))=F w (Fin.last (n+1)) := by simp [F,join,w]
      rw [if_pos e]
      by_cases hw : w.val<B
      · rw [v₁ _ hw]; split_ifs <;> omega
      · have same : y (Fin.last n).castSucc=F w (Fin.last n).castSucc := by
          change v=F w (Fin.last n).castSucc; apply Fin.ext; simpa [F,join,digit,hw] using vz
        rw [v₂ _ hw,if_pos same]
    · let z : Fin q := ⟨v.val-1,by omega⟩
      have zb : z.val<B := by dsimp [z]; omega
      refine ⟨F z,Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩,?_⟩
      rw [WCPSquare.dist,hy,show pre (F z)=word z from pre_join ..,v₁ _ zb]
      have eq : y (Fin.last n).castSucc=F z (Fin.last n).castSucc := by
        change v=F z (Fin.last n).castSucc; apply Fin.ext
        simp [F,join,digit,zb,z]; omega
      rw [if_pos eq]; split_ifs <;> omega

theorem WCPSquare.sphere_card_le {n k r : ℕ} (a : Fin n → ℕ)
    (C : Fin k → (i : Fin n) → Fin (a i))
    (sep : ∀ u v, u ≠ v → r < hammingDist (C u) (C v)) (x : (i : Fin n) → Fin (a i)) :
    (Finset.univ.filter (fun v => hammingDist x (C v)=r+1)).card ≤
      ∑ i : Fin n, (n-1-i.val).choose r*(a i-1) := by
  classical
  let N := Finset.univ.filter (fun v => hammingDist x (C v)=r+1)
  let D (v : N) := Finset.univ.filter (fun i => x i ≠ C v.val i)
  have dc (v : N) : (D v).card=r+1 := (Finset.mem_filter.mp v.property).2
  have existsD (v : N) : (D v).Nonempty := Finset.card_pos.mp (by rw [dc]; omega)
  let m (v : N) := (D v).min' (existsD v)
  have mem (v : N) : m v∈D v := Finset.min'_mem _ _
  let A (i : Fin n) := (Finset.Ioi i).powersetCard r
  let B (i : Fin n) := (Finset.univ : Finset (Fin (a i))).erase (x i)
  let Z := (Σ i : Fin n, (A i) × (B i))
  have sm (v : N) : (D v).erase (m v)∈A (m v) := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_,?_⟩
    · intro i hi
      obtain ⟨ne,h⟩ := Finset.mem_erase.mp hi
      exact Finset.mem_Ioi.mpr (lt_of_le_of_ne (Finset.min'_le _ _ h) ne.symm)
    · have := Finset.card_erase_add_one (mem v); rw [dc] at this; omega
  have bv (v : N) : C v.val (m v)∈B (m v) :=
    Finset.mem_erase.mpr ⟨Ne.symm (Finset.mem_filter.mp (mem v)).2,Finset.mem_univ _⟩
  let f (v : N) : Z := ⟨m v,⟨(D v).erase (m v),sm v⟩,⟨C v.val (m v),bv v⟩⟩
  let read (z : Z) : Fin n × Finset (Fin n) × ℕ := (z.1,z.2.1.val,z.2.2.val.val)
  have inj : Function.Injective f := by
    intro v w eq
    have e := congrArg read eq
    have em : m v=m w := congrArg Prod.fst e
    have er : (D v).erase (m v)=(D w).erase (m w) := congrArg (fun z => z.2.1) e
    have ev : (C v.val (m v)).val=(C w.val (m w)).val := congrArg (fun z => z.2.2) e
    have ed : D v=D w := by
      calc D v = insert (m v) ((D v).erase (m v)) := (Finset.insert_erase (mem v)).symm
           _ = insert (m w) ((D w).erase (m w)) := by rw [er,em]
           _ = D w := Finset.insert_erase (mem w)
    apply Subtype.ext
    by_contra ne
    have small : Finset.univ.filter (fun i => C v.val i≠C w.val i) ⊆ (D v).erase (m v) := by
      intro i hi
      have h := (Finset.mem_filter.mp hi).2
      apply Finset.mem_erase.mpr
      constructor
      · intro eq; subst i; rw [←em] at ev; exact h (Fin.ext ev)
      · by_contra out
        have out' : i∉D w := ed ▸ out
        have vEq : x i=C v.val i := by by_contra d; exact out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩)
        have wEq : x i=C w.val i := by by_contra d; exact out' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩)
        exact h (vEq.symm.trans wEq)
    have low := Finset.card_le_card small
    have ce := (Finset.mem_powersetCard.mp (sm v)).2
    exact (not_lt_of_ge (low.trans ce.le)) (sep _ _ ne)
  have K := Fintype.card_le_of_injective f inj
  change N.card ≤ _
  change Fintype.card N ≤ Fintype.card (Σ i : Fin n, (A i) × (B i)) at K
  simpa only [Fintype.card_coe,Fintype.card_sigma,Fintype.card_prod,A,B,Finset.card_powersetCard,
    Fin.card_Ioi,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] using K

private theorem extended_distance {n : ℕ} {a : Fin (n+1) → ℕ} (x y : (i : Fin (n+1)) → Fin (a i)) :
    hammingDist x y = hammingDist (fun i : Fin n => x i.castSucc) (fun i : Fin n => y i.castSucc) +
      (if x (Fin.last n)=y (Fin.last n) then 0 else 1) := by
  classical
  simp only [hammingDist,Finset.card_filter]
  rw [Fin.sum_univ_castSucc]
  split_ifs <;> omega

theorem op1056_support_bound_well_covered_extension (n r : ℕ) (a : Fin (n+1) → ℕ)
    (budget : (∑ i : Fin n,(n-1-i.val).choose r*(a i.castSucc-1)) < a (Fin.last n))
    (wc : simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs
      (fun i : Fin n => a i.castSucc)) r)) :
    simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) (r+1)) := by
  classical
  let b (i : Fin n) := a i.castSucc
  intro X Y mx my
  have proj (Z : Finset ((i : Fin (n+1)) → Fin (a i))) (mz : Maximal (fun T : Finset _ =>
      (simple_graph_power (cartesian_product_complete_graphs a) (r+1)).IsIndepSet (T : Set _)) Z) :
      ∃ T : Finset ((i : Fin n) → Fin (b i)), T.card=Z.card ∧ Maximal (fun U : Finset _ =>
        (simple_graph_power (cartesian_product_complete_graphs b) r).IsIndepSet (U : Set _)) T := by
    obtain ⟨F,sep,cov⟩ := (op1056_indexed_code_iff_maximal_size _ Z.card (r+1) a).mpr ⟨Z,rfl,mz⟩
    let C (z : Fin Z.card) (i : Fin n) := F z i.castSucc
    have cs (u v : Fin Z.card) (ne : u≠v) : r < hammingDist (C u) (C v) := by
      have h := sep u v ne
      rw [extended_distance] at h; change r+1 < hammingDist (C u) (C v)+_ at h; split_ifs at h <;> omega
    apply (op1056_indexed_code_iff_maximal_size n Z.card r b).mp
    refine ⟨C,cs,?_⟩
    intro x
    by_contra! no
    let U := Finset.univ.filter (fun z => hammingDist x (C z)=r+1)
    let L := U.image (fun z => F z (Fin.last n))
    have lc : L.card < Fintype.card (Fin (a (Fin.last n))) := by
      rw [Fintype.card_fin]; exact (Finset.card_image_le.trans (WCPSquare.sphere_card_le b C cs x)).trans_lt budget
    obtain ⟨v,hv⟩ : ∃ v : Fin (a (Fin.last n)),v∉L := by
      by_contra! no; have eq : L=Finset.univ := Finset.eq_univ_of_forall no
      simpa [eq] using lc
    let y : (i : Fin (n+1)) → Fin (a i) := Fin.lastCases v x
    obtain ⟨z,near⟩ := cov y
    rw [extended_distance] at near
    have pre : (fun i : Fin n => y i.castSucc)=x := by funext i; simp [y]
    rw [pre,show y (Fin.last n)=v by simp [y]] at near
    change hammingDist x (C z)+(if v=F z (Fin.last n) then 0 else 1) ≤ r+1 at near
    have lower := no z
    by_cases eq : v=F z (Fin.last n)
    · rw [if_pos eq] at near
      exact hv (Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,eq.symm⟩)
    · rw [if_neg eq] at near; omega
  obtain ⟨U,cu,mu⟩ := proj X mx
  obtain ⟨V,cv,mv⟩ := proj Y my
  exact cu.symm.trans ((wc U V mu mv).trans cv)

open WCPSquare

theorem op1056_tight_penultimate_square_criterion (n : ℕ) (a : Fin (n+2) → ℕ) (hn : 1 ≤ n)
    (lo : ∀ i,2 ≤ info a i) (mono : Monotone (info a))
    (first : check₁ a=(∑ i,(info a i-1))+1) (lower : 2*(∑ i,(info a i-1))+1 ≤ check₂ a) :
    simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) 2) ↔
      (∑ i,(info a i-1))+(∑ i : Fin n,(n-1-i.val)*(info a i-1)) < check₂ a := by
  classical
  constructor
  · intro wc; by_contra! no; exact op1056_tight_penultimate_square_obstruction n a hn lo mono first lower no wc
  · intro high
    let b (i : Fin (n+1)) := a i.castSucc
    apply op1056_support_bound_well_covered_extension (n+1) 1 a
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last,Nat.add_one_sub_one,Nat.sub_self,Nat.choose_one_right,zero_mul,add_zero]
      have eq (i : Fin n) : n-i.val=1+(n-1-i.val) := by have := i.isLt; omega
      simp_rw [eq,Nat.add_mul,one_mul]; rw [Finset.sum_add_distrib]; exact high
    · apply op1056_support_bound_well_covered_extension n 0 b
      · simp only [Nat.choose_zero_right,one_mul]; change (∑ i,(info a i-1)) < check₁ a; rw [first]; omega
      · intro X Y mx my
        have all (Z : Finset (Word (info a))) (hz : Maximal (fun T : Finset _ =>
            (simple_graph_power (cartesian_product_complete_graphs (info a)) 0).IsIndepSet (T : Set _)) Z) :
            Z=Finset.univ := by
          have full : (simple_graph_power (cartesian_product_complete_graphs (info a)) 0).IsIndepSet
              ((Finset.univ : Finset (Word (info a))) : Set _) := by
            intro x _ y _ ne edge
            have h := edge.2
            rw [op1056_edist_eq_hamming_dist] at h
            have z : hammingDist x y=0 := by exact_mod_cast (show (hammingDist x y : ℕ∞)=0 by simpa using h)
            exact ne (hammingDist_eq_zero.mp z)
          exact Finset.Subset.antisymm (Finset.subset_univ _) (hz.2 full (Finset.subset_univ _))
        rw [all X mx,all Y my]
