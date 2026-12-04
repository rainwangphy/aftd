import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelCoverSchedulable
import AFTD.Kb.Tcs.PinwheelTwoTeamCoverFromDensity
import AFTD.Kb.Tcs.PinwheelFourTeamThreeFiveCoreCover
import AFTD.Kb.Tcs.PinwheelLargeSecondPeriodFirstFold
import AFTD.Kb.Tcs.PinwheelSevenSlotCoreSchedule
import AFTD.Kb.Tcs.PinwheelSixTeamPrefixVerificationSuffices
import AFTD.Kb.Tcs.PinwheelSixTeamPrefixCheck
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.PinwheelTeamFoldPeriod
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.PinwheelCoverMergePartialAndIndexedSchedule
import AFTD.Kb.Tcs.Rate

/-!
# pinwheel_three_team_cover_from_threshold

Topic: algorithms   Node: a55f8ca5888f

Provenance: formalization of a published result. Source: arXiv:2612.00099 Theorem 1.1.

Three teams of positive integer periods a,b,c and respective sizes x,y,z admit a covering schedule whenever their combined reciprocal density is at least 13/12.
-/

section
set_option autoImplicit false
namespace Groups2742
def Schedule {α : Type} (p : α → ℕ) : Prop :=
  ∃ f : ℕ → α, ∀ t u, t < u → f t=f u → p (f t) ≤ u-t
abbrev TeamAgents {ι : Type} (x : ι → ℕ) := (i : ι) × Fin (x i)
def teamPeriod {ι : Type} (p x : ι → ℕ) (j : TeamAgents x) : ℕ := p j.1
theorem transfer {α β : Type} {p : α → ℕ} {q : β → ℕ} (e : α→β) (inj : Function.Injective e)
    (le : ∀ i, q (e i) ≤ p i) (h : Schedule p) : Schedule q := by
  obtain ⟨f,g⟩:=h
  exact ⟨fun t=>e (f t),fun t u lt eq=>(le (f t)).trans (g t u lt (inj eq))⟩
theorem equiv_iff {α β : Type} (e : α ≃ β) (q : β → ℕ) :
    Schedule (fun i=>q (e i)) ↔ Schedule q := by
  constructor
  · exact transfer e e.injective (fun _=>le_rfl)
  · exact transfer e.symm e.symm.injective (by intro i; simp)
theorem append_iff {a b : ℕ} (p : Fin a → ℕ) (q : Fin b → ℕ) :
    pinwheel_cover_schedulable (Fin.append p q) ↔ Schedule (Sum.elim p q) := by
  have same : (fun i : Fin a ⊕ Fin b=>Fin.append p q (finSumFinEquiv i))=Sum.elim p q := by
    funext i; cases i <;> simp [Fin.append_left,Fin.append_right]
  rw [←same]; exact (equiv_iff finSumFinEquiv (Fin.append p q)).symm
theorem lift {α : Type} [Fintype α] (a x : ℕ) (ha : 0 < a) (hx : x < a) (p : α→ℕ)
    (s : Schedule (fun i=>pinwheel_team_fold_period a x (p i))) :
    Schedule (Sum.elim (fun _ : Fin x=>a) p) := by
  classical
  let e:= (Fintype.equivFin α).symm
  have r := (equiv_iff e (fun i=>pinwheel_team_fold_period a x (p i))).mpr s
  have sc := (append_iff (fun _ : Fin x=>a) (fun i=>p (e i))).mp
    (Mechanical2742.lift a x ha hx (fun i=>p (e i)) r)
  let emb := Equiv.sumCongr (Equiv.refl (Fin x)) e
  apply transfer emb emb.injective _ sc
  intro i; cases i <;> rfl
theorem two (a b x y : ℕ) (ha : 0 < a) (hb : 0 < b) (d : (1:ℝ) ≤ (x:ℝ)/a+(y:ℝ)/b) :
    Schedule (Sum.elim (fun _ : Fin x=>a) (fun _ : Fin y=>b)) :=
  (append_iff _ _).mp (Mechanical2742.two a b x y ha hb d)
theorem core (c d y z : ℕ) (hc : 6 ≤ c) (hd : c < d) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (t : (139:ℝ)/120 ≤ 1/3+3/5+(y:ℝ)/c+(z:ℝ)/d) :
    pinwheel_cover_schedulable (Fin.append (![3,5,5,5] : Fin 4→ℕ)
      (Fin.append (fun _ : Fin y=>c) (fun _ : Fin z=>d))) := pinwheel_four_team_three_five_core_cover c d y z hc hd hy hz t
def Small : Prop := ∀ (α : Type) [Fintype α] (p : α→ℕ), (∀ i,0 < p i) →
  (Finset.univ.image p).card ≤ 3 →
  (if (Finset.univ.image p).card ≤ 2 then (1:ℝ) else 13/12) ≤ ∑ i,(1:ℝ)/p i → Schedule p
theorem small_family {ι : Type} [Fintype ι] [DecidableEq ι] (known : Small)
    (p x : ι→ℕ) (pos : ∀i,0 < p i) (xp : ∀i,0 < x i) (k : (Finset.univ.image p).card ≤ 3)
    (density : (if (Finset.univ.image p).card ≤ 2 then (1:ℝ) else 13/12) ≤ ∑ i,(x i:ℝ)/p i) :
    Schedule (teamPeriod p x) := by
  classical
  change Schedule (fun i : (i : ι) × Fin (x i) => p i.1)
  have eq : Finset.univ.image (fun i : (i : ι) × Fin (x i) => p i.1)=Finset.univ.image p := by
    ext v
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨i.1,rfl⟩
    · rintro ⟨i,rfl⟩; exact ⟨⟨i,⟨0,xp i⟩⟩,rfl⟩
  apply known ((i : ι) × Fin (x i)) (fun u => p u.1) (fun u => pos u.1)
  · rwa [eq]
  · rw [eq,Fintype.sum_sigma]
    simpa [div_eq_mul_inv] using density
end Groups2742
end

section
set_option autoImplicit false
namespace Groups2742
theorem of_sorted {k m : ℕ} (a : Fin m→ℕ) (level : ℕ) (pos : ∀i,level≤a i)
    (sz : (Finset.univ.image a).card=k) (t : ℝ)
    (D : t ≤ ∑j,(1:ℝ)/a j)
    (one : ∀ (p x : Fin k→ℕ), StrictMono p → (∀i,level≤p i) →
      (∀i,0 < x i) → t ≤ ∑i,(x i:ℝ)/p i → Schedule (teamPeriod p x)) :
    pinwheel_cover_schedulable a := by
  classical
  let s:=Finset.univ.image a
  have card : s.card=k := sz
  let ord:=s.orderIsoOfFin card
  let p : Fin k→ℕ:=fun i=>(ord i).val
  have inc : StrictMono p := fun i j h=>ord.strictMono h
  let fibers (i : Fin k): Finset (Fin m):=Finset.univ.filter fun j=>a j=p i
  let x (i : Fin k) := (fibers i).card
  let fi (i : Fin k) : ↥(fibers i) ≃ Fin (x i) := Fintype.equivFinOfCardEq (by simp [x])
  let ungroup (u : TeamAgents x) : Fin m:=((fi u.1).symm u.2).val
  have label (u : TeamAgents x) : a (ungroup u)=p u.1 := (Finset.mem_filter.mp ((fi u.1).symm u.2).property).2
  have inj : Function.Injective ungroup := by
    rintro ⟨i,t⟩ ⟨j,v⟩ eq
    have ij : i=j := inc.injective ((label ⟨i,t⟩).symm.trans ((congrArg a eq).trans (label ⟨j,v⟩)))
    subst j; have eq' : (fi i).symm t=(fi i).symm v := Subtype.ext eq
    exact congrArg (Sigma.mk i) ((fi i).symm.injective eq')
  have onto : Function.Surjective ungroup := by
    intro j
    let v : s:=⟨a j,Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
    let i:=ord.symm v
    have eq : p i=a j := congrArg Subtype.val (ord.apply_symm_apply v)
    let w : fibers i:=⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm⟩⟩
    refine ⟨⟨i,fi i w⟩,?_⟩
    change ((fi i).symm (fi i w)).val=j; simp [w]
  let E:=Equiv.ofBijective ungroup ⟨inj,onto⟩
  have rate : (∑u : TeamAgents x,(1:ℝ)/a (ungroup u))=∑i,(x i:ℝ)/p i := by
    simp_rw [label]; rw [Fintype.sum_sigma]; simp [div_eq_mul_inv]
  have total := E.sum_comp (fun j=>(1:ℝ)/a j)
  change (∑u : TeamAgents x,(1:ℝ)/a (ungroup u))=(∑j,(1:ℝ)/a j) at total
  have both (i) : level≤p i ∧ 0 < x i := by
    obtain ⟨j,_,eq⟩:=Finset.mem_image.mp (ord i).property
    refine ⟨?_,Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩⟩⟩
    change level ≤ (ord i).val
    rw [←eq]; exact pos j
  apply transfer ungroup inj (fun i=>(label i).le)
  apply one p x inc (fun i=>(both i).1) (fun i=>(both i).2)
  rwa [←rate,total]
theorem two_sorted (p x : Fin 2→ℕ) (hp : ∀i,0 < p i)
    (h : (1:ℝ) ≤ ∑i,(x i:ℝ)/p i) : Schedule (teamPeriod p x) := by
  let put : Fin (x 0) ⊕ Fin (x 1) → TeamAgents x := Sum.elim (fun i=>⟨0,i⟩) (fun j=>⟨1,j⟩)
  have inj : Function.Injective put := by
    rintro (u|u) (v|v) eq
    · exact congrArg Sum.inl (Sigma.mk.inj eq).2.eq
    · have bad : (0:Fin 2)=1 := congrArg Sigma.fst eq; contradiction
    · have bad : (1:Fin 2)=0 := congrArg Sigma.fst eq; contradiction
    · exact congrArg Sum.inr (Sigma.mk.inj eq).2.eq
  apply transfer put inj _ (two (p 0) (p 1) (x 0) (x 1) (hp 0) (hp 1) (by simpa [Fin.sum_univ_two] using h))
  intro i; cases i <;> rfl
theorem under_two (n : ℕ) (a : Fin n→ℕ) (pos : ∀i,0 < a i)
    (card : (Finset.univ.image a).card ≤ 2) (D : (1:ℝ) ≤ ∑i,(1:ℝ)/a i) :
    pinwheel_cover_schedulable a := by
  generalize eq : (Finset.univ.image a).card=k at card
  apply of_sorted a 1 pos eq 1 D
  intro p x mono hp hx ds
  interval_cases k
  · norm_num at ds
  · have h : p 0 ≤ x 0 := by
      have h' : (1:ℝ) ≤ (x 0:ℝ)/p 0 := by simpa using ds
      have z := (le_div_iff₀ (by exact_mod_cast hp 0 : (0:ℝ) < p 0)).mp h'
      simpa using (show p 0 ≤ x 0 by exact_mod_cast (by simpa using z : (p 0:ℝ) ≤ x 0))
    let e (i : Fin (x 0)) : TeamAgents x := ⟨0,i⟩
    exact transfer (p:=fun _ : Fin (x 0)=>p 0) e (fun u v q=>(Sigma.mk.inj q).2.eq) (fun _=>le_rfl) (Mechanical2742.uniform _ _ (hx 0) h)
  · exact two_sorted p x hp ds
end Groups2742
end

section
set_option autoImplicit false
namespace Groups2742
theorem fold_family {n : ℕ} (p x : Fin n → ℕ) (i : Fin n) (hp : 0 < p i) (hx : x i < p i)
    (s : Finset (Fin n)) (avoid : i∉s)
    (h : Schedule (teamPeriod (fun j : s => pinwheel_team_fold_period (p i) (x i) (p j))
      (fun j : s=>x j))) : Schedule (teamPeriod p x) := by
  let B := TeamAgents (fun j : s=>x j)
  let q : B→ℕ := fun j=>p j.1.val
  let put : Fin (x i) ⊕ B → TeamAgents x := Sum.elim (fun j=>⟨i,j⟩)
    (fun j=>⟨j.1.val,j.2⟩)
  have inj : Function.Injective put := by
    rintro (u|⟨⟨j,hj⟩,u⟩) (v|⟨⟨k,hk⟩,v⟩) eq
    · have uv : u=v := (Sigma.mk.inj eq).2.eq
      exact congrArg Sum.inl uv
    · have ik : i=k := congrArg Sigma.fst eq
      exact False.elim (avoid (ik ▸ hk))
    · have ji : j=i := congrArg Sigma.fst eq
      exact False.elim (avoid (ji ▸ hj))
    · have jk : j=k := congrArg Sigma.fst eq
      subst k
      have uv : u=v := (Sigma.mk.inj eq).2.eq
      subst v; rfl
  apply transfer put inj _ (lift (p i) (x i) hp hx q h)
  intro a; cases a <;> rfl
theorem on_fold (small : Small) (p x : Fin 4→ℕ) (i : Fin 4) (hp : ∀j,0 < p j) (hx : ∀j,0 < x j ∧ x j < p j)
    (target : let s:=Finset.univ.erase i
              let q:=fun j=>pinwheel_team_fold_period (p i) (x i) (p j)
              (if (s.image q).card ≤ 2 then (1:ℝ) else 13/12) ≤ ∑ j∈s,(x j:ℝ)/q j) :
    Schedule (teamPeriod p x) := by
  classical
  let s:=Finset.univ.erase i
  let q:=fun j=>pinwheel_team_fold_period (p i) (x i) (p j)
  have im : Finset.univ.image (fun j : s=>q j)=s.image q := by
    ext v
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,rfl⟩; exact ⟨j,j.property,rfl⟩
    · rintro ⟨j,m,rfl⟩; exact ⟨⟨j,m⟩,rfl⟩
  apply fold_family p x i (hp i) (hx i).2 s (by simp [s])
  apply small_family small (fun j:s=>q j) (fun j:s=>x j)
  · intro j; exact PinwheelFirstFold.qpos (hp i) (hx i).2 (hp _)
  · intro j; exact (hx _).1
  · rw [im]
    exact (Finset.card_image_le.trans (by simp [s]))
  · rw [im]
    rw [Finset.sum_coe_sort s (fun j=>(x j:ℝ)/q j)]
    exact target
end Groups2742
end

section
set_option autoImplicit false
namespace Groups2742
def Bound (k : ℕ) (t : ℝ) : Prop := ∀ n (a : Fin n→ℕ), (∀i,0 < a i) →
  (Finset.univ.image a).card ≤ k → t ≤ ∑i,(1:ℝ)/a i → pinwheel_cover_schedulable a
theorem typed {α : Type} [Fintype α] {k : ℕ} {t : ℝ} (g : Bound k t) (p : α→ℕ) (pos : ∀i,0<p i)
    (cnt : (Finset.univ.image p).card≤k) (D : t ≤ ∑i,(1:ℝ)/p i) : Schedule p := by
  classical
  let e:=(Fintype.equivFin α).symm
  let q:=fun i=>p (e i)
  have im : Finset.univ.image q=Finset.univ.image p := by
    change Finset.univ.image (p ∘ e)=_
    rw [←Finset.image_image,Finset.image_univ_of_surjective e.surjective]
  apply (equiv_iff e p).mp
  apply g _ q (fun j=>pos _) (im ▸ cnt)
  change t ≤ ∑i,(1:ℝ)/p (e i)
  rwa [e.sum_comp (fun i=>(1:ℝ)/p i)]
theorem on_set {n k : ℕ} {t : ℝ} (g : Bound k t) (s : Finset (Fin n)) (p x : Fin n→ℕ)
    (pos : ∀i,0 < p i) (xt : ∀i,0 < x i) (cnt : (s.image p).card≤k)
    (D : t ≤ ∑i∈s,(x i:ℝ)/p i) : Schedule (teamPeriod (fun j:s=>p j.val) (fun j:s=>x j.val)) := by
  classical
  let x' := fun j : s=>x j.val
  let q := fun u : TeamAgents x'=>p u.1.val
  have im : Finset.univ.image q=s.image p := by
    ext z
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨u,rfl⟩; exact ⟨u.1.val,u.1.property,rfl⟩
    · rintro ⟨i,hi,rfl⟩; exact ⟨⟨⟨i,hi⟩,⟨0,xt i⟩⟩,rfl⟩
  apply typed g q (fun u=>pos _) (im ▸ cnt)
  change t ≤ ∑u : (j : s) × Fin (x j.val), (1:ℝ)/p u.1.val
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,one_div]
  have eq := Finset.sum_coe_sort s (fun j=>(x j:ℝ)*(p j:ℝ)⁻¹)
  rw [eq]; simpa [div_eq_mul_inv] using D
theorem from_subset {n : ℕ} (p x : Fin n→ℕ) (s : Finset (Fin n))
    (sc : Schedule (teamPeriod (fun j:s=>p j.val) (fun j:s=>x j.val))) : Schedule (teamPeriod p x) := by
  let e (u : TeamAgents (fun j:s=>x j.val)) : TeamAgents x:=⟨u.1.val,u.2⟩
  apply transfer e _ (fun _=>le_rfl) sc
  rintro ⟨⟨i,hi⟩,u⟩ ⟨⟨j,hj⟩,v⟩ h
  have ij : i=j := congrArg Sigma.fst h
  subst j
  have uv : u=v := (Sigma.mk.inj h).2.eq
  subst v; rfl
theorem from_full_team {n : ℕ} (p x : Fin n→ℕ) {i : Fin n} (hp : 0 < x i) (h : p i ≤ x i) :
    Schedule (teamPeriod p x) := by
  let e (j : Fin (x i)) : TeamAgents x := ⟨i,j⟩
  exact transfer (p:=fun _ : Fin (x i)=>p i) e (fun j k eq=>(Sigma.mk.inj eq).2.eq) (fun _=>le_rfl) (Mechanical2742.uniform _ _ hp h)
theorem use_fold {n k : ℕ} {t : ℝ} (g : Bound k t) (p x : Fin n→ℕ) (i : Fin n)
    (pp : ∀j,0 < p j) (xp : ∀j,0 < x j) (lt : x i < p i)
    (cnt : ((Finset.univ.erase i).image (fun j=>pinwheel_team_fold_period (p i) (x i) (p j))).card≤k)
    (D : t ≤ ∑j∈Finset.univ.erase i, (x j:ℝ)/pinwheel_team_fold_period (p i) (x i) (p j)) :
    Schedule (teamPeriod p x) := by
  apply fold_family p x i (pp i) lt (Finset.univ.erase i) (by simp)
  exact on_set g _ _ x (fun j=>PinwheelFirstFold.qpos (pp i) lt (pp j)) xp cnt D
end Groups2742
end

section
set_option autoImplicit false
namespace Groups2742
def ThreeTeams : Prop := ∀ a b c x y z : ℕ, 0<a → 0<b → 0<c →
    (13:ℝ)/12 ≤ (x:ℝ)/a + (y:ℝ)/b + (z:ℝ)/c →
    pinwheel_cover_schedulable (Fin.append (fun _ : Fin x=>a) (Fin.append (fun _ : Fin y=>b) (fun _ : Fin z=>c)))
theorem three_of_teams (g : ThreeTeams) : Bound 3 (13/12) := by
  intro n a ap card D
  by_cases few : (Finset.univ.image a).card≤2
  · exact under_two n a ap few ((by norm_num : (1:ℝ) ≤ 13/12).trans D)
  apply of_sorted a 1 ap (show (Finset.univ.image a).card=3 by omega) (13/12) D
  intro p x _ pp _ d
  let q:=Fin.append (fun _ : Fin (x 0)=>p 0) (Fin.append (fun _ : Fin (x 1)=>p 1) (fun _ : Fin (x 2)=>p 2))
  let e:=(Equiv.sumCongr (Equiv.refl (Fin (x 0))) (finSumFinEquiv : Fin (x 1) ⊕ Fin (x 2) ≃ _)).trans finSumFinEquiv
  have sc := (equiv_iff e q).mpr (g (p 0) (p 1) (p 2) (x 0) (x 1) (x 2) (pp 0) (pp 1) (pp 2)
    (by simpa [Fin.sum_univ_three,add_assoc] using d))
  let put : (Fin (x 0) ⊕ (Fin (x 1) ⊕ Fin (x 2))) → TeamAgents x :=
    Sum.elim (fun i=>⟨0,i⟩) (Sum.elim (fun i=>⟨1,i⟩) (fun i=>⟨2,i⟩))
  have inj : Function.Injective put := by
    rintro (i|i|i) (j|j|j) h
    · exact congrArg Sum.inl (Sigma.mk.inj h).2.eq
    · have z : (0:Fin 3)=1 := congrArg Sigma.fst h; contradiction
    · have z : (0:Fin 3)=2 := congrArg Sigma.fst h; contradiction
    · have z : (1:Fin 3)=0 := congrArg Sigma.fst h; contradiction
    · exact congrArg Sum.inr (congrArg Sum.inl (Sigma.mk.inj h).2.eq)
    · have z : (1:Fin 3)=2 := congrArg Sigma.fst h; contradiction
    · have z : (2:Fin 3)=0 := congrArg Sigma.fst h; contradiction
    · have z : (2:Fin 3)=1 := congrArg Sigma.fst h; contradiction
    · exact congrArg Sum.inr (congrArg Sum.inr (Sigma.mk.inj h).2.eq)
  apply transfer put inj _ sc
  rintro (i|i|i) <;> simp [put,e,q,teamPeriod,Fin.append_left,Fin.append_right]
end Groups2742
end

section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace PinwheelThreeSharp2742
open SixTree2742
def one : Fr := ⟨1,1⟩
def goal : Fr := ⟨13,12⟩
def special (a b : Team) := (a,b)∈([((2,1),(3,1)),((3,2),(4,1)),((3,1),(5,3)),
  ((4,1),(7,5)),((5,2),(7,4))] : List (Team × Team))
instance (a b : Team) : Decidable (special a b) := inferInstanceAs (Decidable (_∈_))
def possible (a b : Team) (m : ℕ) : Bool :=
  let g:=gain a m
  less (plus goal (times g (fracAfter a b))) (plus (plus (rate a) (rate b)) g)
def failed (a b c : Team) : Bool := less (plus (fracAfter a b) (fracAfter a c)) one
def sizes (a : ℕ) : List Team := (List.range (a-1)).map fun x=>(a,x+1)
def small : List Team := (List.range 12).flatMap fun a=>if 2≤a then sizes a else []
def terminal (a b c : Team) := less (plus (plus (rate a) (rate b)) (rate c)) goal ||
  !(failed a b c && failed b a c && failed c a b)
def rowCheck (a b : Team) := decide (a.1≥b.1) || !less (plus (rate a) (rate b)) one || decide (special a b) ||
  (!(possible a b 45 && possible b a 45) && (List.range 45).all fun p=>decide (p≤b.1) ||
  !(possible a b p && possible b a p) || (sizes p).all (terminal a b))
def check (p : ℕ) := (sizes p).all fun a=>small.all (rowCheck a)
theorem checked2 : check 2=true := by decide +kernel
theorem checked3 : check 3=true := by decide +kernel
theorem checked4 : check 4=true := by decide +kernel
theorem checked5 : check 5=true := by decide +kernel
theorem checked6 : check 6=true := by decide +kernel
theorem checked7 : check 7=true := by decide +kernel
theorem checked8 : check 8=true := by decide +kernel
theorem checked9 : check 9=true := by decide +kernel
theorem checked10 : check 10=true := by decide +kernel
theorem checked11 : check 11=true := by decide +kernel
theorem checked (p : ℕ) (lo : 2≤p) (ub : p<12) : check p=true := by
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le lo
  match i with
  | 0 => exact checked2
  | 1 => exact checked3
  | 2 => exact checked4
  | 3 => exact checked5
  | 4 => exact checked6
  | 5 => exact checked7
  | 6 => exact checked8
  | 7 => exact checked9
  | 8 => exact checked10
  | 9 => exact checked11
  | i+10 => omega
theorem mem_sizes {a : Team} (g : Good a) : a∈sizes a.1 :=
  List.mem_map.mpr ⟨a.2-1,List.mem_range.mpr (by have :=g.1;have :=g.2;omega),
    Prod.ext rfl (by have :=g.1;omega)⟩
theorem mem_small {a : Team} (g : Good a) (lo : 2≤a.1) (ub : a.1<12) : a∈small := by
  apply List.mem_flatMap.mpr
  exact ⟨a.1,List.mem_range.mpr ub,by simpa [lo] using mem_sizes g⟩
theorem fold_bool {a b c : Team} (ga : Good a) (gb : Good b) (gc : Good c) :
    failed a b c=true ↔ val (fracAfter a b)+val (fracAfter a c)<1 := by
  rw [failed,less_iff (plus_pos (q_pos ga gb) (q_pos ga gc)) (by decide : Pos one),
    plus_val (q_pos ga gb) (q_pos ga gc)]
  norm_num [val,one]
theorem plausible {a b c : Team} (ga : Good a) (gb : Good b) (gc : Good c) {m : ℕ} (hm : 0 < m) (cl : m ≤ c.1)
    (tot : (13:ℝ)/12 ≤ val (rate a)+val (rate b)+val (rate c))
    (short : val (fracAfter a b)+val (fracAfter a c)<1) : possible a b m=true := by
  let g:=gain a m
  have gp : Pos g := gain_pos ga hm
  have w:=weighted ga gc hm cl
  have s:=mul_lt_mul_of_pos_left short (gain_strict ga hm)
  rw [possible,less_iff (plus_pos (by decide : Pos goal) (times_pos gp (q_pos ga gb)))
     (plus_pos (plus_pos (rate_pos ga) (rate_pos gb)) gp),
     plus_val (by decide : Pos goal) (times_pos gp (q_pos ga gb)),times_val,
     plus_val (plus_pos (rate_pos ga) (rate_pos gb)) gp,plus_val (rate_pos ga) (rate_pos gb)]
  change 13/12 + val (gain a m)*val (fracAfter a b) < val (rate a)+val (rate b)+val (gain a m)
  linarith only [tot,w,s]
theorem obstruction {a b c : Team} (ga : Good a) (gb : Good b) (gc : Good c)
    (lo : 2≤a.1) (ab : a.1<b.1) (bc : b.1<c.1)
    (non : ¬special a b)
    (tot : (13:ℝ)/12 ≤ val (rate a)+val (rate b)+val (rate c))
    (raw : val (rate a)+val (rate b)<1)
    (fa : val (fracAfter a b)+val (fracAfter a c)<1)
    (fb : val (fracAfter b a)+val (fracAfter b c)<1)
    (fc : val (fracAfter c a)+val (fracAfter c b)<1) : False := by
  have bl : b.1<12 := by
    by_contra! h
    have v:=weighted ga gb (by decide : 0<12) h
    have w:=weighted ga gc (by decide : 0<12) (h.trans bc.le)
    have z:=mul_lt_mul_of_pos_left fa (gain_strict ga (by decide : 0<12))
    have aa : 1 ≤ a.1 := good_period ga
    have xx : a.2≤a.1 := ga.2.le
    have den : (0:ℝ)<a.1 := by exact_mod_cast aa
    have loss : val (gain a 12) ≤ 1-val (rate a)+1/12 := by
      dsimp [gain,val,SixTree2742.rate]
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub xx,Nat.cast_sub aa]
      push_cast; field_simp; linarith
    linarith only [tot,v,w,z,loss]
  have ia:=mem_sizes ga
  have ib:=mem_small gb (lo.trans ab.le) bl
  have hit:=List.all_eq_true.mp (List.all_eq_true.mp (checked _ lo (ab.trans bl)) a ia) b ib
  have raw' : less (plus (rate a) (rate b)) one=true := by
    rw [less_iff (plus_pos (rate_pos ga) (rate_pos gb)) (by decide : Pos one),
       plus_val (rate_pos ga) (rate_pos gb)]; simpa [val,one] using raw
  simp only [rowCheck,not_le_of_gt ab,decide_false,Bool.false_or,raw',Bool.not_true,
    non,Bool.and_eq_true] at hit
  have cl : c.1<45 := by
    by_contra! h
    have v:=plausible ga gb gc (by decide : 0<45) h tot fa
    have w:=plausible gb ga gc (by decide : 0<45) h (by linarith) fb
    have s:=hit.1
    simp [v,w] at s
  have hc:=List.all_eq_true.mp hit.2 c.1 (List.mem_range.mpr cl)
  have cp:=good_period gc
  have v:=plausible ga gb gc cp le_rfl tot fa
  have w:=plausible gb ga gc cp le_rfl (by linarith) fb
  simp only [not_le_of_gt bc,decide_false,Bool.false_or,v,w,Bool.and_self,Bool.not_true] at hc
  have s:=List.all_eq_true.mp hc c (mem_sizes gc)
  have eq : less (plus (plus (rate a) (rate b)) (rate c)) goal=false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    rw [less_iff (plus_pos (plus_pos (rate_pos ga) (rate_pos gb)) (rate_pos gc))
      (by decide : Pos goal),plus_val (plus_pos (rate_pos ga) (rate_pos gb)) (rate_pos gc),
      plus_val (rate_pos ga) (rate_pos gb)] at yes
    exact not_lt_of_ge tot (by simpa [val,goal] using yes)
  simp [terminal,eq,(fold_bool ga gb gc).mpr fa,(fold_bool gb ga gc).mpr fb,(fold_bool gc ga gb).mpr fc] at s
end PinwheelThreeSharp2742
end

section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace PinwheelKernel9_2742
def periods := Fin.append (fun _ : Fin 1=>4) (fun _ : Fin 5=>7)
def word : Fin 45 → Option (Fin 6) := ![none,some 1,some 0,some 2,some 3,some 4,some 0,some 5,some 1,none,some 2,some 0,some 3,some 4,some 5,some 0,some 1,some 2,none,some 3,some 0,some 4,some 5,some 1,some 0,some 2,some 3,none,some 4,some 0,some 5,some 1,some 2,some 0,some 3,some 4,none,some 5,some 0,some 1,some 2,some 3,some 0,some 4,some 5]
def schedule (t : ℕ) : Option (Fin 6) := word ⟨t%45,Nat.mod_lt _ (by decide)⟩
theorem word_none : ∀r : Fin 45,word r=none ↔ r.val%9=0 := by decide +kernel
theorem word_spacing : ∀ (r : Fin 45) (d : Fin 7) (i : Fin 6),
    0<d.val → word r=some i → word ⟨(r.val+d.val)%45,Nat.mod_lt _ (by decide)⟩=some i → periods i≤d.val :=
  by decide +kernel
theorem none_iff (t : ℕ) : schedule t=none ↔ ∃j,9*j=t := by
  rw [schedule,word_none]
  have hmod : (t%45)%9=t%9 := by omega
  rw [hmod,←Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨j,hj⟩; exact ⟨j,by omega⟩
  · rintro ⟨j,rfl⟩; exact ⟨j,rfl⟩
theorem spacing (t u : ℕ) (i : Fin 6) (lt : t<u)
    (ha : schedule t=some i) (hb : schedule u=some i) : periods i ≤ u-t := by
  by_contra h
  have max : periods i≤7 := by fin_cases i <;> decide
  have hd : u-t<7 := by omega
  have eq : u%45 = ((t%45)+(u-t))%45 := by omega
  apply h (word_spacing ⟨t%45,Nat.mod_lt _ (by decide)⟩ ⟨u-t,hd⟩ i (by simp;omega) ha _)
  simpa [schedule,eq] using hb
end PinwheelKernel9_2742

namespace PinwheelKernel10_2742
def periods := Fin.append (fun _ : Fin 2=>5) (fun _ : Fin 4=>7)
def word : Fin 40 → Option (Fin 6) := ![none,some 2,some 0,some 1,some 3,some 4,some 5,some 0,some 1,some 2,none,some 3,some 0,some 1,some 4,some 5,some 2,some 0,some 1,some 3,none,some 4,some 0,some 1,some 5,some 2,some 3,some 0,some 1,some 4,none,some 5,some 0,some 1,some 2,some 3,some 4,some 0,some 1,some 5]
def schedule (t : ℕ) : Option (Fin 6) := word ⟨t%40,Nat.mod_lt _ (by decide)⟩
theorem word_none : ∀r : Fin 40,word r=none ↔ r.val%10=0 := by decide +kernel
theorem word_spacing : ∀ (r : Fin 40) (d : Fin 7) (i : Fin 6),
    0<d.val → word r=some i → word ⟨(r.val+d.val)%40,Nat.mod_lt _ (by decide)⟩=some i → periods i≤d.val :=
  by decide +kernel
theorem none_iff (t : ℕ) : schedule t=none ↔ ∃j,10*j=t := by
  rw [schedule,word_none]
  have hmod : (t%40)%10=t%10 := by omega
  rw [hmod,←Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨j,hj⟩; exact ⟨j,by omega⟩
  · rintro ⟨j,rfl⟩; exact ⟨j,rfl⟩
theorem spacing (t u : ℕ) (i : Fin 6) (lt : t<u)
    (ha : schedule t=some i) (hb : schedule u=some i) : periods i ≤ u-t := by
  by_contra h
  have max : periods i≤7 := by fin_cases i <;> decide
  have hd : u-t<7 := by omega
  have eq : u%40 = ((t%40)+(u-t))%40 := by omega
  apply h (word_spacing ⟨t%40,Nat.mod_lt _ (by decide)⟩ ⟨u-t,hd⟩ i (by simp;omega) ha _)
  simpa [schedule,eq] using hb
end PinwheelKernel10_2742

namespace PinwheelKernels2742
theorem fill {m z L c : ℕ} (p : Fin m→ℕ) (hL : 0<L) (hz : 0<z) (cap : c≤L*z)
    (s : ℕ→Option (Fin m)) (none_iff : ∀t,s t=none ↔ ∃j,L*j=t)
    (spacing : ∀ t u i,t<u → s t=some i → s u=some i → p i≤u-t) :
    pinwheel_cover_schedulable (Fin.append p (fun _ : Fin z=>c)) := by
  apply pinwheel_cover_merge_partial_and_indexed_schedule p (fun _ : Fin z=>z) (fun _ : Fin z=>c)
    (fun j=>L*j) (fun _ _ h=>Nat.mul_lt_mul_of_pos_left h hL) s none_iff spacing
  · intro i j l lt h
    calc c ≤ L*z := cap
         _ ≤ L*(l-j) := Nat.mul_le_mul_left _ h
         _ = L*l-L*j := Nat.mul_sub _ _ _
  · exact Mechanical2742.uniform z z hz le_rfl
end PinwheelKernels2742
end

section
set_option autoImplicit false
namespace Groups2742
open SixTree2742
theorem before_three (p x : Fin 3→ℕ)
    (sc : pinwheel_cover_schedulable (Fin.append (Fin.append (fun _ : Fin (x 0)=>p 0) (fun _ : Fin (x 1)=>p 1))
      (fun _ : Fin (x 2)=>p 2))) : Schedule (teamPeriod p x) := by
  let q:=Fin.append (Fin.append (fun _ : Fin (x 0)=>p 0) (fun _ : Fin (x 1)=>p 1)) (fun _ : Fin (x 2)=>p 2)
  let e:=(Equiv.sumCongr (finSumFinEquiv : Fin (x 0) ⊕ Fin (x 1) ≃ _) (Equiv.refl (Fin (x 2)))).trans finSumFinEquiv
  let put : ((Fin (x 0) ⊕ Fin (x 1)) ⊕ Fin (x 2)) → TeamAgents x :=
    Sum.elim (Sum.elim (fun i=>⟨0,i⟩) (fun i=>⟨1,i⟩)) (fun i=>⟨2,i⟩)
  have inj : Function.Injective put := by
    rintro ((i|i)|i) ((j|j)|j) h
    · exact congrArg Sum.inl (congrArg Sum.inl (Sigma.mk.inj h).2.eq)
    · have z : (0:Fin 3)=1 := congrArg Sigma.fst h; contradiction
    · have z : (0:Fin 3)=2 := congrArg Sigma.fst h; contradiction
    · have z : (1:Fin 3)=0 := congrArg Sigma.fst h; contradiction
    · exact congrArg Sum.inl (congrArg Sum.inr (Sigma.mk.inj h).2.eq)
    · have z : (1:Fin 3)=2 := congrArg Sigma.fst h; contradiction
    · have z : (2:Fin 3)=0 := congrArg Sigma.fst h; contradiction
    · have z : (2:Fin 3)=1 := congrArg Sigma.fst h; contradiction
    · exact congrArg Sum.inr (Sigma.mk.inj h).2.eq
  apply transfer put inj _ ((equiv_iff e q).mpr sc)
  rintro ((i|i)|i) <;> simp [put,e,q,teamPeriod,Fin.append_left,Fin.append_right]
theorem cap_of_rate {c z L : ℕ} (hc : 0<c) (hl : 0<L) (mass : 1/(L:ℝ) ≤ (z:ℝ)/c) : c≤L*z := by
  have r:=(div_le_div_iff₀ (by exact_mod_cast hl : (0:ℝ)<L) (by exact_mod_cast hc : (0:ℝ)<c)).mp mass
  exact_mod_cast (by simpa [mul_comm] using r : (c:ℝ) ≤ L*z)
theorem sharp_special (p x : Fin 3→ℕ) (pp : ∀i,0<p i) (xp : ∀i,0<x i) (ll : ∀i,x i<p i)
    (hit : PinwheelThreeSharp2742.special (p 0,x 0) (p 1,x 1))
    (D : (13:ℝ)/12 ≤ ∑i,(x i:ℝ)/p i) : Schedule (teamPeriod p x) := by
  classical
  have d : (13:ℝ)/12 ≤ (x 0:ℝ)/p 0+(x 1:ℝ)/p 1+(x 2:ℝ)/p 2 := by simpa [Fin.sum_univ_three,add_assoc] using D
  simp [PinwheelThreeSharp2742.special] at hit
  rcases hit with ⟨⟨p0,x0⟩,p1,x1⟩|⟨⟨p0,x0⟩,p1,x1⟩|⟨⟨p0,x0⟩,p1,x1⟩|⟨⟨p0,x0⟩,p1,x1⟩|⟨⟨p0,x0⟩,p1,x1⟩
  · have cap : p 2≤4*x 2 := by
      apply cap_of_rate (pp 2) (by decide : 0<4)
      norm_num [p0,p1,x0,x1] at d ⊢; linarith
    apply use_fold under_two p x 0 pp xp (ll 0) (Finset.card_image_le.trans (by simp))
    rw [show Finset.univ.erase (0:Fin 3)={1,2} by decide]
    simp only [Finset.sum_insert (by decide : (1:Fin 3)∉({2}:Finset (Fin 3))),Finset.sum_singleton]
    rw [p0,x0,p1,x1]
    let c:=p 2
    have hc : 0<c := pp 2
    have hq : 0 < pinwheel_team_fold_period 2 1 c := PinwheelFirstFold.qpos (by decide) (by decide) hc
    have le : pinwheel_team_fold_period 2 1 c ≤ 2*x 2 := by
      dsimp [pinwheel_team_fold_period,c]; omega
    have h : (1:ℝ)/2 ≤ (x 2:ℝ)/pinwheel_team_fold_period 2 1 c := by
      apply (div_le_div_iff₀ (by norm_num) (by exact_mod_cast hq)).mpr
      exact_mod_cast (by simpa [Nat.mul_comm] using le : 1*pinwheel_team_fold_period 2 1 c≤x 2*2)
    rw [show pinwheel_team_fold_period 2 1 3=2 by decide]
    norm_num only [Nat.cast_one,Nat.cast_ofNat]
    dsimp [c] at h; linarith
  · have cap : p 2≤6*x 2 := by
      apply cap_of_rate (pp 2) (by decide : 0<6)
      norm_num [p0,p1,x0,x1] at d ⊢; linarith
    apply use_fold under_two p x 0 pp xp (ll 0) (Finset.card_image_le.trans (by simp))
    rw [show Finset.univ.erase (0:Fin 3)={1,2} by decide]
    simp only [Finset.sum_insert (by decide : (1:Fin 3)∉({2}:Finset (Fin 3))),Finset.sum_singleton]
    rw [p0,x0,p1,x1]
    let c:=p 2
    have hc : 0<c := pp 2
    have hq : 0 < pinwheel_team_fold_period 3 2 c := PinwheelFirstFold.qpos (by decide) (by decide) hc
    have le : pinwheel_team_fold_period 3 2 c ≤ 2*x 2 := by
      dsimp [pinwheel_team_fold_period,c]; omega
    have h : (1:ℝ)/2 ≤ (x 2:ℝ)/pinwheel_team_fold_period 3 2 c := by
      apply (div_le_div_iff₀ (by norm_num) (by exact_mod_cast hq)).mpr
      exact_mod_cast (by simpa [Nat.mul_comm] using le : 1*pinwheel_team_fold_period 3 2 c≤x 2*2)
    rw [show pinwheel_team_fold_period 3 2 4=2 by decide]
    norm_num only [Nat.cast_one,Nat.cast_ofNat]
    dsimp [c] at h; linarith
  · have cap : p 2≤7*x 2 := by
      apply cap_of_rate (pp 2) (by decide : 0<7)
      norm_num [p0,p1,x0,x1] at d ⊢; linarith
    apply before_three p x
    rw [p0,p1,x0,x1]
    obtain ⟨s,hn,hs⟩:=pinwheel_seven_slot_core_schedule
    have eq : Fin.append (fun _ : Fin 1=>3) (fun _ : Fin 3=>5)=(![3,5,5,5] : Fin 4→ℕ) := by
      funext i;fin_cases i <;> rfl
    rw [eq]; exact PinwheelKernels2742.fill _ (by decide) (xp 2) cap s hn hs
  · have cap : p 2≤9*x 2 := by
      apply cap_of_rate (pp 2) (by decide : 0<9)
      norm_num [p0,p1,x0,x1] at d ⊢; linarith
    apply before_three p x
    rw [p0,p1,x0,x1]
    exact PinwheelKernels2742.fill PinwheelKernel9_2742.periods (by decide) (xp 2) cap
      PinwheelKernel9_2742.schedule PinwheelKernel9_2742.none_iff PinwheelKernel9_2742.spacing
  · have cap : p 2≤10*x 2 := by
      apply cap_of_rate (pp 2) (by decide : 0<10)
      norm_num [p0,p1,x0,x1] at d ⊢; linarith
    apply before_three p x
    rw [p0,p1,x0,x1]
    exact PinwheelKernels2742.fill PinwheelKernel10_2742.periods (by decide) (xp 2) cap
      PinwheelKernel10_2742.schedule PinwheelKernel10_2742.none_iff PinwheelKernel10_2742.spacing
theorem sharp_sorted (p x : Fin 3→ℕ) (mono : StrictMono p) (pos : ∀i,0<p i)
    (xp : ∀i,0<x i) (D : (13:ℝ)/12 ≤ ∑i,(x i:ℝ)/p i) : Schedule (teamPeriod p x) := by
  classical
  by_contra no
  have lt (i) : x i < p i := lt_of_not_ge (fun h=>no (from_full_team p x (xp i) h))
  let a : Team:=(p 0,x 0)
  let b : Team:=(p 1,x 1)
  let c : Team:=(p 2,x 2)
  have pp (i) : 0<p i := by have :=pos i; omega
  have fail (i : Fin 3) : (∑j∈Finset.univ.erase i, (x j:ℝ)/pinwheel_team_fold_period (p i) (x i) (p j)) < 1 := by
    apply lt_of_not_ge
    intro h
    apply no (use_fold under_two p x i pp xp (lt i) _ h)
    exact Finset.card_image_le.trans (by simp)
  have zero : (Finset.univ.erase (0:Fin 3))={1,2} := by decide
  have one' : (Finset.univ.erase (1:Fin 3))={0,2} := by decide
  have two' : (Finset.univ.erase (2:Fin 3))={0,1} := by decide
  have fa := fail 0
  have fb := fail 1
  have fc := fail 2
  rw [zero] at fa; rw [one'] at fb; rw [two'] at fc
  simp only [Finset.sum_insert (by decide : (1:Fin 3)∉({2}:Finset (Fin 3))),Finset.sum_insert (by decide : (0:Fin 3)∉({2}:Finset (Fin 3))),
    Finset.sum_insert (by decide : (0:Fin 3)∉({1}:Finset (Fin 3))),Finset.sum_singleton] at fa fb fc
  have hraw : (x 0:ℝ)/p 0 + (x 1:ℝ)/p 1 < 1 := by
    apply lt_of_not_ge
    intro h
    let s : Finset (Fin 3):={0,1}
    apply no (from_subset p x s _)
    apply on_set under_two s p x pp xp
    · exact Finset.card_image_le.trans (by decide)
    · simpa [s] using h
  by_cases special : PinwheelThreeSharp2742.special a b
  · exact no (sharp_special p x pp xp lt special D)
  apply PinwheelThreeSharp2742.obstruction (a:=a) (b:=b) (c:=c) ⟨xp 0,lt 0⟩ ⟨xp 1,lt 1⟩ ⟨xp 2,lt 2⟩ (by have :=xp 0;have :=lt 0;omega : 2≤p 0)
    (mono (by decide : (0:Fin 3)<1)) (mono (by decide : (1:Fin 3)<2)) special _ hraw fa fb fc
  simpa [val,SixTree2742.rate,a,b,c,Fin.sum_univ_three,add_assoc] using D
theorem sharp_three (n : ℕ) (a : Fin n→ℕ) (pos : ∀i,0<a i)
    (card : (Finset.univ.image a).card≤3) (D : (13:ℝ)/12 ≤ ∑i,(1:ℝ)/a i) :
    pinwheel_cover_schedulable a := by
  by_cases small : (Finset.univ.image a).card≤2
  · exact under_two n a (fun i=>by have :=pos i;omega) small ((by norm_num : (1:ℝ) ≤ 13/12).trans D)
  exact of_sorted a 1 pos (show (Finset.univ.image a).card=3 by omega) (13/12) D sharp_sorted
end Groups2742
end
section
set_option autoImplicit false
namespace PinwheelFinish2742
open Groups2742
theorem known_three : ThreeTeams := by
  intro a b c x y z ap bp cp D
  let q:=Fin.append (fun _ : Fin x=>a) (Fin.append (fun _ : Fin y=>b) (fun _ : Fin z=>c))
  have mem (i) : q i∈({a,b,c} : Finset ℕ) := by
    refine Fin.addCases ?_ ?_ i
    · intro j;simp [q,Fin.append_left]
    · intro j;refine Fin.addCases ?_ ?_ j <;> intro h <;> simp [q,Fin.append_left,Fin.append_right]
  have cnt : (Finset.univ.image q).card≤3 := by
    have sub : Finset.univ.image q ⊆ {a,b,c} := by
      intro u hu; obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hu;exact mem i
    apply (Finset.card_le_card sub).trans
    calc ({a,b,c}:Finset ℕ).card ≤ ({b,c}:Finset ℕ).card+1 := Finset.card_insert_le ..
         _ ≤ (({c}:Finset ℕ).card+1)+1 := Nat.add_le_add_right (Finset.card_insert_le ..) 1
         _ = 3 := by simp
  refine sharp_three _ q ?_ cnt ?_
  · intro i
    have w:=mem i
    simp only [Finset.mem_insert,Finset.mem_singleton] at w
    rcases w with h|h|h <;> omega
  · dsimp only [q]
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
    rw [Fin.sum_univ_add (fun j : Fin (y+z)=> (1:ℝ)/(Fin.append (fun _ : Fin y=>b) (fun _ : Fin z=>c) j))]
    simpa [Fin.append_left,Fin.append_right,div_eq_mul_inv,add_assoc] using D
end PinwheelFinish2742
end

theorem pinwheel_three_team_cover_from_threshold (a b c x y z : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hD : (13 : ℝ)/12 ≤ (x : ℝ)/a + (y : ℝ)/b + (z : ℝ)/c) : pinwheel_cover_schedulable (Fin.append (fun _ : Fin x => a) (Fin.append (fun _ : Fin y => b) (fun _ : Fin z => c))) := by exact PinwheelFinish2742.known_three a b c x y z ha hb hc hD
