import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelCoverSchedulable
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.G

/-!
# pinwheel_cover_integer_folding_potential

Topic: algorithms   Node: c8aa148afa41

Provenance: helper lemma. Integer refinement of the bounded-period reduction in arXiv:2510.06533v3, Lemmas 4 and 5, toward arXiv:2612.00099, Conjecture 8.1. AFTD experiments 49161 and 49205.

Every unschedulable finite integer instance with minimum period three reduces to an unschedulable multiset of integers between three and twice the chosen scale k. Its modified reciprocal sum plus 1/max(k,M−1), where M is its maximum, bounds the original ordinary density plus the same potential evaluated at the original maximum. The modified summand is 1/a for a≤k and 1/(a−1) otherwise. Distinct copies of each period are individually labelled in both schedules.
-/

section
set_option Elab.async false
set_option autoImplicit false
namespace PinwheelIntegerFold

abbrev Bag := Multiset ℕ
def peak (s : Bag) := s.toFinset.sup id
def weight (k a : ℕ) : ℚ := 1 / ((if k<a then a-1 else a : ℕ):ℚ)
def pot (k M : ℕ) : ℚ := 1 / ((max k (M-1):ℕ):ℚ)
def total (k : ℕ) (s : Bag) : ℚ := (s.map (weight k)).sum
def raw (s : Bag) : ℚ := (s.map (fun a : ℕ => (1:ℚ) / (a:ℚ))).sum
def score (k : ℕ) (s : Bag) : ℚ := total k s + pot k (peak s)
theorem peak_cons (a : ℕ) (s : Bag) : peak (a::ₘs)=max a (peak s) := by simp [peak]
theorem peak_of_max {s : Bag} {v : ℕ} (hv : v∈s) (hm : ∀a∈s,a≤v) : peak s=v := by
  apply le_antisymm
  · apply Finset.sup_le; simpa using hm
  · exact Finset.le_sup (f:=id) (Multiset.mem_toFinset.mpr hv)
theorem total_cons (k a : ℕ) (s : Bag) : total k (a::ₘs)=weight k a + total k s := by simp [total]
theorem raw_le (k : ℕ) (hk : 2≤k) (s : Bag) : raw s≤total k s := by
  induction s using Multiset.induction_on with
  | empty => simp [raw,total]
  | cons a s ih =>
    rw [total_cons]; simp only [raw,Multiset.map_cons,Multiset.sum_cons]
    apply add_le_add _ ih
    by_cases h : k<a
    · rw [weight,if_pos h]
      apply one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0<a-1))
      exact_mod_cast Nat.sub_le _ _
    · simp [weight,h]
theorem pot_le {k a b : ℕ} (hk : 2≤k) (ab : a≤b) : pot k b≤pot k a := by
  apply one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < max k (a-1)))
  exact_mod_cast (by omega : max k (a-1) ≤ max k (b-1))
theorem pot_high {k a : ℕ} (h : k<a) : pot k a=weight k a := by simp [pot,weight,h,max_eq_right (by omega : k≤a-1)]
theorem pot_low {k a : ℕ} (h : a≤k) : pot k a=1/(k:ℚ) := by simp [pot,max_eq_left (by omega : a-1≤k)]
theorem delete_gain {k v : ℕ} (hk : 2≤k) (hv : 2*k<v) : weight k v+weight k v≤1/(k:ℚ) := by
  simp only [weight,if_pos (by omega : k<v)]
  rw [←add_div]
  apply (div_le_div_iff₀ (by exact_mod_cast (by omega : 0<v-1)) (by exact_mod_cast (by omega : 0<k))).mpr
  exact_mod_cast (by omega : (1+1)*k≤1*(v-1))
theorem merge_gain {k v u : ℕ} (hk : 2≤k) (hv : 2*k<v) (hu : k<u) :
    weight k v+weight k v≤weight k (min u ((v+1)/2)) := by
  let c:=min u ((v+1)/2)
  have hc : k<c := by dsimp [c]; omega
  change weight k v+weight k v≤weight k c
  simp only [weight,if_pos (by omega : k<v),if_pos hc]
  rw [←add_div]
  apply (div_le_div_iff₀ (by exact_mod_cast (by omega : 0<v-1)) (by exact_mod_cast (by omega : 0<c-1))).mpr
  have ub : c≤(v+1)/2 := min_le_right .. 
  exact_mod_cast (by omega : (1+1)*(c-1)≤1*(v-1))

/-- Bad families pass to subfamilies and survive replacing the two longest periods by a single alternating agent. -/
theorem reduce (k : ℕ) (hk : 2≤k) (Bad : Bag→Prop)
    (drop : ∀ (v : ℕ) (s : Bag),Bad (v::ₘs) → Bad s)
    (fold : ∀ (v u : ℕ) (s : Bag),u≤v → Bad (v::ₘu::ₘs) → Bad (min u ((v+1)/2)::ₘs))
    (s : Bag) (eligible : ∀a∈s,3≤a) (bad : Bad s) :
    ∃ b : Bag,Bad b ∧ (∀a∈b,3≤a ∧ a≤2*k) ∧ score k s ≤ score k b := by
  classical
  by_cases done : peak s≤2*k
  · refine ⟨s,bad,fun a ha=>⟨eligible a ha,?_⟩,le_rfl⟩
    exact (Finset.le_sup (f:=id) (Multiset.mem_toFinset.mpr ha)).trans done
  have sn : s≠0 := by rintro rfl; simp [peak] at done
  obtain ⟨v,hv,maxv⟩:=Multiset.exists_max_image id sn
  have vm := peak_of_max hv maxv
  have big : 2*k<v := by omega
  let r:=s.erase v
  have sr : v::ₘr=s := Multiset.cons_erase hv
  have elr (a : ℕ) (ha : a∈r) : 3≤a := eligible a (sr ▸ Multiset.mem_cons_of_mem ha)
  by_cases small : peak r≤k
  · refine ⟨r,drop v r (sr ▸ bad),?_,?_⟩
    · intro a ha
      have u : a≤peak r := Finset.le_sup (f:=id) (Multiset.mem_toFinset.mpr ha)
      exact ⟨elr a ha,by omega⟩
    · unfold score
      rw [vm,pot_high (by omega : k<v),←sr,total_cons,pot_low small]
      linarith only [delete_gain hk big]
  have rn : r≠0 := by rintro he; simp [he,peak] at small
  obtain ⟨u,hu,maxu⟩:=Multiset.exists_max_image id rn
  have um:=peak_of_max hu maxu
  have uhi : k<u := by omega
  let z:=r.erase u
  have rz : u::ₘz=r := Multiset.cons_erase hu
  let c:=min u ((v+1)/2)
  have hc : k<c := by dsimp [c]; omega
  have uv : u≤v := maxv u (sr ▸ Multiset.mem_cons_of_mem hu)
  have ns : Bad (c::ₘz) := fold v u z uv (by rwa [rz,sr])
  have zn (a : ℕ) (ha : a∈z) : a∈r := rz ▸ Multiset.mem_cons_of_mem ha
  have nz (a : ℕ) (ha : a∈c::ₘz) : 3≤a := by
    rcases Multiset.mem_cons.mp ha with e|h
    · omega
    · exact elr a (zn a h)
  obtain ⟨b,bb,br,safe⟩:=reduce k hk Bad drop fold (c::ₘz) nz ns
  refine ⟨b,bb,br,le_trans ?_ safe⟩
  have cu : c≤u := min_le_left .. 
  have pu : peak (c::ₘz) ≤ u := by
    rw [peak_cons]; apply max_le cu; apply Finset.sup_le
    intro j hj; exact maxu j (zn j (Multiset.mem_toFinset.mp hj))
  have pe := pot_le hk pu
  rw [pot_high uhi] at pe
  change total k s + pot k (peak s) ≤ total k (c::ₘz) + pot k (peak (c::ₘz))
  rw [vm,pot_high (by omega : k<v),←sr,←rz,total_cons,total_cons,total_cons]
  have gain := merge_gain hk big uhi
  change weight k v+weight k v≤weight k c at gain
  linarith only [gain,pe]
termination_by s.card
decreasing_by
  change (c ::ₘ z).card < s.card
  have h1:=congrArg Multiset.card sr
  have h2:=congrArg Multiset.card rz
  simp only [Multiset.card_cons] at h1 h2 ⊢
  omega

end PinwheelIntegerFold
end
section
set_option Elab.async false
set_option autoImplicit false
namespace PinwheelAlternate

def Covers {α : Type*} (a : α → ℕ) := ∃f : ℕ → α, ∀t u, t < u → f t = f u → a (f t) ≤ u-t

theorem transport {α β : Type*} {a : α → ℕ} {b : β → ℕ} (e : α → β) (inj : Function.Injective e)
    (smaller : ∀i,b (e i) ≤ a i) (h : Covers a) : Covers b := by
  obtain ⟨f,h⟩ := h
  exact ⟨e ∘ f,fun t u lt eq => (smaller (f t)).trans (h t u lt (inj eq))⟩

def opt {α : Type*} (c : ℕ) (a : α → ℕ) : Option α → ℕ
  | none => c
  | some i => a i

def visits {α : Type*} (f : ℕ → Option α) : ℕ → ℕ
  | 0 => 0
  | t+1 => visits f t + (if (f t).isNone then 1 else 0)

theorem visits_succ {α : Type*} (f : ℕ → Option α) (t : ℕ) :
    visits f (t+1) = visits f t + (if (f t).isNone then 1 else 0) := rfl

theorem middle {α : Type*} (f : ℕ → Option α) {t u : ℕ} (tu : t < u)
    (nil : f t=none) (same : visits f t % 2 = visits f u % 2) :
    ∃j,t<j ∧ j<u ∧ f j=none := by
  by_contra! h
  have const (j : ℕ) (lo : t+1≤j) (hi : j≤u) : visits f j=visits f t+1 := by
    induction j,lo using Nat.le_induction with
    | base => simp [visits_succ,nil]
    | succ j lo ih =>
      have ne:=h j (by omega) (by omega)
      rw [visits_succ,ih (by omega)]
      cases hfj : f j with
      | none => exact (ne hfj).elim
      | some i => simp
  have h1:=const u (by omega) le_rfl
  omega

/-- Replace a surrogate by two original agents on successive visits. -/
theorem split {α : Type*} (a : α → ℕ) (u v : ℕ) (uv : u≤v)
    (h : Covers (opt (min u ((v+1)/2)) a)) : Covers (opt v (opt u a)) := by
  let c:= min u ((v+1)/2)
  by_cases cheap : c=u
  · apply transport (a:=opt c a) (fun x : Option α => some x) (Option.some_injective _) ?_ h
    intro i
    cases i with
    | none => exact cheap.ge
    | some j => exact le_rfl
  obtain ⟨f,hf⟩:= h
  let g (t : ℕ) : Option (Option α) := match f t with
    | some i => some (some i)
    | none => if visits f t % 2 = 0 then none else some none
  refine ⟨g,?_⟩
  intro t z lt same
  cases ft : f t with
  | some i =>
    cases fz : f z with
    | some j =>
      have ij : i=j := by simpa [g,ft,fz] using same
      exact (show opt v (opt u a) (g t)=a i by simp [g,ft,opt]) ▸
        (by simpa [ft,opt] using hf t z lt (by simp [ft,fz,ij]))
    | none => simp [g,ft,fz] at same
  | none =>
    cases fz : f z with
    | some j => simp [g,ft,fz] at same
    | none =>
      have parity : visits f t % 2 = visits f z % 2 := by
        by_cases a0 : visits f t % 2=0 <;> by_cases b0 : visits f z % 2=0 <;>
          simp [g,ft,fz,a0,b0] at same <;> omega
      obtain ⟨j,tj,jz,fj⟩:=middle f lt ft parity
      have g1:=hf t j tj (ft.trans fj.symm)
      have g2:=hf j z jz (fj.trans fz.symm)
      rw [ft] at g1
      rw [fj] at g2
      change min u ((v+1)/2) ≤ j-t at g1
      change min u ((v+1)/2) ≤ z-j at g2
      have cap : v ≤ z-t := by dsimp [c] at cheap; omega
      simp only [g,ft]
      split <;> simp only [opt] <;> omega

end PinwheelAlternate
end
section
set_option Elab.async false
set_option autoImplicit false
namespace PinwheelIntegerFold
open PinwheelAlternate

abbrev Slots (s : Bag) := {z : ℕ × ℕ // z.2 < s.count z.1}
def covers (s : Bag) : Prop := Covers (fun z : Slots s => z.val.1)

def addSlot (c : ℕ) (s : Bag) : Option (Slots s) → Slots (c ::ₘ s)
  | none => ⟨(c,s.count c),by simp⟩
  | some z => ⟨z.val,z.property.trans_le (Multiset.count_le_count_cons _ _ _)⟩

theorem addSlot_inj (c : ℕ) (s : Bag) : Function.Injective (addSlot c s) := by
  intro i j eq
  have val:=congrArg Subtype.val eq
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j =>
      change (c,s.count c)=j.val at val
      have hj:=j.property
      rw [←val] at hj
      exact (Nat.lt_irrefl _ hj).elim
  | some i =>
    cases j with
    | none =>
      change i.val=(c,s.count c) at val
      have hi:=i.property
      rw [val] at hi
      exact (Nat.lt_irrefl _ hi).elim
    | some j => exact congrArg Option.some (Subtype.ext val)

theorem addSlot_onto (c : ℕ) (s : Bag) : Function.Surjective (addSlot c s) := by
  rintro ⟨⟨p,k⟩,hk⟩
  change k < (c::ₘs).count p at hk
  rw [Multiset.count_cons] at hk
  by_cases below : k < s.count p
  · exact ⟨some ⟨(p,k),below⟩,rfl⟩
  have same : p=c := by by_contra h; simp [h] at hk; omega
  subst p
  have idx : k=s.count c := by simp at hk; omega
  subst k
  exact ⟨none,rfl⟩

noncomputable def addEquiv (c : ℕ) (s : Bag) : Option (Slots s) ≃ Slots (c::ₘs) :=
  Equiv.ofBijective (addSlot c s) ⟨addSlot_inj c s,addSlot_onto c s⟩

theorem slot_rate (c : ℕ) (s : Bag) (i : Option (Slots s)) :
    (addEquiv c s i).val.1 = opt c (fun z : Slots s => z.val.1) i := by cases i <;> rfl

theorem drop_lifts (v : ℕ) (s : Bag) (h : covers s) : covers (v::ₘs) := by
  apply transport (a:=fun j : Slots s=>j.val.1) (b:=fun j : Slots (v::ₘs)=>j.val.1) (fun j : Slots s => addSlot v s (some j)) ?_ (fun _ => le_rfl) h
  exact (addSlot_inj v s).comp (Option.some_injective _)

theorem fold_lifts (v u : ℕ) (s : Bag) (uv : u≤v) (h : covers (min u ((v+1)/2)::ₘs)) :
    covers (v::ₘu::ₘs) := by
  let c:=min u ((v+1)/2)
  let a:=fun z : Slots s => z.val.1
  have shrunk : Covers (opt c a) := by
    apply transport (addEquiv c s).symm (addEquiv c s).symm.injective _ h
    intro j
    have eq:=slot_rate c s ((addEquiv c s).symm j)
    simpa only [Equiv.apply_symm_apply] using eq.ge
  have splitCal:=PinwheelAlternate.split a u v uv shrunk
  let e:=fun i : Option (Option (Slots s)) => addEquiv v (u::ₘs) (i.map (addEquiv u s))
  apply transport e ?_ ?_ splitCal
  · intro i j eq
    have eq' := (addEquiv v (u::ₘs)).injective eq
    cases i <;> cases j <;> simp_all [e]
  · intro i
    rw [show (e i).val.1 = _ from slot_rate v (u::ₘs) (i.map (addEquiv u s))]
    cases i with
    | none => exact le_rfl
    | some j => exact (slot_rate u s j).le

theorem finite_obstruction (k : ℕ) (hk : 2≤k) (s : Bag) (pos : ∀a∈s,3≤a)
    (bad : ¬covers s) : ∃b : Bag, (¬covers b) ∧ (∀a∈b,3≤a ∧ a≤2*k) ∧ raw s ≤ score k b := by
  obtain ⟨b,hb,range,le⟩ := reduce k hk (fun b=>¬covers b)
    (fun v r bad cal=>bad (drop_lifts v r cal))
    (fun v u r uv bad cal=>bad (fold_lifts v u r uv cal)) s pos bad
  have p0 : 0 ≤ pot k (peak s) := by unfold pot; positivity
  exact ⟨b,hb,range,(raw_le k hk s).trans ((le_add_of_nonneg_right p0).trans le)⟩

def bagOf {n : ℕ} (a : Fin n → ℕ) : Bag := Finset.univ.val.map a

theorem count_bagOf {n : ℕ} (a : Fin n → ℕ) (p : ℕ) :
    Fintype.card {i : Fin n // a i = p} = (bagOf a).count p := by
  classical
  rw [bagOf,Multiset.count_map,←Finset.filter_val]
  change _ = (Finset.univ.filter (fun i=>p=a i)).card
  rw [Fintype.card_subtype]
  congr 1
  ext i
  simp [eq_comm]

noncomputable def labelled {n : ℕ} (a : Fin n → ℕ) (z : Slots (bagOf a)) : Fin n :=
  ((Fintype.equivFinOfCardEq (count_bagOf a z.val.1)).symm ⟨z.val.2,z.property⟩).val

theorem labelled_period {n : ℕ} (a : Fin n→ℕ) (z : Slots (bagOf a)) : a (labelled a z)=z.val.1 :=
  ((Fintype.equivFinOfCardEq (count_bagOf a z.val.1)).symm ⟨z.val.2,z.property⟩).property

theorem labelled_inj {n : ℕ} (a : Fin n→ℕ) : Function.Injective (labelled a) := by
  rintro ⟨⟨p,i⟩,hi⟩ ⟨⟨q,j⟩,hj⟩ eq
  have e:=congrArg a eq
  simp only [labelled_period] at e
  subst q
  let f:=Fintype.equivFinOfCardEq (count_bagOf a p)
  have e' : f.symm ⟨i,hi⟩=f.symm ⟨j,hj⟩ := Subtype.ext eq
  have same:=congrArg Fin.val (f.symm.injective e')
  change i=j at same
  subst j; rfl

theorem labelled_cover {n : ℕ} (a : Fin n → ℕ) (h : covers (bagOf a)) :
    pinwheel_cover_schedulable a := transport (labelled a) (labelled_inj a) (fun z=>(labelled_period a z).le) h

end PinwheelIntegerFold
end
section
set_option Elab.async false
namespace PinwheelIntegerFold
theorem raw_bagOf {n : ℕ} (a : Fin n→ℕ) : raw (bagOf a) = ∑ i,(1:ℚ)/(a i:ℚ) := by
  simp only [raw,bagOf,Multiset.map_map,Finset.sum]
  rfl

theorem labelled_obstruction {n : ℕ} (a : Fin n→ℕ) (ha : ∀i,3≤a i) (bad : ¬pinwheel_cover_schedulable a)
    (k : ℕ) (hk : 2≤k) :
    ∃ b : Multiset ℕ, (∀v∈b,3≤v ∧ v≤2*k) ∧ ¬covers b ∧
      (∑i,(1:ℚ)/(a i:ℚ))+pot k (peak (bagOf a)) ≤ score k b := by
  have el (v : ℕ) (mem : v ∈ bagOf a) : 3≤v := by
    obtain ⟨i,_,rfl⟩:=Multiset.mem_map.mp mem
    exact ha i
  have b0 : ¬covers (bagOf a) := fun h=>bad (labelled_cover a h)
  obtain ⟨b,bc,range,sc⟩:=reduce k hk (fun g=>¬covers g)
    (fun v r h cal=>h (drop_lifts v r cal))
    (fun v u r uv h cal=>h (fold_lifts v u r uv cal)) _ el b0
  refine ⟨b,range,bc,?_⟩
  calc
    _ ≤ total k (bagOf a)+pot k (peak (bagOf a)) :=
      add_le_add (raw_bagOf a ▸ raw_le k hk (bagOf a)) le_rfl
    _ ≤ _ := sc
end PinwheelIntegerFold
end

theorem pinwheel_cover_integer_folding_potential {n : ℕ} (a : Fin n → ℕ) (ha : ∀i, 3 ≤ a i)
    (bad : ¬ pinwheel_cover_schedulable a) (k : ℕ) (hk : 2 ≤ k) :
    ∃ b : Multiset ℕ, (∀v ∈ b, 3 ≤ v ∧ v ≤ 2*k) ∧ ¬ PinwheelIntegerFold.covers b ∧
      (∑ i, (1 : ℚ)/(a i : ℚ)) + PinwheelIntegerFold.pot k (PinwheelIntegerFold.peak (PinwheelIntegerFold.bagOf a))
        ≤ PinwheelIntegerFold.score k b := by
  exact PinwheelIntegerFold.labelled_obstruction a ha bad k hk
