import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# flat_signed_binary_negative_norm

Topic: quantum   Node: 354d6cc6f0bf

Provenance: helper lemma. OP-4076. A step toward the exact threshold for signed probe families using the flatness channel identity and the projection weight formula.

Let a finite index type have cardinality 2d with d odd and d ≥ 2. Suppose τ is a fixed-point-free involution of the indices. If an integer function g on their subsets satisfies ∑ᵧ (−1)^|τ(x)∩y| g(y) = −2^d g(x) for every x, then 4 divides ∑ₓ g(x)².
-/

open Finset
namespace SignedWalsh
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def phase (τ : Equiv.Perm ι) (x y : Finset ι) : ℤ :=
  ∏ i ∈ x, if τ i ∈ y then (-1:ℤ) else 1

def flip (τ : Equiv.Perm ι) (x : Finset ι) : Finset ι := x.map τ.toEmbedding

lemma mem_flip (τ : Equiv.Perm ι) (hτ : Function.Involutive τ)
    (x : Finset ι) (i : ι) : i ∈ flip τ x ↔ τ i ∈ x := by
  simp only [flip,mem_map,Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨j,hj,rfl⟩
    simpa only [hτ j]
  · intro h
    exact ⟨_,h,hτ i⟩

lemma flip_flip (τ : Equiv.Perm ι) (hτ : Function.Involutive τ)
    (x : Finset ι) : flip τ (flip τ x) = x := by
  ext i
  simp only [mem_flip τ hτ,hτ i]

lemma flip_compl (τ : Equiv.Perm ι) (hτ : Function.Involutive τ)
    (x : Finset ι) : flip τ (xᶜ) = (flip τ x)ᶜ := by
  ext i
  simp only [mem_flip τ hτ,mem_compl]

lemma card_flip (τ : Equiv.Perm ι) (x : Finset ι) : (flip τ x).card=x.card :=
  card_map _

def down (g : Finset ι → ℤ) (S : Finset ι) : ℤ := ∑ x ∈ S.powerset, g x

lemma down_all (g : Finset ι → ℤ) (S : Finset ι) :
    down g S = ∑ x : Finset ι, if x ⊆ S then g x else 0 := by
  rw [← sum_filter]
  have : univ.filter (fun x : Finset ι => x ⊆ S) = S.powerset := by ext; simp
  rw [this,down]

lemma partial_phase (τ : Equiv.Perm ι) (S y : Finset ι) :
    ∑ x ∈ S.powerset, phase τ x y =
      if y ⊆ (flip τ S)ᶜ then (2:ℤ)^S.card else 0 := by
  unfold phase
  rw [← prod_one_add]
  split_ifs with h
  · have e (i : ι) (hi : i ∈ S) : τ i ∉ y := fun a =>
      (mem_compl.mp (h a)) (mem_map.mpr ⟨i,hi,rfl⟩)
    calc
      _ = ∏ _i ∈ S, (2:ℤ) := by
        refine prod_congr rfl fun i hi => ?_
        simp [e i hi]
      _ = _ := by simp
  · obtain ⟨i,hi,hn⟩ := not_subset.mp h
    have hi' : i ∈ flip τ S := by simpa using hn
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi'
    exact prod_eq_zero hj (by simp [Equiv.coe_toEmbedding] at hi; simp [hi])

lemma down_relation (τ : Equiv.Perm ι) (d : ℕ) (g : Finset ι → ℤ)
    (he : ∀ x, ∑ y, phase τ x y * g y = -((2:ℤ)^d)*g x) (S : Finset ι) :
    2^S.card * down g (flip τ S)ᶜ = -((2:ℤ)^d)*down g S := by
  have h := sum_congr (s₁ := S.powerset) rfl (fun x _ => he x)
  rw [sum_comm] at h
  simp_rw [← sum_mul, partial_phase, ite_mul, zero_mul] at h
  rw [down_all,down,mul_sum]
  simp only [mul_ite,mul_zero]
  simpa only [← mul_sum] using h

lemma upper_even (τ : Equiv.Perm ι) (d : ℕ) (g : Finset ι → ℤ)
    (he : ∀ x, ∑ y, phase τ x y * g y = -((2:ℤ)^d)*g x)
    (S : Finset ι) (h : d < S.card) : 2 ∣ down g S := by
  have e := down_relation τ d g he S
  have n : (2:ℤ)^d ≠ 0 := by positivity
  refine ⟨-((2:ℤ)^(S.card-(d+1))*down g (flip τ S)ᶜ),mul_left_cancel₀ n ?_⟩
  rw [show S.card = d+1+(S.card-(d+1)) from by omega,pow_add,pow_succ] at e
  linear_combination e

lemma middle (τ : Equiv.Perm ι) (d : ℕ) (g : Finset ι → ℤ)
    (he : ∀ x, ∑ y, phase τ x y * g y = -((2:ℤ)^d)*g x)
    (S : Finset ι) (h : S.card=d) : down g (flip τ S)ᶜ = -down g S := by
  have e := down_relation τ d g he S
  rw [h,neg_mul,← mul_neg] at e
  exact mul_left_cancel₀ (by positivity) e


lemma down_twice (g : Finset ι → ℤ) (x : Finset ι) :
    2 ∣ down (down g) x - g x := by
  have e : down (down g) x =
      ∑ y ∈ x.powerset, (2:ℤ)^(x.card-y.card) * g y := by
    unfold down
    calc
      _ = ∑ s ∈ x.powerset, ∑ y ∈ x.powerset, if y ⊆ s then g y else 0 := by
        refine sum_congr rfl fun s hs => ?_
        rw [← sum_filter]
        have hx : x.powerset.filter (fun y => y ⊆ s) = s.powerset := by
          ext y
          simp only [mem_filter,mem_powerset]
          exact and_iff_right_of_imp fun h => h.trans (mem_powerset.mp hs)
        rw [hx]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun y hy => ?_
        rw [← sum_filter,← Icc_eq_filter_powerset,sum_const,
          card_Icc_finset (mem_powerset.mp hy),nsmul_eq_mul]
        push_cast
        rfl
  rw [e]
  have hx : x ∈ x.powerset := mem_powerset.mpr (Subset.refl _)
  rw [← add_sum_erase _ _ hx,Nat.sub_self,pow_zero,one_mul,add_sub_cancel_left]
  refine dvd_sum fun y hy => dvd_mul_of_dvd_left (dvd_pow_self _ ?_) _
  have h := mem_erase.mp hy
  have := card_lt_card (show y ⊂ x from ⟨mem_powerset.mp h.2,
    fun a => h.1 (Subset.antisymm (mem_powerset.mp h.2) a)⟩)
  omega

def low (d : ℕ) (g : Finset ι → ℤ) (s : Finset ι) : ℤ :=
  if s.card ≤ d then down g s else 0

lemma square_eq {a b : ℤ} (h : 2 ∣ a-b) :
    (a : ZMod 4)^2 = (b : ZMod 4)^2 := by
  obtain ⟨k,hk⟩ := h
  have e : a^2-b^2=4*(b*k + k^2) := by
    rw [show a=b+2*k from by omega]
    ring
  have e' := congrArg (fun n : ℤ => (n : ZMod 4)) e
  push_cast at e'
  rw [show (4:ZMod 4)=0 by decide,zero_mul] at e'
  exact sub_eq_zero.mp e'

lemma sq_low (τ : Equiv.Perm ι) (d : ℕ) (g : Finset ι → ℤ)
    (he : ∀ x, ∑ y, phase τ x y * g y = -((2:ℤ)^d)*g x) (x : Finset ι) :
    (g x : ZMod 4)^2 = (down (low d g) x : ZMod 4)^2 := by
  refine (square_eq (down_twice g x)).symm.trans (square_eq ?_)
  rw [down,down,← sum_sub_distrib]
  refine dvd_sum fun s _ => ?_
  unfold low
  split_ifs with h
  · simp
  · rw [sub_zero]
    exact upper_even τ d g he s (by omega)

def layer (a : Finset ι → ℤ) (s t : Finset ι) : ZMod 4 :=
  (2:ZMod 4)^(Fintype.card ι - (s ∪ t).card) * (a s : ZMod 4) * (a t : ZMod 4)

lemma expand (a : Finset ι → ℤ) :
    ∑ x, (down a x : ZMod 4)^2 = ∑ s, ∑ t, layer a s t := by
  simp only [down_all,Int.cast_sum,apply_ite (Int.cast (R:=ZMod 4)),Int.cast_zero,sq,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  have e : univ.filter (fun x : Finset ι => s ⊆ x ∧ t ⊆ x) = Icc (s ∪ t) univ := by
    ext x
    simp [union_subset_iff]
  simp only [ite_mul,zero_mul,mul_ite,mul_zero,← ite_and]
  rw [← sum_filter,e,sum_const,card_Icc_finset (subset_univ _),card_univ,nsmul_eq_mul]
  simp [layer,mul_assoc,mul_comm,mul_left_comm]

lemma layer_swap (a : Finset ι → ℤ) (s t : Finset ι) : layer a t s = layer a s t := by
  unfold layer
  rw [union_comm]
  ring

def target (a : Finset ι → ℤ) (s t : Finset ι) : ZMod 4 :=
  if t = sᶜ then (a s : ZMod 4) * (a t : ZMod 4) else 0

lemma target_swap (a : Finset ι → ℤ) (s t : Finset ι) : target a t s = target a s t := by
  unfold target
  have e : (s = tᶜ) ↔ (t = sᶜ) := by constructor <;> rintro rfl <;> simp
  simp only [e,mul_comm]

lemma twice_layer (d : ℕ) (hd : Fintype.card ι = 2*d) (g : Finset ι → ℤ)
    (s t : Finset ι) :
    2 * (layer (low d g) s t - target (low d g) s t) = 0 := by
  by_cases hs : s.card ≤ d
  swap
  · simp [layer,target,low,hs]
  by_cases ht : t.card ≤ d
  swap
  · simp [layer,target,low,ht]
  by_cases h : s ∪ t = univ
  · have p := card_union_add_card_inter s t
    rw [h,card_univ,hd] at p
    have hi : s ∩ t = ∅ := card_eq_zero.mp (by omega)
    have hh : t = sᶜ := by
      ext i
      have ha := congrArg (fun z => i ∈ z) h
      have hb := congrArg (fun z => i ∈ z) hi
      simp at ha hb
      simp
      tauto
    simp [layer,target,h,hh]
  · have p : t ≠ sᶜ := fun z => h (by simp [z])
    have e : (s ∪ t).card < Fintype.card ι :=
      lt_of_le_of_ne (card_le_univ _) (fun z => h (eq_of_subset_of_card_le (subset_univ _)
        (by rw [card_univ,z])))
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
      (show Fintype.card ι - (s ∪ t).card ≠ 0 from by omega)
    rw [layer,target,if_neg p,sub_zero,hn,pow_succ]
    ring_nf
    <;> simp [show (4 : ZMod 4)=0 by decide]

lemma diag_layer (d : ℕ) (hd : Fintype.card ι = 2*d) (hp : 2 ≤ d)
    (g : Finset ι → ℤ) (s : Finset ι) :
    layer (low d g) s s - target (low d g) s s = 0 := by
  by_cases hs : s.card ≤ d
  swap
  · simp [layer,target,low,hs]
  have hi : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i⟩ := hi
  have p : s ≠ sᶜ := by
    intro z
    have e := congrArg (fun x => i ∈ x) z
    simp at e
  have e : 2 ≤ Fintype.card ι - s.card := by omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le e
  rw [layer,union_idempotent,hu,pow_add,show (2:ZMod 4)^2=0 by decide]
  simp [target,p]

lemma reduce (d : ℕ) (hd : Fintype.card ι = 2*d) (hp : 2 ≤ d)
    (g : Finset ι → ℤ) :
    ∑ s, ∑ t, layer (low d g) s t =
      ∑ s, (low d g s : ZMod 4) * (low d g (sᶜ) : ZMod 4) := by
  let f := fun p : Finset ι × Finset ι => layer (low d g) p.1 p.2 - target (low d g) p.1 p.2
  have z : ∑ p, f p = 0 := by
    refine sum_ninvolution Prod.swap ?_ ?_ (fun _ => mem_univ _) (fun _ => rfl)
    · rintro ⟨s,t⟩
      change layer _ s t - target _ s t + (layer _ t s - target _ t s) = _
      rw [layer_swap _ s t,target_swap _ s t,← two_mul]
      exact twice_layer d hd g s t
    · rintro ⟨s,t⟩ h z
      have : t = s := congrArg Prod.fst z
      exact h (by rw [this]; exact diag_layer d hd hp g s)
  rw [Fintype.sum_prod_type] at z
  simp only [f,sum_sub_distrib,target,sum_ite_eq',mem_univ,if_true] at z
  exact sub_eq_zero.mp z

lemma fixed_even (τ : Equiv.Perm ι) (hτ : Function.Involutive τ)
    (hfree : ∀ i, τ i ≠ i) (s : Finset ι) (h : flip τ s = s) :
    2 ∣ s.card := by
  have z : ∑ _i ∈ s, (1:ZMod 2) = 0 := by
    refine sum_involution (fun i _ => τ i) (fun _ _ => by decide) (fun i _ _ => hfree i)
      ?_ (fun i _ => hτ i)
    intro i hi
    exact (mem_flip τ hτ s i).mp (h.symm ▸ hi)
  simpa using (ZMod.natCast_eq_zero_iff s.card 2).mp (by simpa using z)

lemma orbit_sum {α : Type} [Fintype α] (c u : α → α)
    (hc : Function.Involutive c) (hu : Function.Involutive u)
    (hcu : ∀ s, c (u s) = u (c s)) (f : α → ZMod 4)
    (fc : ∀ s, f (c s)=f s) (fu : ∀ s, f (u s)=f s)
    (h0 : ∀ s, f s ≠ 0 → c s ≠ s ∧ u s ≠ s ∧ u (c s) ≠ s) :
    ∑ s, f s = 0 := by
  classical
  let n := Fintype.equivFin α
  let score (s : α) := min (n s) (n (u s))
  have inf (s : α) : score (u s) = score s := by
    simp only [score,hu s,min_comm]
  have diff (s : α) (h : f s ≠ 0) : score s ≠ score (c s) := by
    obtain ⟨a,_,b⟩ := h0 s h
    have e1 : u s ≠ c s := fun e => b (by rw [← e,hu s])
    have e2 : u s ≠ u (c s) := fun e => a (hu.injective e.symm)
    unfold score
    rcases min_choice (n s) (n (u s)) with e|e <;> rw [e] <;>
      rcases min_choice (n (c s)) (n (u (c s))) with z|z <;> rw [z] <;>
      intro h' <;> have := n.injective h' <;> tauto
  let w (s : α) := if score s < score (c s) then f s else 0
  have halves (s : α) : f s = w s + w (c s) := by
    simp only [w,hc s,fc s]
    by_cases h : f s = 0
    · simp [h]
    rcases lt_or_gt_of_ne (diff s h) with e|e
    · simp [e,not_lt_of_ge e.le]
    · simp [e,not_lt_of_ge e.le]
  have ew : ∑ s, w (c s) = ∑ s, w s :=
    Equiv.sum_comp (Equiv.mk c c hc hc) w
  have a := sum_congr (s₁ := univ) rfl (fun s _ => halves s)
  rw [a,sum_add_distrib,ew,← sum_add_distrib]
  refine sum_ninvolution u ?_ ?_ (fun _ => mem_univ _) hu
  · intro s
    have ew' : w (u s) = w s := by simp only [w,hcu,inf,fu]
    rw [ew',← two_mul,← two_mul,← mul_assoc,show (2:ZMod 4)*2=0 by decide,zero_mul]
  · intro s h
    have ne : f s ≠ 0 := fun a => h (by simp [w,a])
    exact (h0 s ne).2.1


lemma vanish (τ : Equiv.Perm ι) (hτ : Function.Involutive τ) (hfree : ∀ i, τ i ≠ i)
    (d : ℕ) (hd : Fintype.card ι = 2*d) (hod : Odd d) (hp : 2 ≤ d)
    (g : Finset ι → ℤ) (he : ∀ x, ∑ y, phase τ x y * g y = -((2:ℤ)^d)*g x) :
    4 ∣ ∑ x, g x ^ 2 := by
  change ((4:ℕ):ℤ) ∣ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp_rw [sq_low τ d g he]
  rw [expand,reduce d hd hp]
  let f := fun s : Finset ι => (low d g s : ZMod 4) * (low d g (sᶜ) : ZMod 4)
  let u := fun s : Finset ι => (flip τ s)ᶜ
  have e (s : Finset ι) : u (sᶜ) = (u s)ᶜ := by simp [u,flip_compl τ hτ]
  have hu : Function.Involutive u := by
    intro s
    simp [u,flip_compl τ hτ,flip_flip τ hτ]
  have ez (s : Finset ι) (a : s.card ≠ d) : f s = 0 := by
    have hc := card_le_univ s
    rcases lt_or_gt_of_ne a with a|a
    · have h : ¬ (sᶜ).card ≤ d := by rw [card_compl]; omega
      simp [f,low,h]
    · simp [f,low,not_le_of_gt a]
  have em (s : Finset ι) (a : s.card=d) : low d g (u s) = -low d g s := by
    have b : (u s).card = d := by rw [show u s=(flip τ s)ᶜ from rfl,card_compl,card_flip]; omega
    rw [low,if_pos b.le,low,if_pos a.le]
    exact middle τ d g he s a
  refine orbit_sum (fun s : Finset ι => sᶜ) u (fun s => compl_compl s) hu
    (fun s => (e s).symm) f (fun s => by simp [f,mul_comm]) ?_ ?_
  · intro s
    by_cases a : s.card=d
    · have b : (sᶜ).card = d := by rw [card_compl]; omega
      simp only [f,← e,em s a,em _ b,Int.cast_neg,neg_mul_neg]
    · have b : (u s).card ≠ d := by
        have z := card_le_univ s
        rw [show u s=(flip τ s)ᶜ from rfl,card_compl,card_flip]
        omega
      rw [ez s a,ez _ b]
  · intro s hn
    have a : s.card=d := Classical.byContradiction fun v => hn (ez s v)
    refine ⟨?_,?_,?_⟩
    · have hi : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨i⟩ := hi
      intro z
      have c := congrArg (fun x => i ∈ x) z
      simp at c
    · intro v
      have z := em s a
      rw [v] at z
      have z' : low d g s = 0 := by omega
      exact hn (by simp [f,z'])
    · intro v
      have h : flip τ s = s := by simpa [u,flip_compl τ hτ] using v
      have := fixed_even τ hτ hfree s h
      obtain ⟨k,hk⟩ := hod
      omega
end SignedWalsh

open SignedWalsh in
theorem flat_signed_binary_negative_norm {ι : Type} [Fintype ι] [DecidableEq ι]
    (τ : Equiv.Perm ι) (hτ : Function.Involutive τ) (hfree : ∀ i, τ i ≠ i)
    (d : ℕ) (hd : Fintype.card ι = 2*d) (hod : Odd d) (hp : 2 ≤ d)
    (g : Finset ι → ℤ) (he : ∀ x, ∑ y, phase τ x y * g y = -((2:ℤ)^d)*g x) :
    4 ∣ ∑ x, g x ^ 2 := by
  exact SignedWalsh.vanish τ hτ hfree d hd hod hp g he
