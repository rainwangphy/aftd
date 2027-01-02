import AFTD.Prelude
import AFTD.Kb.Tcs.HammingGridPlanePath
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# hamming_first_array_ownership

Topic: graphs   Node: 3e26a483788c

Provenance: helper lemma. OP-4852, IN-4003. Extends the incidence model of arXiv:2612.38329, Proposition 2.3 and Corollary 3.9. For the Hamilton case compare arXiv:2406.00401v1 Question 7.2 and the revised paper on page 13. See state/campaigns/hamming_incidence_cycle_lengths/product.md, experiments 102246 and 102899, and the OP-4398 technique of fixing both ends of each cell.

Let a be at least two and p be prime. Given a Hamilton cycle using distinct coordinate lines on a-tuples over the integers modulo a, there is a cyclic sequence of length a^(a*p) of distinct first-digit arrays with a rows and p columns over this alphabet. Each step is confined to one entry of its designated row, and each row has a step adding one at some column. At phases with the same designated row, equality outside even one entry of that row forces equality of the phases.
-/

set_option maxHeartbeats 1500000
open Finset
namespace HProd
abbrev Grid (a p : ℕ) := Fin a × ZMod p
abbrev First (a p : ℕ) := Grid a p → ZMod a

variable {a p m : ℕ} [NeZero a] [Fact p.Prime]
structure Good (X : ℕ → First a p) (r : ℕ → Fin a) (m : ℕ) : Prop where
  pos : 0 < m
  close : X m = X 0
  inj : Set.InjOn X (Set.Iio m)
  step : ∀ i < m, ∃ c : ZMod p, ∀ z, z ≠ (r i,c) → X (i+1) z = X i z
  lines : ∀ i < m, ∀ j < m, r i = r j → ∀ c : ZMod p,
    (∀ z, z ≠ (r i,c) → X i z = X j z) → i = j
  unit : ∀ u, ∃ i < m, r i = u ∧ ∃ c : ZMod p, X (i+1) = X i + Pi.single (u,c) 1

lemma periodic {B : Type*} {X : ℕ → B} (cl : X m = X 0) (hm : 0 < m) (i : ℕ) :
    X ((i+1)%m) = X (i%m+1) := by
  have h := Nat.mod_lt i hm
  rw [← Nat.mod_add_mod]
  rcases (show i%m + 1 ≤ m by omega).eq_or_lt with e|lt
  · rw [e,Nat.mod_self,cl]
  rw [Nat.mod_eq_of_lt lt]

def count (a m s t : ℕ) : ZMod a := ((t/m : ℕ) : ZMod a) + if s < t%m then 1 else 0

omit [NeZero a] in
lemma count_step {s : ℕ} (hs : s < m) (t : ℕ) :
    count a m s (t+1) = count a m s t + if t%m = s then 1 else 0 := by
  have hm : 0 < m := by omega
  have h := Nat.mod_lt t hm
  have decomp := Nat.mod_add_div t m
  unfold count
  rcases (show t%m + 1 ≤ m by omega).eq_or_lt with e|lt
  · have r : t+1 = m * (t/m + 1) := by rw [Nat.mul_add,mul_one]; omega
    rw [show (t+1)/m = t/m+1 by rw [r,Nat.mul_div_cancel_left _ hm],
        show (t+1)%m = 0 by rw [r,Nat.mul_mod_right], Nat.cast_add,Nat.cast_one]
    split_ifs <;> first | omega | simp
  · have r : t+1 = t%m+1 + m*(t/m) := by omega
    rw [show (t+1)/m = t/m by rw [r,Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt lt,zero_add],
        show (t+1)%m = t%m+1 by rw [r,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]]
    split_ifs <;> first | omega | simp

omit [NeZero a] in
lemma count_close (hm : 0 < m) (s : ℕ) : count a m s (m*a) = count a m s 0 := by
  simp [count,Nat.mul_div_cancel_left _ hm]

omit [NeZero a] in
lemma count_inj (hm : 0 < m) {i j : ℕ} (hi : i < m*a) (hj : j < m*a)
    (e : i%m = j%m) (s : ℕ) (f : count a m s i = count a m s j) : i = j := by
  unfold count at f
  rw [e] at f
  have h := congrArg ZMod.val (add_right_cancel f)
  have il : i/m < a := (Nat.div_lt_iff_lt_mul hm).mpr (by rwa [mul_comm])
  have jl : j/m < a := (Nat.div_lt_iff_lt_mul hm).mpr (by rwa [mul_comm])
  rw [ZMod.val_natCast_of_lt il,ZMod.val_natCast_of_lt jl] at h
  exact (Nat.mod_add_div i m).symm.trans (by rw [e,h,Nat.mod_add_div])

lemma init (ha : 2 ≤ a) (base : WGS.Loop (ZMod a) a (a^a)) :
    ∃ (X : ℕ → First a p) (r : ℕ → Fin a), Good X r (a^a) ∧
      ∀ i, ∀ z : Grid a p, z.2 ≠ 0 → X i z = 0 := by
  classical
  have : Nontrivial (ZMod a) := ZMod.nontrivial_iff.mpr (by omega)
  obtain ⟨x,r,cl,inj,R⟩ := base
  have sur : Function.Surjective (fun j : Fin (a^a) => x j) := by
    apply ((Fintype.bijective_iff_injective_and_card _).mpr ?_).surjective
    refine ⟨fun i j hij => Fin.ext (inj i.isLt j.isLt hij), ?_⟩
    simp [WGS.Word, ZMod.card]
  have lab : ∀ u : Fin a, ∃ σ : Equiv.Perm (ZMod a), ∃ i < a^a, r i = u ∧
      σ (x i u) = 0 ∧ σ (x (i+1) u) = 1 := by
    intro u
    have change : ∃ i < a^a, x i u ≠ x (i+1) u := by
      by_contra! h
      have fixed : ∀ i < a^a, x i u = x 0 u := by
        intro i hi
        induction i with
        | zero => rfl
        | succ i ih => exact (h i (by omega)).symm.trans (ih (by omega))
      obtain ⟨j,hj⟩ := sur (fun _ => x 0 u + 1)
      have he := fixed j j.isLt
      change x j = _ at hj
      rw [hj] at he
      simp at he
    obtain ⟨i,hi,hne⟩ := change
    have hri : r i = u := by
      by_contra e
      exact hne (R.step i hi u (Ne.symm e))
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair
      (fun b : Bool => if b then x (i+1) u else x i u)
      (fun b : Bool => if b then (1 : ZMod a) else 0)
      (by intro b c; cases b <;> cases c <;> simp [hne,hne.symm])
      (by intro b c; cases b <;> cases c <;> simp)
    exact ⟨σ,i,hi,hri,hσ false,hσ true⟩
  choose σ hσ using lab
  let X : ℕ → First a p := fun i z => if z.2 = 0 then σ z.1 (x i z.1) else 0
  have read : ∀ i j u, X i (u,0) = X j (u,0) → x i u = x j u := by
    intro i j u eq
    apply (σ u).injective
    simpa [X] using eq
  have move : ∀ i < a^a, ∀ z, z ≠ (r i,0) → X (i+1) z = X i z := by
    rintro i hi ⟨u,t⟩ h
    by_cases ht : t = 0
    · subst t
      have ne : u ≠ r i := fun e => h (by rw [e])
      simp [X, R.step i hi u ne]
    simp [X,ht]
  refine ⟨X,r,⟨by positivity, ?_, ?_, fun i hi => ⟨0,move i hi⟩, ?_, ?_⟩, ?_⟩
  · funext z
    simp [X,cl]
  · intro i hi j hj eq
    exact inj hi hj (funext fun u => read i j u (congrFun eq (u,0)))
  · intro i hi j hj eq c h
    apply R.lines i hi j hj eq
    intro u ne
    exact read i j u (h (u,0) (fun e => ne (congrArg Prod.fst e)))
  · intro u
    obtain ⟨i,hi,hri,h0,h1⟩ := hσ u
    refine ⟨i,hi,hri,0,?_⟩
    funext z
    by_cases hz : z = (u,0)
    · subst z
      simp [X,h0,h1]
    rw [Pi.add_apply,Pi.single_eq_of_ne hz,add_zero]
    exact move i hi z (by rwa [hri])
  · intro i z hz
    simp [X,hz]

omit [NeZero a] [Fact p.Prime] in
lemma grow (ha : 2 ≤ a) {X : ℕ → First a p} {r : ℕ → Fin a}
    (G : Good X r m) (w : Grid a p) (fresh : ∀ i, X i w = 0) :
    ∃ (Z : ℕ → First a p) (R : ℕ → Fin a), Good Z R (m*a) ∧
      ∀ z, z ≠ w → (∀ i, X i z = 0) → ∀ i, Z i z = 0 := by
  have : Nontrivial (ZMod a) := ZMod.nontrivial_iff.mpr (by omega)
  have hm := G.pos
  have more : m ≤ m*a := by nlinarith
  obtain ⟨s,hs,rs,c,ds⟩ := G.unit w.1
  let v := (w.1,c)
  have used (z : Grid a p) (zero : ∀ i, X i z = 0) : z ≠ v := by
    intro h
    have b := congrFun ds z
    rw [zero, Pi.add_apply, zero, h] at b
    simp [v] at b
  have diff := used w fresh
  let b := count a m s
  let P (h : ZMod a) : First a p := Pi.single w h - Pi.single v h
  let Z (t : ℕ) := X (t%m) + P (b t)
  let R (t : ℕ) := r (t%m)
  have get (i : ℕ) : Z i w = b i := by simp [Z,fresh,P,diff]
  have equal (i j : ℕ) (e : i%m = j%m) (f : b i = b j) (hi : i < m*a) (hj : j < m*a) :
      i = j := count_inj hm hi hj e s f
  have change (i : ℕ) (hit : i%m = s) : Z (i+1) = Z i + Pi.single w 1 := by
    have val : b (i+1) = b i + 1 := by simp [b,count_step hs,hit]
    have plus (z : Grid a p) (t : ZMod a) :
        (Pi.single z (t + 1) : First a p) = Pi.single z t + Pi.single z 1 := by
      funext y
      by_cases e : y=z <;> simp [e]
    change X (s+1) = X s + Pi.single v 1 at ds
    unfold Z
    rw [periodic G.close hm, hit, ds, val]
    unfold P
    rw [plus,plus]
    abel
  have steady (i : ℕ) (miss : i%m ≠ s) : b (i+1) = b i := by
    simp [b,count_step hs,miss]
  refine ⟨Z,R,⟨hm.trans_le more,?_,?_,?_,?_,?_⟩,?_⟩
  · simp only [Z,b,count_close hm,Nat.mul_mod_right,Nat.zero_mod]
  · intro i hi j hj h
    have hb := (get i).symm.trans ((congrFun h w).trans (get j))
    unfold Z at h
    rw [hb] at h
    exact equal i j (G.inj (Nat.mod_lt _ hm) (Nat.mod_lt _ hm)
      (add_right_cancel h)) hb hi hj
  · intro i _
    by_cases h : i%m = s
    · refine ⟨w.2,fun z ne => ?_⟩
      have ei : R i = w.1 := by simp [R,h,rs]
      rw [ei,Prod.mk.eta] at ne
      rw [change i h,Pi.add_apply,Pi.single_eq_of_ne ne,add_zero]
    obtain ⟨t,ht⟩ := G.step _ (Nat.mod_lt i hm)
    refine ⟨t,fun z ne => ?_⟩
    simp only [Z,periodic G.close hm,steady i h,Pi.add_apply,ht z ne]
  · intro i hi j hj same k off
    by_cases f : w = (R i,k)
    · have active : r (i%m) = w.1 := (congrArg Prod.fst f).symm
      have modEq : i%m = j%m := by
        apply G.lines _ (Nat.mod_lt i hm) _ (Nat.mod_lt j hm) same c
        intro z hz
        rw [active] at hz
        by_cases h : z = w
        · rw [h,fresh,fresh]
        have e := off z (by rwa [← f])
        simpa [Z,P,h,show z ≠ v from hz] using e
      have e := off v (by rw [← f]; exact diff.symm)
      have eb : b i = b j := by
        simp only [Z,Pi.add_apply,modEq,add_right_inj] at e
        simpa [P,diff.symm] using e
      exact equal i j modEq eb hi hj
    · have eb := (get i).symm.trans ((off w f).trans (get j))
      refine equal i j (G.lines _ (Nat.mod_lt i hm) _ (Nat.mod_lt j hm) same k ?_) eb hi hj
      intro z hz
      have e := off z hz
      simp only [Z,Pi.add_apply,eb,add_left_inj] at e
      exact e
  · intro u
    obtain ⟨i,hi,ir,t,ht⟩ := G.unit u
    have fi : i%m = i := Nat.mod_eq_of_lt hi
    refine ⟨i,hi.trans_le more,by simp [R,fi,ir],?_⟩
    by_cases e : i%m = s
    · have eu : u=w.1 := by rw [← ir,← fi,e,rs]
      exact ⟨w.2,by rw [eu,Prod.mk.eta]; exact change i e⟩
    refine ⟨t,?_⟩
    unfold Z
    rw [periodic G.close hm,steady i e,fi,ht,add_right_comm]
  · intro z ne zero i
    simp [Z,P,ne,used z zero,zero]

lemma growSet (ha : 2 ≤ a) (base : WGS.Loop (ZMod a) a (a^a))
    (s : Finset (Grid a p)) (good : ∀ z ∈ s, z.2 ≠ 0) :
    ∃ (X : ℕ → First a p) (r : ℕ → Fin a), Good X r (a^(a+s.card)) ∧
       ∀ z : Grid a p, z.2 ≠ 0 → z ∉ s → ∀ i, X i z = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨X,r,g,zero⟩ := init (p := p) ha base
    exact ⟨X,r,by simpa using g,fun z hz _ i => zero i z hz⟩
  | @insert w s hw ih =>
    obtain ⟨X,r,g,zero⟩ := ih (fun z hz => good z (mem_insert_of_mem hz))
    obtain ⟨Z,R,lift,still⟩ := grow ha g w (zero w (good w (mem_insert_self _ _)) hw)
    rw [card_insert_of_notMem hw,← Nat.add_assoc,pow_succ]
    refine ⟨Z,R,lift,fun z hz ne => ?_⟩
    simp only [mem_insert,not_or] at ne
    exact still z ne.1 (zero z hz ne.2)
end HProd

open HProd

theorem hamming_first_array_ownership {a p : ℕ} [NeZero a] [Fact p.Prime] (ha : 2 ≤ a)
    (base : WGS.Loop (ZMod a) a (a^a)) :
    ∃ (X : ℕ → First a p) (r : ℕ → Fin a), Good X r (a^(a*p)) := by
  let s : Finset (Grid a p) := univ ×ˢ (univ.erase 0)
  have gs (z : Grid a p) (h : z ∈ s) : z.2 ≠ 0 := (mem_erase.mp (mem_product.mp h).2).1
  obtain ⟨X,r,g,_⟩ := growSet ha base s gs
  have sz : a + s.card = a*p := by
    simp only [s, card_product, card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,ZMod.card]
    rw [Nat.mul_sub, Nat.mul_one, Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ (Fact.out : p.Prime).pos)]
  rw [sz] at g
  exact ⟨X,r,g⟩
