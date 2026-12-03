import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelCoverSchedulable
import AFTD.Kb.Tcs.PinwheelCoverMergePartialAndIndexedSchedule
import AFTD.Kb.Tcs.PinwheelTeamFoldPeriod

/-!
# pinwheel_two_team_cover_from_density

Topic: algorithms   Node: 6c1c341c10a4

Provenance: formalization of a published result. Source: arXiv:2612.00099, Theorem 3.1.

Two teams with positive integer periods c,d and y,z agents respectively admit a covering schedule whenever their combined reciprocal density is at least one.
-/

set_option Elab.async false
set_option autoImplicit false
namespace Mechanical2742
def slot (a y j : ℕ) := j*a/y
theorem slot_add (a y r k : ℕ) (hy : 0 < y) : slot a y (r+y*k)=slot a y r+a*k := by
  unfold slot
  rw [Nat.add_mul,show y*k*a=y*(a*k) by ac_rfl,Nat.add_mul_div_left _ _ hy]
theorem slot_small {a y r : ℕ} (ha : 0 < a) (hy : 0 < y) (hr : r < y) : slot a y r < a := by
  apply (Nat.div_lt_iff_lt_mul hy).mpr
  simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right hr ha
theorem slot_increasing {a y : ℕ} (hy : 0 < y) (small : y ≤ a) : StrictMono (slot a y) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have h : (j*a+y)/y ≤ (j+1)*a/y := Nat.div_le_div_right (by rw [Nat.add_mul]; omega)
  simpa [slot,Nat.add_div_right _ hy] using h
theorem ceil_bound (n a : ℕ) (ha : 0 < a) : n ≤ a*((n+a-1)/a) := by
  have m:=Nat.mod_add_div (n+a-1) a
  have b:=Nat.mod_lt (n+a-1) ha
  omega
theorem slot_space {a y j l b : ℕ} (ha : 0 < a) (hy : 0 < y) (jl : j ≤ l)
    (test : (b*y+a-1)/a ≤ l-j) : b ≤ slot a y l-slot a y j := by
  have bound := (ceil_bound (b*y) a ha).trans (Nat.mul_le_mul_left a test)
  have eq : j*a+a*(l-j)=l*a := by
    rw [Nat.mul_comm a (l-j),←Nat.add_mul]; congr 1; omega
  have le : j*a+b*y ≤ l*a := by omega
  have h := Nat.div_le_div_right (c:=y) le
  rw [Nat.add_mul_div_right _ _ hy] at h
  change b ≤ l*a/y-j*a/y; omega
theorem period_gap {t u a : ℕ} (lt : t < u) (same : t%a=u%a) : a ≤ u-t := by
  have tt:=Nat.mod_add_div t a
  have uu:=Nat.mod_add_div u a
  have dl : t/a < u/a := by
    by_contra! le
    have q:=Nat.mul_le_mul_left a le
    omega
  have q:=Nat.mul_le_mul_left a (Nat.succ_le_of_lt dl)
  rw [Nat.mul_succ] at q; omega

theorem lift {n : ℕ} (a x : ℕ) (ha : 0 < a) (hx : x < a) (periods : Fin n → ℕ)
    (res : pinwheel_cover_schedulable (fun i => pinwheel_team_fold_period a x (periods i))) :
    pinwheel_cover_schedulable (Fin.append (fun _ : Fin x => a) periods) := by
  classical
  let y:=a-x
  have hy : 0 < y := Nat.sub_pos_of_lt hx
  have le : y ≤ a := Nat.sub_le .. 
  have mono:=slot_increasing hy le
  let phase (t : ℕ) : Fin a := ⟨t%a,Nat.mod_lt _ ha⟩
  let emb : Fin y ↪ Fin a := ⟨fun i=>⟨slot a y i,slot_small ha hy i.isLt⟩,
    by intro i j eq; exact Fin.ext (mono.injective (congrArg Fin.val eq))⟩
  let R : Finset (Fin a):=Finset.univ.map emb
  let seats:=Rᶜ
  have rc : R.card=y := by simp [R]
  have sc : Fintype.card ↥seats=x := by
    rw [Fintype.card_coe,Finset.card_compl,Fintype.card_fin,rc]; dsimp [y]; omega
  let label := Fintype.equivFinOfCardEq sc
  let s (t : ℕ) : Option (Fin x) := if h : phase t∈seats then some (label ⟨phase t,h⟩) else none
  have characterized (t : ℕ) : phase t∈R ↔ ∃j,slot a y j=t := by
    constructor
    · intro hit
      obtain ⟨v,_,eq⟩ := Finset.mem_map.mp hit
      have rem : slot a y v=t%a := congrArg Fin.val eq
      refine ⟨v.val+y*(t/a),?_⟩
      rw [slot_add _ _ _ _ hy,rem,Nat.mod_add_div]
    · rintro ⟨j,rfl⟩
      let v : Fin y:=⟨j%y,Nat.mod_lt _ hy⟩
      refine Finset.mem_map.mpr ⟨v,Finset.mem_univ _,Fin.ext ?_⟩
      have eq := slot_add a y (j%y) (j/y) hy
      rw [Nat.mod_add_div] at eq
      change slot a y (j%y)=slot a y j%a
      rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (slot_small ha hy (Nat.mod_lt _ hy))]
  apply pinwheel_cover_merge_partial_and_indexed_schedule (fun _ : Fin x => a)
    (fun i=>pinwheel_team_fold_period a x (periods i)) periods (slot a y) mono s
  · intro t; by_cases m : phase t∈R <;> simp [s,seats,m,←characterized t]
  · intro t u i tu st su
    by_cases mt : phase t∈seats
    · by_cases mu : phase u∈seats
      · have h : label ⟨phase t,mt⟩=label ⟨phase u,mu⟩ := by
          have e:=st.trans su.symm
          simpa only [s,dif_pos mt,dif_pos mu,Option.some.injEq] using e
        have eq := congrArg (fun v : ↥seats => (v.val:ℕ)) (label.injective h)
        exact period_gap tu eq
      · simp [s,mu] at su
    · simp [s,mt] at st
  · intro i j l jl diff
    exact slot_space ha hy jl.le diff
  · exact res

theorem mono_period {n : ℕ} {p q : Fin n→ℕ} (le : ∀i,p i ≤ q i) (h : pinwheel_cover_schedulable q) :
    pinwheel_cover_schedulable p := by
  obtain ⟨f,h⟩:=h
  exact ⟨f,fun t u tu same => (le (f t)).trans (h t u tu same)⟩
theorem injection {n m : ℕ} (p : Fin n→ℕ) (q : Fin m→ℕ) (e : Fin n ↪ Fin m)
    (h : ∀i,q (e i) ≤ p i) (s : pinwheel_cover_schedulable p) : pinwheel_cover_schedulable q := by
  obtain ⟨f,sp⟩:=s
  exact ⟨fun t=>e (f t),fun t u tu eq=>(h (f t)).trans (sp t u tu (e.injective eq))⟩
theorem uniform (n p : ℕ) (hn : 0 < n) (hp : p ≤ n) : pinwheel_cover_schedulable (fun _ : Fin n => p) := by
  let f (t : ℕ) : Fin n:=⟨t%n,Nat.mod_lt _ hn⟩
  exact ⟨f,fun t u lt eq => hp.trans (period_gap lt (congrArg Fin.val eq))⟩
theorem two (c d y z : ℕ) (hc : 0 < c) (hd : 0 < d)
    (density : (1:ℝ) ≤ (y:ℝ)/c+(z:ℝ)/d) :
    pinwheel_cover_schedulable (Fin.append (fun _ : Fin y=>c) (fun _ : Fin z=>d)) := by
  classical
  by_cases full : c ≤ y
  · exact injection (fun _ : Fin y=>c) _ ⟨Fin.castAdd z,Fin.castAdd_injective ..⟩
      (by intro i; simp [Fin.append_left]) (uniform y c (hc.trans_le full) full)
  have ysmall : y < c := Nat.lt_of_not_ge full
  have cp : (0:ℝ) < c := by exact_mod_cast hc
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have mul : (c:ℝ)*d ≤ (y:ℝ)*d+(z:ℝ)*c := by
    field_simp [cp.ne',dp.ne'] at density
    nlinarith only [density]
  have imul : c*d ≤ y*d+z*c := by exact_mod_cast mul
  have divok : d*(c-y) ≤ z*c := by
    rw [Nat.mul_sub_left_distrib]; have le:=Nat.mul_le_mul_left d ysmall.le
    rw [Nat.mul_comm c d,Nat.mul_comm y d] at imul
    omega
  have ceil : pinwheel_team_fold_period c y d ≤ z := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hc).mpr
    rw [Nat.succ_mul]; omega
  have zpos : 0 < z := by
    by_contra! le
    have h:=Nat.mul_pos hd (Nat.sub_pos_of_lt ysmall)
    have zz : z=0 := by omega
    rw [zz,Nat.zero_mul] at divok
    omega
  apply lift c y hc ysmall (fun _ : Fin z=>d)
  exact uniform z (pinwheel_team_fold_period c y d) zpos ceil
end Mechanical2742

theorem pinwheel_two_team_cover_from_density (c d y z : ℕ) (hc : 0 < c) (hd : 0 < d) (hD : (1 : ℝ) ≤ (y : ℝ)/c + (z : ℝ)/d) : pinwheel_cover_schedulable (Fin.append (fun _ : Fin y => c) (fun _ : Fin z => d)) := by exact Mechanical2742.two c d y z hc hd hD
