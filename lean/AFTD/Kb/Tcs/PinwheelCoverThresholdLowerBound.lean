import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelCoverThreshold
import AFTD.Kb.Tcs.PinwheelThreeTeamCoverFromThreshold
import AFTD.Kb.Tcs.PinwheelSevenCoreThresholdGap
import AFTD.Kb.Tcs.PinwheelCoverSchedulable
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# pinwheel_cover_threshold_lower_bound

Topic: algorithms   Node: 3a71bd68e75e

Provenance: helper lemma. step towards pinwheel_cover_threshold_distinct_periods

For every natural number k with k ≥ 2, the pinwheel cover threshold pinwheel_cover_threshold k is at least the sum over j from 0 to k-2 of 1/(2^j+1) plus 1/2^(k-1).
-/

section
set_option autoImplicit false
namespace PinwheelLower2742
theorem hole {α : Type} (f : ℕ→α) (m : ℕ) (head : Fin m→α)
    (gap : ∀ (i : Fin m) t u,t<u → f t=head i → f u=head i → 2^i.val+1≤u-t)
    (t : ℕ) : ∃j,t≤j ∧ j<t+2^m ∧ ∀ i,f j≠head i := by
  induction m generalizing t with
  | zero => exact ⟨t,le_rfl,by simp,fun i=>i.elim0⟩
  | succ m ih =>
    let old (i : Fin m):=head i.castSucc
    have ok (i : Fin m) (t u : ℕ) (lt : t<u) (a : f t=old i) (b : f u=old i) :
        2^i.val+1≤u-t := gap i.castSucc t u lt a b
    obtain ⟨j,lo,hi,avoid⟩:=ih old ok t
    have p : 0<2^m := by positivity
    by_cases hit : f j=head (Fin.last m)
    · obtain ⟨v,lt,ub,miss⟩:=ih old ok (j+1)
      refine ⟨v,by omega,by rw [pow_succ];omega,?_⟩
      intro i
      refine Fin.lastCases ?_ (fun k=>miss k) i
      intro eq
      have w:=gap (Fin.last m) j v (by omega) hit eq
      change 2^m+1≤v-j at w
      omega
    · refine ⟨j,lo,by rw [pow_succ];omega,?_⟩
      intro i;exact Fin.lastCases hit (fun k=>avoid k) i
theorem too_few {z L : ℕ} {α : Type} (f : ℕ→α) (tail : Fin z→α)
    (hits : ∀ t, ∃ u,t≤u ∧ u<t+L ∧ ∃i,f u=tail i)
    (gap : ∀ (i : Fin z) t u,t<u → f t=tail i → f u=tail i → L*z+1≤u-t) : False := by
  classical
  choose slot lo hi atslot using hits
  choose label labelled using atslot
  let ord : ℕ→ℕ:=Nat.rec (slot 0) (fun _ prev=>slot (prev+1))
  have succ (n) : ord (n+1)=slot (ord n+1) := rfl
  have increasing : StrictMono ord := strictMono_nat_of_lt_succ (fun n=>by rw [succ];have:=lo (ord n+1);omega)
  have upper (n) : ord n ≤ ord 0+L*n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ,Nat.mul_succ]; have h:=hi (ord n+1);omega
  let index : ℕ→Fin z := Nat.rec (label 0) (fun n _=>label (ord n+1))
  have eq (n) : f (ord n)=tail (index n) := by
    cases n with
    | zero => exact labelled 0
    | succ n => exact labelled (ord n+1)
  have apart {a b : Fin (z+1)} (lt : a<b) : index a≠index b := by
    intro same
    have lower:=gap (index a) (ord a) (ord b) (increasing lt) (eq _) ((eq b).trans (congrArg tail same.symm))
    have start:=increasing.monotone (Nat.zero_le a.val)
    have stop:=(upper b.val).trans (Nat.add_le_add_left (Nat.mul_le_mul_left L (by have:=b.isLt;omega : b.val≤z)) _)
    omega
  have inj : Function.Injective (fun i : Fin (z+1)=>index i.val) := by
    intro a b same
    rcases lt_trichotomy a b with h|h|h
    · exact False.elim (apart h same)
    · exact h
    · exact False.elim (apart h same.symm)
  have impossible:=Fintype.card_le_of_injective _ inj
  simp at impossible
def inst (m z : ℕ) : Fin (m+z)→ℕ := Fin.append (fun i : Fin m=>2^i.val+1) (fun _ : Fin z=>2^m*z+1)
theorem impossible (m z : ℕ) : ¬pinwheel_cover_schedulable (inst m z) := by
  rintro ⟨f,gap⟩
  let head (i : Fin m) : Fin (m+z):=i.castAdd z
  let tail (i : Fin z) : Fin (m+z):=i.natAdd m
  have hgap (i : Fin m) (t u : ℕ) (lt : t<u) (e : f t=head i) (d : f u=head i) :
      2^i.val+1 ≤ u-t := by
    have h:=gap t u lt (e.trans d.symm)
    rw [e] at h
    simpa [head,inst,Fin.append_left] using h
  apply too_few (L:=2^m) f tail
  · intro t
    obtain ⟨u,lo,hi,avoid⟩:=hole f m head hgap t
    refine ⟨u,lo,hi,?_⟩
    have either (v : Fin (m+z)) : (∀i,v≠head i) → ∃i,v=tail i := by
      refine Fin.addCases ?_ ?_ v
      · intro i h; exact False.elim (h i rfl)
      · intro i _; exact ⟨i,rfl⟩
    exact either (f u) avoid
  · intro i t u lt a b
    have h:=gap t u lt (a.trans b.symm)
    rw [a] at h
    simpa [tail,inst,Fin.append_right] using h
end PinwheelLower2742
end

section
set_option autoImplicit false
namespace PinwheelLower2742
theorem coarse (k : ℕ) : Groups2742.Bound k ((k:ℝ)+1) := by
  intro n a pos card D
  apply Groups2742.of_sorted a 1 pos rfl ((k:ℝ)+1) D
  intro p x _ pp xp d
  by_contra no
  have lt (i) : x i < p i := lt_of_not_ge (fun h=>no (Groups2742.from_full_team p x (xp i) h))
  have su:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>show (x i:ℝ)/p i ≤ 1 from
    (div_le_one (by exact_mod_cast pp i : (0:ℝ)<p i)).mpr (by exact_mod_cast (lt i).le))
  simp at su
  have cc : ((Finset.univ.image a).card:ℝ)≤k := by exact_mod_cast card
  linarith
theorem inst_card (m z : ℕ) : (Finset.univ.image (inst m z)).card ≤ m+1 := by
  let head : Fin m→ℕ:=fun i=>2^i.val+1
  let v:=2^m*z+1
  have h (i : Fin (m+z)) : inst m z i ∈ insert v (Finset.univ.image head) := by
    refine Fin.addCases ?_ ?_ i
    · intro j; simp [inst,Fin.append_left,head,Finset.mem_image_of_mem]
    · intro j; simp [inst,Fin.append_right,v]
  have sub : Finset.univ.image (inst m z) ⊆ insert v (Finset.univ.image head) := by
    intro q hq; obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hq; exact h i
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le ..).trans (Nat.add_le_add_right
    (Finset.card_image_le.trans (by simp)) 1))
theorem mass (m z : ℕ) : (∑i,(1:ℝ)/(inst m z i))=
    (∑j∈Finset.range m,1/((2:ℝ)^j+1))+(z:ℝ)/((2:ℝ)^m*z+1) := by
  rw [Fin.sum_univ_add,←Fin.sum_univ_eq_sum_range]
  simp [inst,Fin.append_left,Fin.append_right,div_eq_mul_inv]
theorem lower (k : ℕ) (hk : 2≤k) : PinwheelGap.C k ≤ pinwheel_cover_threshold k := by
  classical
  change PinwheelGap.C k ≤ sInf {d : ℝ | Groups2742.Bound k d}
  apply le_csInf ⟨_,coarse k⟩
  intro d gd
  by_contra! short
  let m:=k-1
  let p : ℝ:=∑j∈Finset.range m,1/((2:ℝ)^j+1)
  let L : ℝ:=(2:ℝ)^m
  let e:=p+1/L-d
  have ep : 0<e := by change 0<PinwheelGap.C k-d; linarith
  have lp : 1≤L := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
  have lpos : 0<L := by linarith
  obtain ⟨z,hz⟩:=exists_nat_gt (1/e)
  have zp : 0<(z:ℝ) := (one_div_pos.mpr ep).trans hz
  have near : 1/(z:ℝ)<e := (div_lt_iff₀ zp).mpr (by simpa [mul_comm] using (div_lt_iff₀ ep).mp hz)
  have h1:=mul_le_mul_of_nonneg_right lp zp.le
  have h2:=mul_le_mul_of_nonneg_right lp (by positivity : 0≤L*z+1)
  have huge : (z:ℝ)≤L*(L*z+1) := by nlinarith only [h1,h2]
  have gap : 1/(L*(L*z+1))≤1/(z:ℝ) := one_div_le_one_div_of_le zp huge
  have eq : 1/L-(z:ℝ)/(L*z+1)=1/(L*(L*z+1)) := by
    have h : 0<L*z+1 := by positivity
    field_simp;ring
  have upper : d ≤ p+(z:ℝ)/(L*z+1) := by dsimp [e] at near; linarith
  apply impossible m z
  apply gd _ (inst m z)
  · intro i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [inst,Fin.append_left,Fin.append_right]
  · exact (inst_card ..).trans (by dsimp [m];omega)
  · rw [mass];exact upper
end PinwheelLower2742
end

/-- For k ≥ 2, the pinwheel cover threshold is at least ∑_{j=0}^{k-2} 1/(2^j+1) + 1/2^(k-1). -/
theorem pinwheel_cover_threshold_lower_bound (k : ℕ) (hk : 2 ≤ k) :
    (∑ j ∈ Finset.range (k - 1), 1 / ((2 : ℝ) ^ j + 1)) + 1 / (2 : ℝ) ^ (k - 1) ≤
      pinwheel_cover_threshold k := by exact PinwheelLower2742.lower k hk
