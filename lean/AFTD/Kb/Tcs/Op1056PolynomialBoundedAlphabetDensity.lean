import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056PackingLargerThanCover
import AFTD.Kb.Tcs.Op1056HammingPowerFiniteAlphabetReduction
import AFTD.Kb.Tcs.Op1056EdistEqHammingDist
import AFTD.Kb.Tcs.SimpleGraphHasWellCoveredPowers
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.G

/-!
# op1056_polynomial_bounded_alphabet_density

Topic: combinatorics   Node: 5c0136f7771d

Provenance: original. Related work: OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. For a prime p between Q and 2Q use balanced columns on p-1 and p rows. Independently permute each column to keep the sum of squared pair-agreement errors at most the number of ordered pairs times the number of active columns. An exact agreement margin in each active column gives a packing larger than a dominating packing.

For every integer Q at least two and any finite Cartesian product of complete graphs with all alphabet sizes at least two, if every positive power is well-covered then at most (2Q)^6 of the coordinates have alphabet at most Q.
-/

namespace WCPBalance

abbrev Pair (k : ℕ) := {x : Fin k × Fin k // x.1 ≠ x.2}

def act {k : ℕ} (p : Equiv.Perm (Fin k)) (x : Pair k) : Pair k :=
  ⟨(p x.val.1,p x.val.2),p.injective.ne x.property⟩

private theorem transitive {k : ℕ} (x y : Pair k) : ∃ p : Equiv.Perm (Fin k),act p x=y := by
  let a : Bool → Fin k := fun b => if b then x.val.1 else x.val.2
  let b : Bool → Fin k := fun u => if u then y.val.1 else y.val.2
  have inj (z : Pair k) : Function.Injective (fun u : Bool => if u then z.val.1 else z.val.2) := by
    intro u v h; cases u <;> cases v <;> simp_all [z.property,Ne.symm z.property]
  obtain ⟨p,h⟩ := Equiv.Perm.exists_extending_pair a b (inj _) (inj _)
  refine ⟨p,Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact h true
  · exact h false

private def rotate {k : ℕ} (p : Equiv.Perm (Fin k)) : Pair k ≃ Pair k where
  toFun := act p
  invFun := act p.symm
  left_inv x := Subtype.ext (Prod.ext (p.symm_apply_apply _) (p.symm_apply_apply _))
  right_inv x := Subtype.ext (Prod.ext (p.apply_symm_apply _) (p.apply_symm_apply _))

private theorem rearrange {k : ℕ} (hk : 2 ≤ k) (F H : Pair k → ℝ) :
    ∃ p : Equiv.Perm (Fin k), (∑ x, F x*(H (act p x) - (∑ y,H y)/(Fintype.card (Pair k)))) ≤ 0 := by
  classical
  let G := Equiv.Perm (Fin k)
  let z : Pair k := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),by intro eq; exact Nat.zero_ne_one (congrArg Fin.val eq)⟩
  have many : 0 < (Fintype.card (Pair k) : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨z⟩
  have fixed (x : Pair k) : (∑ p : G,H (act p x))=∑ p : G,H (act p z) := by
    obtain ⟨h,e⟩ := transitive z x
    rw [←e]
    exact Equiv.sum_comp (Equiv.mulRight h) (fun p : G => H (act p z))
  have total : (Fintype.card (Pair k) : ℝ)*(∑ p : G,H (act p z))=(Fintype.card G : ℝ)*(∑ y,H y) := by
    calc _ = ∑ x : Pair k,∑ p : G,H (act p x) := by simp [fixed]
         _ = ∑ p : G,∑ x : Pair k,H (act p x) := Finset.sum_comm
         _ = _ := by simp only [show ∀ p : G,(∑ x : Pair k,H (act p x))=∑ x,H x from
                   fun p => (rotate p).sum_comp H,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have zero (x : Pair k) : (∑ p : G,(H (act p x) - (∑ y,H y)/(Fintype.card (Pair k))))=0 := by
    rw [Finset.sum_sub_distrib,fixed]; simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp; linarith
  by_contra! bad
  have pos : 0 < ∑ p : G,∑ x : Pair k,F x*(H (act p x) - (∑ y,H y)/(Fintype.card (Pair k))) :=
    Finset.sum_pos (fun i _ => bad i) Finset.univ_nonempty
  rw [Finset.sum_comm] at pos
  simp only [←Finset.mul_sum,zero,mul_zero,Finset.sum_const_zero,lt_self_iff_false] at pos

theorem balanced_columns (k : ℕ) (hk : 2 ≤ k) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ι → Pair k → ℝ) (bounds : ∀ i x,0 ≤ h i x ∧ h i x ≤ 1)
    (active : Finset ι) (outside : ∀ i,i∉active → ∀ x,h i x=0) :
    ∃ p : ι → Equiv.Perm (Fin k), (∑ x : Pair k, (∑ i,
      (h i (act (p i) x) - (∑ y,h i y)/(Fintype.card (Pair k))))^2) ≤ Fintype.card (Pair k)*active.card := by
  classical
  let μ (i : ι) := (∑ y,h i y)/(Fintype.card (Pair k))
  let z : Pair k := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),by intro eq; exact Nat.zero_ne_one (congrArg Fin.val eq)⟩
  have card : 0 < (Fintype.card (Pair k) : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨z⟩
  have rangeμ (i : ι) : 0 ≤ μ i ∧ μ i ≤ 1 := by
    constructor
    · exact div_nonneg (Finset.sum_nonneg (fun x _ => (bounds i x).1)) card.le
    · apply (div_le_iff₀ card).mpr
      simpa using Finset.sum_le_sum (s:=(Finset.univ : Finset (Pair k))) (fun x _ => (bounds i x).2)
  have part_bound (S : Finset ι) : ∃ p : ι → Equiv.Perm (Fin k), (∑ x : Pair k,
        (∑ i∈S,(h i (act (p i) x)-μ i))^2) ≤ Fintype.card (Pair k)*S.card := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 1,by simp⟩
    | @insert i S fresh ih =>
      obtain ⟨p,est⟩ := ih
      let L (x : Pair k) := ∑ v∈S,(h v (act (p v) x)-μ v)
      obtain ⟨σ,good⟩ := rearrange hk L (h i)
      let e (x : Pair k) := h i (act σ x)-μ i
      change ∑ x,L x*e x ≤ 0 at good
      have b (x : Pair k) : e x^2 ≤ 1 := by
        have ⟨h₁,h₂⟩ := bounds i (act σ x)
        have ⟨m₁,m₂⟩ := rangeμ i
        have a : -1 ≤ e x := by dsimp [e]; linarith
        have b : e x ≤ 1 := by dsimp [e]; linarith
        nlinarith [mul_nonneg (show 0 ≤ 1+e x by linarith) (show 0 ≤ 1-e x by linarith)]
      have sumB : (∑ x,e x^2) ≤ Fintype.card (Pair k) := by
        simpa using Finset.sum_le_sum (s:=(Finset.univ : Finset (Pair k))) (fun x _ => b x)
      let q := Function.update p i σ
      refine ⟨q,?_⟩
      have rows (x : Pair k) : (∑ v∈insert i S,(h v (act (q v) x)-μ v))=L x+e x := by
        rw [Finset.sum_insert fresh,add_comm]
        congr 1
        · exact Finset.sum_congr rfl (fun v hv => by
            have vi : v≠i := by rintro rfl; exact fresh hv
            rw [show q v=p v from Function.update_of_ne vi _ _])
        · simp [q,e]
      simp only [rows,add_sq,Finset.sum_add_distrib,←Finset.mul_sum,Finset.card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one]
      change ∑ x,L x^2 ≤ _ at est
      have dbl : (∑ x,2*L x*e x)=2*∑ x,L x*e x := by simp [Finset.mul_sum,mul_assoc]
      linarith
  obtain ⟨p,hp⟩ := part_bound active
  refine ⟨p,?_⟩
  have rm (x : Pair k) : (∑ i,(h i (act (p i) x)-μ i))=∑ i∈active,(h i (act (p i) x)-μ i) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ ni
    simp [outside i ni,μ]
  change (∑ x : Pair k,(∑ i,(h i (act (p i) x)-μ i))^2) ≤ _
  simpa only [rm] using hp

end WCPBalance

namespace WCPBalance

private def diagEquiv (n : ℕ) : Fin n ≃ {x : Fin n × Fin n // ¬x.1 ≠ x.2} where
  toFun i := ⟨(i,i),by simp⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl (not_ne_iff.mp p.property))

theorem pair_card (n : ℕ) : Fintype.card (Pair n)=n*(n-1) := by
  classical
  have H := Fintype.card_subtype_compl (fun (p : Fin n × Fin n) => p.1≠p.2)
  have K := Fintype.card_congr (diagEquiv n)
  have C := Fintype.card_subtype_le (fun (p : Fin n × Fin n) => p.1≠p.2)
  change _ = _ - Fintype.card (Pair n) at H
  simp only [Fintype.card_fin,Fintype.card_prod] at H K C
  change Fintype.card (Pair n) ≤ n*n at C
  cases n with
  | zero => omega
  | succ n =>
    simp only [Nat.add_one_sub_one]
    have add := Nat.sub_add_cancel C
    rw [←H,←K] at add
    nlinarith

def hit {n a : ℕ} (f : Fin n → Fin a) (p : Pair n) : ℝ :=
  if f p.val.1=f p.val.2 then 1 else 0

private theorem same_sum {n a : ℕ} (f : Fin n → Fin a) :
    (∑ p,hit f p)+(n : ℝ) = ∑ u,∑ v : Fin n,(if f u=f v then (1 : ℝ) else 0) := by
  classical
  let val (x : Fin n × Fin n) : ℝ := if f x.1=f x.2 then 1 else 0
  have sum := Fintype.sum_subtype_add_sum_subtype (fun x : Fin n × Fin n => x.1≠x.2) val
  have diagonal : (∑ z : {x : Fin n × Fin n // ¬x.1 ≠ x.2},val z.val)=n := by
    rw [←(diagEquiv n).sum_comp (fun z => val z.val)]
    simp [val,diagEquiv]
  change (∑ p,hit f p)+(∑ z : {x : Fin n × Fin n // ¬x.1 ≠ x.2},val z.val)=_ at sum
  rw [diagonal] at sum
  rw [Fintype.sum_prod_type] at sum
  exact sum

private theorem initial_indicator (a u : ℕ) (le : u ≤ a) :
    (Finset.univ.filter (fun i : Fin a => i.val < u)).card = u := by
  let E : Fin u ↪ Fin a := ⟨Fin.castLE le,fun _ _ h => Fin.ext (congrArg (fun z : Fin a => z.val) h)⟩
  have eq : Finset.univ.filter (fun i : Fin a => i.val < u)=Finset.univ.map E := by
    ext i; constructor
    · intro h; exact Finset.mem_map.mpr ⟨⟨i.val,(Finset.mem_filter.mp h).2⟩,Finset.mem_univ _,rfl⟩
    · intro h; obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.isLt⟩
  simp [eq]

theorem balanced_column (k a e : ℕ) (ha : 2 ≤ a) (prime : (k+1).Prime) (extra : e ≤ 1) :
    ∃ f : Fin (k+e) → Fin a,
    (∀ z,(k/a : ℕ) ≤ (Finset.univ.filter (fun u => f u=z)).card) ∧
    (∀ p : Pair (k+e),k < a → hit f p=0) ∧
    (∑ p,hit f p)+(if a ≤ k then (1 : ℝ) else 0) ≤
      (Fintype.card (Pair (k+e)) : ℝ)*(k/a : ℕ)/k := by
  classical
  let q := k/a
  let r := k%a
  let s := r+e
  let n := k+e
  let b (z : Fin a) := q+(if z.val < s then 1 else 0)
  have hp := prime.two_le
  have apos : 0 < a := by omega
  have decomp : r+a*q=k := Nat.mod_add_div _ _
  have rem : r < a := Nat.mod_lt _ apos
  have sa : s ≤ a := by dsimp [s]; omega
  let A := (Finset.univ : Finset (Fin a)).filter (fun i => i.val < s)
  have ac : A.card=s := initial_indicator a s sa
  have count : (∑ z : Fin a,(if z.val < s then 1 else 0 : ℕ))=s := by
    simpa only [A,Finset.card_filter] using ac
  have sumB : ∑ z,b z = n := by
    simp only [b,Finset.sum_add_distrib,count,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    dsimp [n,s]; omega
  let X := (z : Fin a) × Fin (b z)
  have cx : Fintype.card X=n := by simpa [X,Fintype.card_sigma] using sumB
  let iso : Fin n ≃ X := Fintype.equivOfCardEq (by simpa using cx.symm)
  let f (i : Fin n) := (iso i).1
  have fibers (z : Fin a) : (Finset.univ.filter (fun u => f u=z)).card=b z := by
    have h : (∑ u,if f u=z then 1 else 0 : ℕ)=b z := by
      rw [←iso.symm.sum_comp (fun u => if f u=z then (1 : ℕ) else 0)]
      simp only [f,Equiv.apply_symm_apply]
      rw [Fintype.sum_sigma]
      simp [apply_ite Finset.card]
    simpa only [Finset.card_filter] using h
  have weight (z : Fin a) : (∑ u,if z=f u then (1 : ℝ) else 0)=(b z : ℝ) := by
    have h := fibers z
    rw [Finset.card_filter] at h
    exact_mod_cast (show (∑ u,if z=f u then (1 : ℕ) else 0)=b z by simpa [eq_comm] using h)
  have squares : (∑ u,(b (f u) : ℝ))=∑ z : Fin a,(b z : ℝ)^2 := by
    rw [←iso.symm.sum_comp (fun u => (b (f u) : ℝ))]
    simp [f,X,Fintype.sum_sigma,pow_two]
  have value : (∑ u,hit f u)+(n : ℝ)=(a : ℝ)*(q : ℝ)^2+(s : ℝ)*(2*q+1) := by
    rw [same_sum]; simp_rw [weight]; rw [squares]
    have b2 (z : Fin a) : (b z : ℝ)^2=(q : ℝ)^2+(if z.val < s then (2*q+1 : ℝ) else 0) := by
      by_cases hz : z.val < s <;> simp [b,hz] <;> ring
    rw [Finset.sum_congr rfl (fun z _ => b2 z),Finset.sum_add_distrib]
    have val : (∑ z : Fin a,if z.val < s then (2*(q : ℝ)+1) else 0)=(s:ℝ)*(2*q+1) := by
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      change (A.card : ℝ)*(2*(q:ℝ)+1)=_
      rw [ac]
    simp [val]
  refine ⟨f,fun z => by rw [fibers]; dsimp [b,q]; omega,?_,?_⟩
  · intro p lt
    have qz : q=0 := Nat.div_eq_of_lt lt
    by_contra bad
    have eq : f p.val.1=f p.val.2 := by by_contra ne; exact bad (by simp [hit,ne])
    let B := Finset.univ.filter (fun u => f u=f p.val.1)
    have le : B.card ≤ 1 := by rw [show B.card=b (f p.val.1) from fibers _]; dsimp [b]; rw [qz]; split <;> decide
    exact p.property (Finset.card_le_one.mp le _ (by simp [B]) _ (by simp [B,eq]))
  · have kr : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have rde : (r:ℝ)+(a:ℝ)*q=k := by exact_mod_cast decomp
    have nr : (n:ℝ)=(k:ℝ)+e := by simp [n]
    have sr : (s:ℝ)=(r:ℝ)+e := by simp [s]
    have xgap : (if a ≤ k then (1:ℝ) else 0) ≤ (q:ℝ)*((a:ℝ)-1-r) := by
      by_cases le : a ≤ k
      · rw [if_pos le]
        have qpos : 1 ≤ q := (Nat.le_div_iff_mul_le apos).mpr (by simpa using le)
        have gap : r+1 < a := by
          by_contra! no
          have eq : r+1=a := by omega
          have dvd : a ∣ k+1 := ⟨q+1,by rw [Nat.mul_add,Nat.mul_one]; omega⟩
          rcases (Nat.dvd_prime prime).mp dvd with h|h <;> omega
        have g : 1 ≤ (a:ℝ)-1-r := by
          have z : (r:ℝ)+1 < a := by exact_mod_cast gap
          have z' : (r:ℝ)+1+1 ≤ a := by exact_mod_cast (show r+1+1 ≤ a by omega)
          linarith
        have z : 1 ≤ (q:ℝ) := by exact_mod_cast qpos
        nlinarith [mul_nonneg (sub_nonneg.mpr z) (sub_nonneg.mpr g)]
      · rw [if_neg le]; have qz : q=0 := Nat.div_eq_of_lt (show k < a by omega); simp [qz]
    rw [pair_card]
    apply (le_div_iff₀ kr).mpr
    have npos : 1 ≤ k+e := by omega
    rw [Nat.cast_mul,Nat.cast_sub npos,Nat.cast_one,Nat.cast_add]
    change _ ≤ ((k:ℝ)+e)*(((k:ℝ)+e)-1)*(q:ℝ)
    have sumle (U : ℝ) (eq : (∑ p,hit f p)+(q:ℝ)*((a:ℝ)-1-r)=U) :
        ((∑ p,hit f p)+(if a ≤ k then (1:ℝ) else 0))*(k:ℝ) ≤ U*k :=
      mul_le_mul_of_nonneg_right ((add_le_add_right xgap _).trans eq.le) kr.le
    rcases (show e=0 ∨ e=1 by omega) with he|he
    · subst e; simp only [Nat.cast_zero,add_zero] at sr nr
      rw [nr,sr] at value
      have identity : (∑ p,hit f p)+(q:ℝ)*((a:ℝ)-1-r)=((k:ℝ)-1)*q := by
        nlinarith [congrArg (fun z : ℝ => z*(q:ℝ)) rde]
      calc _ ≤ (((k:ℝ)-1)*q)*k := sumle _ identity
           _ = _ := by push_cast; ring
    · subst e; simp only [Nat.cast_one] at sr nr
      rw [nr,sr] at value
      have identity : (∑ p,hit f p)+(q:ℝ)*((a:ℝ)-1-r)=((k:ℝ)+1)*q := by
        nlinarith [congrArg (fun z : ℝ => z*(q:ℝ)) rde]
      calc _ ≤ (((k:ℝ)+1)*q)*k := sumle _ identity
           _ = _ := by push_cast; ring

end WCPBalance

namespace WCPBalance

private theorem strict_load (K m d h : ℝ) (Kpos : 0 < K) (size : K^3 < m)
    (energy : d^2 ≤ K*m) (mean : h ≤ -(m/K)) : d+h < 0 := by
  have mp : 0 < m := lt_trans (pow_pos Kpos _) size
  have z : K*m < (m/K)^2 := by
    rw [div_pow]; apply (lt_div_iff₀ (pow_pos Kpos 2)).mpr
    nlinarith [mul_lt_mul_of_pos_right size mp]
  have b : 0 < m/K := div_pos mp Kpos
  by_contra! no
  have le : m/K ≤ d := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr le) (show 0 ≤ d+m/K by linarith)]

theorem balanced_packing_rows (t k e : ℕ) (a : Fin t → ℕ) (ha : ∀ i,2 ≤ a i)
    (prime : (k+1).Prime) (hk : 2 ≤ k) (extra : e ≤ 1)
    (many : (k+1)^6 < (Finset.univ.filter (fun i => a i ≤ k)).card) :
    ∃ C : Fin (k+e) → (i : Fin t) → Fin (a i),
      (∀ i z, k/(a i) ≤ (Finset.univ.filter (fun u => C u i=z)).card) ∧
      ∀ u v,u≠v → k*(Finset.univ.filter (fun i => C u i=C v i)).card < ∑ i,k/(a i) := by
  classical
  let n := k+e
  let I := Finset.univ.filter (fun i => a i≤k)
  let m := I.card
  let K := Fintype.card (Pair n)
  let T := ∑ i,k/(a i)
  have npos : 2 ≤ n := by dsimp [n]; omega
  have ek : K=n*(n-1) := pair_card _
  have KK : 0 < K := by rw [ek]; exact Nat.mul_pos (by omega) (by omega)
  have Kpos : 0 < (K : ℝ) := by exact_mod_cast KK
  have kpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have b1 : K ≤ (k+1)^2 := by
    rw [ek,pow_two]; exact Nat.mul_le_mul (by dsimp [n]; omega) (by dsimp [n]; omega)
  have KL : K^3 < m := by
    have := Nat.pow_le_pow_left b1 3
    rw [←pow_mul] at this; exact this.trans_lt many
  choose f fibers out load using fun i => balanced_column k (a i) e (ha i) prime extra
  let μ (i : Fin t) := (∑ x,hit (f i) x)/K
  obtain ⟨p,energy⟩ := balanced_columns n npos (fun i => hit (f i))
    (fun i x => by unfold hit; split <;> norm_num) I
    (fun i ni x => out i x (by simpa [I] using ni))
  let C (u : Fin n) (i : Fin t) := f i (p i u)
  have mean : (∑ i,μ i)+(m:ℝ)/K ≤ (T:ℝ)/k := by
    have point (i : Fin t) : μ i+(if a i≤k then 1 else 0)/(K:ℝ) ≤ (k/(a i) : ℕ)/(k:ℝ) := by
      rw [←add_div]
      apply (div_le_iff₀ Kpos).mpr
      simpa [μ,K,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using load i
    have est := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin t))) (fun i _ => point i)
    rw [Finset.sum_add_distrib] at est
    have count : (∑ i : Fin t,if a i≤k then (1:ℝ) else 0)=m := by
      dsimp [m,I]; rw [Finset.card_filter]; push_cast; rfl
    have indsum : (∑ i : Fin t,((if a i≤k then 1 else 0):ℝ)/K)=(m:ℝ)/K := by rw [←Finset.sum_div,count]
    have endsum : (∑ i : Fin t,(((k/(a i) : ℕ):ℝ)/(k:ℝ)))=(T:ℝ)/k := by
      rw [←Finset.sum_div]; simp only [T,Nat.cast_sum]
    rw [indsum,endsum] at est
    exact est
  refine ⟨C,?_,?_⟩
  · intro i z
    have eq : (Finset.univ.filter (fun u => C u i=z)).card=(Finset.univ.filter (fun u => f i u=z)).card := by
      simp only [Finset.card_filter]
      exact Equiv.sum_comp (p i) (fun u => if f i u=z then (1:ℕ) else 0)
    rw [eq]; exact fibers _ _
  · intro u v ne
    let w : Pair n := ⟨(u,v),ne⟩
    let d := ∑ i,(hit (f i) (act (p i) w)-μ i)
    have ed : d^2 ≤ K*m := (Finset.single_le_sum (s:=Finset.univ)
      (f:=fun x : Pair n => (∑ i,(hit (f i) (act (p i) x)-μ i))^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ w)).trans energy
    have sl := strict_load (K:ℝ) m d ((∑ i,μ i)-(T:ℝ)/k) Kpos (by exact_mod_cast KL) ed (by linarith)
    dsimp only [d] at sl
    rw [Finset.sum_sub_distrib] at sl
    have th : (∑ i,hit (f i) (act (p i) w)) < (T:ℝ)/k := by linarith
    have eq : (∑ i,hit (f i) (act (p i) w))=((Finset.univ.filter (fun i => C u i=C v i)).card:ℝ) := by
      rw [Finset.card_filter]; push_cast; rfl
    rw [eq] at th
    exact_mod_cast (show (k:ℝ)*(Finset.univ.filter (fun i => C u i=C v i)).card < T by
      simpa [mul_comm] using (lt_div_iff₀ kpos).mp th)

end WCPBalance

theorem op1056_polynomial_bounded_alphabet_density (t Q : ℕ) (a : Fin t → ℕ)
    (lo : ∀ i,2 ≤ a i) (hQ : 2 ≤ Q)
    (wc : simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a)) :
    (Finset.univ.filter (fun i => a i ≤ Q)).card ≤ (2*Q)^6 := by
  classical
  by_contra! bad
  obtain ⟨p,prime,qp,up⟩ := Nat.exists_prime_lt_and_le_two_mul Q (by omega)
  let k := p-1
  have kp : k+1=p := by dsimp [k]; omega
  have ge : Q ≤ k := by omega
  have hk : 2 ≤ k := by omega
  have many : (k+1)^6 < (Finset.univ.filter (fun i => a i ≤ k)).card := by
    have st := Finset.card_le_card (Finset.monotone_filter_right (s:=Finset.univ) (fun i _ (h : a i≤Q) => h.trans ge))
    rw [kp]; exact (Nat.pow_le_pow_left up 6).trans_lt (bad.trans_le st)
  obtain ⟨C,bal,sep⟩ := WCPBalance.balanced_packing_rows t k 0 a lo (kp ▸ prime) hk (by decide) many
  obtain ⟨D,_,sep'⟩ := WCPBalance.balanced_packing_rows t k 1 a lo (kp ▸ prime) hk (by decide) many
  let T := ∑ i,k/(a i)
  let M := (T-1)/k
  have full : (Finset.univ.filter (fun i => a i ≤ k)).card ≤ t := by simpa using Finset.card_le_univ (Finset.univ.filter (fun i => a i ≤ k))
  have tlarge : k+1 ≤ t := by
    have zz : k+1 ≤ (k+1)^6 := by simpa using Nat.pow_le_pow_right (show 0 < k+1 by omega) (show 1 ≤ 6 by decide)
    omega
  have Tpos : 0 < T := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (lt_trans (by positivity : 0<(k+1)^6) many)
    have v : 1 ≤ k/(a i) := (Nat.le_div_iff_mul_le (by have := lo i; omega)).mpr (by simpa using (Finset.mem_filter.mp hi).2)
    exact v.trans (Finset.single_le_sum (f:=fun i => k/(a i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have mlower : k*M < T := by dsimp [M]; have := Nat.div_mul_le_self (T-1) k; rw [Nat.mul_comm] at this; omega
  have upper : T ≤ k*(t-1) := by
    have ht : T ≤ t*(k-1) := by
      dsimp only [T]
      calc _ ≤ ∑ _ : Fin t,(k-1) := Finset.sum_le_sum (fun i _ =>
                show k/(a i) ≤ k-1 by have := Nat.div_lt_self (by omega : 0<k) (lo i); omega)
           _ = _ := by simp
    have tt : t-1+1=t := by omega
    have kk : k-1+1=k := by omega
    nlinarith
  have size : M < t-1 := by
    by_contra! no
    have h := Nat.mul_le_mul_left k no
    omega
  let r := t-(M+1)
  have dist (x y : (i : Fin t) → Fin (a i)) :
      (Finset.univ.filter (fun i => x i=y i)).card+hammingDist x y=t := by
    simpa [hammingDist] using Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin t))) (fun i => x i=y i)
  have separate (n : ℕ) (Z : Fin n → (i : Fin t) → Fin (a i)) (hZ : ∀ u v,u≠v →
      k*(Finset.univ.filter (fun i => Z u i=Z v i)).card < T) :
      ∀ u v,u≠v → r < hammingDist (Z u) (Z v) := by
    intro u v ne
    have h := hZ u v ne
    have le : (Finset.univ.filter (fun i => Z u i=Z v i)).card ≤ M :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; omega)
    have dd := dist (Z u) (Z v); dsimp [r]; omega
  apply op1056_packing_larger_than_cover a (show k+0 < k+1 by omega) C D (separate _ _ sep) _ (separate _ _ sep') (wc r (by dsimp [r]; omega))
  intro x
  have total : T ≤ ∑ u : Fin (k+0),(Finset.univ.filter (fun i => C u i=x i)).card := by
    simp only [Finset.card_filter]; rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro i _
    simpa only [Finset.card_filter] using bal i (x i)
  obtain ⟨u,hu⟩ : ∃ u : Fin (k+0),M < (Finset.univ.filter (fun i => C u i=x i)).card := by
    by_contra! no
    have h := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin (k+0)))) (fun u _ => no u)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    exact (not_lt_of_ge (total.trans h)) mlower
  have h := dist (C u) x
  refine ⟨u,?_⟩; rw [hammingDist_comm]; dsimp [r]; omega
