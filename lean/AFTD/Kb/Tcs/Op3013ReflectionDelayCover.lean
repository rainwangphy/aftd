import AFTD.Prelude
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.Op3013ReflectionSchedule
import AFTD.Kb.Tcs.Op3013JumpPairCount
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.Op3013SingleWaitResidualCover
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# op_3013_reflection_delay_cover

Topic: automata   Node: 81bf34a14b37

Provenance: helper lemma. OP-3013. Extension of the progression construction for arXiv:2612.05989 Appendix D.1.2. Experiments 81813 and 81853.

For any transition f on the natural numbers, label t and return value ret, and d<n, there are at most 77 n times the cube of the binary digit count of n regular factors of index at most n+1 containing every word ending at or below n away from d. They jointly exclude words with a trigger. This means f advances by at least one, ret is at most d, the word has length n+e+1 with e+r=d+D and r≤d, and the first d steps are unit. At position p (starting at zero) the label is at most n and either greater than p+1 or at most p−e−1 in integer arithmetic. From state r the letters after position n+D reach d by unit steps. Either D=0 or the letter at n+D has return value r and label at least r, with label at most d unless r=0.
-/

namespace GateWidth

-- Each scheduled reflection needs at most two period tests per phase.
private def reflectPhases (D y b : ℕ) : Finset ℕ :=
  {y, (y+b) % D, (y+D-b) % D}

private def reflectTests (u : ℕ × ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (reflectPhases u.1 u.2.1 u.2.2).biUnion fun z =>
    {(u.1,u.1+z), (u.1,2*u.1+z)}

private lemma reflectTests_card (u : ℕ × ℕ × ℕ) : (reflectTests u).card ≤ 6 := by
  have hp : (reflectPhases u.1 u.2.1 u.2.2).card ≤ 3 := by
    unfold reflectPhases
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    exact le_of_eq (Finset.card_singleton _)
  unfold reflectTests
  refine (Finset.card_biUnion_le_card_mul _ _ 2 ?_).trans (Nat.mul_le_mul_right 2 hp)
  intro z _
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (le_of_eq (Finset.card_singleton _)))

private lemma reflect_lift (f : ℕ → ℕ) (D z : ℕ) (hz : z < 2*D)
    (hp : f (D+z%D) = f (2*D+z%D) ∧ f (2*D+z%D) = f (3*D+z%D)) :
    f (D+z) = f (D+z%D) ∧ f (2*D+z) = f (D+z%D) := by
  by_cases h : z < D
  · rw [Nat.mod_eq_of_lt h] at hp ⊢
    exact ⟨rfl,hp.1.symm⟩
  have hm : z%D = z-D := by
    rw [Nat.mod_eq_sub_mod (by omega : z ≥ D), Nat.mod_eq_of_lt (by omega : z-D < D)]
  rw [hm] at hp ⊢
  exact ⟨(congrArg f (show D+z = 2*D+(z-D) by omega)).trans hp.1.symm,
    (congrArg f (show 2*D+z = 3*D+(z-D) by omega)).trans (hp.1.trans hp.2).symm⟩

private lemma reflect_transfer (M D y b : ℕ) (f : ℕ → ℕ)
    (hd : 0 < D) (hM : 3*D ≤ M) (hy : y < D) (hb : 2*b ≤ D)
    (hplus : f (D+y) ≠ f (D+(y+b)%D)) (hminus : f (D+y) ≠ f (D+(y+D-b)%D))
    (h : ∀ i, (D,i) ∈ reflectTests (D,y,b) → D ≤ i → i ≤ M → f i = f (i+D)) :
    f (D+y+b) ≠ f (2*D+y) ∧ f (3*D+y-b) ≠ f (3*D+y) := by
  have period (z : ℕ) (hz : z ∈ reflectPhases D y b) (hlt : z < D) :
      f (D+z) = f (2*D+z) ∧ f (2*D+z) = f (3*D+z) := by
    have h₁ : (D,D+z) ∈ reflectTests (D,y,b) := by
      unfold reflectTests
      exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_insert_self _ _⟩
    have h₂ : (D,2*D+z) ∈ reflectTests (D,y,b) := by
      unfold reflectTests
      exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    exact ⟨(h _ h₁ (by omega) (by omega)).trans (congrArg f (by omega)),
      (h _ h₂ (by omega) (by omega)).trans (congrArg f (by omega))⟩
  have hc := period y (by simp [reflectPhases]) hy
  have hp := reflect_lift f D (y+b) (by omega)
    (period ((y+b)%D) (by simp [reflectPhases]) (Nat.mod_lt _ hd))
  have hm := reflect_lift f D (y+D-b) (by omega)
    (period ((y+D-b)%D) (by simp [reflectPhases]) (Nat.mod_lt _ hd))
  constructor
  · intro e
    apply hplus
    exact (hc.1.trans e.symm).trans ((congrArg f (show D+y+b = D+(y+b) by omega)).trans hp.1)
  · intro e
    apply hminus
    exact ((hc.1.trans hc.2).trans e.symm).trans
      ((congrArg f (show 3*D+y-b = 2*D+(y+D-b) by omega)).trans hm.2)

private lemma reflect_progression (M D : ℕ) (f : ℕ → ℕ)
    (h : ∀ k, (k+1)*D ≤ M → f (M-k*D) = f (M-k*D+D)) :
    f (D+M%D) = f (M+D) := by
  have go (k r : ℕ) (he : r+k*D = M) : f (D+r) = f (M+D) := by
    induction k generalizing r with
    | zero =>
      simp only [Nat.zero_mul, Nat.add_zero] at he
      exact congrArg f (by omega)
    | succ k ih =>
      have hk : (k+1)*D ≤ M := by
        rw [← he]
        exact Nat.le_add_left _ _
      rw [Nat.succ_mul] at he
      calc
        f (D+r) = f (M-k*D) := congrArg f (by omega)
        _ = f (M-k*D+D) := h k hk
        _ = f (D+(M-k*D)) := congrArg f (Nat.add_comm _ _)
        _ = f (M+D) := ih (M-k*D) (by omega)
  exact go (M/D) (M%D) (Nat.mod_add_div' _ _)

lemma reflection_indices (M : ℕ) :
    ∃ A : Finset (ℕ × ℕ), ∃ B : Finset (ℕ × ℕ × ℕ),
      A.card ≤ 10*(M+1)*(Nat.log 2 (M+1)+1) ∧
      B.card ≤ (M+1)*(Nat.log 2 (M+1)+1) ∧
      ∀ D : ℕ, 0 < D → 3*D ≤ M → ∀ f : ℕ → ℕ, f (M+D) ≠ f D →
        (∃ i, (D,i) ∈ A ∧ D ≤ i ∧ i ≤ M ∧ f i ≠ f (i+D)) ∨
        (∃ y b, (D,y,b) ∈ B ∧ y < D ∧ 0 < b ∧ 2*b ≤ D ∧
          f (D+y+b) ≠ f (2*D+y) ∧ f (3*D+y-b) ≠ f (3*D+y)) := by
  classical
  have schedule (D : ℕ) : ∃ E : Finset (ℕ × ℕ), E.card ≤ Nat.log 2 D + 1 ∧
      (0 < D → ∀ g : ℕ → ℕ, g (M%D) ≠ g 0 →
        ∃ u ∈ E, u.1 < D ∧ 0 < u.2 ∧ 2*u.2 ≤ D ∧
          g u.1 ≠ g ((u.1+u.2)%D) ∧ g u.1 ≠ g ((u.1+D-u.2)%D)) := by
    by_cases hd : 0 < D
    · obtain ⟨E,hE,hg⟩ := op_3013_reflection_schedule D (M%D) hd (Nat.mod_lt _ hd)
      exact ⟨E,hE,fun _ => hg⟩
    exact ⟨∅,by simp,fun h => (hd h).elim⟩
  choose E cap find using schedule
  let L := Nat.log 2 (M+1)+1
  let C := fun D : ℕ => (E D).image (fun u => (D,u))
  let B := (Finset.range (M+1)).biUnion C
  have bound : B.card ≤ (M+1)*L := by
    have hC (D : ℕ) (hD : D ∈ Finset.range (M+1)) : (C D).card ≤ L := by
      have hlog := Nat.log_mono_right (b := 2) (Finset.mem_range.mp hD).le
      exact Finset.card_image_le.trans ((cap D).trans (Nat.succ_le_succ hlog))
    simpa only [Finset.card_range] using Finset.card_biUnion_le_card_mul
      (Finset.range (M+1)) C L hC
  obtain ⟨P,hP,inP⟩ := op_3013_jump_pair_count (M+1) (M/3+1)
  let X := P.image fun z => (z.1,M-z.2*z.1)
  let A := X ∪ B.biUnion reflectTests
  refine ⟨A,B,?_,bound,?_⟩
  · have hx : X.card ≤ 2*(M+1)*L := Finset.card_image_le.trans hP
    have ht : (B.biUnion reflectTests).card ≤ (M+1)*L*6 :=
      (Finset.card_biUnion_le_card_mul B reflectTests 6
        (fun u _ => reflectTests_card u)).trans (Nat.mul_le_mul_right _ bound)
    calc
      A.card ≤ 2*(M+1)*L + (M+1)*L*6 :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add hx ht)
      _ = 8*(M+1)*L := by ring
      _ ≤ 10*(M+1)*L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 8 ≤ 10))
  intro D hd hM f diff
  refine or_iff_not_imp_left.mpr fun miss => ?_
  have same (i : ℕ) (hi : (D,i) ∈ A) (lo : D ≤ i) (up : i ≤ M) : f i = f (i+D) := by
    by_contra ne
    exact miss ⟨i,hi,lo,up,ne⟩
  have prog : f (D+M%D) = f (M+D) := by
    apply reflect_progression
    intro k hk
    have hin : (D,M-k*D) ∈ X := Finset.mem_image.mpr
      ⟨(D,k),inP D k hd (by omega) (by omega),rfl⟩
    rw [Nat.succ_mul] at hk
    exact same _ (Finset.mem_union_left _ hin) (by omega) (by omega)
  have diff' : f (D+M%D) ≠ f (D+0) := by
    rw [prog, Nat.add_zero]
    exact diff
  obtain ⟨u,hu,hs⟩ := find D hd (fun x => f (D+x)) diff'
  obtain ⟨y,b⟩ := u
  change y < D ∧ 0 < b ∧ 2*b ≤ D ∧ f (D+y) ≠ f (D+(y+b)%D) ∧
    f (D+y) ≠ f (D+(y+D-b)%D) at hs
  obtain ⟨hy,hb,hb',hp,hm⟩ := hs
  have hin : (D,y,b) ∈ B := Finset.mem_biUnion.mpr
    ⟨D,Finset.mem_range.mpr (by omega),Finset.mem_image.mpr ⟨(y,b),hu,rfl⟩⟩
  refine ⟨y,b,hin,hy,hb,hb',reflect_transfer M D y b f hd hM hy hb' hp hm ?_⟩
  intro i hi
  exact same i (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(D,y,b),hin,hi⟩))

end GateWidth

namespace GateWidth

def twoGate {α : Type} (f : ℕ → α → ℕ) (t ret : α → ℕ) (n d R z δ b : ℕ)
    (c : Bool) (z' δ' b' : ℕ) (c' : Bool) (q : ℕ) (a : α) : ℕ :=
  if q < d then min (d+1) (f q a)
  else if q = d+1 ∧ ¬ (R ≤ t a ∧ t a ≤ d+2) then q
  else if q = z ∧ (t a).testBit b = c then q+1-δ
  else if q = z' ∧ (t a).testBit b' = c' then q+1-δ'
  else if q < n then q+1 else ret a

def twoLanguage {α : Type} (f : ℕ → α → ℕ) (t ret : α → ℕ) (n d R z δ b : ℕ)
    (c : Bool) (z' δ' b' : ℕ) (c' : Bool) : Language α :=
  {w : List α | w.foldl (twoGate f t ret n d R z δ b c z' δ' b' c') 0 ≠ d}

lemma two_safe {α : Type} (f : ℕ → α → ℕ) (t ret : α → ℕ)
    (n d R z δ b : ℕ) (c : Bool) (z' δ' b' : ℕ) (c' : Bool) (hz : d+δ < z)
    (hd : d < n) (hz' : d+δ' < z') (hf : ∀ q a, q+1 ≤ f q a)
    (w : List α) (hw : w.foldl f 0 ≤ n) (hw' : w.foldl f 0 ≠ d) :
    w.foldl (twoGate f t ret n d R z δ b c z' δ' b' c') 0 ≠ d := by
  have hgrow : ∀ (u : List α) (r : ℕ), r ≤ u.foldl f r := by
    intro u
    induction u with
    | nil => intro r; exact le_rfl
    | cons a u ih =>
      intro r
      rw [List.foldl_cons]
      exact le_trans (le_trans (Nat.le_succ r) (hf r a)) (ih (f r a))
  have hsafe : ∀ (u : List α) (q r : ℕ),
      ((q = r ∧ q ≤ d) ∨ (d < q ∧ q ≤ r)) →
      u.foldl f r ≤ n → u.foldl f r ≠ d →
      u.foldl (twoGate f t ret n d R z δ b c z' δ' b' c') q ≠ d := by
    intro u
    induction u with
    | nil =>
      intro q r hqr _ hr
      simp only [List.foldl_nil] at hr ⊢
      omega
    | cons a u ih =>
      intro q r hqr hn hr
      rw [List.foldl_cons] at hn hr ⊢
      refine ih _ _ ?_ hn hr
      have hstep := hf r a
      have hbound := (hgrow u (f r a)).trans hn
      have hqn : q < n := by omega
      by_cases hqd : q < d
      · have he : q = r := by omega
        rw [twoGate, if_pos hqd, he]
        omega
      · rw [twoGate, if_neg hqd]
        split_ifs <;> omega
  exact hsafe w 0 0 (Or.inl ⟨rfl, Nat.zero_le _⟩) hw hw'

end GateWidth
namespace GateWidth
variable {α : Type}

lemma two_admissible (f : ℕ → α → ℕ) (t ret : α → ℕ) (n d R z δ b : ℕ)
    (c : Bool) (z' δ' b' : ℕ) (c' : Bool) (hd : d < n) (hz' : d+δ' < z') (hz : d+δ < z)
    (hδ : 0 < δ) (hδ' : 0 < δ') (hr : ∀ a, ret a ≤ d) (hf : ∀ q a, q+1 ≤ f q a) :
    admissible f n d (twoLanguage f t ret n d R z δ b c z' δ' b' c') := by
  have hs := small (twoGate f t ret n d R z δ b c z' δ' b' c') {q | q ≠ d} n (by
    intro q a h
    have := hr a
    unfold twoGate
    split_ifs <;> omega)
  exact ⟨hs.1,hs.2,two_safe f t ret n d R z δ b c z' δ' b' c' hz hd hz' hf⟩

lemma return_finishes (f g : ℕ → α → ℕ) (w : List α) (P d y : ℕ)
    (hg : ∀ q a, q < d → g q a = min (d+1) (f q a))
    (hlen : P+1+d = w.length+y) (hy : y ≤ d)
    (tail : ∀ (i : ℕ) (hi : i < w.length), P < i →
      f (d+i-w.length) w[i] = d+i-w.length+1)
    (reset : (w.take (P+1)).foldl g 0 = y) :
    w.foldl g 0 = d := by
  have post : (w.take w.length).foldl g 0 = d+w.length-w.length := by
    apply segment w g (fun i => d+i-w.length) (P+1) w.length (by omega) (by omega) le_rfl
    intro i hi hi' _
    rw [hg _ _ (by omega),tail i hi' (by omega)]
    omega
  simpa using post

lemma distinguishing_bit (n x y : ℕ) (hx : x ≤ n) (hy : y ≤ n) (h : x ≠ y) :
    ∃ b ≤ Nat.log 2 n, ∃ c : Bool, x.testBit b = c ∧ y.testBit b ≠ c := by
  by_contra bad
  apply h
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b ≤ Nat.log 2 n
  · by_contra ne
    exact bad ⟨b,hb,_,rfl,Ne.symm ne⟩
  · have hp : n < 2^b := (Nat.log_lt_iff_lt_pow (x := b) (by decide : 1 < 2)
        (by omega : n ≠ 0)).mp (by omega)
    exact (Nat.testBit_eq_false_of_lt (hx.trans_lt hp)).trans
        (Nat.testBit_eq_false_of_lt (hy.trans_lt hp)).symm

end GateWidth

namespace GateWidth

lemma two_run {α : Type} (f : ℕ → α → ℕ) (t ret : α → ℕ) (n d R z δ b p : ℕ)
    (c : Bool) (z' δ' b' : ℕ) (c' : Bool) (w : List α) (hd : d < n) (hp : d+1 ≤ p)
    (hz : d+1+δ ≤ z) (hz' : z+δ' ≤ z') (hzn : z' ≤ n) (hδ : 0 < δ) (hδ' : 0 < δ')
    (hw : p + (n-(d+1)) + δ + δ' < w.length) (hpw : p < w.length)
    (pre : ∀ (i : ℕ) (hi : i < w.length), i < d → f i w[i] = i+1)
    (wait : ∀ (i : ℕ) (hi : i < w.length), d+1 ≤ i → i < p →
      ¬ (R ≤ t w[i] ∧ t w[i] ≤ d+2))
    (fire : R ≤ t w[p] ∧ t w[p] ≤ d+2)
    (h1 : ∀ hi : p + (z-(d+1)) < w.length, (t w[p + (z-(d+1))]).testBit b = c)
    (h2 : ∀ hi : p + (z-(d+1)) + δ < w.length,
      (t w[p + (z-(d+1)) + δ]).testBit b ≠ c)
    (h3 : ∀ hi : p + (z'-(d+1)) + δ < w.length,
      (t w[p + (z'-(d+1)) + δ]).testBit b' = c')
    (h4 : ∀ hi : p + (z'-(d+1)) + δ + δ' < w.length,
      (t w[p + (z'-(d+1)) + δ + δ']).testBit b' ≠ c') :
    (w.take (p + (n-(d+1)) + δ + δ' + 1)).foldl
        (twoGate f t ret n d R z δ b c z' δ' b' c') 0 =
      ret w[p + (n-(d+1)) + δ + δ'] := by
  let g := twoGate f t ret n d R z δ b c z' δ' b' c'
  let u := p + (z-(d+1))
  let u' := p + (z'-(d+1)) + δ
  let v := p + (n-(d+1)) + δ + δ'
  have hu : u + (d+1) = p + z := by dsimp [u]; omega
  have hu' : u' + (d+1) = p + z' + δ := by dsimp [u']; omega
  have hv : v + (d+1) = p + n + δ + δ' := by dsimp [v]; omega
  have hvw : v < w.length := hw
  have huw : u < w.length := by omega
  have huw' : u' < w.length := by omega
  have start : (w.take (d+1)).foldl g 0 = d+1 := by
    apply segment w g (fun i => i) 0 (d+1) rfl (by omega) (by omega)
    intro i _ hi hi'
    dsimp only [g, twoGate]
    by_cases h : i < d
    · rw [if_pos h, pre i hi' h]
      omega
    · rw [if_neg h, if_neg (by rintro ⟨heq, _⟩; omega),
        if_neg (by rintro ⟨heq, _⟩; omega), if_neg (by rintro ⟨heq, _⟩; omega),
        if_pos (by omega)]
  have hold : (w.take p).foldl g 0 = d+1 := by
    apply segment w g (fun _ => d+1) (d+1) p start hp hpw.le
    intro i hi hip hi'
    dsimp only [g, twoGate]
    rw [if_neg (by omega), if_pos ⟨rfl, wait i hi' hi hip⟩]
  have first : (w.take u).foldl g 0 = z := by
    have h := segment w g (fun i => d+1+(i-p)) p u (by omega) (by omega) huw.le
    refine (h ?_).trans (by omega)
    intro i hi hiu hi'
    dsimp only [g, twoGate]
    rw [if_neg (by omega), if_neg ?_, if_neg (by rintro ⟨heq, _⟩; omega),
      if_neg (by rintro ⟨heq, _⟩; omega), if_pos (by omega)]
    · omega
    · rintro ⟨he, hn⟩
      have eq : i = p := by omega
      subst i
      exact hn fire
  have turn : (w.take (u+1)).foldl g 0 = z+1-δ := by
    rw [List.take_succ_eq_append_getElem huw, List.foldl_append, first]
    simp only [List.foldl_cons, List.foldl_nil, g, twoGate]
    rw [if_neg (by omega), if_neg (by rintro ⟨heq, _⟩; omega),
      if_pos ⟨True.intro, h1 huw⟩]
  have miss (i : ℕ) (hi : i < w.length) (q : ℕ) (he : q+p+δ = i+(d+1)) :
      ¬ (q = z ∧ (t w[i]).testBit b = c) := by
    rintro ⟨hq, hc⟩
    have eq : i = p + (z-(d+1)) + δ := by omega
    subst i
    exact h2 hi hc
  have second : (w.take u').foldl g 0 = z' := by
    have h := segment w g (fun i => d+1+(i-p-δ)) (u+1) u' (by omega)
      (by omega) huw'.le
    refine (h ?_).trans (by omega)
    intro i hi hiu hi'
    dsimp only [g, twoGate]
    rw [if_neg (by omega), if_neg (by rintro ⟨heq, _⟩; omega),
      if_neg (miss i hi' (d+1+(i-p-δ)) (by omega)),
      if_neg (by rintro ⟨heq, _⟩; omega), if_pos (by omega)]
    omega
  have turn' : (w.take (u'+1)).foldl g 0 = z'+1-δ' := by
    rw [List.take_succ_eq_append_getElem huw', List.foldl_append, second]
    simp only [List.foldl_cons, List.foldl_nil, g, twoGate]
    rw [if_neg (by omega), if_neg (by rintro ⟨heq, _⟩; omega),
      if_neg (by rintro ⟨heq, _⟩; omega), if_pos ⟨True.intro, h3 huw'⟩]
  have miss' (i : ℕ) (hi : i < w.length) (q : ℕ) (he : q+p+δ+δ' = i+(d+1)) :
      ¬ (q = z' ∧ (t w[i]).testBit b' = c') := by
    rintro ⟨hq, hc⟩
    have eq : i = p + (z'-(d+1)) + δ + δ' := by omega
    subst i
    exact h4 hi hc
  have count : (w.take v).foldl g 0 = n := by
    have h := segment w g (fun i => d+1+(i-p-δ-δ')) (u'+1) v (by omega)
      (by omega) hvw.le
    refine (h ?_).trans (by omega)
    intro i hi hiv hi'
    dsimp only [g, twoGate]
    rw [if_neg (by omega), if_neg (by rintro ⟨heq, _⟩; omega),
      if_neg (by rintro ⟨heq, _⟩; omega),
      if_neg (miss' i hi' (d+1+(i-p-δ-δ')) (by omega)), if_pos (by omega)]
    omega
  change (w.take (v+1)).foldl g 0 = ret w[v]
  rw [List.take_succ_eq_append_getElem hvw, List.foldl_append, count]
  simp only [List.foldl_cons, List.foldl_nil, g, twoGate]
  rw [if_neg (by omega), if_neg (by rintro ⟨heq, _⟩; omega),
    if_neg (by rintro ⟨heq, _⟩; omega), if_neg (miss' v hvw n (by omega)),
    if_neg (by omega)]

end GateWidth

namespace GateWidth
variable {α : Type}

def rebound (f : ℕ → α → ℕ) (t ret : α → ℕ) (n d R δ y b l : ℕ) (c : Bool)
    (l' : ℕ) (c' : Bool) :=
  twoLanguage f t ret n d R (d+1+(δ+y+b)) (δ-b) l c (d+1+(2*δ+y)) b l' c'

def available (f : ℕ → α → ℕ) (t ret : α → ℕ) (n d R : ℕ)
    (A : Finset (ℕ × ℕ)) (B : Finset (ℕ × ℕ × ℕ)) (S : Finset (Language α)) : Prop :=
  (∀ j, d < j → j ≤ n → jumpLanguage f t ret n d R j (n+1) 0 0 false ∈ S) ∧
  (∀ δ i l c, (δ,i) ∈ A → l ≤ Nat.log 2 n →
    jumpLanguage f t ret n d R (d+1) (d+1+i) δ l c ∈ S) ∧
  (∀ δ y b l c l' c', (δ,y,b) ∈ B → l ≤ Nat.log 2 n → l' ≤ Nat.log 2 n →
    rebound f t ret n d R δ y b l c l' c' ∈ S)

lemma available_ex (f : ℕ → α → ℕ) (t ret : α → ℕ) (n d R : ℕ) (hd : d < n)
    (A : Finset (ℕ × ℕ)) (B : Finset (ℕ × ℕ × ℕ))
    (hA : A.card ≤ 10*(n-d)*(Nat.log 2 n+1)) (hB : B.card ≤ (n-d)*(Nat.log 2 n+1)) :
    ∃ S : Finset (Language α), S.card ≤ 25*(n-d)*(Nat.log 2 n+1)^3 ∧
      available f t ret n d R A B S := by
  classical
  let L := Nat.log 2 n+1
  let I := Finset.range L ×ˢ (Finset.univ : Finset Bool)
  let C := (Finset.Ioc d n).image fun j => jumpLanguage f t ret n d R j (n+1) 0 0 false
  let U := (A ×ˢ I).image fun x =>
    jumpLanguage f t ret n d R (d+1) (d+1+x.1.2) x.1.1 x.2.1 x.2.2
  let V := (B ×ˢ (I ×ˢ I)).image fun x =>
    rebound f t ret n d R x.1.1 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2
  refine ⟨C ∪ U ∪ V,?_,?_,?_,?_⟩
  · have ci : I.card = L*2 := by simp [I]
    have cu : U.card ≤ 10*(n-d)*L*(L*2) := Finset.card_image_le.trans (by
      rw [Finset.card_product,ci]
      exact Nat.mul_le_mul_right _ hA)
    have cv : V.card ≤ (n-d)*L*(L*2*(L*2)) := Finset.card_image_le.trans (by
      rw [Finset.card_product,Finset.card_product,ci]
      exact Nat.mul_le_mul_right _ hB)
    have cc : C.card ≤ n-d := Finset.card_image_le.trans (by rw [Nat.card_Ioc])
    have le1 : 1 ≤ L := Nat.succ_pos _
    have up : 1 ≤ L^3 := by simpa using Nat.pow_le_pow_right le1 (by decide : 0 ≤ 3)
    have uq := Nat.mul_le_mul_left (n-d) up
    have ur := Nat.mul_le_mul_left (n-d) (Nat.pow_le_pow_right le1 (by decide : 2 ≤ 3))
    refine (Finset.card_union_le _ _).trans ((Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add cc cu)) cv).trans ?_)
    change _ ≤ 25*(n-d)*L^3
    nlinarith
  · intro j hj hj'
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨j,Finset.mem_Ioc.mpr ⟨hj,hj'⟩,rfl⟩))
  · intro δ i l c hi hl
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨((δ,i),l,c),Finset.mem_product.mpr ⟨hi,Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hl),Finset.mem_univ _⟩⟩,rfl⟩))
  · intro δ y b l c l' c' h hl hl'
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨((δ,y,b),(l,c),l',c'),Finset.mem_product.mpr ⟨h,Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hl),Finset.mem_univ _⟩,
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hl'),Finset.mem_univ _⟩⟩⟩,
        rfl⟩)

lemma fixed_ex (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) :
    ∃ F : Finset (Language α), F.card ≤ 2*(d+1) ∧
      ∀ r, r ≤ d → fixedFactor f t n d r (n+1) ∈ F ∧ fixedFactor f t n d r (d+1) ∈ F := by
  classical
  let S := Finset.range (d+1)
  refine ⟨(S.image fun r => fixedFactor f t n d r (n+1)) ∪
    (S.image fun r => fixedFactor f t n d r (d+1)),?_,?_⟩
  · exact (Finset.card_union_le _ _).trans
      ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans (by simp [S,two_mul]))
  · intro r hr
    have h : r ∈ S := Finset.mem_range.mpr (by omega)
    exact ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r,h,rfl⟩),
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r,h,rfl⟩)⟩

end GateWidth

namespace GateWidth
variable {α : Type}

def reports (M : ℕ) (A : Finset (ℕ × ℕ)) (B : Finset (ℕ × ℕ × ℕ)) : Prop :=
  ∀ D : ℕ, 0 < D → 3*D ≤ M → ∀ f : ℕ → ℕ, f (M+D) ≠ f D →
    (∃ i, (D,i) ∈ A ∧ D ≤ i ∧ i ≤ M ∧ f i ≠ f (i+D)) ∨
    (∃ y b, (D,y,b) ∈ B ∧ y < D ∧ 0 < b ∧ 2*b ≤ D ∧
      f (D+y+b) ≠ f (2*D+y) ∧ f (3*D+y-b) ≠ f (3*D+y))

structure Trigger (f : ℕ → α → ℕ) (t ret : α → ℕ) (w : List α)
    (n d e r D : ℕ) : Prop where
  hd : d < n
  hf : ∀ q a, q+1 ≤ f q a
  hret : ∀ a, ret a ≤ d
  len : w.length = n+e+1
  hr : r ≤ d
  eqn : e+r = d+D
  pre : ∀ (i : ℕ) (hi : i < w.length), i < d → f i w[i] = i+1
  letters : ∀ (p : ℕ) (hp : p < w.length),
    t w[p] ≤ n ∧ (p+1 < t w[p] ∨ t w[p]+e+1 ≤ p)
  tail : ∀ (i : ℕ) (hi : i < w.length), n+D < i →
    f (d+i-w.length) w[i] = d+i-w.length+1
  last : D = 0 ∨ ∃ hw : n+D < w.length, r ≤ t w[n+D] ∧ ret w[n+D] = r ∧ (t w[n+D] ≤ d ∨ r = 0)

lemma catch_jumps {f : ℕ → α → ℕ} {t ret : α → ℕ} {n d e r D : ℕ} {w : List α}
    (h : Trigger f t ret w n d e r D)
    (S : Finset (Language α)) (A : Finset (ℕ × ℕ)) (B : Finset (ℕ × ℕ × ℕ))
    (rep : reports (n-(d+1)) A B) (R p δ : ℕ) (G : available f t ret n d R A B S)
    (hδ : 0 < δ) (hδ' : 3*δ ≤ n-(d+1)) (hpd : d < p) (hw : n+D < w.length)
    (hpw : p < w.length) (eq : d+1+D = p+δ) (hret : ret w[n+D] = r)
    (hold : ∀ (i : ℕ) (hi : i < w.length), d+1 ≤ i → i < p →
      ¬ (R ≤ t w[i] ∧ t w[i] ≤ d+2))
    (fire : R ≤ t w[p] ∧ t w[p] ≤ d+2)
    (hpδ : p+δ < w.length) (ne : t w[n+D] ≠ t w[p+δ]) :
    caught f n d w S := by
  have hd := h.hd
  have hl := h.len
  have he := h.eqn
  have hr := h.hr
  let s := fun i => if hh : p+i < w.length then t w[p+i] else 0
  have sval (i : ℕ) (hi : p+i < w.length) : s i = t w[p+i] := dif_pos hi
  have sb (i : ℕ) : s i ≤ n := by
    by_cases hi : p+i < w.length
    · exact (sval _ hi).trans_le (h.letters _ hi).1
    · simp [s,hi]
  have diff : s (n-(d+1)+δ) ≠ s δ := by
    rw [sval _ (by omega),sval _ hpδ]
    simpa only [show p+(n-(d+1)+δ) = n+D by omega] using ne
  rcases rep δ hδ hδ' s diff with ⟨i,hi,hlo,hup,hne⟩ | ⟨y,b,hb,hy,hbp,hbd,ha,hb'⟩
  · obtain ⟨l,hl',c,a1,a2⟩ := distinguishing_bit n _ _ (sb _) (sb _) hne
    let z := d+1+i
    have hz : d+1+δ ≤ z := by unfold z; omega
    have hzn : z ≤ n := by unfold z; omega
    have ez : z-(d+1) = i := by unfold z; omega
    refine ⟨_,G.2.1 _ _ _ c hi hl',
      jump_admissible f t ret n d R (d+1) z δ l c hd (by omega) (by omega)
        (Or.inl hδ) h.hret h.hf,?_⟩
    intro accept
    apply accept
    apply return_finishes f (jumpGate f t ret n d R (d+1) z δ l c) w (n+D) d r
      (by intros; rw [jumpGate,if_pos (by assumption)]) (by omega) hr h.tail
    rw [sval _ (by omega)] at a1 a2
    have run := jump_run f t ret n d R z δ l p c w hd hpd hz hzn hδ (by omega) hpw
      h.pre hold fire (by intro hi; simpa only [ez] using a1)
      (by intro hi; simpa only [ez,Nat.add_assoc] using a2)
    simp only [show p+(n-(d+1))+δ=n+D by omega] at run
    exact run.trans hret
  · obtain ⟨l,hl',c,a1,a2⟩ := distinguishing_bit n _ _ (sb _) (sb _) ha
    obtain ⟨l',hl'',c',a3,a4⟩ := distinguishing_bit n _ _ (sb _) (sb _) hb'
    let z := d+1+(δ+y+b)
    let z' := d+1+(2*δ+y)
    have hz : d+1+(δ-b) ≤ z := by unfold z; omega
    have hz' : z+b ≤ z' := by unfold z z'; omega
    have hzn : z' ≤ n := by unfold z'; omega
    have ez1 : p+(z-(d+1)) = p+(δ+y+b) := by unfold z; omega
    have ez2 : p+(z-(d+1))+(δ-b) = p+(2*δ+y) := by unfold z; omega
    have ez3 : p+(z'-(d+1))+(δ-b) = p+(3*δ+y-b) := by unfold z'; omega
    have ez4 : p+(z'-(d+1))+(δ-b)+b = p+(3*δ+y) := by unfold z'; omega
    refine ⟨_,G.2.2 _ _ _ _ c _ c' hb hl' hl'',
      two_admissible f t ret n d R z (δ-b) l c z' b l' c' hd (by omega) (by omega)
        (by omega) hbp h.hret h.hf,?_⟩
    intro accept
    apply accept
    apply return_finishes f (twoGate f t ret n d R z (δ-b) l c z' b l' c') w (n+D) d r
      (by intros; rw [twoGate,if_pos (by assumption)]) (by omega) hr h.tail
    rw [sval _ (by omega)] at a1 a2 a3 a4
    have run := two_run f t ret n d R z (δ-b) l p c z' b l' c' w hd hpd hz hz' hzn
      (by omega) hbp (by omega) hpw h.pre hold fire
      (by intro hi; simpa only [ez1] using a1) (by intro hi; simpa only [ez2] using a2)
      (by intro hi; simpa only [ez3] using a3) (by intro hi; simpa only [ez4] using a4)
    simp only [show p+(n-(d+1))+(δ-b)+b=n+D by omega] at run
    exact run.trans hret

lemma catch_trigger {f : ℕ → α → ℕ} {t ret : α → ℕ} {n d e r D : ℕ} {w : List α}
    (h : Trigger f t ret w n d e r D)
    (S : Finset (Language α)) (A : Finset (ℕ × ℕ)) (B : Finset (ℕ × ℕ × ℕ))
    (rep : reports (n-(d+1)) A B) (R : ℕ) (G : available f t ret n d R A B S)
    (H : fixedFactor f t n d r (n+1) ∈ S ∧ fixedFactor f t n d r (d+1) ∈ S)
    (hR : R ≤ r) (hR' : r ≤ R+(n-(d+1))/3) : caught f n d w S := by
  have hd := h.hd
  have hl := h.len
  have he := h.eqn
  have hr := h.hr
  have direct (j p : ℕ) (hj : d < j) (hjn : j ≤ n+1)
      (hp : p = min j n + D) (hin : fixedFactor f t n d r j ∈ S)
      (wait : ∀ (i : ℕ) (hi : i < w.length), min j n ≤ i → i < p →
        min j n = j ∧ ¬ (r ≤ t w[i] ∧ t w[i] ≤ j+1))
      (fire : ∀ (hi : p < w.length), min j n = j → r ≤ t w[p] ∧ t w[p] ≤ j+1) :
      caught f n d w S := by
    refine ⟨_,hin,jump_admissible f t (fun _ => r) n d r j (n+1) 0 0 false hd hj
      (by omega) (by omega) (fun _ => hr) h.hf,?_⟩
    intro accept
    apply accept
    exact return_finishes f (jumpGate f t (fun _ => r) n d r j (n+1) 0 0 false) w (n+D) d r
      (by intros; rw [jumpGate,if_pos (by assumption)]) (by omega) hr h.tail
      (ordinary_run f t (fun _ => r) n d r j p D w hd hj hjn hp (by omega) h.pre wait fire)
  rcases h.last with h0|⟨hw,hT,ht,top⟩
  · exact direct (n+1) n (by omega) le_rfl (by omega) H.1 (by intros; omega) (by intros; omega)
  obtain ⟨p,hpw,hpd,hpq,hp,lo,hmin⟩ :=
    first_low w t n d e R (n+D) h.letters hw (by omega)
      ⟨hR.trans hT,by have := (h.letters _ hw).1; omega⟩
  by_cases late : d+1+D ≤ p
  · let j := p-D
    have hj : d < j := by unfold j; omega
    have hjn : j ≤ n := by unfold j; omega
    have hpj : p=j+D := by unfold j; omega
    refine ⟨_,G.1 j hj hjn,jump_admissible f t ret n d R j (n+1) 0 0 false hd hj
      (by omega) (by omega) h.hret h.hf,?_⟩
    intro accept
    apply accept
    apply return_finishes f (jumpGate f t ret n d R j (n+1) 0 0 false) w (n+D) d r
      (by intros; rw [jumpGate,if_pos (by assumption)]) (by omega) hr h.tail
    refine Eq.trans (ordinary_run f t ret n d R j p D w hd hj
      (by omega) (by omega) hw h.pre ?_ ?_) ht
    · intro i hi hji hip
      refine ⟨by omega,?_⟩
      rintro ⟨h1,h2⟩
      exact hmin i hi (by omega) hip ⟨h1,by omega⟩
    · intro _ _
      exact ⟨hp,by omega⟩
  let δ := d+1+D-p
  have hδ : 0 < δ := by unfold δ; omega
  have hδ' : 3*δ ≤ n-(d+1) := by unfold δ; omega
  have eq : d+1+D=p+δ := by unfold δ; omega
  have hpδ : p+δ < w.length := by omega
  by_cases same : t w[n+D] = t w[p+δ]
  · have hs := (h.letters _ hpδ).2
    have hc := (h.letters _ hw).1
    refine direct (d+1) (p+δ) (by omega) (by omega) (by omega) H.2 ?_ ?_
    · intro i hi hji hip
      have := (h.letters _ hi).2
      omega
    · intro _ _
      omega
  exact catch_jumps h S A B rep R p δ G hδ hδ' hpd hw hpw eq ht
    (by
      intro i hi di ip ha
      exact hmin i hi di ip ⟨ha.1,by have := ha.2; omega⟩)
    ⟨hp,by omega⟩ hpδ same

end GateWidth

theorem op_3013_reflection_delay_cover {α : Type}
    (f : ℕ → α → ℕ) (t ret : α → ℕ) (n d : ℕ) (hd : d < n) :
    ∃ S : Finset (Language α), S.card ≤ 77*n*(Nat.log 2 n+1)^3 ∧
      (∀ K ∈ S, K.IsRegular ∧ myhill_nerode_index K ≤ n+1 ∧
        ∀ w : List α, w.foldl f 0 ≤ n → w.foldl f 0 ≠ d → w ∈ K) ∧
      ∀ w : List α, ∀ e r D : ℕ, GateWidth.Trigger f t ret w n d e r D →
        ∃ K ∈ S, w ∉ K := by
  classical
  let M := n-(d+1)
  let H := M/3+1
  have HH : 1 ≤ H := Nat.succ_pos _
  have mm : M+1 = n-d := by unfold M; omega
  obtain ⟨A,B,ca,cb,rep⟩ := GateWidth.reflection_indices M
  have le : Nat.log 2 (M+1)+1 ≤ Nat.log 2 n+1 :=
    Nat.succ_le_succ (Nat.log_mono_right (by omega))
  have hA : A.card ≤ 10*(n-d)*(Nat.log 2 n+1) :=
    ca.trans (Nat.mul_le_mul (by rw [mm]) le)
  have hB : B.card ≤ (n-d)*(Nat.log 2 n+1) :=
    cb.trans (Nat.mul_le_mul (le_of_eq mm) le)
  choose U cu su using fun i : ℕ => GateWidth.available_ex f t ret n d (i*H) hd A B hA hB
  obtain ⟨F,cf,sf⟩ := GateWidth.fixed_ex f t n d
  let I := Finset.range (d/H+1)
  let S := F ∪ I.biUnion U
  refine ⟨S.filter (GateWidth.admissible f n d),?_,?_,?_⟩
  · have hi : I.card * (n-d) ≤ 3*n := by
      have h : n-d ≤ 3*H := by unfold H; omega
      rw [show I.card = d/H+1 from Finset.card_range _,Nat.succ_mul]
      have h1 := Nat.mul_le_mul_left (d/H) h
      rw [Nat.mul_left_comm] at h1
      have h2 := Nat.div_mul_le_self d H
      omega
    have hc := Finset.card_biUnion_le_card_mul I U _ (fun i _ => cu i)
    have hp : 1 ≤ (Nat.log 2 n+1)^3 := by
      simpa only [pow_zero] using Nat.pow_le_pow_right (Nat.succ_pos (Nat.log 2 n))
        (by decide : 0 ≤ 3)
    refine (Finset.card_filter_le _ _).trans ((Finset.card_union_le _ _).trans
      ((Nat.add_le_add cf hc).trans ?_))
    calc
      _ = 2*(d+1)+25*(I.card*(n-d))*(Nat.log 2 n+1)^3 := by ring
      _ ≤ 2*n*(Nat.log 2 n+1)^3 + 25*(3*n)*(Nat.log 2 n+1)^3 :=
        Nat.add_le_add (by simpa using Nat.mul_le_mul (Nat.mul_le_mul_left 2 hd) hp)
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hi))
      _ = _ := by ring
  · exact fun K hk => (Finset.mem_filter.mp hk).2
  · intro w e r D h
    have hi : r/H ∈ I := Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h.hr))
    have sub : U (r/H) ⊆ S := fun _ hk => Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨_,hi,hk⟩)
    have hs : GateWidth.available f t ret n d (r/H*H) A B S := by
      obtain ⟨hs,ha,hb⟩ := su (r/H)
      exact ⟨fun j hj hj' => sub (hs j hj hj'),
        fun δ i l c hin hl => sub (ha δ i l c hin hl),
        fun δ y b l c l' c' hin hl hl' => sub (hb δ y b l c l' c' hin hl hl')⟩
    have hrR : r ≤ r/H*H+(n-(d+1))/3 := by
      have := Nat.mod_add_div' r H
      have := Nat.mod_lt r HH
      change r ≤ r/H*H+M/3
      have : H=M/3+1 := rfl
      omega
    have mem := sf r h.hr
    obtain ⟨K,hk,ha,hout⟩ := GateWidth.catch_trigger h S A B rep (r/H*H) hs
      ⟨Finset.mem_union_left _ mem.1,Finset.mem_union_left _ mem.2⟩
      (Nat.div_mul_le_self _ _) hrR
    exact ⟨K,Finset.mem_filter.mpr ⟨hk,ha⟩,hout⟩
