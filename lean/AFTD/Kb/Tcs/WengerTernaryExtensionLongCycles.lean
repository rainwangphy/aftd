import AFTD.Prelude
import AFTD.Kb.Tcs.WengerExtensionLongCycles
import AFTD.Kb.Tcs.WengerHammingCellTours
import AFTD.Kb.Tcs.PairedCellLengthInterval
import AFTD.Kb.Tcs.CyclicJoinDisjointPaths
import AFTD.Kb.Tcs.HammingShortOppositePaths
import AFTD.Kb.Tcs.WengerGraph
import AFTD.Kb.Tcs.WengerCoarseTour

/-!
# wenger_ternary_extension_long_cycles

Topic: graphs   Node: d36e2ce75387

Provenance: helper lemma. IN-3367, OP-4398. arXiv:2612.38329, Conjecture 1 and Theorems 1.1–1.2. Three-symbol specialization of the extension-cell construction. Experiments 91137 and 91143.

For every finite field of characteristic three with size q equal to three or at least nine, and any natural numbers n and k with 3 ≤ n+1 ≤ q and (2q+1)q^(n−1) < k ≤ q^(n+1), the graph wengerGraph n F contains a simple cycle of length 2k.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

namespace WGThree

set_option maxHeartbeats 1000000 in
lemma relabel {k : ℕ}
    (h : ∀ d : Fin 3, WGSmall.Path k (fun _ : Fin 3 => (0 : Fin 3))
      (fun z : Fin 3 => if z.val ≤ d.val then (1 : Fin 3) else 0) 0)
    {K : Type*} [Fintype K] (hc : Fintype.card K = 3) (w v : K → K) (e : K) :
    WGSmall.Path k w v e := by
  classical
  let S := Finset.univ.filter fun z => z ≠ e ∧ w z ≠ v z
  have mem (z : K) : z ∈ S ↔ z ≠ e ∧ w z ≠ v z := by simp [S]
  have he : e ∉ S := by simp [mem]
  have hd : S.card < 3 := by
    have upper := Finset.card_le_univ (insert e S)
    rw [Finset.card_insert_of_notMem he,hc] at upper
    exact upper
  let E : Fin 3 ≃ K := (Fintype.equivFinOfCardEq hc).symm
  let D : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let f (i : Fin (S.card+1)) := E ⟨i.val,by omega⟩
  let g (i : Fin S.card) := (D i).val
  have fi : Function.Injective f := by
    intro i j eq
    have vals := congrArg Fin.val (E.injective eq)
    exact Fin.ext vals
  have gi : Function.Injective (Fin.cons (α := fun _ => K) e g) := by
    apply Fin.cons_injective_of_injective
    · rintro ⟨i,hi⟩
      exact he (hi ▸ (show g i ∈ S from (D i).property))
    · exact Subtype.val_injective.comp D.injective
  obtain ⟨ρ,hρ⟩ := Equiv.Perm.exists_extending_pair _ _ fi gi
  let π : Fin 3 ≃ K := E.trans ρ
  have h0 : π 0 = e := by
    have eq := hρ 0
    rw [Fin.cons_zero] at eq
    exact eq
  have hs (i : Fin S.card) : π ⟨i.val+1,by omega⟩ = g i := by
    have eq := hρ i.succ
    rw [Fin.cons_succ] at eq
    exact eq
  have indexed (z : Fin 3) (nz : z ≠ 0) : z.val ≤ S.card ↔ π z ∈ S := by
    constructor
    · intro le
      have pos : z.val ≠ 0 := fun hz => nz (Fin.ext hz)
      let i : Fin S.card := ⟨z.val-1,by omega⟩
      have eq : z = ⟨i.val+1,by omega⟩ := by
        apply Fin.ext
        change z.val = z.val-1+1
        omega
      rw [eq,hs]
      exact (D i).property
    · intro hz
      obtain ⟨i,hi⟩ := D.surjective ⟨π z,hz⟩
      have eq : (⟨i.val+1,by omega⟩ : Fin 3) = z :=
        π.injective ((hs i).trans (congrArg Subtype.val hi))
      rw [← eq]
      exact i.isLt
  have two (a b c d : K) (diff : a ≠ b ↔ c ≠ d) :
      ∃ σ : Equiv.Perm K, σ a = c ∧ σ b = d := by
    by_cases eq : a=b
    · have eq' : c=d := by by_contra ne; exact diff.mpr ne eq
      exact ⟨Equiv.swap a c,by simp,by rw [← eq,← eq']; simp⟩
    have eq' := diff.mp eq
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair
      (fun z : Bool => if z then a else b) (fun z => if z then c else d)
      (by intro i j; cases i <;> cases j <;> simp [eq,Ne.symm eq])
      (by intro i j; cases i <;> cases j <;> simp [eq',eq'.symm])
    exact ⟨σ,hσ true,hσ false⟩
  obtain ⟨x,t,xi,ti,step,x0,tlast,last⟩ := h ⟨S.card,hd⟩
  have maps (z : Fin 3) : ∃ σ : Equiv.Perm K, σ (E (x 0 z))=w (π z) ∧
      (π z ≠ e → σ (E (x (k-1) z))=v (π z)) := by
    by_cases hn : π z = e
    · exact ⟨Equiv.swap (E (x 0 z)) (w (π z)),by simp,fun ne => (ne hn).elim⟩
    have nz : z ≠ 0 := fun hz => hn ((congrArg π hz).trans h0)
    have diff : E (x 0 z) ≠ E (x (k-1) z) ↔ w (π z) ≠ v (π z) := by
      rw [x0,last z nz]
      change E 0 ≠ E (if z.val ≤ S.card then 1 else 0) ↔ w (π z) ≠ v (π z)
      by_cases le : z.val ≤ S.card
      · rw [if_pos le]
        exact iff_of_true (E.injective.ne (show (0 : Fin 3) ≠ 1 by decide))
          ((mem _).mp ((indexed z nz).mp le)).2
      · rw [if_neg le]
        exact iff_of_false (fun ne => ne rfl)
          (fun ne => le ((indexed z nz).mpr ((mem _).mpr ⟨hn,ne⟩)))
    obtain ⟨σ,h1,h2⟩ := two _ _ _ _ diff
    exact ⟨σ,h1,fun _ => h2⟩
  choose σ h1 h2 using maps
  let y (i : ℕ) (z : K) := σ (π.symm z) (E (x i (π.symm z)))
  have atπ (i : ℕ) (z : Fin 3) : y i (π z) = σ z (E (x i z)) := by simp [y]
  refine ⟨y,fun i => π (t i),?_,?_,?_,?_,(congrArg π tlast).trans h0,?_⟩
  · intro i hi j hj eq
    apply xi hi hj
    funext z
    apply E.injective
    apply (σ z).injective
    rw [← atπ,← atπ,eq]
  · intro i hi j hj eq same
    apply ti i hi j hj (π.injective eq)
    intro z hz
    apply E.injective
    apply (σ z).injective
    rw [← atπ,← atπ]
    exact same (π z) (π.injective.ne hz)
  · intro i hi s hs'
    obtain ⟨z,rfl⟩ := π.surjective s
    rw [atπ,atπ,step _ hi z (fun hz => hs' (congrArg π hz))]
  · funext s
    obtain ⟨z,rfl⟩ := π.surjective s
    rw [atπ,h1]
  · intro s hs'
    obtain ⟨z,rfl⟩ := π.surjective s
    rw [atπ,h2 _ hs']

set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

def fresh (f : ℕ → ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, b => (!b.testBit (f k)) && fresh f k (b ||| 2^(f k))

lemma fresh_spec {f : ℕ → ℕ} {k b : ℕ} (h : fresh f k b = true) :
    (∀ i < k, b.testBit (f i) = false) ∧ Set.InjOn f (Set.Iio k) := by
  induction k generalizing b with
  | zero =>
    constructor
    · intro i hi
      omega
    intro i hi j hj eq
    exact (Nat.not_lt_zero _ (Set.mem_Iio.mp hi)).elim
  | succ k ih =>
    rw [fresh,Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨low,inj⟩ := ih h.2
    have old (i : ℕ) (hi : i < k) : b.testBit (f i) = false ∧ f k ≠ f i := by
      have z := low i hi
      simpa only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_false_iff,
        decide_eq_false_iff_not] using z
    constructor
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l|rfl
      · exact (old i l).1
      exact h.1
    intro i hi j hj eq
    change i < k+1 at hi
    change j < k+1 at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with li|rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lj|rfl
    · exact inj li lj eq
    · exact ((old i li).2 eq.symm).elim
    · exact ((old j lj).2 eq).elim
    · rfl

def scan (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => p i && scan p i

lemma scan_spec {p : ℕ → Bool} {k : ℕ} (h : scan p k = true) :
    ∀ i < k, p i = true := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    rw [scan,Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l|rfl
    · exact ih h.2 i l
    exact h.1

abbrev Q := Fin 3
def pt (a i : ℕ) (z : Q) : Q := Fin.ofNat 3 (a / 81^i / 3^(z.val+1))
def dir (a i : ℕ) : Q := Fin.ofNat 3 (a / 81^i)
def val (x : Q → Q) : ℕ := (x 0).val + 3*(x 1).val + 9*(x 2).val
def line (x : Q → Q) (t : Q) : ℕ := t.val + 3*val (fun z => if z=t then 0 else x z)
def goal (d z : Q) : Q := if z.val ≤ d.val then 1 else 0
def off (x y : Q → Q) (t : Q) : Bool :=
  decide (∀ z : Q, z ≠ t → x z = y z)
def ok (a k : ℕ) (d : Q) : Bool :=
  fresh (fun i => val (pt a i)) k 0 &&
  fresh (fun i => line (pt a i) (dir a i)) k 0 &&
  scan (fun i => off (pt a (i+1)) (pt a i) (dir a i)) (k-1) &&
  decide (∀ z : Q, pt a 0 z = 0) &&
  decide (dir a (k-1) = 0) &&
  off (pt a (k-1)) (goal d) 0

lemma sound {a k : ℕ} {d : Q} (h : ok a k d = true) :
    WGSmall.Path k (fun _ : Fin 3 => (0:Fin 3)) (goal d) 0 := by
  simp only [ok, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := h
  unfold off at h₆
  refine ⟨pt a,dir a,?_,?_,?_,funext (of_decide_eq_true h₄),of_decide_eq_true h₅,
    of_decide_eq_true h₆⟩
  · intro i hi j hj e
    exact (fresh_spec h₁).2 hi hj (congrArg val e)
  · intro i hi j hj e g
    have eq : (fun z => if z=dir a i then (0 : Q) else pt a i z) =
        (fun z => if z=dir a j then (0 : Q) else pt a j z) := by
      funext z
      rw [← e]
      split
      · rfl
      next hne => exact g z hne
    apply (fresh_spec h₂).2 hi hj
    change line (pt a i) (dir a i) = line (pt a j) (dir a j)
    unfold line
    rw [eq,e]
  · intro i hi
    have step := scan_spec h₃ i (by omega)
    unfold off at step
    exact of_decide_eq_true step

-- Each of the k base-81 digits records a direction and three symbols,
-- starting at the units digit. The witnesses come from experiments 91137 and 91143.
lemma pass_6_0 : ok 22443676346 6 0 = true := by decide +kernel
lemma pass_6_1 : ok 42829742574 6 1 = true := by decide +kernel
lemma pass_6_2 : ok 149536722053 6 2 = true := by decide +kernel
lemma pass_7_0 : ok 893300654017 7 0 = true := by decide +kernel
lemma pass_7_1 : ok 3533958693675 7 1 = true := by decide +kernel
lemma pass_7_2 : ok 12112465301136 7 2 = true := by decide +kernel
lemma pass_26_0 : ok 1690070002906330018184131903480938758782193684167 26 0 = true := by decide +kernel
lemma pass_26_1 : ok 6623233272414289052693013095096967571570053421950 26 1 = true := by decide +kernel
lemma pass_26_2 : ok 20417613438577170296064572118762525338995459442162 26 2 = true := by decide +kernel
lemma pass_27_0 : ok 268846340946385490735192065551298672046885319818840 27 0 = true := by decide +kernel
lemma pass_27_1 : ok 649194951246652125121947250418407077912366855229080 27 1 = true := by decide +kernel
lemma pass_27_2 : ok 1770888319998594670654621285379040556603732123488920 27 2 = true := by decide +kernel

lemma pass_22_0 : ok 81104779196916683981211749941402264731929 22 0 = true := by decide +kernel
lemma pass_22_1 : ok 110605180023936828573461098404036010715423 22 1 = true := by decide +kernel
lemma pass_22_2 : ok 469039317810532184377579606381311431512610 22 2 = true := by decide +kernel
lemma pass_23_0 : ok 3296517613036078480245206013515540006792576 23 0 = true := by decide +kernel
lemma pass_23_1 : ok 12133564099765250626367223946056243333601074 23 1 = true := by decide +kernel
lemma pass_23_2 : ok 35046496803563013669646530607657533914784939 23 2 = true := by decide +kernel
lemma pass_24_0 : ok 505580860410611798575238863478290422104501516 24 0 = true := by decide +kernel
lemma pass_24_1 : ok 1203159049398479902080862922858015122774190683 24 1 = true := by decide +kernel
lemma pass_24_2 : ok 3077202649795836328756729483585032463783106276 24 2 = true := by decide +kernel
lemma pass_25_0 : ok 40976391162689976381716753258961214972874084005 25 0 = true := by decide +kernel
lemma pass_25_1 : ok 58802570309760440921552540917378092140710965704 25 1 = true := by decide +kernel
lemma pass_25_2 : ok 271342773869662166775391257683994125932506705272 25 2 = true := by decide +kernel

end WGThree

theorem hamming_three_cell_paths {k : ℕ} (hk : k=6 ∨ k=7 ∨ 22 ≤ k ∧ k ≤ 27)
    {K : Type*} [Fintype K] (hc : Fintype.card K = 3) (w v : K → K) (e : K) :
    WGSmall.Path k w v e := by
  refine WGThree.relabel ?_ hc w v e
  intro d
  rcases hk with rfl|rfl|⟨a,b⟩
  all_goals try interval_cases k
  all_goals fin_cases d
  · exact WGThree.sound WGThree.pass_6_0
  · exact WGThree.sound WGThree.pass_6_1
  · exact WGThree.sound WGThree.pass_6_2
  · exact WGThree.sound WGThree.pass_7_0
  · exact WGThree.sound WGThree.pass_7_1
  · exact WGThree.sound WGThree.pass_7_2
  · exact WGThree.sound WGThree.pass_22_0
  · exact WGThree.sound WGThree.pass_22_1
  · exact WGThree.sound WGThree.pass_22_2
  · exact WGThree.sound WGThree.pass_23_0
  · exact WGThree.sound WGThree.pass_23_1
  · exact WGThree.sound WGThree.pass_23_2
  · exact WGThree.sound WGThree.pass_24_0
  · exact WGThree.sound WGThree.pass_24_1
  · exact WGThree.sound WGThree.pass_24_2
  · exact WGThree.sound WGThree.pass_25_0
  · exact WGThree.sound WGThree.pass_25_1
  · exact WGThree.sound WGThree.pass_25_2
  · exact WGThree.sound WGThree.pass_26_0
  · exact WGThree.sound WGThree.pass_26_1
  · exact WGThree.sound WGThree.pass_26_2
  · exact WGThree.sound WGThree.pass_27_0
  · exact WGThree.sound WGThree.pass_27_1
  · exact WGThree.sound WGThree.pass_27_2

theorem wenger_ternary_extension_size (q n d m k : ℕ) (hq : 9 ≤ q) (hn : 3 ≤ n+1)
    (hm : 0 < m) (hd : q ≤ 3^d*3) (hc : m*3^d*27=q^(n+1))
    (hk : (2*q+1)*q^(n-1) < k) (hu : k ≤ q^(n+1)) :
    ∃ j ≤ d, 27 ≤ m*3^j ∧ (m*3^j)*6 ≤ k ∧ k ≤ (m*3^j)*27 := by
  have qp : 0 < q := by omega
  have top : 27 ≤ m*3^d := by
    have cap : 9^3 ≤ m*3^d*27 :=
      ((Nat.pow_le_pow_left hq 3).trans (Nat.pow_le_pow_right qp hn)).trans_eq hc.symm
    norm_num at cap
    omega
  have low : 2*q^n ≤ k := by
    calc
      2*q^n = (2*q)*q^(n-1) := by
        rw [mul_assoc, ← pow_succ', show n-1+1=n by omega]
      _ ≤ (2*q+1)*q^(n-1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ k := hk.le
  by_cases small : k < 486
  · have np : n = 2 := by
      by_contra h
      have large : 9^3 ≤ q^n :=
        (Nat.pow_le_pow_left hq 3).trans (Nat.pow_le_pow_right qp (by omega))
      norm_num at large
      omega
    subst n
    have bound : q ≤ 15 := by
      by_contra h
      have large : 16^2 ≤ q^2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at large
      omega
    have dp : 1 ≤ d := by
      by_contra h
      have dz : d = 0 := by omega
      rw [dz, pow_zero] at hd
      omega
    have div : m*3^(d-1)*81 = q^3 := by
      calc
        m*3^(d-1)*81 = m*(3^(d-1)*3)*27 := by ring
        _ = q^3 := by rw [← pow_succ, show d-1+1=d by omega]; exact hc
    have multiple : 81 ∣ q^3 := ⟨m*3^(d-1), div.symm.trans (mul_comm _ _)⟩
    have nine : q = 9 := by
      interval_cases q <;> first | rfl | norm_num at multiple
    subst q
    refine ⟨d, le_rfl, top, ?_, hu.trans_eq hc.symm⟩
    norm_num at hc low
    omega
  let M (j : ℕ) := m*3^j
  have last : 27 ≤ M d ∧ k ≤ M d*27 := ⟨top, hu.trans_eq hc.symm⟩
  have hex : ∃ j, 27 ≤ M j ∧ k ≤ M j*27 := ⟨d, last⟩
  let j := Nat.find hex
  have hj : 27 ≤ M j ∧ k ≤ M j*27 := Nat.find_spec hex
  refine ⟨j, Nat.find_min' hex last, hj.1, ?_, hj.2⟩
  change M j*6 ≤ k
  by_cases hz : j = 0
  · have base : 0 < m*6 ∧ m*6 ≤ q^n := by
      refine ⟨Nat.mul_pos hm (by decide), ?_⟩
      apply Nat.le_of_mul_le_mul_right _ (show 0 < (3:ℕ)^d by positivity)
      have cap : m*3^d*27 ≤ q^n*3^d*3 := by
        rw [hc, pow_succ, mul_assoc (q^n)]
        exact Nat.mul_le_mul_left _ hd
      rw [mul_right_comm m 6 (3^d)]
      omega
    simpa only [hz, M, pow_zero, mul_one] using base.2.trans (show q^n ≤ k by omega)
  have prev : ¬ (27 ≤ M (j-1) ∧ k ≤ M (j-1)*27) :=
    Nat.find_min hex (show j-1 < j by omega)
  have step : M j = M (j-1)*3 := by
    calc
      M j = M (j-1+1) := congrArg M (show j=j-1+1 by omega)
      _ = M (j-1)*3 := by unfold M; rw [pow_succ,mul_assoc]
  rw [step]
  omega

namespace WGTriAssembly

open WGCoarse (v)
open WGAssembly (E pack same_line own direction off owner_unique from_E)

abbrev Alphabet := ZMod 3

lemma choose_paths (M k : ℕ) (hm : 27 ≤ M ∨ M = 1 ∧ 22 ≤ k) (hk : M*6 ≤ k) (hu : k ≤ M*27)
    (w u : ℕ → Alphabet → Alphabet) (e : ℕ → Alphabet) :
    ∃ L : ℕ → ℕ, ∑ i ∈ Finset.range M, L i = k ∧
      ∀ i < M, 0 < L i ∧ WGSmall.Path (L i) (w i) (u i) (e i) := by
  have hcard : Fintype.card Alphabet = 3 := ZMod.card 3
  rcases hm with hm|⟨rfl,hk'⟩
  swap
  · refine ⟨fun _ => k, by simp, fun i _ => ⟨show 0 < k by omega,?_⟩⟩
    exact hamming_three_cell_paths (k := k) (by omega) hcard (w i) (u i) (e i)
  have low : ∑ _i ∈ Finset.range M, (6 : ℕ) ≤ k := by
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact hk
  obtain ⟨L,hl,len⟩ := paired_cell_length_interval M 27 k (fun _ => 6) hm
    (fun _ _ => by decide) low hu
  refine ⟨L,len,?_⟩
  intro i hi
  have opt : L i = 6 ∨ L i = 7 ∨ L i = 26 ∨ L i = 27 := hl i hi
  exact ⟨by omega, hamming_three_cell_paths (k := L i) (by omega)
    hcard (w i) (u i) (e i)⟩

lemma join (F : Type*) [Field F] (ι : Alphabet →+* F) (n M k : ℕ)
    (hm : 27 ≤ M ∨ M = 1 ∧ 22 ≤ k) (hk : M*6 ≤ k) (hu : k ≤ M*27)
    (s : ℕ → Fin (n+1) → F) (cl : s M=s 0)
    (sep : ∀ i < M, ∀ j < M, ∀ u w : Alphabet → Alphabet,
      pack ι (s i) u = pack ι (s j) w → i=j ∧ u=w)
    (link : ∀ i < M, ∃ (u w : Alphabet → Alphabet) (c : F),
      pack ι (s (i+1)) w = pack ι (s i) u + c • v n (pack ι (s i) u 0)) :
    ∃ (a : (Fin (n+1) → F) ⊕ (Fin (n+1) → F)) (w : (wengerGraph n F).Walk a a),
      w.IsCycle ∧ w.length = 2*k := by
  classical
  have pos : 0 < M := by omega
  have h2 : 2 ≤ k := by omega
  have shift (i : ℕ) (hi : i < M) : s ((i+1)%M)=s (i+1) := by
    by_cases lt : i+1 < M
    · rw [Nat.mod_eq_of_lt lt]
    rw [show i+1=M by omega,Nat.mod_self,cl]
  have l (i : ℕ) : ∃ u w : Alphabet → Alphabet, i < M →
      E (pack ι (s ((i+1)%M)) w) (pack ι (s i) u) := by
    by_cases hi : i < M
    · obtain ⟨u,w,c,he⟩ := link i hi
      refine ⟨u,w,fun _ => ?_⟩
      rw [shift i hi]
      unfold E
      rw [he]
      simp [v]
    exact ⟨0,0,fun h => (hi h).elim⟩
  choose u out hout using l
  let w (i : ℕ) := out (if i=0 then M-1 else i-1)
  let e (i : ℕ) := ∑ t, u i t
  have start (i : ℕ) (hi : i < M) : w ((i+1)%M)=out i := by
    by_cases lt : i+1 < M
    · simp [w,Nat.mod_eq_of_lt lt]
    have h : i+1=M := by omega
    simp [w,h,show M-1=i by omega]
  obtain ⟨L,hL,paths⟩ := choose_paths M k hm hk hu w u e
  have hpos (i : ℕ) (hi : i < M) := (paths i hi).1
  have opt (i : ℕ) (hi : i < M) := (paths i hi).2
  unfold WGSmall.Path at opt
  choose! x t xi ti step first last offE using opt
  let X (i a : ℕ) := pack ι (s i) (x i a)
  let Y (i a : ℕ) := pack ι (s i) (own (x i a) (t i a))
  have Xinj (i : ℕ) (hi : i < M) (j : ℕ) (hj : j < M) (a : ℕ) (ha : a < L i)
      (b : ℕ) (hb : b < L j) (h : X i a=X j b) : i=j ∧ a=b := by
    obtain ⟨rfl,hx⟩ := sep _ hi _ hj _ _ h
    exact ⟨rfl,xi i hi ha hb hx⟩
  have Yinj (i : ℕ) (hi : i < M) (j : ℕ) (hj : j < M) (a : ℕ) (ha : a < L i)
      (b : ℕ) (hb : b < L j) (h : Y i a=Y j b) : i=j ∧ a=b := by
    obtain ⟨rfl,hy⟩ := sep _ hi _ hj _ _ h
    change own (x i a) (t i a)=own (x i b) (t i b) at hy
    have ht : t i a=t i b := by rw [← direction (x i a) (t i a),hy,direction]
    refine ⟨rfl,ti i hi a ha b hb ht ?_⟩
    intro z hz
    rw [← off (x i a) (t i a) z hz,hy,off _ _ _ (by rwa [← ht])]
  have inside (i : ℕ) (_ : i < M) (a : ℕ) (_ : a < L i) : E (X i a) (Y i a) := by
    apply same_line
    rw [direction]
    exact fun z hz => (off _ _ _ hz).symm
  have next (i : ℕ) (hi : i < M) (a : ℕ) (ha : a+1 < L i) : E (X i (a+1)) (Y i a) := by
    apply same_line
    rw [direction]
    exact fun z hz => (step i hi a ha z hz).trans (off _ _ _ hz).symm
  have cross (i : ℕ) (hi : i < M) : E (X ((i+1)%M) 0) (Y i (L i-1)) := by
    have h := owner_unique (x i (L i-1)) (u i) (e i) rfl (offE i hi)
    unfold X Y
    rw [first _ (Nat.mod_lt _ pos),start i hi,last _ hi,h]
    exact hout i hi
  have ready := cyclic_join_disjoint_paths E M pos L hpos X Y Xinj Yinj inside next cross
  dsimp only at ready
  rw [hL] at ready
  obtain ⟨A,B,close,hA,hB,h⟩ := ready
  exact from_E h2 A B close hA hB h

end WGTriAssembly

theorem wenger_ternary_extension_long_cycles (F : Type*) [Field F] [Fintype F]
    [CharP F 3] (hq : Fintype.card F = 3 ∨ 9 ≤ Fintype.card F) (n k : ℕ)
    (hb : 3 ≤ n+1) (hn : n+1 ≤ Fintype.card F)
    (hk : (2*Fintype.card F+1)*Fintype.card F^(n-1) < k)
    (hu : k ≤ (Fintype.card F)^(n+1)) :
    ∃ (a : (Fin (n+1) → F) ⊕ (Fin (n+1) → F)) (w : (wengerGraph n F).Walk a a),
      w.IsCycle ∧ w.length = 2*k := by
  obtain ⟨ι,d,m,hm,hd,num,tours⟩ := wenger_hamming_cell_tours F 3 (by decide) n hb hn
  rcases hq with hf|hq
  · have e : n = 2 := by omega
    subst n
    rw [hf] at num hk hu
    change m*3^d*27 = 27 at num
    norm_num at hk hu
    obtain ⟨s,cl,sep,links⟩ := tours d le_rfl
    exact WGTriAssembly.join F ι 2 (m*3^d) k (Or.inr ⟨by omega,by omega⟩)
      (by omega) (by omega) s cl sep links
  obtain ⟨j,hj,size,lo,up⟩ :=
    wenger_ternary_extension_size (Fintype.card F) n d m k hq hb hm hd num hk hu
  obtain ⟨s,cl,sep,links⟩ := tours j hj
  exact WGTriAssembly.join F ι n (m*3^j) k (Or.inl size) lo up s cl sep links
