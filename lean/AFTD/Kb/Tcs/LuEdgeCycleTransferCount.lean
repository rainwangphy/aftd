import AFTD.Prelude
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuCycleLengthBound
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.SimpleGraphCyclesStartingWithEdge
import AFTD.Kb.Tcs.LuTransferCycleBound
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraphEgirthLowerBound
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.C

/-!
# lu_edge_cycle_transfer_count

Topic: graphs   Node: 4edbddd4d4c6

Provenance: helper lemma. OP-3535. Transfer method as in lu_cycle_half_trace and lu_trace_girth for OP-3475, applied to counting at a specified edge.

For a field F, dimension k at least two and target length 2n equal to k+4 or k+5, the cycle count with fixed initial edge x to y equals the cardinality of length 2n nonzero increment lists whose transfer minus identity vanishes in each row up to the corresponding width, that of y first and that of x second.
-/

set_option maxHeartbeats 1600000

namespace LUEdge
open Polynomial LUWalk SimpleGraph SimpleGraph.Walk
variable {F : Type} [Field F] {k n : ℕ}

abbrev Circuit (x y : V F k) (m : ℕ) :=
  {w : (lazebnik_ustimenko_lambda_graph F k).Walk x x // w.IsCycle ∧ w.length = m ∧ w.snd = y}

def deltaList : ℕ → (ℕ → V F k) → List F
  | 0, _ => []
  | m+1, f => (get (f 2) 0 - get (f 0) 0) :: deltaList m (fun i => f (i+1))

theorem delta_length (m : ℕ) (f : ℕ → V F k) : (deltaList m f).length = m := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => simp [deltaList,ih]

theorem delta_ext (hk : 2 ≤ k) (m : ℕ) (f g : ℕ → V F k)
    (af : ∀ i ≤ m, (lazebnik_ustimenko_lambda_graph F k).Adj (f i) (f (i+1)))
    (ag : ∀ i ≤ m, (lazebnik_ustimenko_lambda_graph F k).Adj (g i) (g (i+1)))
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h : deltaList m f = deltaList m g) :
    ∀ i ≤ m+1, f i = g i := by
  induction m generalizing f g with
  | zero =>
    intro i hi
    interval_cases i <;> assumption
  | succ m ih =>
    simp only [deltaList,List.cons.injEq,h0,sub_left_inj] at h
    have e : f 2 = g 2 := uniq hk (af 1 (by omega)).symm
      (by rw [h1];exact (ag 1 (by omega)).symm) h.1
    rintro (_|i) hi
    · exact h0
    exact ih (fun i => f (i+1)) (fun i => g (i+1)) (fun j hj => af _ (by omega))
      (fun j hj => ag _ (by omega)) h1 e h.2 i (by omega)

theorem delta_congr (m : ℕ) (f g : ℕ → V F k) (h : ∀ i ≤ m+1, f i = g i) :
    deltaList m f = deltaList m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    rw [deltaList,deltaList,h 0 (by omega),h 2 (by omega)]
    exact congrArg (List.cons _) (ih _ _ fun j hj => h _ (by omega))

theorem delta_matrix (hk : 2 ≤ k) (m : ℕ) (p : ℕ → V F k)
    (ha : ∀ i ≤ m, (lazebnik_ustimenko_lambda_graph F k).Adj (p i) (p (i+1)))
    (hn : ∀ i < m, p i ≠ p (i+2)) (M : Matrix (Fin 2) (Fin 2) F[X])
    (h0 : Fits (p 1) (M 0)) (h1 : Fits (p 0) (M 1)) :
    (∀ a ∈ deltaList m p, a ≠ 0) ∧
      Fits (p (m+1)) ((lu_transfer (deltaList m p) * M) 0) ∧
      Fits (p m) ((lu_transfer (deltaList m p) * M) 1) := by
  induction m generalizing p M with
  | zero => exact ⟨by simp [deltaList], by simpa [deltaList,lu_transfer] using h0,
      by simpa [deltaList,lu_transfer] using h1⟩
  | succ m ih =>
    let a := get (p 2) 0 - get (p 0) 0
    have e0 := ha 0 (by omega)
    have e1 := (ha 1 (by omega)).symm
    have hne : a ≠ 0 := sub_ne_zero.mpr fun e => hn 0 (by omega) (uniq hk e0 e1 e.symm)
    have he := fits_step hk e0 e1 h0 h1 (show a = _ from rfl)
    obtain ⟨hz,hv,hu⟩ := ih (fun i => p (i+1)) (fun i hi => ha (i+1) (by omega))
      (fun i hi => hn (i+1) (by omega)) _ he.1 he.2
    refine ⟨?_,?_,?_⟩
    · rw [deltaList,List.forall_mem_cons];exact ⟨hne,hz⟩
    · rw [deltaList,lu_transfer,Matrix.mul_assoc];exact hv
    · rw [deltaList,lu_transfer,Matrix.mul_assoc];exact hu

theorem realize_delta (hk : 2 ≤ k) (l : List F) (hz : ∀ a ∈ l, a ≠ 0)
    {u v : V F k} (h : (lazebnik_ustimenko_lambda_graph F k).Adj u v) :
    ∃ p : ℕ → V F k, p 0 = u ∧ p 1 = v ∧
      (∀ i ≤ l.length, (lazebnik_ustimenko_lambda_graph F k).Adj (p i) (p (i+1))) ∧
      (∀ i < l.length, p i ≠ p (i+2)) ∧ deltaList l.length p = l := by
  induction l generalizing u v with
  | nil =>
    refine ⟨fun i => if i = 0 then u else v, rfl, rfl, ?_, ?_, rfl⟩
    · intro i hi; have : i = 0 := by simpa using hi
      subst i; exact h
    · simp
  | cons a l ih =>
    obtain ⟨w,hw,he⟩ := neighbor hk v (a + get u 0)
    obtain ⟨q,hq0,hq1,ha,hn,hq⟩ := ih (fun b hb => hz b (by simp [hb])) hw.symm
    let p : ℕ → V F k := fun i => Nat.casesOn i u q
    refine ⟨p,rfl,hq0,?_,?_,?_⟩
    · rintro (_|i) hi
      · change (lazebnik_ustimenko_lambda_graph F k).Adj u (q 0)
        rwa [hq0]
      · exact ha i (by simpa using hi)
    · rintro (_|i) hi
      · change u ≠ q 1
        rw [hq1]
        intro e
        apply hz a (by simp)
        rw [←e] at he
        exact (add_right_cancel (show a + get u 0 = 0 + get u 0 by rw [zero_add,← he]))
      · exact hn i (by simpa using hi)
    · change (get (q 1) 0 - get u 0) :: deltaList l.length q = _
      rw [hq1,he,add_sub_cancel_right,hq]


theorem same_rows (hk : 2 ≤ k) {x y u v : V F k}
    (a : (lazebnik_ustimenko_lambda_graph F k).Adj x y)
    (b : (lazebnik_ustimenko_lambda_graph F k).Adj u v)
    (hs : u.isLeft = x.isLeft) (ht : v.isLeft = y.isLeft)
    (h0 : Fits v (row y)) (h1 : Fits u (row x)) : u=x ∧ v=y := by
  have R {r z : V F k} (hr : r.isLeft = z.isLeft) (hz : Fits r (row z))
      (j : ℕ) (hj : idx r.isLeft (j+1) ≤ k) :
      get r (idx r.isLeft (j+1)) = get z (idx r.isLeft (j+1)) := by
    let c : Fin 2 := if low z.isLeft (j+1) then 1 else 0
    have h := (hz c (j+1) hj).symm.trans (fits_row z c _ (hr ▸ hj))
    simpa only [slot,hr,c,if_true,val,Nat.succ_ne_zero,if_false] using h
  have e : ∀ s, idx s 1 = 0 := by intro s; unfold idx; split <;> rfl
  have h : get u 0 = get x 0 := by simpa [e] using R hs h1 0 (by simp [e])
  have g : get v 0 = get y 0 := by simpa [e] using R ht h0 0 (by simp [e])
  have key : ∀ i ≤ k, i ≠ 1 → get u i = get x i ∧ get v i = get y i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi hh
      by_cases hi0 : i = 0
      · exact hi0 ▸ ⟨h,g⟩
      have hl : 2 ≤ i := by omega
      have ha := get_adj a hl hi
      have hb := get_adj b hl hi
      have E : (if (i % 4 ≥ 2 ↔ x.isLeft = true) then get y 0 * get u (i-2) else get x 0 * get v (i-2)) =
          (if (i % 4 ≥ 2 ↔ x.isLeft = true) then get y 0 * get x (i-2) else get x 0 * get y (i-2)) := by
        by_cases h3 : i = 3
        · subst i
          rw [show 3-2=1 by decide]
          rw [get_one hk u,get_one hk x,get_one hk v,get_one hk y,hs,ht]
          rw [(ih 2 (by omega) hk (by omega)).1,(ih 2 (by omega) hk (by omega)).2]
        · rw [(ih (i-2) (by omega) (by omega) (by omega)).1,(ih (i-2) (by omega) (by omega) (by omega)).2]
      rw [hs,h,g,E,← ha] at hb
      let j := (i+1)/2
      have hidx : idx u.isLeft (j+1) = i ∨ idx v.isLeft (j+1) = i := by
        rw [flip b]
        cases he : v.isLeft <;> simp [idx,low,j] <;> split_ifs <;> omega
      rcases hidx with e'|e'
      · have hr : get u i = get x i := by rw [← e'];exact R hs h1 j (by omega)
        rw [hr] at hb
        exact ⟨hr,add_left_cancel hb⟩
      · have hr : get v i = get y i := by rw [← e'];exact R ht h0 j (by omega)
        rw [hr] at hb
        exact ⟨add_right_cancel hb,hr⟩
  have ux : u=x := by
    refine get_ext hs fun i hi => ?_
    by_cases h : i = 1
    · rw [h,get_one hk,get_one hk,hs,(key 2 hk (by decide)).1]
    exact (key i hi h).1
  exact ⟨ux,uniq hk (ux ▸ b.symm) a.symm g⟩


def wlen (x y : V F k) (i : Fin 2) : ℕ :=
  if i = 0 then width y.isLeft k else width x.isLeft k

def Return (x y : V F k) (n : ℕ) (l : List F) : Prop :=
  l.length = 2*n ∧ (∀ a ∈ l, a ≠ 0) ∧ ∀ i j, X ^ wlen x y i ∣ (lu_transfer l-1) i j

theorem cancel_row (A M : Matrix (Fin 2) (Fin 2) F[X]) (d : Fin 2 → ℕ)
    (hM : M.det.coeff 0 ≠ 0)
    (h : ∀ i j, X^(d i) ∣ (A*M - M) i j) : ∀ i j, X^(d i) ∣ (A-1) i j := by
  intro i j
  have he : X^(d i) ∣ ((A*M-M)*M.adjugate) i j := by
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_left (h _ _) _) (dvd_mul_of_dvd_left (h _ _) _)
  rw [show A*M-M=(A-1)*M by simp [sub_mul],Matrix.mul_assoc,Matrix.mul_adjugate,
    Matrix.mul_smul,Matrix.mul_one,Matrix.smul_apply,smul_eq_mul,mul_comm] at he
  exact (prime_X (R:=F)).pow_dvd_of_dvd_mul_right _ (mt X_dvd_iff.mp hM) he

theorem close_delta (hk : 2 ≤ k) (p : ℕ → V F k)
    (ha : ∀ i ≤ 2*n, (lazebnik_ustimenko_lambda_graph F k).Adj (p i) (p (i+1)))
    (hn : ∀ i < 2*n, p i ≠ p (i+2)) :
    Return (p 0) (p 1) n (deltaList (2*n) p) ↔ p (2*n) = p 0 ∧ p (2*n+1) = p 1 := by
  let M := base (p 0) (p 1)
  let A := lu_transfer (deltaList (2*n) p)
  let d := wlen (p 0) (p 1)
  have h0 : Fits (p 1) (M 0) := fits_row _
  have h1 : Fits (p 0) (M 1) := fits_row _
  obtain ⟨hz,hv,hu⟩ := delta_matrix hk (2*n) p ha hn M h0 h1
  constructor
  · rintro ⟨_,_,h⟩
    have H (i j) : X^(d i) ∣ (A*M - M) i j := by
      rw [show A*M-M=(A-1)*M by simp [sub_mul],Matrix.mul_apply,Fin.sum_univ_two]
      exact dvd_add (dvd_mul_of_dvd_left (h _ _) _) (dvd_mul_of_dvd_left (h _ _) _)
    have T (m : ℕ) (hm : m ≤ n) : (p (2*m)).isLeft = (p 0).isLeft := by
      induction m with
      | zero => rfl
      | succ i ih =>
        rw [Nat.mul_succ,flip (ha (2*i+1) (by omega)).symm,flip (ha (2*i) (by omega)).symm,Bool.not_not]
        exact ih (by omega)
    have t1 : (p (2*n)).isLeft = (p 0).isLeft := T n le_rfl
    have t0 : (p (2*n+1)).isLeft = (p 1).isLeft := by
      rw [flip (ha (2*n) le_rfl).symm,flip (ha 0 (by omega)).symm,t1]
    apply same_rows hk (ha 0 (by omega)) (ha _ le_rfl) t1 t0
    · intro j i hi
      have h' : i < d 0 := (width_iff ..).mpr (by rwa [t0] at hi)
      have E := X_pow_dvd_iff.mp (H 0 j) i h'
      rw [Matrix.sub_apply,coeff_sub,sub_eq_zero] at E
      exact E.symm.trans (hv j i hi)
    · intro j i hi
      have h' : i < d 1 := (width_iff ..).mpr (by rwa [t1] at hi)
      have E := X_pow_dvd_iff.mp (H 1 j) i h'
      rw [Matrix.sub_apply,coeff_sub,sub_eq_zero] at E
      exact E.symm.trans (hu j i hi)
  · rintro ⟨e,e'⟩
    rw [e'] at hv
    rw [e] at hu
    refine ⟨delta_length ..,hz,cancel_row A M d (base_unit (ha _ (by omega))) ?_⟩
    intro i j
    fin_cases i
    · exact fits_dvd hv h0 j
    · exact fits_dvd hu h1 j

def point {x y : V F k} {m : ℕ} (w : Circuit x y m) (i : ℕ) : V F k :=
  if i ≤ m then w.val.getVert i else y

theorem point_prop {x y : V F k} {m : ℕ} (w : Circuit x y m) :
    point w 0 = x ∧ point w 1 = y ∧ point w m = x ∧ point w (m+1) = y ∧
    (∀ i ≤ m, (lazebnik_ustimenko_lambda_graph F k).Adj (point w i) (point w (i+1))) ∧
    (∀ i < m, point w i ≠ point w (i+2)) := by
  obtain ⟨w,hp,rfl,rfl⟩ := w
  have ht := hp.three_le_length
  refine ⟨by simp [point], by simp [point,show 1 ≤ w.length by omega,snd],
    by simp [point],by simp [point],?_,?_⟩
  · intro i hi
    by_cases he : i = w.length
    · subst i
      simpa [point,snd] using w.adj_getVert_succ (show 0 < w.length by omega)
    · simpa only [point,if_pos hi, if_pos (show i+1 ≤ w.length by omega)] using
        w.adj_getVert_succ (show i < w.length by omega)
  · intro i hi
    by_cases he : i+2 ≤ w.length
    · simp only [point,if_pos he,if_pos (show i ≤ w.length by omega)]
      simpa using hp.getVert_sub_one_ne_getVert_add_one (show i+1 ≤ w.length by omega)
    · have e : i = w.length-1 := by omega
      simp only [point,if_neg he,if_pos (show i ≤ w.length by omega)]
      rw [e]
      exact hp.snd_ne_penultimate.symm


theorem cycle_from_path {x y : V F k} (hk : 2 ≤ k) (hkn : k+4=2*n ∨ k+5=2*n)
    (p : ℕ → V F k) (p0 : p 0=x) (p1 : p 1=y)
    (ha : ∀ i ≤ 2*n, (lazebnik_ustimenko_lambda_graph F k).Adj (p i) (p (i+1)))
    (hb : ∀ i < 2*n, p i ≠ p (i+2)) (h : p (2*n)=p 0) (h' : p (2*n+1)=p 1) :
    ∃ w : Circuit x y (2*n), deltaList (2*n) (point w) = deltaList (2*n) p := by
  obtain ⟨w,hw,he⟩ := mk_walk _ p (2*n) fun i hi => ha i hi.le
  let q := w.copy p0 (h.trans p0)
  have hq : q.length = 2*n := by simpa [q] using hw
  have hf : ∀ i ≤ 2*n, q.getVert i = p i := by simpa [q] using he
  have rep (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ 2*n) (eq : p i = p j) : False := by
    have hb' := loop_bound (lazebnik_ustimenko_lambda_graph F k) (fun a => p (i+a)) (j-i)
      (by omega) (fun a h => by simpa [Nat.add_assoc] using ha (i+a) (by omega))
      (fun a h => by simpa [Nat.add_assoc] using hb (i+a) (by omega))
      (by simpa [Nat.add_sub_of_le hij.le] using eq.symm)
    have hle := (lazebnik_ustimenko_lambda_graph_egirth_lower_bound F k hk).trans hb'
    have hle' : (if Even k then k+4 else k+5) ≤ j-i := by exact_mod_cast hle
    simp only [Nat.even_iff] at hle'
    split at hle' <;> omega
  have hc : q.IsCycle := by
    apply isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨(IsPath.getVert_injOn_iff _).mp ?_, by omega⟩
    intro i hi j hj hij
    change i ≤ q.tail.length at hi
    change j ≤ q.tail.length at hj
    rw [length_tail,hq] at hi hj
    rw [getVert_tail,getVert_tail,hf _ (by omega),hf _ (by omega)] at hij
    rcases lt_trichotomy i j with hh|hh|hh
    · exact (rep (i+1) (j+1) (by omega) (by omega) (by omega) hij).elim
    · exact hh
    · exact (rep (j+1) (i+1) (by omega) (by omega) (by omega) hij.symm).elim
  have hy : q.snd = y := (hf 1 (by omega)).trans p1
  refine ⟨⟨q,hc,hq,hy⟩,delta_congr _ _ _ ?_⟩
  intro i hi
  by_cases he : i ≤ 2*n
  · exact (if_pos he).trans (hf i he)
  · have ei : i = 2*n+1 := by omega
    rw [point,if_neg he,ei,h',p1]

theorem count_return (hk : 2 ≤ k) (hkn : k+4=2*n ∨ k+5=2*n) {x y : V F k}
    (a : (lazebnik_ustimenko_lambda_graph F k).Adj x y) :
    simple_graph_cycles_starting_with_edge (lazebnik_ustimenko_lambda_graph F k) x y (2*n) =
    Nat.card {l : List F // Return x y n l} := by
  let D : Circuit x y (2*n) → {l : List F // Return x y n l} :=
    fun w => ⟨deltaList (2*n) (point w), by
      obtain ⟨p0,p1,pe,pf,ha,hb⟩ := point_prop w
      have e := (close_delta hk _ ha hb).mpr ⟨pe.trans p0.symm,pf.trans p1.symm⟩
      rwa [p0,p1] at e⟩
  suffices Function.Bijective D from Nat.card_congr (Equiv.ofBijective _ this)
  constructor
  · intro u v huv
    obtain ⟨p0,p1,_,_,ha,_⟩ := point_prop u
    obtain ⟨q0,q1,_,_,hb,_⟩ := point_prop v
    have hh := delta_ext hk _ _ _ ha hb (p0.trans q0.symm) (p1.trans q1.symm)
      (congrArg Subtype.val huv)
    apply Subtype.ext
    apply ext_getVert_le_length (u.property.2.1.trans v.property.2.1.symm)
    intro i hi
    rw [u.property.2.1] at hi
    simpa [point,hi] using hh i (by omega)
  · rintro ⟨l,hl,hz,h⟩
    obtain ⟨p,p0,p1,ha,hb,hp⟩ := realize_delta hk l hz a
    rw [hl] at ha hb hp
    have e := (close_delta hk p ha hb).mp (by rw [p0,p1,hp];exact ⟨hl,hz,h⟩)
    obtain ⟨w,hw⟩ := cycle_from_path hk hkn p p0 p1 ha hb e.1 e.2
    exact ⟨w,Subtype.ext (hw.trans hp)⟩

end LUEdge

theorem lu_edge_cycle_transfer_count {F : Type} [Field F] {k n : ℕ} (hk : 2 ≤ k)
    (hkn : k+4=2*n ∨ k+5=2*n) {x y : LUWalk.V F k}
    (a : (lazebnik_ustimenko_lambda_graph F k).Adj x y) :
    simple_graph_cycles_starting_with_edge (lazebnik_ustimenko_lambda_graph F k) x y (2*n) =
      Nat.card {l : List F // l.length = 2*n ∧ (∀ z ∈ l, z ≠ 0) ∧
        ∀ i j, Polynomial.X^(if i = 0 then LUWalk.width y.isLeft k else LUWalk.width x.isLeft k)
          ∣ (lu_transfer l - 1) i j} := by
  exact LUEdge.count_return hk hkn a
