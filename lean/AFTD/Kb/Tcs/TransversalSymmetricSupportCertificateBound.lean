import AFTD.Prelude
import AFTD.Kb.Tcs.TransversalSupportMomentTableLowerBound
import AFTD.Kb.Tcs.SupportMinimalCoverCorrespondence
import AFTD.Kb.Tcs.V

/-!
# transversal_symmetric_support_certificate_bound

Topic: combinatorics   Node: 0425c161db79

Provenance: helper lemma. Minimal-transversal support polynomials in arXiv:2612.00371v1, Theorem 7.11 and Conjecture 8.2.

For support masses on finitely many rows, average monomials over row permutations. Any checked program of row identities and nonnegative weighted squares, with normalized rows and vanishing incompatible products, gives a lower bound on the objective from the residual coefficients.
-/

namespace SymmetricSupportBound
open Finset TransversalMoments
open scoped Classical
variable {n : ℕ}
abbrev RowPerm (n : ℕ) := Equiv.Perm (Fin n)

def label (g : RowPerm n) (S : Finset (Fin n)) := S.map g.toEmbedding
theorem label_mul (g h : RowPerm n) (S : Finset (Fin n)) : label g (label h S) = label (g*h) S := by
  unfold label
  rw [map_map] <;> rfl

def term (x : Finset (Fin n) → ℝ) (w : List (Finset (Fin n))) (g : RowPerm n) : ℝ :=
  (w.map (fun S => x (label g S))).prod

noncomputable def mean (x : Finset (Fin n) → ℝ) (w : List (Finset (Fin n))) : ℝ :=
  (∑ g : RowPerm n, term x w g) / Fintype.card (RowPerm n)

theorem term_rename (x : Finset (Fin n) → ℝ) (w : List (Finset (Fin n))) (g h : RowPerm n) :
    term x (w.map (label g)) h = term x w (h*g) := by simp [term,List.map_map,label_mul,Function.comp_def]
theorem mean_rename (x : Finset (Fin n) → ℝ) (w : List (Finset (Fin n))) (g : RowPerm n) :
    mean x (w.map (label g)) = mean x w := by
  unfold mean
  simp_rw [term_rename]
  rw [Function.Bijective.sum_comp (Group.mulRight_bijective g) (fun h => term x w h)]
theorem mean_word_perm (x : Finset (Fin n) → ℝ) {t u : List (Finset (Fin n))} (h : t.Perm u) :
    mean x t = mean x u := by
  unfold mean
  congr 1
  exact sum_congr rfl (fun g _ => (h.map (fun S => x (label g S))).prod_eq)

theorem term_unit (x : Finset (Fin n) → ℝ) (hx : ∀ S, 0≤ x S ∧ x S≤ 1)
    (w : List (Finset (Fin n))) (g : RowPerm n) : 0≤ term x w g ∧ term x w g≤ 1 := by
  induction w with
  | nil => simp [term]
  | cons p w ih =>
    change 0≤ x (label g p)*term x w g ∧ x (label g p)*term x w g≤ 1
    exact ⟨mul_nonneg (hx _).1 ih.1,mul_le_one₀ (hx _).2 ih.1 ih.2⟩

theorem mean_unit (x : Finset (Fin n) → ℝ) (hx : ∀ S, 0≤ x S ∧ x S≤ 1)
    (w : List (Finset (Fin n))) : 0≤ mean x w ∧ mean x w≤ 1 := by
  have hp : 0 < (Fintype.card (RowPerm n):ℝ) := by exact_mod_cast Fintype.card_pos
  unfold mean
  refine ⟨div_nonneg (sum_nonneg (fun g _ => (term_unit x hx w g).1)) hp.le,(div_le_one hp).mpr ?_⟩
  simpa using sum_le_sum (s:=(univ : Finset (RowPerm n))) (fun g _ => (term_unit x hx w g).2)

def wordVal (f : List ℕ → ℝ) (terms : List (List ℕ × ℤ)) : ℝ :=
  (terms.map (fun p => (p.2:ℝ)*f p.1)).sum
theorem wordVal_cons (f : List ℕ → ℝ) (w : List ℕ) (a : ℤ) (ts : List (List ℕ × ℤ)) :
    wordVal f ((w,a)::ts) = (a:ℝ)*f w+wordVal f ts := by simp [wordVal]
theorem wordVal_append (f : List ℕ → ℝ) (ts us : List (List ℕ × ℤ)) :
    wordVal f (ts++us) = wordVal f ts+wordVal f us := by simp [wordVal]

theorem mean_linear (d : ℕ → Finset (Fin n)) (x : Finset (Fin n) → ℝ) (ts : List (List ℕ × ℤ)) :
    wordVal (fun w => mean x (w.map d)) ts =
    (∑ g : RowPerm n, wordVal (fun w => term x (w.map d) g) ts) / Fintype.card (RowPerm n) := by
  induction ts with
  | nil => simp [wordVal]
  | cons h ts ih =>
    obtain ⟨w,a⟩ := h
    simp only [wordVal_cons]
    rw [ih]
    simp only [mean,Finset.sum_add_distrib,←Finset.mul_sum,add_div,mul_div_assoc]

def conflicting (d : ℕ → Finset (Fin n)) (w : List ℕ) : Bool :=
  w.any (fun p => w.any (fun q => decide (d p ∪ d q=univ)))

theorem mean_conflict (x : Finset (Fin n) → ℝ) (hzero : ∀ S T, S∪T=univ → x S*x T=0)
    (d : ℕ → Finset (Fin n)) (w : List ℕ) (h : conflicting d w=true) : mean x (w.map d)=0 := by
  obtain ⟨p,hp,q,hq,he⟩ : ∃ p ∈ w, ∃ q ∈ w, d p ∪ d q=univ := by simpa [conflicting,List.any_eq_true] using h
  unfold mean
  apply div_eq_zero_iff.mpr (Or.inl ?_)
  apply sum_eq_zero
  intro g _
  have hu : label g (d p) ∪ label g (d q)=univ := by
    simp only [label,←Finset.map_union,he]
    exact Finset.map_univ_equiv g
  rcases mul_eq_zero.mp (hzero _ _ hu) with hz|hz
  · exact List.prod_eq_zero (List.mem_map.mpr ⟨d p,List.mem_map.mpr ⟨p,hp,rfl⟩,hz⟩)
  · exact List.prod_eq_zero (List.mem_map.mpr ⟨d q,List.mem_map.mpr ⟨q,hq,rfl⟩,hz⟩)

abbrev WForm := List (List ℕ × ℤ)
abbrev Hint := ℕ × ℕ

def checkOne (d : ℕ → Finset (Fin n)) (reps : Array (List ℕ)) (perms : Array (RowPerm n))
    (w : List ℕ) (h : Hint) : Bool :=
  if h.1=0 then conflicting d w else
    decide ((((reps[h.1-1]!).map d).map (label perms[h.2]!)).Perm (w.map d))

def checks (d : ℕ → Finset (Fin n)) (reps : Array (List ℕ)) (perms : Array (RowPerm n)) :
    WForm → List Hint → Bool
  | [],[] => true
  | (w,_)::ts,h::hs => checkOne d reps perms w h && checks d reps perms ts hs
  | _,_ => false

theorem checks_append {d : ℕ → Finset (Fin n)} {reps : Array (List ℕ)} {perms : Array (RowPerm n)}
    {ts us : WForm} {hs js : List Hint} (a : checks d reps perms ts hs=true)
    (b : checks d reps perms us js=true) : checks d reps perms (ts++us) (hs++js)=true := by
  induction ts generalizing hs with
  | nil =>
    cases hs <;> simp_all [checks]
  | cons t ts ih =>
    obtain ⟨w,c⟩ := t
    rcases hs with _|⟨h,hs⟩
    · simp [checks] at a
    · have ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp a
      exact Bool.and_eq_true_iff.mpr ⟨h1,ih h2⟩

def project : WForm → List Hint → Form
  | (_,a)::ts,h::hs => if h.1=0 then project ts hs else (h.1-1,a)::project ts hs
  | _,_ => []

theorem project_value (d : ℕ → Finset (Fin n)) (reps : Array (List ℕ)) (perms : Array (RowPerm n))
    (x : Finset (Fin n) → ℝ) (hzero : ∀ S T, S∪T=univ → x S*x T=0)
    (ts : WForm) (hs : List Hint) (hc : checks d reps perms ts hs=true) :
    value (fun k : ℕ => mean x (reps[k]!.map d)) (project ts hs) =
    wordVal (fun w => mean x (w.map d)) ts := by
  induction ts generalizing hs with
  | nil =>
    cases hs <;> simp_all [checks,project,value,wordVal]
  | cons t ts ih =>
    obtain ⟨w,a⟩ := t
    rcases hs with _|⟨h,hs⟩
    · simp [checks] at hc
    have ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hc
    have hi := ih hs h2
    by_cases hd : h.1=0
    · have hbad : conflicting d w=true := by simpa [checkOne,hd] using h1
      simp [project,hd,wordVal_cons,mean_conflict x hzero d w hbad,hi]
    · have he : (((reps[h.1-1]!).map d).map (label perms[h.2]!)).Perm (w.map d) := by simpa [checkOne,hd] using h1
      have hh := mean_word_perm x he
      rw [mean_rename] at hh
      simp [project,hd,value_cons,wordVal_cons,hi,hh]

end SymmetricSupportBound

namespace SymmetricSupportBound
open Finset TransversalMoments
open scoped Classical
variable {n : ℕ}

inductive LocalMove where
  | row (w : List ℕ) (r : ℕ) (a : ℤ)
  | square (w : List ℕ) (p : ℕ) (a b : ℤ) (c : ℕ)
deriving Repr, DecidableEq

def move (rows : List (List ℕ)) : LocalMove → WForm
  | .row w r a => (rows[r]?.map (fun vs => (w,a)::vs.map (fun p => (p::w,-a)))).getD []
  | .square w p a b c => [(w,-(c:ℤ)*a*a),(p::w,2*(c:ℤ)*a*b),(p::p::w,-(c:ℤ)*b*b)]

def productVal (y : ℕ → ℝ) (w : List ℕ) : ℝ := (w.map y).prod

theorem vextensions (y : ℕ → ℝ) (w ps : List ℕ) (a : ℤ) :
    wordVal (productVal y) (ps.map (fun p => (p::w,a))) = (a:ℝ)*productVal y w*(ps.map y).sum := by
  induction ps with
  | nil => simp [wordVal]
  | cons p ps ih =>
    simp only [List.map_cons,wordVal_cons,List.sum_cons,ih]
    change (a:ℝ)*(y p*productVal y w) + _ = _
    ring

theorem nonpos_move (rows : List (List ℕ)) (y : ℕ → ℝ) (hy : ∀ p, 0≤ y p)
    (hr : ∀ r ∈ rows, (r.map y).sum=1) (m : LocalMove) :
    wordVal (productVal y) (move rows m) ≤ 0 := by
  cases m with
  | row w r a =>
    cases hh : rows[r]? with
    | none => simp [move,hh,wordVal]
    | some ps =>
      obtain ⟨h,he⟩ := List.getElem?_eq_some_iff.mp hh
      have hs := hr ps (he ▸ List.getElem_mem h)
      simp [move,hh,wordVal_cons,vextensions,hs]
  | square w p a b c =>
    have he : wordVal (productVal y) (move rows (.square w p a b c)) =
        -(c:ℝ)*productVal y w*((a:ℝ)-(b:ℝ)*y p)^2 := by
      simp [move,wordVal,productVal]
      ring
    rw [he]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg c))
        (List.prod_nonneg (fun z hz => by obtain ⟨p,_,rfl⟩ := List.mem_map.mp hz; exact hy p))) (sq_nonneg _)

theorem nonpos_moves (rows : List (List ℕ)) (y : ℕ → ℝ) (hy : ∀ p, 0≤ y p)
    (hr : ∀ r ∈ rows, (r.map y).sum=1) (ms : List LocalMove) :
    wordVal (productVal y) (ms.flatMap (move rows)) ≤ 0 := by
  induction ms with
  | nil => simp [wordVal]
  | cons m ms ih =>
    rw [List.flatMap_cons,wordVal_append]
    exact add_nonpos (nonpos_move rows y hy hr m) ih

theorem term_eq (d : ℕ → Finset (Fin n)) (x : Finset (Fin n) → ℝ) (g : RowPerm n) :
    (fun w => term x (w.map d) g) = productVal (fun p => x (label g (d p))) := by
  funext w
  simp [term,productVal,List.map_map,Function.comp_def]

theorem nonpos_mean_moves (d : ℕ → Finset (Fin n)) (x : Finset (Fin n) → ℝ) (hx : ∀ S, 0≤ x S)
    (rows : List (List ℕ)) (hr : ∀ g : RowPerm n, ∀ r∈rows, (r.map (fun p => x (label g (d p)))).sum=1)
    (ms : List LocalMove) :
    wordVal (fun w => mean x (w.map d)) (ms.flatMap (move rows)) ≤ 0 := by
  rw [mean_linear]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  apply sum_nonpos
  intro g _
  rw [term_eq]
  exact nonpos_moves rows _ (fun p => hx _) (hr g) ms

def bias (ss : List (List ℕ)) (scale baseline : ℤ) : WForm := ([], -baseline)::ss.map (fun w => (w,scale))

theorem eval_bias (ss : List (List ℕ)) (y : ℕ → ℝ) (scale baseline : ℤ) :
    wordVal (productVal y) (bias ss scale baseline) = (scale:ℝ)*coverSum y ss-baseline := by
  have h (ts : List (List ℕ)) : wordVal (productVal y) (ts.map (fun w => (w,scale))) = (scale:ℝ)*coverSum y ts := by
    induction ts with
    | nil => simp [wordVal,coverSum]
    | cons t ts ih =>
      change (scale:ℝ)*productVal y t + wordVal (productVal y) (ts.map (fun w => (w,scale))) =
        (scale:ℝ)*((t.map y).prod+coverSum y ts)
      rw [ih,mul_add] <;> rfl
  simp [bias,wordVal_cons,h,productVal]
  ring

theorem mean_bias_upper (d : ℕ → Finset (Fin n)) (x : Finset (Fin n) → ℝ)
    (ss : List (List ℕ)) (scale baseline : ℤ) (hscale : 0≤ scale) (B : ℝ)
    (h : ∀ g : RowPerm n, coverSum (fun p => x (label g (d p))) ss ≤ B) :
    wordVal (fun w => mean x (w.map d)) (bias ss scale baseline) ≤ (scale:ℝ)*B-baseline := by
  rw [mean_linear]
  have hp : 0 < (Fintype.card (RowPerm n):ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ ∑ _g : RowPerm n, ((scale:ℝ)*B-baseline) := by
      apply sum_le_sum
      intro g _
      rw [term_eq,eval_bias]
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left (h g) (by exact_mod_cast hscale)) _
    _ = _ := by simp <;> ring

end SymmetricSupportBound

namespace SymmetricSupportBound
open Finset TransversalMoments
open scoped Classical
variable {n : ℕ}

theorem covers_renamed (g : RowPerm n) (T : Finset (Finset (Fin n))) :
    ts1521_index_cover univ id (T.map g.finsetCongr.toEmbedding) ↔ ts1521_index_cover univ id T := by
  constructor
  · intro h i _
    obtain ⟨S,hS,hi⟩ := h (g i) (mem_univ _)
    obtain ⟨U,hU,rfl⟩ := mem_map.mp hS
    exact ⟨U,hU,by simpa using hi⟩
  · intro h i _
    obtain ⟨S,hS,hi⟩ := h (g.symm i) (mem_univ _)
    exact ⟨S.map g.toEmbedding,mem_map.mpr ⟨S,hS,rfl⟩,by simpa using hi⟩

theorem minimal_renamed (g : RowPerm n) (T : Finset (Finset (Fin n))) :
    (ts1521_index_cover univ id (T.map g.finsetCongr.toEmbedding) ∧
      ∀ U ⊂ T.map g.finsetCongr.toEmbedding, ¬ts1521_index_cover univ id U) ↔
    (ts1521_index_cover univ id T ∧ ∀ U ⊂ T, ¬ts1521_index_cover univ id U) := by
  rw [covers_renamed]
  apply and_congr_right
  intro _
  constructor
  · intro h U hU hu
    exact h _ (map_ssubset_map.mpr hU) ((covers_renamed _ _).mpr hu)
  · intro h V hV hv
    obtain ⟨U,rfl⟩ := g.finsetCongr.finsetCongr.surjective V
    exact h U (map_ssubset_map.mp hV) ((covers_renamed _ _).mp hv)

theorem psi_invariant (x : Finset (Fin n) → ℝ) (g : RowPerm n) :
    psi univ (fun S => x (label g S)) = psi univ x := by
  unfold psi
  rw [sum_filter,sum_filter]
  conv_rhs => rw [←g.finsetCongr.finsetCongr.sum_comp]
  apply sum_congr rfl
  intro T _
  simp only [Equiv.finsetCongr_apply,Finset.prod_map,Function.Embedding.coeFn_mk,Equiv.coe_toEmbedding]
  by_cases h : ts1521_index_cover univ id T ∧ ∀ U ⊂ T, ¬ts1521_index_cover univ id U
  · simp only [if_pos h,if_pos ((minimal_renamed g T).mpr h),label]
  · simp only [if_neg h,if_neg (fun h' => h ((minimal_renamed g T).mp h'))]

theorem row_renamed {C : Finset (Finset (Fin n))} (hC : ∀ g : RowPerm n, ∀ S, label g S∈C ↔ S∈C)
    (x : Finset (Fin n) → ℝ) (hr : ∀ i : Fin n, ∑ S ∈ C.filter (fun S => i∈S), x S=1)
    (g : RowPerm n) (i : Fin n) : ∑ S ∈ C.filter (fun S => i∈S), x (label g S)=1 := by
  have he : (C.filter (fun S => i∈S)).map g.finsetCongr.toEmbedding = C.filter (fun S => g i∈S) := by
    ext V
    obtain ⟨S,rfl⟩ := g.finsetCongr.surjective V
    change g.finsetCongr.toEmbedding S ∈ _ ↔ _
    constructor
    · intro h
      obtain ⟨U,hU,he⟩ := mem_map.mp h
      have hUS : U=S := g.finsetCongr.injective he
      subst U
      exact mem_filter.mpr ⟨(hC g S).mpr (mem_filter.mp hU).1,mem_map.mpr ⟨i,(mem_filter.mp hU).2,rfl⟩⟩
    · intro h
      have hi : g i ∈ S.map g.toEmbedding := (mem_filter.mp h).2
      exact mem_map.mpr ⟨S,mem_filter.mpr ⟨(hC g S).mp (mem_filter.mp h).1,by simpa using hi⟩,rfl⟩
  rw [←hr (g i),←he,sum_map]
  rfl
end SymmetricSupportBound

open Finset TransversalMoments SymmetricSupportBound

theorem transversal_symmetric_support_certificate_bound {n : ℕ} (d : ℕ → Finset (Fin n)) (reps : Array (List ℕ)) (perms : Array (RowPerm n))
    (x : Finset (Fin n) → ℝ) (hx : ∀ S, 0≤ x S ∧ x S≤ 1) (hzero : ∀ S T, S∪T=univ → x S*x T=0)
    (rows ss : List (List ℕ)) (scale baseline : ℤ) (scpos : 0≤ scale) (B : ℝ)
    (hrows : ∀ g : RowPerm n, ∀ r∈rows, (r.map (fun p => x (label g (d p)))).sum=1)
    (hobj : ∀ g : RowPerm n, coverSum (fun p => x (label g (d p))) ss ≤ B)
    (moves : List LocalMove) (hints : List Hint)
    (hcheck : checks d reps perms (bias ss scale baseline ++ moves.flatMap (move rows)) hints=true) :
    ((baseline+negativeMass (clean (project (bias ss scale baseline ++ moves.flatMap (move rows)) hints)):ℤ):ℝ)
      ≤ (scale:ℝ)*B := by
  let raw := bias ss scale baseline ++ moves.flatMap (move rows)
  let f (k : ℕ) := mean x (reps[k]!.map d)
  have h := value_lower f (fun k => mean_unit x hx _) (clean (project raw hints))
  rw [value_clean] at h
  change _ ≤ value (fun k : ℕ => mean x (reps[k]!.map d)) (project raw hints) at h
  rw [project_value d reps perms x hzero raw hints hcheck,wordVal_append] at h
  have h1 := mean_bias_upper d x ss scale baseline scpos B hobj
  have h2 := nonpos_mean_moves d x (fun S => (hx S).1) rows hrows moves
  dsimp only [raw] at h
  push_cast
  linarith
