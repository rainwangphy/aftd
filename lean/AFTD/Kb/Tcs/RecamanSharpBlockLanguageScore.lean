import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanProgramAllSuffixWitnesses
import AFTD.Kb.Tcs.RecamanSharpSignBlock

/-!
# recaman_sharp_block_language_score

Topic: combinatorics   Node: d1b4ea778b8e

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1 §7; finite sign walks and exact witness windows.

Any finite concatenation of the two sharp blocks has as many witnessed up-steps, counted by its signed suffix test, as down-steps.
-/

namespace RecamanSharp


def query (p : List Bool) : Bool :=
  p.tails.any (fun y => decide (RecamanProgram.sig y=(1,-1)))

theorem query_true (p : List Bool) : query p=true ↔
    ∃ y : List Bool, y <:+ p ∧ RecamanProgram.sig y=(1,-1) := by
  simp [query,List.any_eq_true]

def score (p w : List Bool) : ℕ := ∑ i ∈ Finset.range w.length,
  if w[i]?.getD false && query (p++w.take i) then 1 else 0

theorem score_append (p x y : List Bool) :
    score p (x++y)=score p x+score (p++x) y := by
  unfold score
  rw [List.length_append,Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [List.getElem?_append_left h,List.take_append,Nat.sub_eq_zero_of_le h.le]
    simp
  · apply Finset.sum_congr rfl
    intro i _
    rw [List.getElem?_append_right (show x.length≤ x.length+i by omega),
      List.take_append,List.take_of_length_le (show x.length≤ x.length+i by omega)]
    simp [List.append_assoc]

def profiles : List (ℤ × ℤ) := [(0,0),(1,0),(2,0),(2,1),(3,2),(3,3),(3,4)]
def allowed (z : ℤ × ℤ) : Prop := 4≤ z.1 ∨ z∈profiles
instance (z : ℤ × ℤ) : Decidable (allowed z) := by unfold allowed; infer_instance
def valid (p : List Bool) : Prop := ∀ y : List Bool, y <:+ p → allowed (RecamanProgram.sig y)
def extend (z : ℤ × ℤ) (w : List Bool) : ℤ × ℤ :=
  (z.1+(RecamanProgram.sig w).1,z.2+(RecamanProgram.sig w).2+(w.length:ℤ)*z.1)

theorem decomp {p x y : List Bool} (h : y <:+ p++x) :
    y <:+ x ∨ ∃ z : List Bool, z <:+ p ∧ y=z++x := by
  obtain ⟨l,e⟩ := h
  rcases List.append_eq_append_iff.mp e with ⟨z,hp,hy⟩ | ⟨z,_,hx⟩
  · exact Or.inr ⟨z,⟨l,hp.symm⟩,hy⟩
  · exact Or.inl ⟨z,hx.symm⟩

theorem valid_empty : valid [] := by
  intro y hy
  have e : y=[] := by simpa using hy
  subst y; decide

theorem valid_block (p : List Bool) (hp : valid p) (b : Bool) :
    valid (p++recaman_sharp_sign_block b) := by
  let x := recaman_sharp_sign_block b
  have rise : 2≤ (RecamanProgram.sig x).1 := by cases b <;> decide
  have tails : x.tails.all (fun z => decide (allowed (RecamanProgram.sig z)))=true := by cases b <;> decide
  have extendOK : profiles.all (fun z => decide (allowed (extend z x)))=true := by cases b <;> decide
  intro y hy
  rcases decomp (p:=p) (x:=x) hy with h | ⟨z,hz,rfl⟩
  · exact of_decide_eq_true (List.all_eq_true.mp tails y ((List.mem_tails _ _).mpr h))
  · have e : RecamanProgram.sig (z++x)=extend (RecamanProgram.sig z) x := RecamanProgram.append z x
    rw [e]
    rcases hp z hz with high | small
    · left; change 4≤ (RecamanProgram.sig z).1+(RecamanProgram.sig x).1; omega
    · exact of_decide_eq_true (List.all_eq_true.mp extendOK _ small)

theorem separate (p x : List Bool) (hp : valid p) (floor : -2≤ (RecamanProgram.sig x).1)
    (safe : profiles.all (fun z => decide (extend z x=(1,-1) → query x=true))=true) :
    query (p++x)=query x := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro yes
    obtain ⟨y,hy,hit⟩ := (query_true _).mp yes
    rcases decomp hy with h | ⟨z,hz,rfl⟩
    · exact (query_true _).mpr ⟨y,h,hit⟩
    · have e : extend (RecamanProgram.sig z) x=(1,-1) := (RecamanProgram.append z x).symm.trans hit
      rcases hp z hz with high | small
      · have a := congrArg Prod.fst e
        change (RecamanProgram.sig z).1+(RecamanProgram.sig x).1=1 at a; omega
      · exact (of_decide_eq_true (List.all_eq_true.mp safe _ small)) e
  · intro yes
    obtain ⟨y,⟨l,e⟩,hit⟩ := (query_true _).mp yes
    exact (query_true _).mpr ⟨y,⟨p++l,by simp only [List.append_assoc,e]⟩,hit⟩

theorem block_score (p : List Bool) (hp : valid p) (b : Bool) :
    score p (recaman_sharp_sign_block b) = (recaman_sharp_sign_block b).count false := by
  let x := recaman_sharp_sign_block b
  have checked : ∀ i : Fin x.length, x[i.val]?.getD false=true →
      -2≤ (RecamanProgram.sig (x.take i.val)).1 ∧ profiles.all
        (fun z => decide (extend z (x.take i.val)=(1,-1) → query (x.take i.val)=true))=true := by
    cases b <;> decide
  have eq : score p x=score [] x := by
    unfold score; apply Finset.sum_congr rfl; intro k hk
    by_cases yes : x[k]?.getD false=true
    · have h := checked ⟨k,Finset.mem_range.mp hk⟩ yes
      rw [separate p (x.take k) hp h.1 h.2,List.nil_append]
    · have no : x[k]?.getD false=false := Bool.eq_false_iff.mpr yes
      simp [no]
  have exactCount : score [] x=x.count false := by cases b <;> decide
  exact eq.trans exactCount

theorem monoid_score (bs p : List Bool) (hp : valid p) :
    score p (bs.flatMap recaman_sharp_sign_block)=(bs.flatMap recaman_sharp_sign_block).count false := by
  induction bs generalizing p with
  | nil => simp [score]
  | cons b bs ih =>
    simp only [List.flatMap_cons,List.count_append,score_append]
    rw [block_score p hp b,ih _ (valid_block p hp b)]

end RecamanSharp

theorem recaman_sharp_block_language_score (blocks : List Bool) :
    RecamanSharp.score [] (blocks.flatMap recaman_sharp_sign_block) = (blocks.flatMap recaman_sharp_sign_block).count false := by
  exact RecamanSharp.monoid_score blocks [] RecamanSharp.valid_empty
