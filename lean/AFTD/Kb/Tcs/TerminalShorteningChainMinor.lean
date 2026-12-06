import AFTD.Prelude

/-!
# terminal_shortening_chain_minor

Topic: graphs   Node: 57895490910d

Provenance: helper lemma. Terminal inclusion and ordered prefix tests for OP-2803, Appendix L of arXiv:2612.02091v1.

In the explicit eleven-vertex six-terminal tree with pendant lengths 2,1,1,2,1,1 and internal splits 012|345 and 34|0125, the single terminal-subset incidence histograms at representatives 0 and 4 sum to those at 3 and 5 at every cardinality and span. After doubling the lengths and shortening one of the five inequivalent pendant arms by one edge, five specified nested-subset cardinality-and-span tests distinguish all five candidate columns by rational linear independence.
-/

open Finset

def terminalExampleArmLength : Fin 6 → ℕ := ![2,1,1,2,1,1]
def terminalExampleCut (s A : Finset (Fin 6)) : ℕ := if (s ∩ A).Nonempty ∧ (s \ A).Nonempty then 1 else 0

def terminalExampleSpan (s : Finset (Fin 6)) : ℕ :=
  (∑ i, terminalExampleArmLength i * terminalExampleCut s {i}) + terminalExampleCut s {0,1,2} + terminalExampleCut s {3,4}

def terminalExampleIncidence (i : Fin 6) (n d : ℕ) : ℕ :=
  (univ.filter fun s : Finset (Fin 6) => i∈s ∧ s.card=n ∧ terminalExampleSpan s=d).card

def terminalExampleShortSpan (i : Fin 6) (s : Finset (Fin 6)) : ℕ :=
  2*terminalExampleSpan s - if 2 ≤ s.card ∧ i∈s then 1 else 0

def terminalExampleChainCount (i : Fin 6) (n d m e : ℕ) : ℕ :=
  ∑ s ∈ (univ : Finset (Finset (Fin 6))).filter (fun s => s.card=m ∧ terminalExampleShortSpan i s=e),
    (s.powerset.filter (fun u => u.card=n ∧ terminalExampleShortSpan i u=d)).card

def terminalExampleReps : Fin 5 → Fin 6 := ![0,1,3,4,5]

def terminalExampleRows : Fin 5 → ℕ × ℕ × ℕ × ℕ := ![(2,3,3,9),(2,4,3,9),(2,4,3,11),(2,4,3,7),(2,4,4,15)]

def terminalExampleMatrix (i j : Fin 5) : ℕ :=
  let z := terminalExampleRows i
  terminalExampleChainCount (terminalExampleReps j) z.1 z.2.1 z.2.2.1 z.2.2.2

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in

open Finset SimpleGraph in
theorem terminal_shortening_chain_minor (n d : ℕ) :
    terminalExampleIncidence 0 n d+terminalExampleIncidence 4 n d=terminalExampleIncidence 3 n d+terminalExampleIncidence 5 n d ∧
    ∀ w : Fin 5 → ℚ, (∀ i, (∑ j, (terminalExampleMatrix i j:ℚ)*w j)=0) → ∀ j,w j=0 := by
  constructor
  · have hb : ∀ s : Finset (Fin 6),terminalExampleSpan s ≤ 10 := by decide +kernel
    have exact_ : ∀ k : Fin 7, ∀ l : Fin 11,
        terminalExampleIncidence 0 k l+terminalExampleIncidence 4 k l=terminalExampleIncidence 3 k l+terminalExampleIncidence 5 k l := by decide +kernel
    by_cases h : n<7 ∧ d<11
    · exact exact_ ⟨n,h.1⟩ ⟨d,h.2⟩
    · have vanish (i) : terminalExampleIncidence i n d=0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro s hs
        have hh := (mem_filter.mp hs).2
        have hn : s.card ≤ 6 := by simpa using card_le_univ s
        have := hb s
        omega
      simp [vanish]
  · have cert : ∀ i j : Fin 5, terminalExampleMatrix i j =
        ![![0,1,0,0,0],![0,0,0,1,0],![0,0,1,0,0],![1,0,0,0,1],![1,0,1,0,0]] i j := by decide +kernel
    intro w h
    have eqs := fun i => h i
    simp only [cert,Fin.sum_univ_succ] at eqs
    have h0 := eqs 0
    have h1 := eqs 1
    have h2 := eqs 2
    have h3 := eqs 3
    have h4 := eqs 4
    norm_num [Fin.succ] at h0 h1 h2 h3 h4
    intro j
    fin_cases j <;> simp_all <;> linarith
