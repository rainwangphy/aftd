import AFTD.Prelude

/-!
# condorcet_clock_variance_terminal

Topic: social_choice   Node: c5f0f8390e89

Provenance: helper lemma. OP-4157, IN-2719. See state/campaigns/condorcet_four_tools/clock_screen.md.

For a probability law of conditional terminal survival a with mean x, no smaller than the probability 1−p of erasure, suppose the mean fast mass and p times .58 to the fourth sum to at most .50015. Then the mean fourth power pays the fourth power of x plus 1.12 times the variance.
-/

theorem condorcet_clock_variance_terminal {Ω : Type*} [Fintype Ω]
    (w a : Ω → ℝ) (x p : ℝ)
    (prob : ∀ i, 0 ≤ w i) (sum : ∑ i, w i = 1) (mean : ∑ i, w i*a i = x)
    (pl : 0 ≤ p) (ph : p ≤ 1) (alive : ∀ i, 1-p ≤ a i)
    (budget : 1-x+p*(58/100)^4 ≤ 10003/20000) :
    x^4+(28/25)*∑ i, w i*(a i-x)^2 ≤ ∑ i, w i*a i^4 := by
  have hx_lower : 9997/20000 + p*(58/100)^4 ≤ x := by linarith [budget]
  have hpoint : ∀ i, (28/25 : ℝ) ≤ (a i)^2 + 2*(a i)*x + 3*x^2 := by
    intro i
    set d : ℝ := (58/100)^4 with hd
    set c : ℝ := 9997/20000 with hc
    set q : ℝ := 1 - p with hqdef
    set e : ℝ := c + d with hedef
    set r : ℝ := e - d*q with hrdef
    have hq0 : 0 ≤ q := by rw [hqdef]; linarith [pl]
    have hq1 : q ≤ 1 := by rw [hqdef]; linarith
    have hp_eq : p = 1 - q := by rw [hqdef]; ring
    have ha : q ≤ a i := by simpa [hqdef] using alive i
    have hhx : c + p*d ≤ x := by
      simp only [hc, hd]
      exact hx_lower
    have hdpos : 0 ≤ d := by rw [hd]; positivity
    have hcpos : 0 ≤ c := by rw [hc]; norm_num
    have hpd : p*d = d - d*q := by rw [hp_eq]; ring
    have hrx : r ≤ x := by
      rw [hrdef, hedef]
      linarith [hhx, hpd]
    have hdqle : d*q ≤ d := by
      simpa using mul_le_mul_of_nonneg_left hq1 hdpos
    have hr0 : 0 ≤ r := by
      rw [hrdef, hedef]
      linarith
    have h_a0 : 0 ≤ a i := le_trans hq0 ha
    have h1 : q*q ≤ (a i)*(a i) := mul_le_mul ha ha hq0 h_a0
    have h2 : q*r ≤ (a i)*x := mul_le_mul ha hrx hr0 h_a0
    have h3 : r*r ≤ x*x := mul_le_mul hrx hrx hr0 (le_trans hr0 hrx)
    have hA : 0 ≤ 2*e*(1 - 3*d) := by
      rw [hedef, hc, hd]; norm_num
    have hB : 0 ≤ 1 - 2*d + 3*d^2 := by
      rw [hd]; norm_num
    have h_expand : q^2 + 2*q*r + 3*r^2 - 3*e^2
        = (2*e*(1 - 3*d))*q + (1 - 2*d + 3*d^2)*q^2 := by
      rw [hrdef]; ring
    have ht1 : 0 ≤ (2*e*(1 - 3*d))*q := mul_nonneg hA hq0
    have ht2 : 0 ≤ (1 - 2*d + 3*d^2)*q^2 := mul_nonneg hB (sq_nonneg q)
    have hpoly : (3*e^2 : ℝ) ≤ q^2 + 2*q*r + 3*r^2 := by linarith
    have hbase : (28/25 : ℝ) ≤ 3*e^2 := by
      rw [hedef, hc, hd]
      norm_num
    have hsum : q^2 + 2*q*r + 3*r^2 ≤ (a i)^2 + 2*(a i)*x + 3*x^2 := by
      nlinarith [h1, h2, h3]
    exact le_trans hbase (le_trans hpoly hsum)
  have hfactor : ∀ i, (28/25)*(a i - x)^2 ≤
      a i^4 - x^4 - 4*x^3*(a i - x) := by
    intro i
    have hid : a i ^ 4 = x^4 + 4*x^3*(a i-x)
        + (a i - x)^2 * ((a i)^2 + 2*(a i)*x + 3*x^2) := by ring
    have hmul : (28/25)*(a i-x)^2
        ≤ (a i-x)^2 * ((a i)^2 + 2*(a i)*x + 3*x^2) := by
      calc
        (28/25)*(a i-x)^2 = (a i-x)^2*(28/25) := by ring
        _ ≤ (a i-x)^2 * ((a i)^2 + 2*(a i)*x + 3*x^2) :=
          mul_le_mul_of_nonneg_left (hpoint i) (sq_nonneg (a i - x))
    have hrew : a i^4 - x^4 - 4*x^3*(a i-x)
        = (a i - x)^2 * ((a i)^2 + 2*(a i)*x + 3*x^2) := by
      rw [hid]; ring
    rw [hrew]
    exact hmul
  have hweighted : ∑ i, w i * ((28/25)*(a i - x)^2)
      ≤ ∑ i, w i * (a i^4 - x^4 - 4*x^3*(a i - x)) := by
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hfactor i) (prob i)
  have hleft : ∑ i, w i * ((28/25)*(a i - x)^2)
      = (28/25) * ∑ i, w i * (a i - x)^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hwx : ∑ i, w i * x = x := by
    rw [← Finset.sum_mul, sum, one_mul]
  have hinner : ∑ i, w i * (a i - x) = 0 := by
    have hsplit : ∑ i, w i * (a i - x) = ∑ i, w i * a i - ∑ i, w i * x := by
      calc
        ∑ i, w i * (a i - x) = ∑ i, (w i * a i - w i * x) :=
          Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i, w i * a i - ∑ i, w i * x := by rw [Finset.sum_sub_distrib]
    rw [hsplit, mean, hwx]; ring
  have hthird : ∑ i, w i * (4*x^3*(a i - x)) = 0 := by
    have hterm : ∑ i, w i * (4*x^3*(a i - x))
        = 4*x^3 * ∑ i, w i * (a i - x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hterm, hinner]; ring
  have hright : ∑ i, w i * (a i^4 - x^4 - 4*x^3*(a i - x))
      = (∑ i, w i * a i^4) - x^4 := by
    have hsplit : ∑ i, w i * (a i^4 - x^4 - 4*x^3*(a i - x))
        = (∑ i, w i * a i^4 - ∑ i, w i * x^4)
          - ∑ i, w i * (4*x^3*(a i - x)) := by
      calc
        ∑ i, w i * (a i^4 - x^4 - 4*x^3*(a i - x))
            = ∑ i, (w i * a i^4 - w i * x^4
                - w i * (4*x^3*(a i - x))) :=
              Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i, w i * a i^4 - ∑ i, w i * x^4)
              - ∑ i, w i * (4*x^3*(a i - x)) := by
              rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hx4 : ∑ i, w i * x^4 = x^4 := by
      rw [← Finset.sum_mul, sum, one_mul]
    rw [hsplit, hx4, hthird]
    ring
  rw [hleft, hright] at hweighted
  have hfinal := add_le_add_left hweighted (x^4)
  have hrhs : x^4 + ((∑ i, w i * a i^4) - x^4)
      = ∑ i, w i * a i^4 := by ring
  simpa [hrhs, add_comm] using hfinal
