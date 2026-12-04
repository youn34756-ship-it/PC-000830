import Mathlib

open scoped BigOperators

namespace PC830Aux

/-- Exact total mass balance for the externally supplied consumer-resource
system, valid even for signed preference coefficients. This is an auxiliary
finite-dimensional identity, not the weak-disorder packing theorem. -/
theorem total_balance {I J : Type*} [Fintype I] [Fintype J]
    (C : I → J → ℝ) (N : I → ℝ) (R : J → ℝ) (m : ℝ)
    (hR : ∀ j, R j * (1 + ∑ i, N i * C i j) = 1)
    (hN : ∀ i, N i * ((∑ j, C i j * R j) - m) = 0) :
    m * (∑ i, N i) + (∑ j, R j) = (Fintype.card J : ℝ) := by
  classical
  have hn (i : I) : m * N i = ∑ j, N i * (C i j * R j) := by
    rw [← Finset.mul_sum]
    nlinarith only [hN i]
  calc
    m * (∑ i, N i) + (∑ j, R j)
        = (∑ i, ∑ j, N i * (C i j * R j)) + (∑ j, R j) := by
            rw [Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl (fun i _ => hn i)
    _ = (∑ j, ∑ i, N i * (C i j * R j)) + (∑ j, R j) := by
          rw [Finset.sum_comm]
    _ = ∑ j, R j * (1 + ∑ i, N i * C i j) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          have hmul : (∑ i, N i * (C i j * R j)) =
              R j * (∑ i, N i * C i j) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
          rw [hmul]
          ring
    _ = (Fintype.card J : ℝ) := by simp [hR]


/-- Deterministic upper bound on total abundance; the signs of the
preference coefficients are unrestricted. -/
theorem total_abundance_bound {I J : Type*} [Fintype I] [Fintype J]
    (C : I → J → ℝ) (N : I → ℝ) (R : J → ℝ) (m : ℝ)
    (hm : 0 < m) (hpos : ∀ j, 0 ≤ R j)
    (hR : ∀ j, R j * (1 + ∑ i, N i * C i j) = 1)
    (hN : ∀ i, N i * ((∑ j, C i j * R j) - m) = 0) :
    (∑ i, N i) ≤ (Fintype.card J : ℝ) / m := by
  have hb := total_balance C N R m hR hN
  have hr : 0 ≤ ∑ j, R j := Finset.sum_nonneg (fun j _ => hpos j)
  apply (le_div_iff₀ hm).2
  nlinarith only [hb, hr]

/-- The deterministic identity-plus-uniform preference matrix. -/
noncomputable def zeroPreference (M : ℕ) (i j : Fin M) : ℝ :=
  (if i = j then 1 else 0) + 1 / (M : ℝ)

/-- Equilibrium conditions written independently for the standalone
formalization. No official task sources are redistributed. -/
def Equilibrium {M : ℕ} (C : Fin M → Fin M → ℝ)
    (N R : Fin M → ℝ) : Prop :=
  (∀ j, 0 < R j ∧ R j * (1 + ∑ i, N i * C i j) = 1) ∧
  (∀ i, 0 ≤ N i ∧ (∑ j, C i j * R j) - 1 / 10 ≤ 0 ∧
    N i * ((∑ j, C i j * R j) - 1 / 10) = 0)

private theorem zeroPreference_col (M : ℕ) (hM : 0 < M) (j : Fin M) :
    (∑ i, zeroPreference M i j) = 2 := by
  classical
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
  unfold zeroPreference
  rw [Finset.sum_add_distrib]
  have hdiag : (∑ i : Fin M, if i = j then (1 : ℝ) else 0) = 1 := by simp
  rw [hdiag]
  norm_num [nsmul_eq_mul, hm]

private theorem zeroPreference_row (M : ℕ) (hM : 0 < M) (i : Fin M) :
    (∑ j, zeroPreference M i j) = 2 := by
  calc
    (∑ j, zeroPreference M i j) = ∑ j, zeroPreference M j i := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [zeroPreference, eq_comm]
    _ = 2 := zeroPreference_col M hM i

/-- At exactly zero disorder, all M species have the positive abundance
19/2, and all resource concentrations equal 1/20. This is not the
fixed-positive-disorder limit theorem. -/
theorem zero_disorder_equilibrium (M : ℕ) (hM : 0 < M) :
    Equilibrium (zeroPreference M)
      (fun _ => (19 : ℝ) / 2) (fun _ => (1 : ℝ) / 20) := by
  constructor
  · intro j
    constructor
    · norm_num
    · change (1 : ℝ) / 20 *
          (1 + ∑ i : Fin M, ((19 : ℝ) / 2) * zeroPreference M i j) = 1
      rw [← Finset.mul_sum, zeroPreference_col M hM j]
      norm_num
  · intro i
    have hsum :
        (∑ j : Fin M, zeroPreference M i j * ((1 : ℝ) / 20)) = 1 / 10 := by
      rw [← Finset.sum_mul, zeroPreference_row M hM i]
      norm_num
    constructor
    · norm_num
    constructor
    · rw [hsum]
      norm_num
    · rw [hsum]
      norm_num

noncomputable def packingFraction {M : ℕ} (N : Fin M → ℝ) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun i => 0 < N i)).card : ℝ) / (M : ℝ)

theorem zero_disorder_packing (M : ℕ) (hM : 0 < M) :
    packingFraction (fun _ : Fin M => (19 : ℝ) / 2) = 1 := by
  classical
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
  have hp : (0 : ℝ) < 19 / 2 := by norm_num
  simp [packingFraction, hp, hm]

/-- Continuous cutoff used to approximate the strict positive-abundance
indicator without incorrectly assuming continuity at zero. -/
noncomputable def softSupport (δ x : ℝ) : ℝ :=
  min 1 (max 0 (x / δ))

noncomputable def positiveIndicator (x : ℝ) : ℝ :=
  if 0 < x then 1 else 0

theorem softSupport_nonneg (δ x : ℝ) : 0 ≤ softSupport δ x := by
  unfold softSupport
  exact le_min (by norm_num) (le_max_left _ _)

theorem softSupport_le_indicator (δ x : ℝ) (hδ : 0 < δ) :
    softSupport δ x ≤ positiveIndicator x := by
  by_cases hx : 0 < x
  · simp only [positiveIndicator, if_pos hx, softSupport]
    exact min_le_left _ _
  · have hd : x / δ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hx) hδ.le
    simp [positiveIndicator, softSupport, hx, max_eq_left hd]

private theorem sum_positiveIndicator {M : ℕ} (x : Fin M → ℝ) :
    (∑ i, positiveIndicator (x i)) =
      ((Finset.univ.filter (fun i => 0 < x i)).card : ℝ) := by
  classical
  calc
    (∑ i, positiveIndicator (x i)) =
        ∑ i ∈ Finset.univ.filter (fun i => 0 < x i), (1 : ℝ) := by
          simp only [Finset.sum_filter, positiveIndicator]
    _ = _ := by simp

/-- Finite support squeeze underlying Section 5 of PROOF.md.
Both abundance and invasion-slack cutoffs are needed: abundance
convergence alone does not establish convergence of exact support. -/
theorem support_sandwich {M : ℕ} (N s : Fin M → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hcomp : ∀ i, N i * s i = 0) :
    (∑ i, softSupport δ (N i)) ≤
      ((Finset.univ.filter (fun i => 0 < N i)).card : ℝ) ∧
    ((Finset.univ.filter (fun i => 0 < N i)).card : ℝ) ≤
      (M : ℝ) - (∑ i, softSupport δ (s i)) := by
  classical
  have hN : (∑ i, softSupport δ (N i)) ≤ ∑ i, positiveIndicator (N i) :=
    Finset.sum_le_sum (fun i _ => softSupport_le_indicator δ (N i) hδ)
  have hs : (∑ i, softSupport δ (s i)) ≤ ∑ i, positiveIndicator (s i) :=
    Finset.sum_le_sum (fun i _ => softSupport_le_indicator δ (s i) hδ)
  have hpt (i : Fin M) : positiveIndicator (N i) + positiveIndicator (s i) ≤ 1 := by
    by_cases hn : 0 < N i
    · have hsn : ¬ 0 < s i := by
        intro hsp
        exact (ne_of_gt (mul_pos hn hsp)) (hcomp i)
      simp [positiveIndicator, hn, hsn]
    · by_cases hsp : 0 < s i <;> simp [positiveIndicator, hn, hsp]
  have htotal :
      (∑ i, positiveIndicator (N i)) + (∑ i, positiveIndicator (s i)) ≤
        (M : ℝ) := by
    rw [← Finset.sum_add_distrib]
    calc
      (∑ i, (positiveIndicator (N i) + positiveIndicator (s i))) ≤
          ∑ _i : Fin M, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hpt i)
      _ = _ := by simp
  rw [← sum_positiveIndicator]
  exact ⟨hN, by linarith only [htotal, hs]⟩

/-- The exact support bound in normalized form. -/
theorem normalized_support_sandwich {M : ℕ} (hM : 0 < M)
    (N s : Fin M → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hcomp : ∀ i, N i * s i = 0) :
    (∑ i, softSupport δ (N i)) / (M : ℝ) ≤ packingFraction N ∧
    packingFraction N ≤ 1 - (∑ i, softSupport δ (s i)) / (M : ℝ) := by
  classical
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  obtain ⟨hlo, hhi⟩ := support_sandwich N s δ hδ hcomp
  unfold packingFraction
  constructor
  · exact div_le_div_of_nonneg_right hlo hm.le
  · calc
      ((Finset.univ.filter (fun i => 0 < N i)).card : ℝ) / (M : ℝ) ≤
          ((M : ℝ) - ∑ i, softSupport δ (s i)) / (M : ℝ) :=
        div_le_div_of_nonneg_right hhi hm.le
      _ = 1 - (∑ i, softSupport δ (s i)) / (M : ℝ) := by
        rw [sub_div, div_self hm.ne']

open Filter MeasureTheory
open scoped Topology ENNReal

/-- Abstract probability squeeze for exact support recovery. The two
cutoff averages converge separately in measure to constants. If the
population expectations approximate complementary probabilities,
the intervening packing fraction converges in measure, even though
its defining strict-positive indicator is discontinuous.

This proves the probability transfer in Section 5 of PROOF.md under
its explicit cutoff-convergence and population-limit hypotheses.
It does not prove the Gaussian localization hypotheses themselves. -/
theorem packing_converges_in_measure_of_cutoffs
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (l : Filter ι)
    (packing : ι → Ω → ℝ)
    (lower slack : ℝ → ι → Ω → ℝ)
    (A B : ℝ → ℝ) (ρ : ℝ)
    (hSandwich : ∀ δ > 0, ∀ i ω,
      lower δ i ω ≤ packing i ω ∧ packing i ω ≤ 1 - slack δ i ω)
    (hLower : ∀ δ > 0,
      TendstoInMeasure μ (lower δ) l (fun _ => A δ))
    (hSlack : ∀ δ > 0,
      TendstoInMeasure μ (slack δ) l (fun _ => B δ))
    (hClose : ∀ ε > 0, ∃ δ > 0,
      ρ - ε < A δ ∧ 1 - ρ - ε < B δ) :
    TendstoInMeasure μ packing l (fun _ => ρ) := by
  apply (tendstoInMeasure_iff_dist).2
  intro ε hε
  have he : 0 < ε / 2 := by linarith
  obtain ⟨δ, hδ, ha, hb⟩ := hClose (ε / 2) he
  have hl := (tendstoInMeasure_iff_dist.1 (hLower δ hδ)) (ε / 2) he
  have hs := (tendstoInMeasure_iff_dist.1 (hSlack δ hδ)) (ε / 2) he
  have hlim : Tendsto (fun i =>
      μ {ω | ε / 2 ≤ dist (lower δ i ω) (A δ)} +
      μ {ω | ε / 2 ≤ dist (slack δ i ω) (B δ)}) l (𝓝 0) := by
    simpa using hl.add hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hlim (fun _ => zero_le _)
  intro i
  calc
    μ {ω | ε ≤ dist (packing i ω) ρ} ≤
      μ ({ω | ε / 2 ≤ dist (lower δ i ω) (A δ)} ∪
         {ω | ε / 2 ≤ dist (slack δ i ω) (B δ)}) := by
      apply measure_mono
      intro ω hω
      change ε ≤ dist (packing i ω) ρ at hω
      change ε / 2 ≤ dist (lower δ i ω) (A δ) ∨
        ε / 2 ≤ dist (slack δ i ω) (B δ)
      by_cases h1 : ε / 2 ≤ dist (lower δ i ω) (A δ)
      · exact Or.inl h1
      by_cases h2 : ε / 2 ≤ dist (slack δ i ω) (B δ)
      · exact Or.inr h2
      exfalso
      have h1' : |lower δ i ω - A δ| < ε / 2 := by
        simpa [Real.dist_eq] using lt_of_not_ge h1
      have h2' : |slack δ i ω - B δ| < ε / 2 := by
        simpa [Real.dist_eq] using lt_of_not_ge h2
      obtain ⟨hlo, hhi⟩ := hSandwich δ hδ i ω
      have habs : |packing i ω - ρ| < ε := abs_lt.mpr
        ⟨by linarith only [(abs_lt.mp h1').1, ha, hlo],
         by linarith only [(abs_lt.mp h2').1, hb, hhi]⟩
      exact (not_lt_of_ge hω) (by simpa [Real.dist_eq] using habs)
    _ ≤ _ := measure_union_le _ _

#print axioms total_balance
#print axioms total_abundance_bound
#print axioms zero_disorder_equilibrium
#print axioms zero_disorder_packing
#print axioms softSupport_nonneg
#print axioms softSupport_le_indicator
#print axioms support_sandwich
#print axioms normalized_support_sandwich
#print axioms packing_converges_in_measure_of_cutoffs

end PC830Aux
