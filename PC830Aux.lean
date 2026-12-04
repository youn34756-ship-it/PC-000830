import Mathlib

section
open scoped BigOperators Topology
open Filter MeasureTheory ProbabilityTheory

-- Original checker-facing definitions, kept definitionally identical.
namespace PC000830

noncomputable def gaussianMatrixLaw (M : ℕ) : Measure ((Fin M × Fin M) → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)

noncomputable def preferenceMatrix {M : ℕ} (σ : ℝ) (z : (Fin M × Fin M) → ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  fun i α => (if i = α then 1 else 0) + 1 / (M : ℝ) + σ / Real.sqrt M * z (i, α)

noncomputable def growthRate {M : ℕ} (C : Matrix (Fin M) (Fin M) ℝ)
    (R : Fin M → ℝ) (i : Fin M) : ℝ :=
  (∑ α, C i α * R α) - 1 / 10

def UninvadableEquilibrium {M : ℕ} (C : Matrix (Fin M) (Fin M) ℝ)
    (N R : Fin M → ℝ) : Prop :=
  (∀ α, 0 < R α ∧ R α * (1 + ∑ i, N i * C i α) = 1) ∧
  (∀ i, 0 ≤ N i ∧ growthRate C R i ≤ 0 ∧ N i * growthRate C R i = 0)

noncomputable def packingRatio {M : ℕ} (N : Fin M → ℝ) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun i => 0 < N i)).card : ℝ) / (M : ℝ)

def packingEvent (M : ℕ) (σ ρ ε : ℝ) : Set ((Fin M × Fin M) → ℝ) :=
  {z | let C := preferenceMatrix σ z
       C.det ≠ 0 ∧
         ∃ N R, UninvadableEquilibrium C N R ∧ |packingRatio N - ρ| < ε}

end PC000830
end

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
    tendsto_const_nhds hlim (fun _ => zero_le)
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

/-- Resource stationarity written without a logarithm. -/
theorem equilibrium_load {M : ℕ} {C : Fin M → Fin M → ℝ}
    {N R : Fin M → ℝ} (h : Equilibrium C N R) (j : Fin M) :
    (∑ i, N i * C i j) = 1 / R j - 1 := by
  have hR := (h.1 j).1
  have he := (h.1 j).2
  have hd : 1 / R j = 1 + ∑ i, N i * C i j := by
    apply (div_eq_iff hR.ne').2
    rw [mul_comm]
    exact he.symm
  linarith

/-- Resource concentrations are unique among complementarity equilibria,
even for signed preference matrices. This proof uses only the finite
equations, not existence or an imported convex-duality theorem. -/
theorem equilibrium_resource_unique {M : ℕ} (C : Fin M → Fin M → ℝ)
    (N R N' R' : Fin M → ℝ)
    (h : Equilibrium C N R) (h' : Equilibrium C N' R') : R = R' := by
  classical
  have hspecies (i : Fin M) :
      0 ≤ (N i - N' i) * (∑ j, C i j * (R j - R' j)) := by
    obtain ⟨hn, hg, hc⟩ := h.2 i
    obtain ⟨hn', hg', hc'⟩ := h'.2 i
    have hcross := mul_nonpos_of_nonneg_of_nonpos hn hg'
    have hcross' := mul_nonpos_of_nonneg_of_nonpos hn' hg
    rw [show (∑ j, C i j * (R j - R' j)) =
      (∑ j, C i j * R j) - (∑ j, C i j * R' j) by
        simp only [mul_sub, Finset.sum_sub_distrib]]
    nlinarith only [hc, hc', hcross, hcross']
  have hload (j : Fin M) :
      (∑ i, (N i - N' i) * C i j) = 1 / R j - 1 / R' j := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [equilibrium_load h j, equilibrium_load h' j]
    ring
  have hswap :
      (∑ i, (N i - N' i) * (∑ j, C i j * (R j - R' j))) =
        ∑ j, (R j - R' j) * (1 / R j - 1 / R' j) := by
    calc
      (∑ i, (N i - N' i) * (∑ j, C i j * (R j - R' j))) =
          ∑ i, ∑ j, (N i - N' i) * (C i j * (R j - R' j)) := by
        simp only [Finset.mul_sum]
      _ = ∑ j, ∑ i, (N i - N' i) * (C i j * (R j - R' j)) :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← hload j, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  have hformula (j : Fin M) :
      (R j - R' j) * (1 / R j - 1 / R' j) =
        -(R j - R' j)^2 / (R j * R' j) := by
    have hp := (h.1 j).1.ne'
    have hp' := (h'.1 j).1.ne'
    field_simp [hp, hp'] <;> ring
  have hpoint (j : Fin M) :
      (R j - R' j) * (1 / R j - 1 / R' j) ≤ 0 := by
    rw [hformula]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (mul_pos (h.1 j).1 (h'.1 j).1).le
  have htot : (∑ j, (R j - R' j) * (1 / R j - 1 / R' j)) = 0 := by
    apply le_antisymm (Finset.sum_nonpos (fun j _ => hpoint j))
    rw [← hswap]
    exact Finset.sum_nonneg (fun i _ => hspecies i)
  have hneg : (∑ j, -((R j - R' j) * (1 / R j - 1 / R' j))) = 0 := by
    rw [Finset.sum_neg_distrib, htot, neg_zero]
  funext j
  have hsingle :
      -((R j - R' j) * (1 / R j - 1 / R' j)) ≤
        ∑ k, -((R k - R' k) * (1 / R k - 1 / R' k)) :=
    Finset.single_le_sum (f := fun k =>
      -((R k - R' k) * (1 / R k - 1 / R' k)))
      (fun k _ => neg_nonneg.mpr (hpoint k)) (Finset.mem_univ j)
  rw [hneg] at hsingle
  have heq : (R j - R' j) * (1 / R j - 1 / R' j) = 0 :=
    le_antisymm (hpoint j) (by linarith only [hsingle])
  rw [hformula] at heq
  have hsq : (R j - R' j)^2 = 0 := by
    have hn := (div_eq_iff (mul_ne_zero (h.1 j).1.ne' (h'.1 j).1.ne')).1 heq
    linarith only [hn]
  have hm : (R j - R' j) * (R j - R' j) = 0 := by
    simpa [pow_two] using hsq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).elim id id)

/-- If the transpose preference map is injective, both consumers and
resources are unique. This is conditional on the deterministic
invertibility property, not an assumption about Gaussian convergence. -/
theorem equilibrium_unique_of_injective {M : ℕ} (C : Fin M → Fin M → ℝ)
    (hinj : Function.Injective (fun x : Fin M → ℝ =>
      fun j : Fin M => ∑ i, x i * C i j))
    (N R N' R' : Fin M → ℝ)
    (h : Equilibrium C N R) (h' : Equilibrium C N' R') :
    N = N' ∧ R = R' := by
  have hr := equilibrium_resource_unique C N R N' R' h h'
  refine ⟨hinj ?_, hr⟩
  funext j
  change (∑ i, N i * C i j) = ∑ i, N' i * C i j
  rw [equilibrium_load h j, equilibrium_load h' j, hr]


open scoped InnerProductSpace

/-- Covariance difference of the scalar-augmented primary Gaussian
process and the auxiliary process in Section 2 of PROOF.md. This is
the algebraic identity used in Gordon's comparison argument; it
does not yet establish the Gaussian comparison theorem. -/
theorem gordon_covariance_factorization {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (r r' : E) (n n' : F) :
    ⟪r, r'⟫_ℝ * ⟪n, n'⟫_ℝ +
      (‖r‖ * ‖r'‖) * (‖n‖ * ‖n'‖) -
      ((‖r‖ * ‖r'‖) * ⟪n, n'⟫_ℝ +
        (‖n‖ * ‖n'‖) * ⟪r, r'⟫_ℝ) =
    (‖r‖ * ‖r'‖ - ⟪r, r'⟫_ℝ) *
      (‖n‖ * ‖n'‖ - ⟪n, n'⟫_ℝ) := by
  ring

theorem gordon_covariance_nonneg {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (r r' : E) (n n' : F) :
    0 ≤ ⟪r, r'⟫_ℝ * ⟪n, n'⟫_ℝ +
      (‖r‖ * ‖r'‖) * (‖n‖ * ‖n'‖) -
      ((‖r‖ * ‖r'‖) * ⟪n, n'⟫_ℝ +
        (‖n‖ * ‖n'‖) * ⟪r, r'⟫_ℝ) := by
  rw [gordon_covariance_factorization]
  exact mul_nonneg (sub_nonneg.mpr (real_inner_le_norm r r'))
    (sub_nonneg.mpr (real_inner_le_norm n n'))

/-- The same covariance difference vanishes if either vector index
is fixed. This is also valid if deterministic slack coordinates
are attached to either index. -/
theorem gordon_covariance_same_left {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (r : E) (n n' : F) :
    ⟪r, r⟫_ℝ * ⟪n, n'⟫_ℝ +
      (‖r‖ * ‖r‖) * (‖n‖ * ‖n'‖) -
      ((‖r‖ * ‖r‖) * ⟪n, n'⟫_ℝ +
        (‖n‖ * ‖n'‖) * ⟪r, r⟫_ℝ) = 0 := by
  rw [gordon_covariance_factorization, real_inner_self_eq_norm_sq, pow_two,
    sub_self, zero_mul]

theorem gordon_covariance_same_right {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (r r' : E) (n : F) :
    ⟪r, r'⟫_ℝ * ⟪n, n⟫_ℝ +
      (‖r‖ * ‖r'‖) * (‖n‖ * ‖n‖) -
      ((‖r‖ * ‖r'‖) * ⟪n, n⟫_ℝ +
        (‖n‖ * ‖n‖) * ⟪r, r'⟫_ℝ) = 0 := by
  rw [gordon_covariance_factorization, real_inner_self_eq_norm_sq, pow_two,
    sub_self, mul_zero]

/-- The squared distance to the matching-norm point on a nonnegative
ray is controlled exactly by the Cauchy--Schwarz deficit. This is the
Hilbert-space identity underlying the reversed saddle localization
in Sections 3.4 and 4.2. -/
theorem ray_distance_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n x : E) (hp : 0 < ‖n‖) :
    ‖x - (‖x‖ / ‖n‖) • n‖ ^ 2 =
      2 * ‖x‖ * (‖x‖ - ⟪n, x⟫_ℝ / ‖n‖) := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (norm_nonneg _) hp.le),
    real_inner_smul_right, real_inner_comm x n]
  field_simp [hp.ne'] <;> ring

/-- Probability-transfer part of the restricted min-max argument,
Section 4.3. A positive restricted auxiliary gap and a one-sided
comparison imply that primary optimizers are not in the bad set
with probability tending to one, provided the unrestricted primary
value converges. The one-sided comparison and the auxiliary gap
are explicit hypotheses and are NOT asserted as proven here. -/
theorem restricted_minmax_localization
    {Ω Ξ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) (l : Filter ι)
    (P Pbad : ι → Ω → ℝ) (Abad : ι → Ξ → ℝ)
    (bad : ι → Ω → Prop) (V gap : ℝ) (hg : 0 < gap)
    (hP : TendstoInMeasure μ P l (fun _ => V))
    (hEq : ∀ i ω, bad i ω → Pbad i ω = P i ω)
    (hCompare : ∀ i,
      μ {ω | Pbad i ω < V + gap} ≤
        2 * ν {ξ | Abad i ξ ≤ V + gap})
    (hGap : Tendsto (fun i => ν {ξ | Abad i ξ ≤ V + gap}) l (𝓝 0)) :
    Tendsto (fun i => μ {ω | bad i ω}) l (𝓝 0) := by
  have htail := (tendstoInMeasure_iff_dist.1 hP) gap hg
  have hlim : Tendsto (fun i =>
      (ν {ξ | Abad i ξ ≤ V + gap} + ν {ξ | Abad i ξ ≤ V + gap}) +
        μ {ω | gap ≤ dist (P i ω) V}) l (𝓝 0) := by
    simpa using (hGap.add hGap).add htail
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hlim (fun _ => zero_le)
  intro i
  calc
    μ {ω | bad i ω} ≤
      μ ({ω | Pbad i ω < V + gap} ∪ {ω | gap ≤ dist (P i ω) V}) := by
        apply measure_mono
        intro ω hω
        change bad i ω at hω
        change Pbad i ω < V + gap ∨ gap ≤ dist (P i ω) V
        by_cases h : Pbad i ω < V + gap
        · exact Or.inl h
        · right
          have hp : V + gap ≤ P i ω := by
            simpa [hEq i ω hω] using le_of_not_gt h
          rw [Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ P i ω - V)]
          linarith
    _ ≤ μ {ω | Pbad i ω < V + gap} +
        μ {ω | gap ≤ dist (P i ω) V} := measure_union_le _ _
    _ ≤ (ν {ξ | Abad i ξ ≤ V + gap} + ν {ξ | Abad i ξ ≤ V + gap}) +
        μ {ω | gap ≤ dist (P i ω) V} := by
      exact add_le_add (by simpa only [two_mul] using hCompare i) le_rfl

/-- Explicit numerical inequality used in Section 6; the analytic
Gaussian-tail and variational bounds leading to these constants
remain separate obligations. -/
theorem weak_disorder_error_margin (σ : ℝ)
    (hσ : σ ≤ 1 / 10000000) :
    (19 / 2 : ℝ) * 12 * σ + (3 / 40) *
      (100 * σ + 2500 * (1 / 1000000000)) < 1 / 51200 := by
  linarith only [hσ]


/-- The support squeeze on varying probability spaces. The official
target uses a different matrix space for each system size, so a
fixed-space TendstoInMeasure theorem alone is not enough. -/
theorem packing_bad_probability_of_cutoffs
    {ι : Type*} (Ω : ι → Type*) [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) (l : Filter ι)
    (packing : ∀ i, Ω i → ℝ)
    (lower slack : ℝ → ∀ i, Ω i → ℝ)
    (A B : ℝ → ℝ) (ρ : ℝ)
    (hSandwich : ∀ δ > 0, ∀ i ω,
      lower δ i ω ≤ packing i ω ∧ packing i ω ≤ 1 - slack δ i ω)
    (hLower : ∀ δ > 0, ∀ ε > 0,
      Tendsto (fun i => μ i {ω | ε ≤ |lower δ i ω - A δ|}) l (𝓝 0))
    (hSlack : ∀ δ > 0, ∀ ε > 0,
      Tendsto (fun i => μ i {ω | ε ≤ |slack δ i ω - B δ|}) l (𝓝 0))
    (hClose : ∀ ε > 0, ∃ δ > 0,
      ρ - ε < A δ ∧ 1 - ρ - ε < B δ) :
    ∀ ε > 0, Tendsto (fun i => μ i {ω | ε ≤ |packing i ω - ρ|}) l (𝓝 0) := by
  intro ε hε
  have he : 0 < ε / 2 := by linarith
  obtain ⟨δ, hδ, ha, hb⟩ := hClose (ε / 2) he
  have hl := hLower δ hδ (ε / 2) he
  have hs := hSlack δ hδ (ε / 2) he
  have hlim : Tendsto (fun i =>
      μ i {ω | ε / 2 ≤ |lower δ i ω - A δ|} +
      μ i {ω | ε / 2 ≤ |slack δ i ω - B δ|}) l (𝓝 0) := by
    simpa using hl.add hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hlim (fun _ => zero_le)
  intro i
  calc
    μ i {ω | ε ≤ |packing i ω - ρ|} ≤
      μ i ({ω | ε / 2 ≤ |lower δ i ω - A δ|} ∪
         {ω | ε / 2 ≤ |slack δ i ω - B δ|}) := by
      apply measure_mono
      intro ω hω
      change ε ≤ |packing i ω - ρ| at hω
      change ε / 2 ≤ |lower δ i ω - A δ| ∨
        ε / 2 ≤ |slack δ i ω - B δ|
      by_cases h1 : ε / 2 ≤ |lower δ i ω - A δ|
      · exact Or.inl h1
      by_cases h2 : ε / 2 ≤ |slack δ i ω - B δ|
      · exact Or.inr h2
      exfalso
      have h1' := abs_lt.mp (lt_of_not_ge h1)
      have h2' := abs_lt.mp (lt_of_not_ge h2)
      obtain ⟨hlo, hhi⟩ := hSandwich δ hδ i ω
      exact (not_lt_of_ge hω) (abs_lt.mpr
        ⟨by linarith only [h1'.1, ha, hlo],
         by linarith only [h2'.1, hb, hhi]⟩)
    _ ≤ _ := measure_union_le _ _

/-- Convert a small exceptional probability and a packing convergence
estimate to the success-event formulation used by the official target.
Measurability, the exceptional-event estimate and the packing estimate
are explicit prerequisites, not unproved claims about Gaussian matrices. -/
theorem packing_success_probability_of_bad_bounds
    {ι : Type*} (Ω : ι → Type*) [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (l : Filter ι) (packing : ∀ i, Ω i → ℝ)
    (exceptional : ∀ i, Set (Ω i)) (success : ∀ i, Set (Ω i))
    (ρ ε : ℝ)
    (hMeasurable : ∀ i, MeasurableSet (success i))
    (hInclude : ∀ i ω, ω ∉ exceptional i →
      |packing i ω - ρ| < ε → ω ∈ success i)
    (hExceptional : Tendsto (fun i => μ i (exceptional i)) l (𝓝 0))
    (hPacking : Tendsto (fun i => μ i {ω | ε ≤ |packing i ω - ρ|}) l (𝓝 0)) :
    Tendsto (fun i => μ i (success i)) l (𝓝 1) := by
  have hlim : Tendsto (fun i =>
      μ i (exceptional i) + μ i {ω | ε ≤ |packing i ω - ρ|}) l (𝓝 0) := by
    simpa using hExceptional.add hPacking
  have hle : ∀ i, μ i (success i) ≤ 1 := by
    intro i
    calc
      μ i (success i) ≤ μ i Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  apply (ENNReal.tendsto_const_sub_nhds_zero_iff (by simp) hle).1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hlim (fun _ => zero_le)
  intro i
  calc
    1 - μ i (success i) = μ i (success i)ᶜ := by
      rw [measure_compl (hMeasurable i) (measure_ne_top (μ i) _), measure_univ]
    _ ≤ μ i (exceptional i ∪ {ω | ε ≤ |packing i ω - ρ|}) := by
      apply measure_mono
      intro ω hω
      change ω ∉ success i at hω
      change ω ∈ exceptional i ∨ ε ≤ |packing i ω - ρ|
      by_cases hx : ω ∈ exceptional i
      · exact Or.inl hx
      · right
        by_contra hbad
        exact hω (hInclude i ω hx (lt_of_not_ge hbad))
    _ ≤ _ := measure_union_le _ _


open ProbabilityTheory

/-- Differentiation of the standard normal density. -/
theorem standardGaussianDensity_hasDerivAt (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hq : HasDerivAt (fun y : ℝ => -(y ^ 2) / 2) (-x) x := by
    convert (hpow.neg.div_const (2 : ℝ)) using 1 <;> ring
  have he := hq.exp.const_mul ((Real.sqrt (2 * Real.pi))⁻¹)
  have hfun : gaussianPDFReal 0 1 =
      (fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2) / 2)) := by
    funext y
    simp [gaussianPDFReal]
  rw [hfun]
  convert he using 1 <;> ring

/-- Absolute integrability of the derivative of the Gaussian density. -/
theorem standardGaussianDensity_derivative_integrable :
    Integrable (fun x : ℝ => -x * gaussianPDFReal 0 1 x) := by
  have h : Integrable (fun x : ℝ => x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
    integrable_mul_exp_neg_mul_sq (by norm_num)
  have h' := h.const_mul (-((Real.sqrt (2 * Real.pi))⁻¹))
  apply h'.congr
  filter_upwards [] with x
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [show -(x ^ 2) / 2 = -(1 / 2 : ℝ) * x ^ 2 by ring]
  ring

private theorem integrable_mul_bounded_continuous (f g : ℝ → ℝ)
    (hf : Integrable f) (hg : Continuous g) (B : ℝ)
    (hB : ∀ x, ‖g x‖ ≤ B) :
    Integrable (f * g) := by
  refine (hf.norm.mul_const B).mono' (hf.aestronglyMeasurable.mul
    hg.aestronglyMeasurable) ?_
  filter_upwards [] with x
  change ‖f x * g x‖ ≤ ‖f x‖ * B
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)

/-- One-dimensional Gaussian integration by parts (Stein's identity)
for a C1 test function with bounded values and bounded derivative.
The integrability assumptions of improper integration by parts are
proved from the normal density and the bounds, not assumed as axioms.
This is one analytic ingredient of Gaussian interpolation. -/
theorem standardGaussian_integration_by_parts
    (f f' : ℝ → ℝ)
    (hderiv : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f') (B D : ℝ)
    (hB : ∀ x, ‖f x‖ ≤ B) (hD : ∀ x, ‖f' x‖ ≤ D) :
    (∫ x, f' x ∂gaussianReal 0 1) =
      ∫ x, x * f x ∂gaussianReal 0 1 := by
  let p : ℝ → ℝ := gaussianPDFReal 0 1
  have hp : Integrable p := integrable_gaussianPDFReal 0 1
  have hp' : Integrable (fun x => -x * p x) :=
    standardGaussianDensity_derivative_integrable
  have hf : Continuous f := continuous_iff_continuousAt.mpr
    (fun x => (hderiv x).continuousAt)
  have hparts := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := p) (u' := fun x => -x * p x) (v := f) (v' := f')
    (fun x _ => standardGaussianDensity_hasDerivAt x)
    (fun x _ => hderiv x)
    (integrable_mul_bounded_continuous p f' hp hf' D hD)
    (integrable_mul_bounded_continuous (fun x => -x * p x) f hp' hf B hB)
    (integrable_mul_bounded_continuous p f hp hf B hB)
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0),
      integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  simp only [smul_eq_mul]
  change (∫ x, p x * f' x) = ∫ x, p x * (x * f x)
  have hneg : (fun x : ℝ => (-x * p x) * f x) =
      (fun x : ℝ => -(p x * (x * f x))) := by
    funext x
    ring
  rw [hneg, integral_neg, neg_neg] at hparts
  exact hparts


/-- Smooth surrogate for the event that at least one entry of a
maximizing row exceeds a threshold. -/
noncomputable def gordonRowScore {J : Type*} [Fintype J]
    (φ : ℝ → ℝ) (x : J → ℝ) : ℝ :=
  1 - ∏ j, (1 - φ (x j))

/-- The smooth surrogate for "every row has a successful entry." -/
noncomputable def gordonEventScore {I J : Type*} [Fintype I] [Fintype J]
    (φ : ℝ → ℝ) (x : I → J → ℝ) : ℝ :=
  ∏ i, gordonRowScore φ (x i)

theorem gordonRowScore_nonneg {J : Type*} [Fintype J]
    (φ : ℝ → ℝ) (hφ : ∀ t, 0 ≤ φ t ∧ φ t ≤ 1) (x : J → ℝ) :
    0 ≤ gordonRowScore φ x := by
  unfold gordonRowScore
  apply sub_nonneg.mpr
  exact Finset.prod_le_one₀ (fun j _ => sub_nonneg.mpr (hφ (x j)).2)
    (fun j _ => by linarith only [(hφ (x j)).1])

theorem gordonEventScore_nonneg {I J : Type*} [Fintype I] [Fintype J]
    (φ : ℝ → ℝ) (hφ : ∀ t, 0 ≤ φ t ∧ φ t ≤ 1) (x : I → J → ℝ) :
    0 ≤ gordonEventScore φ x := by
  unfold gordonEventScore
  exact Finset.prod_nonneg (fun i _ => gordonRowScore_nonneg φ hφ (x i))

/-- Varying one entry factors the row score into a constant
times the scalar transition function. -/
theorem gordonRowScore_update {J : Type*} [Fintype J] [DecidableEq J]
    (φ : ℝ → ℝ) (x : J → ℝ) (j : J) (t : ℝ) :
    gordonRowScore φ (Function.update x j t) =
      1 - (∏ k ∈ Finset.univ.erase j, (1 - φ (x k))) * (1 - φ t) := by
  unfold gordonRowScore
  rw [← Finset.prod_erase_mul Finset.univ
    (fun k => 1 - φ (Function.update x j t k)) (Finset.mem_univ j)]
  have hprod :
      (∏ k ∈ Finset.univ.erase j, (1 - φ (Function.update x j t k))) =
      ∏ k ∈ Finset.univ.erase j, (1 - φ (x k)) := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hprod, Function.update_self]

/-- The mixed derivative of two different rows is nonnegative:
all other row factors are absorbed in K, and the other entries
of the selected two rows in a and b. This is the cross-row
analytic condition in the Gaussian interpolation proof. -/
theorem gordon_cross_row_mixed_derivative
    (f g : ℝ → ℝ) (x y df dg K a b : ℝ)
    (hf : HasDerivAt f df x) (hg : HasDerivAt g dg y)
    (hK : 0 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hdf : 0 ≤ df) (hdg : 0 ≤ dg) :
    HasDerivAt
      (fun z => deriv (fun w => K * (1 - a + a * f w) *
        (1 - b + b * g z)) x)
      (K * (a * df) * (b * dg)) y ∧
    0 ≤ K * (a * df) * (b * dg) := by
  have hfx : HasDerivAt (fun w => 1 - a + a * f w) (a * df) x :=
    (hf.const_mul a).const_add (1 - a)
  have hgy : HasDerivAt (fun z => 1 - b + b * g z) (b * dg) y :=
    (hg.const_mul b).const_add (1 - b)
  have hfun :
      (fun z => deriv (fun w => K * (1 - a + a * f w) *
        (1 - b + b * g z)) x) =
      (fun z => K * (a * df) * (1 - b + b * g z)) := by
    funext z
    exact ((hfx.const_mul K).mul_const (1 - b + b * g z)).deriv
  rw [hfun]
  exact ⟨hgy.const_mul (K * (a * df)), by positivity⟩

/-- Sign of the covariance-weighted Hessian contraction.
The within-row contributions vanish; every cross-row contribution
is nonnegative. The stochastic differentiation of the interpolated
Gaussian expectation is a separate proof obligation. -/
theorem gordon_hessian_contraction_nonneg
    {I J : Type*} [Fintype I] [Fintype J]
    (D H : (I × J) → (I × J) → ℝ)
    (hzero : ∀ i j k, D (i, j) (i, k) = 0)
    (hD : ∀ a b, 0 ≤ D a b)
    (hH : ∀ a b, a.1 ≠ b.1 → 0 ≤ H a b) :
    0 ≤ ∑ a, ∑ b, D a b * H a b := by
  classical
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro b _
  by_cases h : a.1 = b.1
  · obtain ⟨i, j⟩ := a
    obtain ⟨k, l⟩ := b
    change i = k at h
    subst k
    rw [hzero, zero_mul]
  · exact mul_nonneg (hD a b) (hH a b h)


/-- Exact factorization of the smooth event score when entries in two
different rows vary. This connects the two-variable derivative
calculation to an arbitrary finite min-max Gaussian array. -/
theorem gordonEventScore_update_two {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (φ : ℝ → ℝ) (X : I → J → ℝ) (i k : I) (j l : J)
    (hik : i ≠ k) (t u : ℝ) :
    gordonEventScore φ
      (Function.update (Function.update X i (Function.update (X i) j t))
        k (Function.update (X k) l u)) =
    (∏ a ∈ (Finset.univ.erase k).erase i, gordonRowScore φ (X a)) *
      (1 - (∏ b ∈ Finset.univ.erase j, (1 - φ (X i b))) * (1 - φ t)) *
      (1 - (∏ b ∈ Finset.univ.erase l, (1 - φ (X k b))) * (1 - φ u)) := by
  let Y := Function.update (Function.update X i (Function.update (X i) j t))
        k (Function.update (X k) l u)
  change gordonEventScore φ Y = _
  have hi : i ∈ Finset.univ.erase k :=
    Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩
  have hYk : Y k = Function.update (X k) l u := by simp [Y]
  have hYi : Y i = Function.update (X i) j t := by
    simp [Y, Function.update_of_ne hik]
  have hprod :
      (∏ a ∈ (Finset.univ.erase k).erase i, gordonRowScore φ (Y a)) =
      ∏ a ∈ (Finset.univ.erase k).erase i, gordonRowScore φ (X a) := by
    apply Finset.prod_congr rfl
    intro a ha
    have hai := Finset.ne_of_mem_erase ha
    have hak := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)
    simp [Y, Function.update_of_ne hai, Function.update_of_ne hak]
  unfold gordonEventScore
  rw [← Finset.prod_erase_mul Finset.univ (fun a => gordonRowScore φ (Y a))
      (Finset.mem_univ k)]
  rw [← Finset.prod_erase_mul (Finset.univ.erase k)
      (fun a => gordonRowScore φ (Y a)) hi]
  rw [hprod, hYi, hYk, gordonRowScore_update, gordonRowScore_update]

/-- Cross-row mixed partial derivative of the actual finite smooth
min-max event score, not merely of an abstract two-factor model. -/
theorem gordonEventScore_cross_row_derivative {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (φ : ℝ → ℝ) (hφ : ∀ t, 0 ≤ φ t ∧ φ t ≤ 1)
    (X : I → J → ℝ) (i k : I) (j l : J) (hik : i ≠ k)
    (t u dt du : ℝ) (ht : HasDerivAt φ dt t) (hu : HasDerivAt φ du u)
    (hdt : 0 ≤ dt) (hdu : 0 ≤ du) :
    ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt
      (fun y => deriv (fun x => gordonEventScore φ
        (Function.update (Function.update X i (Function.update (X i) j x))
          k (Function.update (X k) l y))) t) d u := by
  let K : ℝ := ∏ a ∈ (Finset.univ.erase k).erase i, gordonRowScore φ (X a)
  let A : ℝ := ∏ b ∈ Finset.univ.erase j, (1 - φ (X i b))
  let B : ℝ := ∏ b ∈ Finset.univ.erase l, (1 - φ (X k b))
  have hK : 0 ≤ K := Finset.prod_nonneg (fun a _ => gordonRowScore_nonneg φ hφ (X a))
  have hA : 0 ≤ A := Finset.prod_nonneg (fun b _ => sub_nonneg.mpr (hφ (X i b)).2)
  have hB : 0 ≤ B := Finset.prod_nonneg (fun b _ => sub_nonneg.mpr (hφ (X k b)).2)
  obtain ⟨hd, hdn⟩ := gordon_cross_row_mixed_derivative φ φ t u dt du K A B
    ht hu hK hA hB hdt hdu
  have heq :
      (fun y => deriv (fun x => gordonEventScore φ
        (Function.update (Function.update X i (Function.update (X i) j x))
          k (Function.update (X k) l y))) t) =
      (fun y => deriv (fun x => K * (1 - A + A * φ x) *
        (1 - B + B * φ y)) t) := by
    funext y
    congr 1
    funext x
    rw [gordonEventScore_update_two φ X i k j l hik]
    change K * (1 - A * (1 - φ x)) * (1 - B * (1 - φ y)) = _
    ring
  refine ⟨_, hdn, ?_⟩
  rw [heq]
  exact hd


/-- Product law of independent standard Gaussian coordinates. -/
noncomputable def standardGaussianPi (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d => gaussianReal 0 1)

/-- Coordinatewise Gaussian integration by parts on the finite product
space, with bounded C1 coordinate sections. The two product integrability
hypotheses are ordinary analytic conditions, not new axioms.
This reduces multivariate Gaussian interpolation to the scalar identity
and Fubini's theorem. -/
theorem standardGaussianPi_integration_by_parts
    (d : ℕ) (i : Fin (d + 1))
    (f df : (Fin (d + 1) → ℝ) → ℝ)
    (hderiv : ∀ (y : Fin d → ℝ) (t : ℝ),
      HasDerivAt (fun s : ℝ => f (i.insertNth s y)) (df (i.insertNth t y)) t)
    (hcont : ∀ y : Fin d → ℝ, Continuous (fun t : ℝ => df (i.insertNth t y)))
    (B D : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) (hD : ∀ x, ‖df x‖ ≤ D)
    (hdf : Integrable df (standardGaussianPi (d + 1)))
    (hxf : Integrable (fun x => x i * f x) (standardGaussianPi (d + 1))) :
    (∫ x, df x ∂standardGaussianPi (d + 1)) =
      ∫ x, x i * f x ∂standardGaussianPi (d + 1) := by
  let γ : Measure ℝ := gaussianReal 0 1
  let ν : Measure (Fin d → ℝ) := standardGaussianPi d
  letI : IsProbabilityMeasure ν := by
    dsimp [ν, standardGaussianPi]
    infer_instance
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) i
  have hm : MeasurePreserving e.symm (γ.prod ν) (standardGaussianPi (d + 1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => γ) i).symm
  have hdf' : Integrable (fun z : ℝ × (Fin d → ℝ) => df (e.symm z)) (γ.prod ν) :=
    (hm.integrable_comp_emb e.symm.measurableEmbedding).mpr hdf
  have hxf' : Integrable (fun z : ℝ × (Fin d → ℝ) => (e.symm z) i * f (e.symm z))
      (γ.prod ν) :=
    (hm.integrable_comp_emb e.symm.measurableEmbedding).mpr hxf
  have he (t : ℝ) (y : Fin d → ℝ) : e.symm (t, y) = i.insertNth t y := rfl
  calc
    (∫ x, df x ∂standardGaussianPi (d + 1)) =
        ∫ z, df (e.symm z) ∂γ.prod ν := by
          rw [hm.integral_comp']
    _ = ∫ y, ∫ t, df (e.symm (t, y)) ∂γ ∂ν := integral_prod_symm _ hdf'
    _ = ∫ y, ∫ t, (e.symm (t, y)) i * f (e.symm (t, y)) ∂γ ∂ν := by
      apply integral_congr_ae
      filter_upwards [] with y
      simp only [he, Fin.insertNth_apply_same]
      exact standardGaussian_integration_by_parts
        (fun t => f (i.insertNth t y)) (fun t => df (i.insertNth t y))
        (hderiv y) (hcont y) B D (fun t => hB _) (fun t => hD _)
    _ = ∫ z, (e.symm z) i * f (e.symm z) ∂γ.prod ν :=
      (integral_prod_symm _ hxf').symm
    _ = ∫ x, x i * f x ∂standardGaussianPi (d + 1) := by
      exact hm.integral_comp' (fun x => x i * f x)


/-- A linear image of a vector of independent standard normals. -/
def gaussianLinearImage {I : Type*} {d : ℕ}
    (A : I → Fin d → ℝ) (z : Fin d → ℝ) : I → ℝ :=
  fun a => ∑ i, A a i * z i

theorem gaussianLinearImage_continuous {I : Type*} [Fintype I] {d : ℕ}
    (A : I → Fin d → ℝ) : Continuous (gaussianLinearImage A) := by
  unfold gaussianLinearImage
  fun_prop

theorem gaussianLinearImage_coordinate_derivative {I : Type*} {d : ℕ}
    (A : I → Fin (d + 1) → ℝ) (i : Fin (d + 1))
    (a : I) (y : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun s => gaussianLinearImage A (i.insertNth s y) a) (A a i) t := by
  have he :
      (fun s => gaussianLinearImage A (i.insertNth s y) a) =
        (fun s => A a i * s + ∑ j : Fin d, A a (i.succAbove j) * y j) := by
    funext s
    unfold gaussianLinearImage
    rw [Fin.sum_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [he]
  exact (hasDerivAt_const_mul (x := t) (A a i)).add_const _

/-- Gaussian integration by parts for a linear image of independent
normal coordinates. The gradient is specified through its chain rule
along differentiable coordinate curves. Bounded continuous gradients
and Hessian entries give the needed integrability.
No Gaussian comparison inequality is assumed. -/
theorem gaussianLinear_stein {I : Type*} [Fintype I] {d : ℕ}
    (A : I → Fin (d + 1) → ℝ)
    (G : (I → ℝ) → ℝ) (H : I → (I → ℝ) → ℝ)
    (hG : Continuous G) (hH : ∀ a, Continuous (H a))
    (B D : ℝ) (hB : ∀ x, ‖G x‖ ≤ B) (hD : ∀ a x, ‖H a x‖ ≤ D)
    (hchain : ∀ (x : ℝ → I → ℝ) (t : ℝ) (v : I → ℝ),
      (∀ a, HasDerivAt (fun s => x s a) (v a) t) →
      HasDerivAt (fun s => G (x s)) (∑ a, H a (x t) * v a) t)
    (i : Fin (d + 1)) :
    (∫ z, z i * G (gaussianLinearImage A z) ∂standardGaussianPi (d + 1)) =
      ∑ a, A a i * (∫ z, H a (gaussianLinearImage A z) ∂standardGaussianPi (d + 1)) := by
  let μ := standardGaussianPi (d + 1)
  letI : IsProbabilityMeasure μ := by
    dsimp [μ, standardGaussianPi]
    infer_instance
  let f : (Fin (d + 1) → ℝ) → ℝ := fun z => G (gaussianLinearImage A z)
  let df : (Fin (d + 1) → ℝ) → ℝ :=
    fun z => ∑ a, H a (gaussianLinearImage A z) * A a i
  have hf : Continuous f := hG.comp (gaussianLinearImage_continuous A)
  have hterm (a : I) : Continuous (fun z => H a (gaussianLinearImage A z) * A a i) :=
    ((hH a).comp (gaussianLinearImage_continuous A)).mul continuous_const
  have hdf : Continuous df := by
    dsimp [df]
    exact continuous_finset_sum _ (fun a _ => hterm a)
  have hdfBound (z : Fin (d + 1) → ℝ) : ‖df z‖ ≤ ∑ a, D * ‖A a i‖ := by
    calc
      ‖df z‖ ≤ ∑ a, ‖H a (gaussianLinearImage A z) * A a i‖ := by
        dsimp [df]
        exact norm_sum_le Finset.univ (fun a : I => H a (gaussianLinearImage A z) * A a i)
      _ ≤ _ := Finset.sum_le_sum (fun a _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hD a _) (norm_nonneg _))
  have hdfInt : Integrable df μ := by
    refine (integrable_const (∑ a, D * ‖A a i‖)).mono' hdf.aestronglyMeasurable ?_
    exact ae_of_all _ hdfBound
  have hcoord : Integrable (fun z : Fin (d + 1) → ℝ => z i) μ := by
    have hnormal : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) := by
      apply memLp_one_iff_integrable.mp
      exact memLp_id_gaussianReal (μ := 0) (v := 1) 1
    exact integrable_eval hnormal
  have hxfInt : Integrable (fun z => z i * f z) μ := by
    refine (hcoord.norm.mul_const B).mono' (by fun_prop) ?_
    filter_upwards [] with z
    change ‖z i * f z‖ ≤ ‖z i‖ * B
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  have hsection (y : Fin d → ℝ) (t : ℝ) :
      HasDerivAt (fun s => f (i.insertNth s y)) (df (i.insertNth t y)) t := by
    exact hchain (fun s => gaussianLinearImage A (i.insertNth s y)) t (fun a => A a i)
      (fun a => gaussianLinearImage_coordinate_derivative A i a y t)
  have hsectionCont (y : Fin d → ℝ) :
      Continuous (fun t => df (i.insertNth t y)) := by
    apply hdf.comp
    apply continuous_pi
    intro j
    by_cases h : j = i
    · subst j
      simp only [Fin.insertNth_apply_same]
      fun_prop
    · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h
      rw [← hk]
      simp only [Fin.insertNth_apply_succAbove]
      exact continuous_const
  have hstein := standardGaussianPi_integration_by_parts d i f df hsection hsectionCont
    B (∑ a, D * ‖A a i‖) (fun z => hB _) hdfBound hdfInt hxfInt
  change (∫ z, z i * f z ∂μ) = _
  rw [← hstein]
  unfold df
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro a _
    rw [integral_mul_const, mul_comm]
  · intro a _
    refine (integrable_const (D * ‖A a i‖)).mono' (hterm a).aestronglyMeasurable ?_
    filter_upwards [] with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hD a _) (norm_nonneg _)


/-- A Gaussian coordinate is integrable for every finite product size. -/
theorem standardGaussianPi_eval_integrable (d : ℕ) (i : Fin d) :
    Integrable (fun z : Fin d → ℝ => z i) (standardGaussianPi d) := by
  have hnormal : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) := by
    apply memLp_one_iff_integrable.mp
    exact memLp_id_gaussianReal (μ := 0) (v := 1) 1
  exact integrable_eval hnormal

/-- A bounded continuous function multiplied by a Gaussian coordinate
is integrable. -/
theorem standardGaussianPi_coordinate_mul_integrable {d : ℕ}
    (i : Fin d) (f : (Fin d → ℝ) → ℝ)
    (hf : Continuous f) (B : ℝ) (hB : ∀ z, ‖f z‖ ≤ B) :
    Integrable (fun z => z i * f z) (standardGaussianPi d) := by
  have hc := standardGaussianPi_eval_integrable d i
  refine (hc.norm.mul_const B).mono' (by fun_prop) ?_
  filter_upwards [] with z
  change ‖z i * f z‖ ≤ ‖z i‖ * B
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

/-- Stein's identity contracted with a second coefficient matrix.
This is the covariance-weighted Hessian expression in Gaussian
interpolation, proved by Gaussian integration by parts, not assumed. -/
theorem gaussianLinear_expectation_contraction {I : Type*} [Fintype I] {d : ℕ}
    (K T : I → Fin (d + 1) → ℝ)
    (G : I → (I → ℝ) → ℝ) (H : I → I → (I → ℝ) → ℝ)
    (hG : ∀ a, Continuous (G a)) (hH : ∀ a b, Continuous (H a b))
    (D E : ℝ) (hD : ∀ a x, ‖G a x‖ ≤ D) (hE : ∀ a b x, ‖H a b x‖ ≤ E)
    (hchain : ∀ (a : I) (x : ℝ → I → ℝ) (t : ℝ) (v : I → ℝ),
      (∀ b, HasDerivAt (fun s => x s b) (v b) t) →
      HasDerivAt (fun s => G a (x s)) (∑ b, H a b (x t) * v b) t) :
    (∫ z, ∑ a, G a (gaussianLinearImage K z) * gaussianLinearImage T z a
        ∂standardGaussianPi (d + 1)) =
      ∑ a, ∑ b, (∑ i, T a i * K b i) *
        (∫ z, H a b (gaussianLinearImage K z) ∂standardGaussianPi (d + 1)) := by
  let μ := standardGaussianPi (d + 1)
  have hterm (a : I) (i : Fin (d + 1)) :
      Integrable (fun z => T a i * (z i * G a (gaussianLinearImage K z))) μ :=
    (standardGaussianPi_coordinate_mul_integrable i
      (fun z => G a (gaussianLinearImage K z))
      ((hG a).comp (gaussianLinearImage_continuous K)) D (fun z => hD a _)).const_mul _
  have hpoint (z : Fin (d + 1) → ℝ) :
      (∑ a, G a (gaussianLinearImage K z) * gaussianLinearImage T z a) =
        ∑ a, ∑ i, T a i * (z i * G a (gaussianLinearImage K z)) := by
    apply Finset.sum_congr rfl
    intro a _
    change G a (gaussianLinearImage K z) * (∑ i, T a i * z i) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change (∫ z, ∑ a, G a (gaussianLinearImage K z) * gaussianLinearImage T z a ∂μ) = _
  simp_rw [hpoint]
  rw [integral_finsetSum Finset.univ (fun a _ =>
      integrable_finsetSum Finset.univ (fun i _ => hterm a i))]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum Finset.univ (fun i _ => hterm a i)]
  calc
    (∑ i, ∫ z, T a i * (z i * G a (gaussianLinearImage K z)) ∂μ) =
        ∑ i, T a i * ∑ b, K b i *
          (∫ z, H a b (gaussianLinearImage K z) ∂μ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_const_mul]
      rw [gaussianLinear_stein K (G a) (H a) (hG a) (hH a)
        D E (hD a) (hE a) (hchain a) i]
    _ = ∑ b, (∑ i, T a i * K b i) *
          (∫ z, H a b (gaussianLinearImage K z) ∂μ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring


/-- Differentiate a bounded smooth observable of a parameter-dependent
linear Gaussian image. A uniform coefficient-derivative bound gives
an integrable dominating function (a finite weighted sum of absolute
standard normal coordinates). This proves differentiation under the
expectation, not merely the formal chain rule. -/
theorem gaussianLinear_expectation_hasDerivAt {I : Type*} [Fintype I] {d : ℕ}
    (K T : ℝ → I → Fin d → ℝ) (W : I → Fin d → ℝ)
    (hK : ∀ u a i, HasDerivAt (fun t => K t a i) (T u a i) u)
    (hW : ∀ u a i, ‖T u a i‖ ≤ W a i)
    (f : (I → ℝ) → ℝ) (G : I → (I → ℝ) → ℝ)
    (hf : Continuous f) (hG : ∀ a, Continuous (G a))
    (B D : ℝ) (hD0 : 0 ≤ D)
    (hB : ∀ x, ‖f x‖ ≤ B) (hD : ∀ a x, ‖G a x‖ ≤ D)
    (hchain : ∀ (x : ℝ → I → ℝ) (u : ℝ) (v : I → ℝ),
      (∀ a, HasDerivAt (fun s => x s a) (v a) u) →
      HasDerivAt (fun s => f (x s)) (∑ a, G a (x u) * v a) u)
    (t : ℝ) :
    HasDerivAt (fun u => ∫ z, f (gaussianLinearImage (K u) z) ∂standardGaussianPi d)
      (∫ z, ∑ a, G a (gaussianLinearImage (K t) z) * gaussianLinearImage (T t) z a
        ∂standardGaussianPi d) t := by
  let μ := standardGaussianPi d
  letI : IsProbabilityMeasure μ := by
    dsimp [μ, standardGaussianPi]
    infer_instance
  let F : ℝ → (Fin d → ℝ) → ℝ := fun u z => f (gaussianLinearImage (K u) z)
  let F' : ℝ → (Fin d → ℝ) → ℝ :=
    fun u z => ∑ a, G a (gaussianLinearImage (K u) z) * gaussianLinearImage (T u) z a
  let bound : (Fin d → ℝ) → ℝ := fun z => ∑ a, D * ∑ i, W a i * ‖z i‖
  have hFc (u : ℝ) : Continuous (F u) :=
    hf.comp (gaussianLinearImage_continuous (K u))
  have hF'c (u : ℝ) : Continuous (F' u) := by
    unfold F'
    apply continuous_finset_sum
    intro a _
    exact ((hG a).comp (gaussianLinearImage_continuous (K u))).mul
      ((continuous_apply a).comp (gaussianLinearImage_continuous (T u)))
  have hFint (u : ℝ) : Integrable (F u) μ := by
    refine (integrable_const B).mono' (hFc u).aestronglyMeasurable ?_
    exact ae_of_all _ (fun z => hB _)
  have hboundInt : Integrable bound μ := by
    unfold bound
    apply integrable_finsetSum
    intro a _
    apply Integrable.const_mul
    apply integrable_finsetSum
    intro i _
    exact (standardGaussianPi_eval_integrable d i).norm.const_mul _
  have hnorm (u : ℝ) (z : Fin d → ℝ) (a : I) :
      ‖gaussianLinearImage (T u) z a‖ ≤ ∑ i, W a i * ‖z i‖ := by
    unfold gaussianLinearImage
    calc
      ‖∑ i, T u a i * z i‖ ≤ ∑ i, ‖T u a i * z i‖ :=
        norm_sum_le Finset.univ (fun i : Fin d => T u a i * z i)
      _ ≤ _ := Finset.sum_le_sum (fun i _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hW u a i) (norm_nonneg _))
  have hBound (z : Fin d → ℝ) (u : ℝ) : ‖F' u z‖ ≤ bound z := by
    calc
      ‖F' u z‖ ≤ ∑ a, ‖G a (gaussianLinearImage (K u) z) *
          gaussianLinearImage (T u) z a‖ := by
        unfold F'
        exact norm_sum_le Finset.univ (fun a : I =>
          G a (gaussianLinearImage (K u) z) * gaussianLinearImage (T u) z a)
      _ ≤ bound z := by
        unfold bound
        apply Finset.sum_le_sum
        intro a _
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hD a _) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (hnorm u z a) hD0)
  have hDiff (z : Fin d → ℝ) (u : ℝ) :
      HasDerivAt (fun s => F s z) (F' u z) u := by
    apply hchain (fun s => gaussianLinearImage (K s) z) u
      (gaussianLinearImage (T u) z)
    intro a
    unfold gaussianLinearImage
    exact HasDerivAt.fun_sum (fun i _ => (hK u a i).mul_const (z i))
  change HasDerivAt (fun u => ∫ z, F u z ∂μ) (∫ z, F' t z ∂μ) t
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.univ) (F := F) (F' := F') (bound := bound)
    (by simp) (Eventually.of_forall (fun u => (hFc u).aestronglyMeasurable))
    (hFint t) (hF'c t).aestronglyMeasurable
    (ae_of_all _ (fun z u _ => hBound z u)) hboundInt
    (ae_of_all _ (fun z u _ => hDiff z u))).2

/-- Smooth trigonometric interpolation of two Gaussian linear images.
A and B are represented using independent coordinate blocks of a common
standard Gaussian vector. Their mixed covariance sums vanish. -/
theorem gaussian_interpolation_covariance {I : Type*} {d : ℕ}
    (A B : I → Fin d → ℝ)
    (hAB : ∀ a b, (∑ i, A a i * B b i) = 0)
    (hBA : ∀ a b, (∑ i, B a i * A b i) = 0)
    (a b : I) (t : ℝ) :
    (∑ i, (Real.cos t * A a i - Real.sin t * B a i) *
      (Real.sin t * A b i + Real.cos t * B b i)) =
      Real.sin t * Real.cos t *
        ((∑ i, A a i * A b i) - (∑ i, B a i * B b i)) := by
  have he :
      (∑ i, (Real.cos t * A a i - Real.sin t * B a i) *
        (Real.sin t * A b i + Real.cos t * B b i)) =
      ∑ i, (Real.sin t * Real.cos t * (A a i * A b i) +
        (Real.cos t)^2 * (A a i * B b i) -
        (Real.sin t)^2 * (B a i * A b i) -
        Real.sin t * Real.cos t * (B a i * B b i)) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hAB, hBA, mul_zero, add_zero, sub_zero]
  ring


/-- Gaussian interpolation comparison for a bounded smooth observable.
The coefficient matrices have orthogonal coordinate blocks, and the
covariance difference times each Hessian entry is pointwise nonnegative.
Both derivative identities are established by the preceding theorems.
This still needs instantiation with the specific smooth min-max event
score and the limit from smooth scores to event probabilities. -/
theorem gaussianSmoothComparison {I : Type*} [Fintype I] {d : ℕ}
    (A B : I → Fin (d + 1) → ℝ)
    (hAB : ∀ a b, (∑ i, A a i * B b i) = 0)
    (hBA : ∀ a b, (∑ i, B a i * A b i) = 0)
    (f : (I → ℝ) → ℝ) (G : I → (I → ℝ) → ℝ)
    (H : I → I → (I → ℝ) → ℝ)
    (hf : Continuous f) (hG : ∀ a, Continuous (G a))
    (hH : ∀ a b, Continuous (H a b))
    (B0 D E : ℝ) (hD0 : 0 ≤ D)
    (hB0 : ∀ x, ‖f x‖ ≤ B0)
    (hD : ∀ a x, ‖G a x‖ ≤ D) (hE : ∀ a b x, ‖H a b x‖ ≤ E)
    (hchain : ∀ (x : ℝ → I → ℝ) (u : ℝ) (v : I → ℝ),
      (∀ a, HasDerivAt (fun s => x s a) (v a) u) →
      HasDerivAt (fun s => f (x s)) (∑ a, G a (x u) * v a) u)
    (hchainG : ∀ (a : I) (x : ℝ → I → ℝ) (u : ℝ) (v : I → ℝ),
      (∀ b, HasDerivAt (fun s => x s b) (v b) u) →
      HasDerivAt (fun s => G a (x s)) (∑ b, H a b (x u) * v b) u)
    (hweighted : ∀ a b x,
      0 ≤ ((∑ i, A a i * A b i) - (∑ i, B a i * B b i)) * H a b x) :
    (∫ z, f (gaussianLinearImage B z) ∂standardGaussianPi (d + 1)) ≤
      ∫ z, f (gaussianLinearImage A z) ∂standardGaussianPi (d + 1) := by
  let μ := standardGaussianPi (d + 1)
  let K : ℝ → I → Fin (d + 1) → ℝ :=
    fun u a i => Real.sin u * A a i + Real.cos u * B a i
  let T : ℝ → I → Fin (d + 1) → ℝ :=
    fun u a i => Real.cos u * A a i - Real.sin u * B a i
  let W : I → Fin (d + 1) → ℝ := fun a i => ‖A a i‖ + ‖B a i‖
  let Ψ : ℝ → ℝ := fun u => ∫ z, f (gaussianLinearImage (K u) z) ∂μ
  have hK (u : ℝ) (a : I) (i : Fin (d + 1)) :
      HasDerivAt (fun t => K t a i) (T u a i) u := by
    unfold K T
    convert ((Real.hasDerivAt_sin u).mul_const (A a i)).add
      ((Real.hasDerivAt_cos u).mul_const (B a i)) using 1 <;> ring
  have hW (u : ℝ) (a : I) (i : Fin (d + 1)) : ‖T u a i‖ ≤ W a i := by
    unfold T W
    calc
      ‖Real.cos u * A a i - Real.sin u * B a i‖ ≤
        ‖Real.cos u * A a i‖ + ‖Real.sin u * B a i‖ := norm_sub_le _ _
      _ ≤ _ := by
        simp only [norm_mul]
        apply add_le_add
        · have hc : ‖Real.cos u‖ ≤ 1 := by
            simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one u
          simpa using mul_le_mul_of_nonneg_right hc (norm_nonneg (A a i))
        · have hs : ‖Real.sin u‖ ≤ 1 := by
            simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one u
          simpa using mul_le_mul_of_nonneg_right hs (norm_nonneg (B a i))
  have hd (u : ℝ) : HasDerivAt Ψ
      (∑ a, ∑ b, (∑ i, T u a i * K u b i) *
        (∫ z, H a b (gaussianLinearImage (K u) z) ∂μ)) u := by
    rw [← gaussianLinear_expectation_contraction (K u) (T u) G H
      hG hH D E hD hE hchainG]
    exact gaussianLinear_expectation_hasDerivAt K T W hK hW f G hf hG
      B0 D hD0 hB0 hD hchain u
  have hderivNonneg (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
      0 ≤ deriv Ψ u := by
    rw [(hd u).deriv]
    apply Finset.sum_nonneg
    intro a _
    apply Finset.sum_nonneg
    intro b _
    change 0 ≤ (∑ i, (Real.cos u * A a i - Real.sin u * B a i) *
      (Real.sin u * A b i + Real.cos u * B b i)) *
      (∫ z, H a b (gaussianLinearImage (K u) z) ∂μ)
    rw [gaussian_interpolation_covariance A B hAB hBA a b u]
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [hu.2, Real.pi_pos])
    have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [hu.1, Real.pi_pos]) hu.2
    have hpos : 0 ≤ ((∑ i, A a i * A b i) - (∑ i, B a i * B b i)) *
        (∫ z, H a b (gaussianLinearImage (K u) z) ∂μ) := by
      rw [← integral_const_mul]
      exact integral_nonneg (fun z => hweighted a b _)
    rw [mul_assoc]
    exact mul_nonneg (mul_nonneg hs hc) hpos
  have hdiff : Differentiable ℝ Ψ := fun u => (hd u).differentiableAt
  have hmono : MonotoneOn Ψ (Set.Icc (0 : ℝ) (Real.pi / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) hdiff.continuous.continuousOn
      hdiff.differentiableOn (fun u hu => hderivNonneg u (interior_subset hu))
  have hp : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hle := hmono (a := 0) (b := Real.pi / 2) ⟨le_rfl, hp⟩ ⟨hp, le_rfl⟩ hp
  simpa [Ψ, K, μ, Real.sin_pi_div_two, Real.cos_pi_div_two] using hle


/-- First derivative of a smooth maximizing-row score along an
arbitrary coordinatewise differentiable curve. -/
theorem gordonRowScore_chain {J : Type*} [Fintype J] [DecidableEq J]
    (φ φ' : ℝ → ℝ) (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    (x : ℝ → J → ℝ) (u : ℝ) (v : J → ℝ)
    (hx : ∀ j, HasDerivAt (fun t => x t j) (v j) u) :
    HasDerivAt (fun t => gordonRowScore φ (x t))
      (∑ j, (∏ k ∈ Finset.univ.erase j, (1 - φ (x u k))) *
        (φ' (x u j) * v j)) u := by
  have hentry (j : J) :
      HasDerivAt (fun t => 1 - φ (x t j)) (-(φ' (x u j) * v j)) u :=
    ((hφ (x u j)).comp u (hx j)).const_sub 1
  have hp := (HasDerivAt.fun_finsetProd (u := Finset.univ)
    (fun j _ => hentry j)).const_sub 1
  unfold gordonRowScore
  simpa only [smul_eq_mul, mul_neg, Finset.sum_neg_distrib, neg_neg] using hp

/-- The gradient entries of the smooth finite min-max event. -/
noncomputable def gordonGradient {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (φ φ' : ℝ → ℝ)
    (a : I × J) (X : (I × J) → ℝ) : ℝ :=
  (∏ i ∈ Finset.univ.erase a.1, gordonRowScore φ (fun j => X (i, j))) *
    (∏ j ∈ Finset.univ.erase a.2, (1 - φ (X (a.1, j)))) * φ' (X a)

/-- Full directional chain rule for the smooth min-max event.
The gradient here is the explicit product formula, not an assumed
abstract differentiability hypothesis. -/
theorem gordonEventScore_chain {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (φ φ' : ℝ → ℝ) (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    (X : ℝ → (I × J) → ℝ) (u : ℝ) (v : (I × J) → ℝ)
    (hX : ∀ a, HasDerivAt (fun t => X t a) (v a) u) :
    HasDerivAt (fun t => gordonEventScore φ (fun i j => X t (i, j)))
      (∑ a, gordonGradient φ φ' a (X u) * v a) u := by
  have hrow (i : I) := gordonRowScore_chain φ φ' hφ
    (fun t j => X t (i, j)) u (fun j => v (i, j)) (fun j => hX (i, j))
  have hp := HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => hrow i)
  unfold gordonEventScore
  convert hp using 1
  rw [Fintype.sum_prod_type]
  simp only [gordonGradient, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem gordonGradient_continuous {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (φ φ' : ℝ → ℝ)
    (hφ : Continuous φ) (hφ' : Continuous φ') (a : I × J) :
    Continuous (gordonGradient φ φ' a) := by
  unfold gordonGradient gordonRowScore
  fun_prop

theorem gordonGradient_bound {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (φ φ' : ℝ → ℝ)
    (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (D : ℝ) (hD : ∀ x, ‖φ' x‖ ≤ D)
    (a : I × J) (X : (I × J) → ℝ) :
    ‖gordonGradient φ φ' a X‖ ≤ D := by
  let P := ∏ i ∈ Finset.univ.erase a.1, gordonRowScore φ (fun j => X (i, j))
  let Q := ∏ j ∈ Finset.univ.erase a.2, (1 - φ (X (a.1, j)))
  have hrow (i : I) : gordonRowScore φ (fun j => X (i, j)) ≤ 1 := by
    unfold gordonRowScore
    have hprod : 0 ≤ ∏ j, (1 - φ (X (i, j))) :=
      Finset.prod_nonneg (fun j _ => sub_nonneg.mpr (hφ _).2)
    linarith
  have hP0 : 0 ≤ P :=
    Finset.prod_nonneg (fun i _ => gordonRowScore_nonneg φ hφ _)
  have hP1 : P ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => gordonRowScore_nonneg φ hφ _) (fun i _ => hrow i)
  have hQ0 : 0 ≤ Q := Finset.prod_nonneg (fun j _ => sub_nonneg.mpr (hφ _).2)
  have hQ1 : Q ≤ 1 := Finset.prod_le_one₀
    (fun j _ => sub_nonneg.mpr (hφ _).2) (fun j _ => by linarith [(hφ (X (a.1, j))).1])
  change ‖P * Q * φ' (X a)‖ ≤ D
  rw [norm_mul, norm_mul, Real.norm_of_nonneg hP0, Real.norm_of_nonneg hQ0]
  have hPQ : P * Q ≤ 1 := by
    calc
      P * Q ≤ 1 * Q := mul_le_mul_of_nonneg_right hP1 hQ0
      _ = Q := one_mul _
      _ ≤ 1 := hQ1
  calc
    P * Q * ‖φ' (X a)‖ ≤ 1 * ‖φ' (X a)‖ :=
      mul_le_mul_of_nonneg_right hPQ (norm_nonneg _)
    _ = ‖φ' (X a)‖ := one_mul _
    _ ≤ D := hD _


/-- The explicit Hessian of the smoothed finite min-max event score.
The three cases distinguish equal coordinates, distinct columns in the
same row, and distinct rows. -/
noncomputable def gordonHessian {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (φ φ' φ'' : ℝ → ℝ)
    (a b : I × J) (X : (I × J) → ℝ) : ℝ :=
  if b.1 = a.1 then
    if b.2 = a.2 then
      (∏ i ∈ Finset.univ.erase a.1, gordonRowScore φ (fun j => X (i, j))) *
      (∏ j ∈ Finset.univ.erase a.2, (1 - φ (X (a.1, j)))) * φ'' (X a)
    else
      -((∏ i ∈ Finset.univ.erase a.1, gordonRowScore φ (fun j => X (i, j))) *
      (∏ j ∈ (Finset.univ.erase a.2).erase b.2, (1 - φ (X (a.1, j)))) *
      φ' (X a) * φ' (X b))
  else
    (∏ i ∈ (Finset.univ.erase a.1).erase b.1, gordonRowScore φ (fun j => X (i, j))) *
    (∏ j ∈ Finset.univ.erase a.2, (1 - φ (X (a.1, j)))) *
    (∏ j ∈ Finset.univ.erase b.2, (1 - φ (X (b.1, j)))) *
    φ' (X a) * φ' (X b)

theorem gordonHessian_continuous {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (φ φ' φ'' : ℝ → ℝ)
    (hφ : Continuous φ) (hφ' : Continuous φ') (hφ'' : Continuous φ'')
    (a b : I × J) : Continuous (gordonHessian φ φ' φ'' a b) := by
  unfold gordonHessian
  split
  · split <;> unfold gordonRowScore <;> fun_prop
  · unfold gordonRowScore
    fun_prop

theorem gordonHessian_cross_nonneg {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (φ φ' φ'' : ℝ → ℝ)
    (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (hφ' : ∀ x, 0 ≤ φ' x)
    (a b : I × J) (X : (I × J) → ℝ) (hab : a.1 ≠ b.1) :
    0 ≤ gordonHessian φ φ' φ'' a b X := by
  simp only [gordonHessian, Ne.symm hab, if_false]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (Finset.prod_nonneg (fun i _ => gordonRowScore_nonneg φ hφ _))
    (Finset.prod_nonneg (fun j _ => sub_nonneg.mpr (hφ _).2)))
    (Finset.prod_nonneg (fun j _ => sub_nonneg.mpr (hφ _).2)))
    (hφ' _)) (hφ' _)

private theorem gordonRowScore_le_one {J : Type*} [Fintype J]
    (φ : ℝ → ℝ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (x : J → ℝ) :
    gordonRowScore φ x ≤ 1 := by
  unfold gordonRowScore
  have h : 0 ≤ ∏ j, (1 - φ (x j)) :=
    Finset.prod_nonneg (fun j _ => sub_nonneg.mpr (hφ _).2)
  linarith

theorem gordonEventScore_bound {I J : Type*} [Fintype I] [Fintype J]
    (φ : ℝ → ℝ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (X : I → J → ℝ) :
    ‖gordonEventScore φ X‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (gordonEventScore_nonneg φ hφ X)]
  unfold gordonEventScore
  exact Finset.prod_le_one₀ (fun i _ => gordonRowScore_nonneg φ hφ _)
    (fun i _ => gordonRowScore_le_one φ hφ _)

theorem gordonHessian_bound {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (φ φ' φ'' : ℝ → ℝ)
    (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (D E : ℝ) (hD0 : 0 ≤ D) (hE0 : 0 ≤ E)
    (hD : ∀ x, ‖φ' x‖ ≤ D) (hE : ∀ x, ‖φ'' x‖ ≤ E)
    (a b : I × J) (X : (I × J) → ℝ) :
    ‖gordonHessian φ φ' φ'' a b X‖ ≤ max E (D * D) := by
  have hP (s : Finset I) :
      ‖∏ i ∈ s, gordonRowScore φ (fun j => X (i, j))‖ ≤ 1 := by
    rw [Real.norm_of_nonneg
      (Finset.prod_nonneg (fun i _ => gordonRowScore_nonneg φ hφ _))]
    exact Finset.prod_le_one₀ (fun i _ => gordonRowScore_nonneg φ hφ _)
      (fun i _ => gordonRowScore_le_one φ hφ _)
  have hQ (i : I) (s : Finset J) : ‖∏ j ∈ s, (1 - φ (X (i, j)))‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Finset.prod_nonneg (fun j _ => sub_nonneg.mpr (hφ _).2))]
    exact Finset.prod_le_one₀ (fun j _ => sub_nonneg.mpr (hφ _).2)
      (fun j _ => by linarith [(hφ (X (i, j))).1])
  unfold gordonHessian
  split
  · split
    · simp only [norm_mul]
      calc
        _ ≤ 1 * 1 * E := by gcongr <;> first | apply hP | apply hQ | apply hE
        _ = E := by ring
        _ ≤ _ := le_max_left _ _
    · simp only [norm_neg, norm_mul]
      calc
        _ ≤ 1 * 1 * D * D := by gcongr <;> first | apply hP | apply hQ | apply hD
        _ = D * D := by ring
        _ ≤ _ := le_max_right _ _
  · simp only [norm_mul]
    calc
      _ ≤ 1 * 1 * 1 * D * D := by gcongr <;> first | apply hP | apply hQ | apply hD
      _ = D * D := by ring
      _ ≤ _ := le_max_right _ _

/-- Directional chain rule of the explicit gradient. -/
theorem gordonGradient_chain {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (φ φ' φ'' : ℝ → ℝ)
    (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x, HasDerivAt φ' (φ'' x) x)
    (a : I × J) (X : ℝ → (I × J) → ℝ) (u : ℝ) (v : (I × J) → ℝ)
    (hX : ∀ b, HasDerivAt (fun t => X t b) (v b) u) :
    HasDerivAt (fun t => gordonGradient φ φ' a (X t))
      (∑ b, gordonHessian φ φ' φ'' a b (X u) * v b) u := by
  rcases a with ⟨i, j⟩
  let P : ℝ → ℝ := fun t => ∏ k ∈ Finset.univ.erase i,
    gordonRowScore φ (fun l => X t (k, l))
  let Q : ℝ → ℝ := fun t => ∏ l ∈ Finset.univ.erase j, (1 - φ (X t (i, l)))
  let Pd : ℝ := ∑ k ∈ Finset.univ.erase i,
    (∏ a ∈ (Finset.univ.erase i).erase k, gordonRowScore φ (fun l => X u (a, l))) *
    ∑ l, (∏ b ∈ Finset.univ.erase l, (1 - φ (X u (k, b)))) *
      (φ' (X u (k, l)) * v (k, l))
  let Qd : ℝ := ∑ l ∈ Finset.univ.erase j,
    (∏ b ∈ (Finset.univ.erase j).erase l, (1 - φ (X u (i, b)))) *
      (-(φ' (X u (i, l)) * v (i, l)))
  have hp : HasDerivAt P Pd u := by
    unfold P Pd
    simpa only [smul_eq_mul] using
      (HasDerivAt.fun_finsetProd (u := Finset.univ.erase i)
        (fun k _ => gordonRowScore_chain φ φ' hφ (fun t l => X t (k,l))
          u (fun l => v (k,l)) (fun l => hX (k,l))))
  have hentry (l : J) :
      HasDerivAt (fun t => 1 - φ (X t (i,l))) (-(φ' (X u (i,l)) * v (i,l))) u :=
    ((hφ (X u (i,l))).comp u (hX (i,l))).const_sub 1
  have hq : HasDerivAt Q Qd u := by
    unfold Q Qd
    simpa only [smul_eq_mul] using
      (HasDerivAt.fun_finsetProd (u := Finset.univ.erase j)
        (fun l _ => hentry l))
  have hlast : HasDerivAt (fun t => φ' (X t (i,j)))
      (φ'' (X u (i,j)) * v (i,j)) u :=
    (hφ' (X u (i,j))).comp u (hX (i,j))
  have hd : HasDerivAt (fun t => P t * Q t * φ' (X t (i,j)))
      ((Pd * Q u + P u * Qd) * φ' (X u (i,j)) +
        P u * Q u * (φ'' (X u (i,j)) * v (i,j))) u :=
    (hp.mul hq).mul hlast
  change HasDerivAt (fun t => P t * Q t * φ' (X t (i,j))) _ u
  convert hd using 1
  rw [Fintype.sum_prod_type]
  have hcross (k : I) (hk : k ∈ Finset.univ.erase i) :
      (∑ l : J, gordonHessian φ φ' φ'' (i,j) (k,l) (X u) * v (k,l)) =
      ((∏ a ∈ (Finset.univ.erase i).erase k, gordonRowScore φ (fun l => X u (a,l))) *
      ∑ l, (∏ b ∈ Finset.univ.erase l, (1 - φ (X u (k,b)))) *
        (φ' (X u (k,l)) * v (k,l))) * Q u * φ' (X u (i,j)) := by
    have hki := Finset.ne_of_mem_erase hk
    simp only [gordonHessian, Prod.fst, Prod.snd, hki, if_false, Q,
      Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hsame :
      (∑ l : J, gordonHessian φ φ' φ'' (i,j) (i,l) (X u) * v (i,l)) =
        P u * Qd * φ' (X u (i,j)) +
          P u * Q u * (φ'' (X u (i,j)) * v (i,j)) := by
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j)]
    have hdiff (l : J) (hl : l ∈ Finset.univ.erase j) :
        gordonHessian φ φ' φ'' (i,j) (i,l) (X u) * v (i,l) =
          P u * ((∏ b ∈ (Finset.univ.erase j).erase l, (1 - φ (X u (i,b)))) *
            (-(φ' (X u (i,l)) * v (i,l)))) * φ' (X u (i,j)) := by
      simp only [gordonHessian, Prod.fst, Prod.snd, if_true,
        Finset.ne_of_mem_erase hl, if_false, P]
      ring
    rw [show (∑ l ∈ Finset.univ.erase j,
        gordonHessian φ φ' φ'' (i,j) (i,l) (X u) * v (i,l)) =
        P u * Qd * φ' (X u (i,j)) by
      unfold Qd
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl hdiff]
    simp only [gordonHessian, Prod.fst, Prod.snd, if_true, P, Q]
    ring
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i), hsame]
  rw [show (∑ k ∈ Finset.univ.erase i, ∑ l : J,
      gordonHessian φ φ' φ'' (i,j) (k,l) (X u) * v (k,l)) =
      Pd * Q u * φ' (X u (i,j)) by
    unfold Pd
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl hcross]
  ring


/-- Gordon's smooth event comparison for finite arrays, allowing arbitrary
deterministic shifts. The only covariance assumptions are the usual
within-row equality and cross-row inequality. -/
theorem gordonSmoothEventComparison {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {d : ℕ}
    (A B : (I × J) → Fin (d + 1) → ℝ)
    (shift : (I × J) → ℝ)
    (hAB : ∀ a b, (∑ i, A a i * B b i) = 0)
    (hBA : ∀ a b, (∑ i, B a i * A b i) = 0)
    (hrow : ∀ a b, a.1 = b.1 →
      (∑ i, A a i * A b i) = ∑ i, B a i * B b i)
    (hcross : ∀ a b, a.1 ≠ b.1 →
      (∑ i, B a i * B b i) ≤ ∑ i, A a i * A b i)
    (φ φ' φ'' : ℝ → ℝ)
    (hdφ : ∀ x, HasDerivAt φ (φ' x) x)
    (hdφ' : ∀ x, HasDerivAt φ' (φ'' x) x)
    (hcφ : Continuous φ) (hcφ' : Continuous φ') (hcφ'' : Continuous φ'')
    (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (hφ' : ∀ x, 0 ≤ φ' x)
    (D E : ℝ) (hD0 : 0 ≤ D) (hE0 : 0 ≤ E)
    (hD : ∀ x, ‖φ' x‖ ≤ D) (hE : ∀ x, ‖φ'' x‖ ≤ E) :
    (∫ z, gordonEventScore φ (fun i j => gaussianLinearImage B z (i,j) + shift (i,j))
        ∂standardGaussianPi (d + 1)) ≤
      ∫ z, gordonEventScore φ (fun i j => gaussianLinearImage A z (i,j) + shift (i,j))
        ∂standardGaussianPi (d + 1) := by
  let tr : ((I × J) → ℝ) → ((I × J) → ℝ) := fun x a => x a + shift a
  let f : ((I × J) → ℝ) → ℝ := fun x => gordonEventScore φ (fun i j => tr x (i,j))
  let G : (I × J) → ((I × J) → ℝ) → ℝ := fun a x => gordonGradient φ φ' a (tr x)
  let H : (I × J) → (I × J) → ((I × J) → ℝ) → ℝ :=
    fun a b x => gordonHessian φ φ' φ'' a b (tr x)
  have htr : Continuous tr := by
    unfold tr
    fun_prop
  have hf : Continuous f := by
    unfold f tr gordonEventScore gordonRowScore
    fun_prop
  have hG (a : I × J) : Continuous (G a) :=
    (gordonGradient_continuous φ φ' hcφ hcφ' a).comp htr
  have hH (a b : I × J) : Continuous (H a b) :=
    (gordonHessian_continuous φ φ' φ'' hcφ hcφ' hcφ'' a b).comp htr
  have hchain (x : ℝ → (I × J) → ℝ) (u : ℝ) (v : (I × J) → ℝ)
      (hx : ∀ a, HasDerivAt (fun t => x t a) (v a) u) :
      HasDerivAt (fun t => f (x t)) (∑ a, G a (x u) * v a) u :=
    gordonEventScore_chain φ φ' hdφ (fun t => tr (x t)) u v
      (fun a => (hx a).add_const (shift a))
  have hchainG (a : I × J) (x : ℝ → (I × J) → ℝ) (u : ℝ) (v : (I × J) → ℝ)
      (hx : ∀ b, HasDerivAt (fun t => x t b) (v b) u) :
      HasDerivAt (fun t => G a (x t)) (∑ b, H a b (x u) * v b) u :=
    gordonGradient_chain φ φ' φ'' hdφ hdφ' a (fun t => tr (x t)) u v
      (fun b => (hx b).add_const (shift b))
  have hw (a b : I × J) (x : (I × J) → ℝ) :
      0 ≤ ((∑ i, A a i * A b i) - (∑ i, B a i * B b i)) * H a b x := by
    by_cases hab : a.1 = b.1
    · rw [hrow a b hab, sub_self, zero_mul]
    · exact mul_nonneg (sub_nonneg.mpr (hcross a b hab))
        (gordonHessian_cross_nonneg φ φ' φ'' hφ hφ' a b (tr x) hab)
  exact gaussianSmoothComparison A B hAB hBA f G H hf hG hH 1 D (max E (D * D)) hD0
    (fun x => gordonEventScore_bound φ hφ _)
    (fun a x => gordonGradient_bound φ φ' hφ D hD a (tr x))
    (fun a b x => gordonHessian_bound φ φ' φ'' hφ D E hD0 hE0 hD hE a b (tr x))
    hchain hchainG hw

/-- A continuous function that vanishes outside [0,1] is bounded. -/
private theorem bounded_of_zero_outside_unit (f : ℝ → ℝ) (hf : Continuous f)
    (hz : ∀ x, x ∉ Set.Icc (0 : ℝ) 1 → f x = 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖f x‖ ≤ D := by
  obtain ⟨b, hb⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).bddAbove_image
    (f := fun x => ‖f x‖) hf.norm.continuousOn
  refine ⟨max 0 b, le_max_left _ _, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · exact (hb ⟨x, hx, rfl⟩).trans (le_max_right _ _)
  · rw [hz x hx, norm_zero]
    exact le_max_left _ _

/-- The standard smooth transition has uniformly bounded first and
second derivatives. The bounds follow from its constant tails and
compactness, with no asymptotic regularity assumption. -/
theorem smoothTransition_derivative_bounds :
    ∃ D E : ℝ, 0 ≤ D ∧ 0 ≤ E ∧
      (∀ x, ‖deriv Real.smoothTransition x‖ ≤ D) ∧
      (∀ x, ‖deriv (deriv Real.smoothTransition) x‖ ≤ E) := by
  have h2 : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  have h1 : ContDiff ℝ 1 (deriv Real.smoothTransition) := h2.deriv'
  have hz (x : ℝ) (hx : x ∉ Set.Icc (0 : ℝ) 1) : deriv Real.smoothTransition x = 0 := by
    by_cases h : x < 0
    · have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℝ)) := by
        filter_upwards [eventually_lt_nhds h] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      rw [he.deriv_eq, deriv_const]
    · have hx' : 1 < x := by
        by_contra! hn
        exact hx ⟨le_of_not_gt h, hn⟩
      have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ : ℝ => (1 : ℝ)) := by
        filter_upwards [eventually_gt_nhds hx'] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      rw [he.deriv_eq, deriv_const]
  have hzz (x : ℝ) (hx : x ∉ Set.Icc (0 : ℝ) 1) :
      deriv (deriv Real.smoothTransition) x = 0 := by
    have he : deriv Real.smoothTransition =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
      exact hz y hy
    rw [he.deriv_eq, deriv_const]
  obtain ⟨D, hD, hDb⟩ := bounded_of_zero_outside_unit _ h1.continuous hz
  obtain ⟨E, hE, hEb⟩ := bounded_of_zero_outside_unit _ h1.continuous_deriv_one hzz
  exact ⟨D, E, hD, hE, hDb, hEb⟩


/-- The strict-threshold approximation uses an actual smooth transition,
zero at the threshold, so atoms at the threshold cause no difficulty. -/
noncomputable def gordonCutoff (c : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.smoothTransition ((n : ℝ) * (x - c))

theorem gordonCutoff_eventually_indicator (c x : ℝ) :
    ∀ᶠ n : ℕ in atTop, gordonCutoff c n x = (if c < x then 1 else 0) := by
  by_cases hx : c < x
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x-c))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hdiv : 1 / (x-c) ≤ (n : ℝ) := hN.le.trans hcast
    have hp : 0 < x-c := sub_pos.mpr hx
    simp only [gordonCutoff, if_pos hx]
    exact Real.smoothTransition.one_of_one_le ((div_le_iff₀ hp).mp hdiv)
  · apply Eventually.of_forall
    intro n
    simp only [gordonCutoff, if_neg hx]
    exact Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr (le_of_not_gt hx)))

/-- A min-max event score formed from exact entry indicators is itself
the indicator that every row contains an entry above the threshold. -/
theorem gordonEventScore_eq_indicator {I J : Type*} [Fintype I] [Fintype J]
    (φ : ℝ → ℝ) (X : I → J → ℝ) (c : ℝ)
    (hφ : ∀ i j, φ (X i j) = (if c < X i j then 1 else 0)) :
    gordonEventScore φ X = (if ∀ i, ∃ j, c < X i j then 1 else 0) := by
  classical
  by_cases h : ∀ i, ∃ j, c < X i j
  · have hr (i : I) : gordonRowScore φ (X i) = 1 := by
      obtain ⟨j, hj⟩ := h i
      unfold gordonRowScore
      rw [← Finset.mul_prod_erase Finset.univ (fun k => 1 - φ (X i k)) (Finset.mem_univ j)]
      simp [hφ i j, hj]
    simp [gordonEventScore, hr, h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hr : gordonRowScore φ (X i) = 0 := by
      unfold gordonRowScore
      have ht (j : J) : ¬ c < X i j := fun hj => hi ⟨j,hj⟩
      simp [hφ, ht]
    unfold gordonEventScore
    rw [← Finset.mul_prod_erase Finset.univ (fun k => gordonRowScore φ (X k)) (Finset.mem_univ i)]
    simp [hr, h]

theorem gordonEventScore_cutoff_limit {I J : Type*} [Fintype I] [Fintype J]
    (X : I → J → ℝ) (c : ℝ) :
    Tendsto (fun n : ℕ => gordonEventScore (gordonCutoff c n) X) atTop
      (𝓝 (if ∀ i, ∃ j, c < X i j then 1 else 0)) := by
  have he : ∀ᶠ n : ℕ in atTop, ∀ i j,
      gordonCutoff c n (X i j) = (if c < X i j then 1 else 0) := by
    apply Filter.eventually_all.mpr
    intro i
    exact Filter.eventually_all.mpr (fun j => gordonCutoff_eventually_indicator c (X i j))
  exact tendsto_nhds_of_eventually_eq (he.mono (fun n hn =>
    gordonEventScore_eq_indicator (gordonCutoff c n) X c hn))

/-- Actual measurable event for the shifted Gaussian array. -/
def gordonStrictEvent {I J : Type*} {d : ℕ}
    (A : (I × J) → Fin d → ℝ) (shift : (I × J) → ℝ) (c : ℝ) :
    Set (Fin d → ℝ) :=
  {z | ∀ i, ∃ j, c < gaussianLinearImage A z (i,j) + shift (i,j)}

theorem gordonStrictEvent_measurable {I J : Type*} [Fintype I] [Fintype J] {d : ℕ}
    (A : (I × J) → Fin d → ℝ) (shift : (I × J) → ℝ) (c : ℝ) :
    MeasurableSet (gordonStrictEvent A shift c) := by
  have he : gordonStrictEvent A shift c =
      ⋂ i : I, ⋃ j : J, {z | c < gaussianLinearImage A z (i,j) + shift (i,j)} := by
    ext z
    simp [gordonStrictEvent]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iUnion
  intro j
  have hc : Continuous (fun z => gaussianLinearImage A z (i,j) + shift (i,j)) :=
    ((continuous_apply (i,j)).comp (gaussianLinearImage_continuous A)).add continuous_const
  exact measurableSet_lt measurable_const hc.measurable

/-- Dominated convergence of the smooth scores to the exact event
probability on the finite-dimensional Gaussian space. -/
theorem gordonSmoothScore_probability_limit {I J : Type*} [Fintype I] [Fintype J] {d : ℕ}
    (A : (I × J) → Fin d → ℝ) (shift : (I × J) → ℝ) (c : ℝ) :
    Tendsto (fun n : ℕ => ∫ z, gordonEventScore (gordonCutoff c n)
      (fun i j => gaussianLinearImage A z (i,j) + shift (i,j)) ∂standardGaussianPi d)
      atTop (𝓝 ((standardGaussianPi d).real (gordonStrictEvent A shift c))) := by
  let μ := standardGaussianPi d
  letI : IsProbabilityMeasure μ := by
    dsimp [μ, standardGaussianPi]
    infer_instance
  let f : ℕ → (Fin d → ℝ) → ℝ := fun n z =>
    gordonEventScore (gordonCutoff c n) (fun i j => gaussianLinearImage A z (i,j) + shift (i,j))
  let S := gordonStrictEvent A shift c
  have hs : MeasurableSet S := gordonStrictEvent_measurable A shift c
  have hc (n : ℕ) : Continuous (f n) := by
    have hφ : Continuous (gordonCutoff c n) := by
      unfold gordonCutoff
      exact Real.smoothTransition.continuous.comp (by fun_prop)
    unfold f gordonEventScore gordonRowScore
    have hA := gaussianLinearImage_continuous A
    fun_prop
  have hlim : Tendsto (fun n => ∫ z, f n z ∂μ) atTop
      (𝓝 (∫ z, S.indicator (fun _ => (1 : ℝ)) z ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (hc n).aestronglyMeasurable) (integrable_const _)
    · intro n
      apply ae_of_all
      intro z
      exact gordonEventScore_bound (gordonCutoff c n)
        (fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩) _
    · apply ae_of_all
      intro z
      have h := gordonEventScore_cutoff_limit
        (fun i j => gaussianLinearImage A z (i,j) + shift (i,j)) c
      simpa [f, S, gordonStrictEvent, Set.indicator] using h
  rw [integral_indicator_const 1 hs, smul_eq_mul, mul_one] at hlim
  exact hlim


/-- The actual finite-array Gordon comparison for strict min-max
events with arbitrary common deterministic shifts. The two Gaussian
arrays are represented by linear images of disjoint Gaussian blocks
(or any two orthogonal coefficient families). No smooth-comparison or
Gaussian-integration-by-parts axiom is required. -/
theorem gordonFiniteStrictComparison {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {d : ℕ}
    (A B : (I × J) → Fin (d + 1) → ℝ)
    (shift : (I × J) → ℝ) (c : ℝ)
    (hAB : ∀ a b, (∑ i, A a i * B b i) = 0)
    (hBA : ∀ a b, (∑ i, B a i * A b i) = 0)
    (hrow : ∀ a b, a.1 = b.1 →
      (∑ i, A a i * A b i) = ∑ i, B a i * B b i)
    (hcross : ∀ a b, a.1 ≠ b.1 →
      (∑ i, B a i * B b i) ≤ ∑ i, A a i * A b i) :
    standardGaussianPi (d + 1) (gordonStrictEvent B shift c) ≤
      standardGaussianPi (d + 1) (gordonStrictEvent A shift c) := by
  let μ := standardGaussianPi (d + 1)
  letI : IsProbabilityMeasure μ := by
    dsimp [μ, standardGaussianPi]
    infer_instance
  obtain ⟨D,E,hD0,hE0,hD,hE⟩ := smoothTransition_derivative_bounds
  have h2 : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  have h1 : ContDiff ℝ 1 (deriv Real.smoothTransition) := h2.deriv'
  have hmono : ∀ x, 0 ≤ deriv Real.smoothTransition x :=
    fun x => Real.smoothTransition.monotone.deriv_nonneg
  have hcompare (n : ℕ) :
      (∫ z, gordonEventScore (gordonCutoff c n)
        (fun i j => gaussianLinearImage B z (i,j) + shift (i,j)) ∂μ) ≤
      ∫ z, gordonEventScore (gordonCutoff c n)
        (fun i j => gaussianLinearImage A z (i,j) + shift (i,j)) ∂μ := by
    let k : ℝ := n
    have hk : 0 ≤ k := Nat.cast_nonneg _
    let ψ : ℝ → ℝ := fun x => deriv Real.smoothTransition (k*(x-c))*k
    let χ : ℝ → ℝ := fun x => deriv (deriv Real.smoothTransition) (k*(x-c))*k*k
    have hl (x : ℝ) : HasDerivAt (fun y => k*(y-c)) k x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).sub_const c).const_mul k
    have hdφ (x : ℝ) : HasDerivAt (gordonCutoff c n) (ψ x) x :=
      ((h2.differentiable (by norm_num) (k*(x-c))).hasDerivAt).comp x (hl x)
    have hdψ (x : ℝ) : HasDerivAt ψ (χ x) x := by
      have hbase : HasDerivAt (deriv Real.smoothTransition)
          (deriv (deriv Real.smoothTransition) (k*(x-c))) (k*(x-c)) :=
        (h1.differentiable (by norm_num) (k*(x-c))).hasDerivAt
      have hcomp : HasDerivAt (fun y => deriv Real.smoothTransition (k*(y-c)))
          (deriv (deriv Real.smoothTransition) (k*(x-c))*k) x := by
        simpa only [Function.comp_def, smul_eq_mul, mul_comm] using
          (HasDerivAt.scomp (h := fun y : ℝ => k * (y-c))
            (g₁ := deriv Real.smoothTransition) x hbase (hl x))
      exact hcomp.mul_const k
    have hcφ : Continuous (gordonCutoff c n) := by
      unfold gordonCutoff
      exact Real.smoothTransition.continuous.comp (by fun_prop)
    have hcψ : Continuous ψ := by
      unfold ψ
      exact (h1.continuous.comp (by fun_prop)).mul continuous_const
    have hcχ : Continuous χ := by
      unfold χ
      exact ((h1.continuous_deriv_one.comp (by fun_prop)).mul continuous_const).mul continuous_const
    have hψ (x : ℝ) : ‖ψ x‖ ≤ D*k := by
      unfold ψ
      rw [norm_mul, Real.norm_of_nonneg hk]
      exact mul_le_mul_of_nonneg_right (hD _) hk
    have hχ (x : ℝ) : ‖χ x‖ ≤ E*k*k := by
      unfold χ
      rw [norm_mul, norm_mul, Real.norm_of_nonneg hk]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hE _) hk) hk
    exact gordonSmoothEventComparison A B shift hAB hBA hrow hcross
      (gordonCutoff c n) ψ χ hdφ hdψ hcφ hcψ hcχ
      (fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
      (fun x => mul_nonneg (hmono _) hk) (D*k) (E*k*k)
      (mul_nonneg hD0 hk) (mul_nonneg (mul_nonneg hE0 hk) hk) hψ hχ
  have hle : μ.real (gordonStrictEvent B shift c) ≤ μ.real (gordonStrictEvent A shift c) :=
    le_of_tendsto_of_tendsto' (gordonSmoothScore_probability_limit B shift c)
      (gordonSmoothScore_probability_limit A shift c) hcompare
  exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top μ _)).mp hle


/-- The actual finite min-max value (nonempty index types). -/
noncomputable def finiteMinmax {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] (X : I → J → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun i => Finset.univ.sup' Finset.univ_nonempty (X i))

theorem finiteMinmax_gt_iff {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] (X : I → J → ℝ) (c : ℝ) :
    c < finiteMinmax X ↔ ∀ i, ∃ j, c < X i j := by
  unfold finiteMinmax
  simp only [Finset.lt_inf'_iff, Finset.lt_sup'_iff, Finset.mem_univ, true_implies, true_and]

/-- Equivalent lower-tail form of the finite Gordon theorem, written
as an inequality of measures of actual min-max values. -/
theorem gordonFiniteLowerTailComparison {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] [DecidableEq I] [DecidableEq J] {d : ℕ}
    (A B : (I × J) → Fin (d + 1) → ℝ)
    (shift : (I × J) → ℝ) (c : ℝ)
    (hAB : ∀ a b, (∑ i, A a i * B b i) = 0)
    (hBA : ∀ a b, (∑ i, B a i * A b i) = 0)
    (hrow : ∀ a b, a.1 = b.1 →
      (∑ i, A a i * A b i) = ∑ i, B a i * B b i)
    (hcross : ∀ a b, a.1 ≠ b.1 →
      (∑ i, B a i * B b i) ≤ ∑ i, A a i * A b i) :
    standardGaussianPi (d + 1)
      {z | finiteMinmax (fun i j => gaussianLinearImage A z (i,j) + shift (i,j)) ≤ c} ≤
    standardGaussianPi (d + 1)
      {z | finiteMinmax (fun i j => gaussianLinearImage B z (i,j) + shift (i,j)) ≤ c} := by
  let μ := standardGaussianPi (d + 1)
  letI : IsProbabilityMeasure μ := by
    dsimp [μ, standardGaussianPi]
    infer_instance
  have he (K : (I × J) → Fin (d + 1) → ℝ) :
      {z | finiteMinmax (fun i j => gaussianLinearImage K z (i,j) + shift (i,j)) ≤ c} =
        (gordonStrictEvent K shift c)ᶜ := by
    ext z
    change finiteMinmax (fun i j => gaussianLinearImage K z (i,j) + shift (i,j)) ≤ c ↔
      ¬ ∀ i, ∃ j, c < gaussianLinearImage K z (i,j) + shift (i,j)
    rw [← finiteMinmax_gt_iff]
    exact not_lt.symm
  rw [he A, he B]
  change μ (gordonStrictEvent A shift c)ᶜ ≤ μ (gordonStrictEvent B shift c)ᶜ
  rw [measure_compl (gordonStrictEvent_measurable A shift c) (measure_ne_top μ _),
      measure_compl (gordonStrictEvent_measurable B shift c) (measure_ne_top μ _), measure_univ]
  exact tsub_le_tsub_left (gordonFiniteStrictComparison A B shift c hAB hBA hrow hcross) 1


/-- Pointwise limits of finite min-max comparisons imply a strict lower
tail versus a closed lower tail. No continuity of the limit law is
needed. The two sequences may be defined on different Gaussian spaces. -/
theorem lowerTailComparison_of_pointwise_limits
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (Pₙ : ℕ → Ω → ℝ) (Qₙ : ℕ → Ξ → ℝ)
    (P : Ω → ℝ) (Q : Ξ → ℝ)
    (hPm : ∀ n, AEStronglyMeasurable (Pₙ n) μ)
    (hQm : ∀ n, AEStronglyMeasurable (Qₙ n) ν)
    (hP : ∀ ω, Tendsto (fun n => Pₙ n ω) atTop (𝓝 (P ω)))
    (hQ : ∀ ξ, Tendsto (fun n => Qₙ n ξ) atTop (𝓝 (Q ξ)))
    (hcomp : ∀ n t, μ {ω | Pₙ n ω ≤ t} ≤ ν {ξ | Qₙ n ξ ≤ t})
    (c : ℝ) :
    μ {ω | P ω < c} ≤ ν {ξ | Q ξ ≤ c} := by
  have hp := tendstoInMeasure_of_tendsto_ae hPm (ae_of_all μ hP)
  have hq := tendstoInMeasure_of_tendsto_ae hQm (ae_of_all ν hQ)
  have hbuf (δ : ℝ) (hδ : 0 < δ) :
      μ {ω | P ω ≤ c - δ - δ} ≤ ν {ξ | Q ξ ≤ c} := by
    have hpl := (tendstoInMeasure_iff_dist.mp hp) δ hδ
    have hql := (tendstoInMeasure_iff_dist.mp hq) δ hδ
    have ht : Tendsto (fun n =>
        (ν {ξ | Q ξ ≤ c} + ν {ξ | δ ≤ dist (Qₙ n ξ) (Q ξ)}) +
        μ {ω | δ ≤ dist (Pₙ n ω) (P ω)}) atTop (𝓝 (ν {ξ | Q ξ ≤ c})) := by
      simpa using (tendsto_const_nhds.add hql).add hpl
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds ht
    intro n
    calc
      μ {ω | P ω ≤ c - δ - δ} ≤
          μ ({ω | Pₙ n ω ≤ c - δ} ∪ {ω | δ ≤ dist (Pₙ n ω) (P ω)}) := by
        apply measure_mono
        intro ω hw
        change P ω ≤ c - δ - δ at hw
        change Pₙ n ω ≤ c - δ ∨ δ ≤ dist (Pₙ n ω) (P ω)
        by_cases h : Pₙ n ω ≤ c - δ
        · exact Or.inl h
        · right
          rw [Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ Pₙ n ω - P ω)]
          linarith
      _ ≤ μ {ω | Pₙ n ω ≤ c - δ} +
          μ {ω | δ ≤ dist (Pₙ n ω) (P ω)} := measure_union_le _ _
      _ ≤ ν {ξ | Qₙ n ξ ≤ c - δ} +
          μ {ω | δ ≤ dist (Pₙ n ω) (P ω)} :=
        add_le_add (hcomp n (c-δ)) le_rfl
      _ ≤ ν ({ξ | Q ξ ≤ c} ∪ {ξ | δ ≤ dist (Qₙ n ξ) (Q ξ)}) +
          μ {ω | δ ≤ dist (Pₙ n ω) (P ω)} := by
        apply add_le_add _ le_rfl
        apply measure_mono
        intro ξ hx
        change Qₙ n ξ ≤ c - δ at hx
        change Q ξ ≤ c ∨ δ ≤ dist (Qₙ n ξ) (Q ξ)
        by_cases h : Q ξ ≤ c
        · exact Or.inl h
        · right
          rw [Real.dist_eq, abs_of_nonpos (by linarith : Qₙ n ξ - Q ξ ≤ 0)]
          linarith
      _ ≤ _ := add_le_add (measure_union_le _ _) le_rfl
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ)+1)
  have hδ (n : ℕ) : 0 < δ n := by unfold δ; positivity
  let S : ℕ → Set Ω := fun n => {ω | P ω ≤ c - δ n - δ n}
  have hS : Monotone S := by
    intro n m hnm ω hw
    have hh : δ m ≤ δ n := by
      unfold δ
      apply one_div_le_one_div_of_le (by positivity)
      have hnm' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
      linarith
    change P ω ≤ c - δ n - δ n at hw
    change P ω ≤ c - δ m - δ m
    linarith
  have he : {ω | P ω < c} = ⋃ n, S n := by
    ext ω
    constructor
    · intro hw
      change P ω < c at hw
      obtain ⟨n, hn⟩ := exists_nat_gt (2 / (c-P ω))
      have hnp : 0 < (n : ℝ)+1 := by positivity
      have hden : 0 < c-P ω := sub_pos.mpr hw
      have hlarge : 2 ≤ ((n : ℝ)+1)*(c-P ω) :=
        (div_le_iff₀ hden).mp (by linarith)
      have hsmall : 2 / ((n : ℝ)+1) ≤ c-P ω :=
        (div_le_iff₀ hnp).mpr (by linarith only [hlarge, mul_comm (c-P ω) ((n : ℝ)+1)])
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      change P ω ≤ c - δ n - δ n
      unfold δ
      linarith only [hsmall, show (2 : ℝ) / ((n : ℝ)+1) =
        1 / ((n : ℝ)+1) + 1 / ((n : ℝ)+1) by ring]
    · intro hw
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hw
      change P ω ≤ c - δ n - δ n at hn
      change P ω < c
      linarith [hδ n]
  rw [he, hS.measure_iUnion]
  exact iSup_le (fun n => hbuf (δ n) (hδ n))

/-- Deterministic finite-net approximation: if every continuous row and
column can be uniformly approximated by a sampled row/column, then the
sampled finite min-max value differs from the attained full value by
at most the uniform error. The row maxima and their minimizing row are
ordinary attainment hypotheses, subsequently supplied by compactness. -/
theorem finiteMinmax_net_error
    {X Y I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (p : X → Y → ℝ) (r : X → ℝ) (V ε : ℝ)
    (xs : I → X) (ys : J → Y)
    (hrow : ∀ x y, p x y ≤ r x)
    (hrowMax : ∀ x, ∃ y, p x y = r x)
    (hmin : ∀ x, V ≤ r x)
    (hminAttain : ∃ x, r x = V)
    (hxs : ∀ x, ∃ i, ∀ y, |p (xs i) y - p x y| ≤ ε)
    (hys : ∀ y, ∃ j, ∀ x, |p x (ys j) - p x y| ≤ ε) :
    |finiteMinmax (fun i j => p (xs i) (ys j)) - V| ≤ ε := by
  classical
  apply abs_le.mpr
  constructor
  · have hlow : V - ε ≤ finiteMinmax (fun i j => p (xs i) (ys j)) := by
      unfold finiteMinmax
      apply (Finset.le_inf'_iff _ _).mpr
      intro i _
      obtain ⟨y, hy⟩ := hrowMax (xs i)
      obtain ⟨j, hj⟩ := hys y
      have hh : V - ε ≤ p (xs i) (ys j) := by
        have ha := (abs_le.mp (hj (xs i))).1
        linarith only [ha, hy, hmin (xs i)]
      exact hh.trans (Finset.le_sup' (fun k : J => p (xs i) (ys k)) (Finset.mem_univ j))
    linarith
  · obtain ⟨x, hx⟩ := hminAttain
    obtain ⟨i, hi⟩ := hxs x
    have hup : finiteMinmax (fun i j => p (xs i) (ys j)) ≤ V + ε := by
      unfold finiteMinmax
      apply (Finset.inf'_le _ (Finset.mem_univ i)).trans
      apply (Finset.sup'_le_iff _ _).mpr
      intro j _
      have ha := (abs_le.mp (hi (ys j))).2
      linarith only [ha, hrow x (ys j), hx]
    linarith


/-- At least half of a centered standard Gaussian law lies on the
nonpositive half-line. Reflection invariance and the union bound are
enough; no separate non-atomicity claim is needed for the factor two. -/
theorem standardGaussian_nonpositive_half :
    (1 : ℝ≥0∞) / 2 ≤ gaussianReal 0 1 (Set.Iic (0 : ℝ)) := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hmap : γ.map (fun x : ℝ => -x) = γ := by
    simpa [γ] using (gaussianReal_map_neg (μ := 0) (v := 1))
  have hpre : (fun x : ℝ => -x) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici (0 : ℝ) := by
    ext x
    simp
  have heq : γ (Set.Iic (0 : ℝ)) = γ (Set.Ici (0 : ℝ)) := by
    calc
      γ (Set.Iic (0 : ℝ)) = (γ.map (fun x : ℝ => -x)) (Set.Iic (0 : ℝ)) := by rw [hmap]
      _ = γ ((fun x : ℝ => -x) ⁻¹' Set.Iic (0 : ℝ)) :=
        Measure.map_apply (by fun_prop) measurableSet_Iic
      _ = _ := by rw [hpre]
  have hun : Set.Iic (0 : ℝ) ∪ Set.Ici (0 : ℝ) = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_univ, iff_true]
    exact le_total x 0
  have hγ : γ Set.univ = 1 := by
    simp [γ]
  have ht : (1 : ℝ≥0∞) ≤ γ (Set.Iic (0 : ℝ)) + γ (Set.Iic (0 : ℝ)) := by
    calc
      1 = γ (Set.Iic (0 : ℝ) ∪ Set.Ici (0 : ℝ)) := by rw [hun, hγ]
      _ ≤ γ (Set.Iic (0 : ℝ)) + γ (Set.Ici (0 : ℝ)) := measure_union_le _ _
      _ = _ := by rw [← heq]
  change (1 : ℝ≥0∞) / 2 ≤ γ (Set.Iic (0 : ℝ))
  apply (ENNReal.div_le_iff (by norm_num) (by norm_num)).mpr
  simpa only [mul_two] using ht

/-- Remove the independent scalar normal used to equalize variances in
Gordon's comparison. The augmentation must be monotone for a
nonpositive scalar; the product measure expresses independence.
The factor 2 is derived rather than postulated. -/
theorem gordon_remove_scalar_factor_two
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (P : Ω → ℝ) (aug : Ω × ℝ → ℝ) (Q : Ξ → ℝ) (c : ℝ)
    (hmono : ∀ ω t, t ≤ 0 → aug (ω,t) ≤ P ω)
    (hcmp : (μ.prod (gaussianReal 0 1)) {z | aug z < c} ≤ ν {ξ | Q ξ ≤ c}) :
    μ {ω | P ω < c} ≤ 2 * ν {ξ | Q ξ ≤ c} := by
  let γ : Measure ℝ := gaussianReal 0 1
  let S : Set Ω := {ω | P ω < c}
  let T : Set ℝ := Set.Iic 0
  have hsub : S ×ˢ T ⊆ {z | aug z < c} := by
    rintro ⟨ω,t⟩ ⟨hω,ht⟩
    exact (hmono ω t ht).trans_lt hω
  have hprod : μ S * γ T ≤ ν {ξ | Q ξ ≤ c} := by
    calc
      μ S * γ T = (μ.prod γ) (S ×ˢ T) := (Measure.prod_prod _ _).symm
      _ ≤ (μ.prod γ) {z | aug z < c} := measure_mono hsub
      _ ≤ _ := hcmp
  have hhalf : (1 : ℝ≥0∞) / 2 ≤ γ T := standardGaussian_nonpositive_half
  have hh : μ S / 2 ≤ ν {ξ | Q ξ ≤ c} := by
    calc
      μ S / 2 = μ S * (1 / 2) := by simp [div_eq_mul_inv]
      _ ≤ μ S * γ T := by gcongr
      _ ≤ _ := hprod
  exact (ENNReal.div_le_iff' (by norm_num) (by norm_num)).mp hh


/-- The compact metric index spaces admit nonempty finite nets at
every positive resolution. -/
theorem compact_finite_net {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] (ε : ℝ) (hε : 0 < ε) :
    ∃ t : Finset X, t.Nonempty ∧ ∀ x : X, ∃ y ∈ t, dist x y < ε := by
  classical
  obtain ⟨s, _, hs, hcover⟩ := finite_cover_balls_of_compact
    (isCompact_univ : IsCompact (Set.univ : Set X)) hε
  have hc (x : X) : ∃ y ∈ hs.toFinset, dist x y < ε := by
    have hx := hcover (Set.mem_univ x)
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hys, hb⟩ := Set.mem_iUnion.mp hy
    exact ⟨y, hs.mem_toFinset.mpr hys, hb⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨y, hy, _⟩ := hc x
  exact ⟨hs.toFinset, ⟨y,hy⟩, hc⟩

/-- Attainment of row maxima and of the minimizing row for a continuous
payoff on a product of nonempty compact metric spaces. In addition
the row maximum is continuous, by uniform continuity of the payoff. -/
theorem compactMinmax_attainment {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    [Nonempty X] [Nonempty Y] (p : X → Y → ℝ)
    (hp : Continuous (fun xy : X × Y => p xy.1 xy.2)) :
    ∃ (r : X → ℝ) (V : ℝ), Continuous r ∧
      (∀ x y, p x y ≤ r x) ∧
      (∀ x, ∃ y, p x y = r x) ∧
      (∀ x, V ≤ r x) ∧ (∃ x, r x = V) := by
  classical
  have hmax (x : X) : ∃ y : Y, ∀ z : Y, p x z ≤ p x y := by
    have hc : Continuous (p x) := hp.comp (continuous_const.prodMk continuous_id)
    obtain ⟨y, _, hy⟩ := (isCompact_univ : IsCompact (Set.univ : Set Y)).exists_isMaxOn
      Set.univ_nonempty hc.continuousOn
    exact ⟨y, fun z => isMaxOn_iff.mp hy z (Set.mem_univ z)⟩
  choose row hrow using hmax
  let r : X → ℝ := fun x => p x (row x)
  have hu : UniformContinuous (fun xy : X × Y => p xy.1 xy.2) :=
    CompactSpace.uniformContinuous_of_continuous hp
  have hr : UniformContinuous r := by
    apply Metric.uniformContinuous_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuous_iff.mp hu ε hε
    refine ⟨δ,hδ,?_⟩
    intro x x' hx
    have h1 := hclose (show dist (x,row x) (x',row x) < δ by simpa using hx)
    have h2 := hclose (show dist (x,row x') (x',row x') < δ by simpa using hx)
    rw [Real.dist_eq] at h1 h2 ⊢
    change |p x (row x) - p x' (row x')| < ε
    exact abs_lt.mpr ⟨by linarith only [(abs_lt.mp h2).1, hrow x (row x')],
      by linarith only [(abs_lt.mp h1).2, hrow x' (row x)]⟩
  obtain ⟨x, _, hx⟩ := (isCompact_univ : IsCompact (Set.univ : Set X)).exists_isMinOn
    Set.univ_nonempty hr.continuous.continuousOn
  exact ⟨r,r x,hr.continuous,hrow,fun y => ⟨row y,rfl⟩,
    fun y => isMinOn_iff.mp hx y (Set.mem_univ y), ⟨x,rfl⟩⟩

/-- Uniform continuity converts sufficiently fine finite metric nets
into a uniform approximation of the min-max value. -/
theorem compactMinmax_net_convergence {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    {I J : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    [∀ n, Nonempty (I n)] [∀ n, Nonempty (J n)]
    (p : X → Y → ℝ) (hp : Continuous (fun xy : X × Y => p xy.1 xy.2))
    (r : X → ℝ) (V : ℝ)
    (hrow : ∀ x y, p x y ≤ r x) (hmax : ∀ x, ∃ y, p x y = r x)
    (hmin : ∀ x, V ≤ r x) (hatt : ∃ x, r x = V)
    (xs : ∀ n, I n → X) (ys : ∀ n, J n → Y)
    (hx : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ x, ∃ i, dist (xs n i) x < δ)
    (hy : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ y, ∃ j, dist (ys n j) y < δ) :
    Tendsto (fun n => finiteMinmax (fun i j => p (xs n i) (ys n j))) atTop (𝓝 V) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε / 2 := by positivity
  have hu := CompactSpace.uniformContinuous_of_continuous hp
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuous_iff.mp hu (ε/2) he
  filter_upwards [hx δ hδ,hy δ hδ] with n hn hm
  have hX (x : X) : ∃ i, ∀ y, |p (xs n i) y - p x y| ≤ ε/2 := by
    obtain ⟨i,hi⟩ := hn x
    refine ⟨i,fun y => ?_⟩
    have h := hclose (show dist (xs n i,y) (x,y) < δ by simpa using hi)
    exact (by simpa only [Real.dist_eq] using h.le)
  have hY (y : Y) : ∃ j, ∀ x, |p x (ys n j) - p x y| ≤ ε/2 := by
    obtain ⟨j,hj⟩ := hm y
    refine ⟨j,fun x => ?_⟩
    have h := hclose (show dist (x,ys n j) (x,y) < δ by simpa using hj)
    exact (by simpa only [Real.dist_eq] using h.le)
  rw [Real.dist_eq]
  exact (finiteMinmax_net_error p r V (ε/2) (xs n) (ys n)
    hrow hmax hmin hatt hX hY).trans_lt (by linarith)


/-- The full (not discretized) min-max value. -/
noncomputable def compactMinmaxValue {X Y : Type*} (p : X → Y → ℝ) : ℝ :=
  sInf (Set.range (fun x => sSup (Set.range (p x))))

theorem compactMinmaxValue_eq_of_attainment {X Y : Type*}
    (p : X → Y → ℝ) (r : X → ℝ) (V : ℝ)
    (hrow : ∀ x y, p x y ≤ r x) (hmax : ∀ x, ∃ y, p x y = r x)
    (hmin : ∀ x, V ≤ r x) (hatt : ∃ x, r x = V) :
    compactMinmaxValue p = V := by
  have hr (x : X) : sSup (Set.range (p x)) = r x := by
    apply IsGreatest.csSup_eq
    exact ⟨hmax x, fun z ⟨y,hy⟩ => hy ▸ hrow x y⟩
  unfold compactMinmaxValue
  simp_rw [hr]
  apply IsLeast.csInf_eq
  exact ⟨hatt, fun z ⟨x,hx⟩ => hx ▸ hmin x⟩

theorem finiteMinmax_continuous {I J Z : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] [TopologicalSpace Z]
    (p : Z → I → J → ℝ) (hp : ∀ i j, Continuous (fun z => p z i j)) :
    Continuous (fun z => finiteMinmax (p z)) := by
  unfold finiteMinmax
  apply Continuous.finset_inf'_apply
  intro i _
  apply Continuous.finset_sup'_apply
  intro j _
  exact hp i j

/-- Compact-index Gaussian comparison, proved using deterministic
finite nets and the finite-array probability theorem. All Gaussian
coefficients and deterministic shifts are continuous in the compact
indices. The covariance comparison is explicit, and the conclusion
allows atoms at the threshold. -/
theorem gordonCompactLowerTailComparison {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    [Nonempty X] [Nonempty Y] {d : ℕ}
    (A B : X → Y → Fin (d+1) → ℝ) (shift : X → Y → ℝ)
    (hcA : ∀ i, Continuous (fun xy : X × Y => A xy.1 xy.2 i))
    (hcB : ∀ i, Continuous (fun xy : X × Y => B xy.1 xy.2 i))
    (hcS : Continuous (fun xy : X × Y => shift xy.1 xy.2))
    (hAB : ∀ x y x' y', (∑ i, A x y i * B x' y' i) = 0)
    (hBA : ∀ x y x' y', (∑ i, B x y i * A x' y' i) = 0)
    (hrow : ∀ x y y', (∑ i, A x y i * A x y' i) = ∑ i, B x y i * B x y' i)
    (hcov : ∀ x y x' y', (∑ i, B x y i * B x' y' i) ≤ ∑ i, A x y i * A x' y' i)
    (c : ℝ) :
    standardGaussianPi (d+1)
      {z | compactMinmaxValue (fun x y => (∑ i, A x y i * z i) + shift x y) < c} ≤
    standardGaussianPi (d+1)
      {z | compactMinmaxValue (fun x y => (∑ i, B x y i * z i) + shift x y) ≤ c} := by
  classical
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ)+1)
  have he (n : ℕ) : 0 < e n := by unfold e; positivity
  choose tx htx hx using fun n => compact_finite_net (X := X) (e n) (he n)
  choose ty hty hy using fun n => compact_finite_net (X := Y) (e n) (he n)
  let I : ℕ → Type _ := fun n => {x : X // x ∈ tx n}
  let J : ℕ → Type _ := fun n => {y : Y // y ∈ ty n}
  letI : ∀ n, Fintype (I n) := fun n => inferInstanceAs (Fintype {x : X // x ∈ tx n})
  letI : ∀ n, Fintype (J n) := fun n => inferInstanceAs (Fintype {y : Y // y ∈ ty n})
  letI : ∀ n, Nonempty (I n) := fun n => by
    obtain ⟨x,hx⟩ := htx n
    exact ⟨⟨x,hx⟩⟩
  letI : ∀ n, Nonempty (J n) := fun n => by
    obtain ⟨y,hy⟩ := hty n
    exact ⟨⟨y,hy⟩⟩
  let xs : ∀ n, I n → X := fun _ i => i.val
  let ys : ∀ n, J n → Y := fun _ j => j.val
  have hres (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, e n < δ := by
    obtain ⟨N,hN⟩ := exists_nat_gt (1 / δ)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpos : 0 < (n : ℝ)+1 := by positivity
    unfold e
    apply (div_lt_iff₀ hpos).mpr
    have h := (div_lt_iff₀ hδ).mp hN
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hcast) hδ.le, hδ]
  have hX (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n : ℕ in atTop, ∀ x, ∃ i, dist (xs n i) x < δ := by
    filter_upwards [hres δ hδ] with n hn x
    obtain ⟨y,hy,hxy⟩ := hx n x
    exact ⟨⟨y,hy⟩, by simpa only [xs, dist_comm] using hxy.trans hn⟩
  have hY (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n : ℕ in atTop, ∀ y, ∃ j, dist (ys n j) y < δ := by
    filter_upwards [hres δ hδ] with n hn y
    obtain ⟨x,hx,hyx⟩ := hy n y
    exact ⟨⟨x,hx⟩, by simpa only [ys, dist_comm] using hyx.trans hn⟩
  let μ := standardGaussianPi (d+1)
  letI : IsProbabilityMeasure μ := by
    dsimp [μ,standardGaussianPi]
    infer_instance
  let val (K : X → Y → Fin (d+1) → ℝ) (z : Fin (d+1) → ℝ) (x : X) (y : Y) :=
    (∑ i, K x y i * z i) + shift x y
  let seq (K : X → Y → Fin (d+1) → ℝ) (n : ℕ) (z : Fin (d+1) → ℝ) :=
    finiteMinmax (fun i : I n => fun j : J n => val K z (xs n i) (ys n j))
  have hmeas (K : X → Y → Fin (d+1) → ℝ) (n : ℕ) :
      AEStronglyMeasurable (seq K n) μ := by
    apply Continuous.aestronglyMeasurable
    apply finiteMinmax_continuous
    intro i j
    unfold val
    fun_prop
  have hlim (K : X → Y → Fin (d+1) → ℝ)
      (hcK : ∀ i, Continuous (fun xy : X × Y => K xy.1 xy.2 i))
      (z : Fin (d+1) → ℝ) :
      Tendsto (fun n => seq K n z) atTop (𝓝 (compactMinmaxValue (val K z))) := by
    have hp : Continuous (fun xy : X × Y => val K z xy.1 xy.2) := by
      unfold val
      apply Continuous.add _ hcS
      exact continuous_finset_sum _ (fun i _ => (hcK i).mul continuous_const)
    obtain ⟨r,V,_,hr,hm,hl,ha⟩ := compactMinmax_attainment (val K z) hp
    rw [compactMinmaxValue_eq_of_attainment (val K z) r V hr hm hl ha]
    exact compactMinmax_net_convergence (val K z) hp r V hr hm hl ha xs ys hX hY
  apply lowerTailComparison_of_pointwise_limits μ μ (seq A) (seq B)
    (fun z => compactMinmaxValue (val A z)) (fun z => compactMinmaxValue (val B z))
    (hmeas A) (hmeas B) (hlim A hcA) (hlim B hcB) _ c
  intro n t
  exact gordonFiniteLowerTailComparison
    (fun a : I n × J n => A (xs n a.1) (ys n a.2))
    (fun a : I n × J n => B (xs n a.1) (ys n a.2))
    (fun a : I n × J n => shift (xs n a.1) (ys n a.2)) t
    (fun a b => hAB _ _ _ _) (fun a b => hBA _ _ _ _)
    (fun a b hab => by simp only [hab]; exact hrow _ _ _)
    (fun a b _ => hcov _ _ _ _)


/-- Independent coordinates of the augmented matrix process and
the auxiliary vector process. The left block contains the matrix and
the variance-correcting scalar; the right block contains g and h. -/
abbrev GordonCoordinates (I J : Type*) := ((I × J) ⊕ Unit) ⊕ (I ⊕ J)

noncomputable def gordonMatrixCoeff {I J : Type*} [Fintype I] [Fintype J]
    (r : EuclideanSpace ℝ J) (n : EuclideanSpace ℝ I) :
    GordonCoordinates I J → ℝ
  | Sum.inl (Sum.inl ij) => n ij.1 * r ij.2
  | Sum.inl (Sum.inr _) => ‖r‖ * ‖n‖
  | Sum.inr _ => 0

noncomputable def gordonVectorCoeff {I J : Type*} [Fintype I] [Fintype J]
    (r : EuclideanSpace ℝ J) (n : EuclideanSpace ℝ I) :
    GordonCoordinates I J → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl i) => ‖r‖ * n i
  | Sum.inr (Sum.inr j) => ‖n‖ * r j

theorem gordonMatrixVector_orthogonal {I J : Type*} [Fintype I] [Fintype J]
    (r r' : EuclideanSpace ℝ J) (n n' : EuclideanSpace ℝ I) :
    (∑ k, gordonMatrixCoeff r n k * gordonVectorCoeff r' n' k) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro k _
  rcases k with k | k <;> simp [gordonMatrixCoeff, gordonVectorCoeff]

/-- Actual coefficient sum for the matrix plus scalar normal.
This establishes the covariance formula of the primary process,
not merely a formal identity between two abstract inner products. -/
theorem gordonMatrixCoeff_covariance {I J : Type*} [Fintype I] [Fintype J]
    (r r' : EuclideanSpace ℝ J) (n n' : EuclideanSpace ℝ I) :
    (∑ k, gordonMatrixCoeff r n k * gordonMatrixCoeff r' n' k) =
      ⟪r,r'⟫_ℝ * ⟪n,n'⟫_ℝ + (‖r‖ * ‖r'‖) * (‖n‖ * ‖n'‖) := by
  classical
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, gordonMatrixCoeff,
    zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_unique,
    PiLp.inner_apply, RCLike.inner_apply',
    RCLike.conj_to_real]
  have he : (∑ i : I, ∑ j : J, n i * r j * (n' i * r' j)) =
      (∑ i : I, n i * n' i) * (∑ j : J, r j * r' j) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  ring

/-- Actual coefficient sum of the auxiliary Gaussian vector process. -/
theorem gordonVectorCoeff_covariance {I J : Type*} [Fintype I] [Fintype J]
    (r r' : EuclideanSpace ℝ J) (n n' : EuclideanSpace ℝ I) :
    (∑ k, gordonVectorCoeff r n k * gordonVectorCoeff r' n' k) =
      (‖r‖ * ‖r'‖) * ⟪n,n'⟫_ℝ + (‖n‖ * ‖n'‖) * ⟪r,r'⟫_ℝ := by
  classical
  simp only [Fintype.sum_sum_type, gordonVectorCoeff, zero_mul,
    Finset.sum_const_zero, zero_add, PiLp.inner_apply, RCLike.inner_apply',
    RCLike.conj_to_real]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  all_goals
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- The covariance ordering needed by the comparison theorem now
follows for the explicit matrix and vector coefficient arrays. -/
theorem gordonActualCovariance_order {I J : Type*} [Fintype I] [Fintype J]
    (r r' : EuclideanSpace ℝ J) (n n' : EuclideanSpace ℝ I) :
    (∑ k, gordonVectorCoeff r n k * gordonVectorCoeff r' n' k) ≤
      ∑ k, gordonMatrixCoeff r n k * gordonMatrixCoeff r' n' k := by
  rw [gordonMatrixCoeff_covariance, gordonVectorCoeff_covariance]
  exact sub_nonneg.mp (gordon_covariance_nonneg r r' n n')

theorem gordonActualCovariance_same_min {I J : Type*} [Fintype I] [Fintype J]
    (r : EuclideanSpace ℝ J) (n n' : EuclideanSpace ℝ I) :
    (∑ k, gordonMatrixCoeff r n k * gordonMatrixCoeff r n' k) =
      ∑ k, gordonVectorCoeff r n k * gordonVectorCoeff r n' k := by
  rw [gordonMatrixCoeff_covariance, gordonVectorCoeff_covariance]
  exact sub_eq_zero.mp (gordon_covariance_same_left r n n')

/-- The augmented random matrix payoff expressed by a single linear
Gaussian coefficient family. The stochastic inputs in this formula
are the actual independent matrix and scalar coordinates. -/
theorem gordonMatrixCoeff_expand {I J : Type*} [Fintype I] [Fintype J]
    (r : EuclideanSpace ℝ J) (n : EuclideanSpace ℝ I)
    (z : GordonCoordinates I J → ℝ) :
    (∑ k, gordonMatrixCoeff r n k * z k) =
      (∑ i : I, ∑ j : J, n i * z (.inl (.inl (i,j))) * r j) +
      ‖r‖ * ‖n‖ * z (.inl (.inr ())) := by
  classical
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, gordonMatrixCoeff,
    zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_unique, show (default : Unit) = () by rfl]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem gordonVectorCoeff_expand {I J : Type*} [Fintype I] [Fintype J]
    (r : EuclideanSpace ℝ J) (n : EuclideanSpace ℝ I)
    (z : GordonCoordinates I J → ℝ) :
    (∑ k, gordonVectorCoeff r n k * z k) =
      ‖r‖ * (∑ i : I, z (.inr (.inl i)) * n i) +
      ‖n‖ * (∑ j : J, z (.inr (.inr j)) * r j) := by
  classical
  simp only [Fintype.sum_sum_type, gordonVectorCoeff, zero_mul,
    Finset.sum_const_zero, zero_add, Finset.mul_sum]
  congr 1
  all_goals
    apply Finset.sum_congr rfl
    intro i _
    ring


/-- Standard independent Gaussian coordinates indexed by any finite type. -/
noncomputable def gaussianProduct (K : Type*) [Fintype K] : Measure (K → ℝ) :=
  Measure.pi (fun _ : K => gaussianReal 0 1)

/-- Gaussian compact-index comparison is invariant under reindexing
the independent Gaussian coordinates. This removes the artificial
Fin-indexed representation used to establish multivariate Stein. -/
theorem gordonCompactComparison_reindex {X Y K : Type*}
    [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    [Nonempty X] [Nonempty Y] [Fintype K] [Nonempty K]
    (A B : X → Y → K → ℝ) (shift : X → Y → ℝ)
    (hcA : ∀ i, Continuous (fun xy : X × Y => A xy.1 xy.2 i))
    (hcB : ∀ i, Continuous (fun xy : X × Y => B xy.1 xy.2 i))
    (hcS : Continuous (fun xy : X × Y => shift xy.1 xy.2))
    (hAB : ∀ x y x' y', (∑ i, A x y i * B x' y' i) = 0)
    (hBA : ∀ x y x' y', (∑ i, B x y i * A x' y' i) = 0)
    (hrow : ∀ x y y', (∑ i, A x y i * A x y' i) = ∑ i, B x y i * B x y' i)
    (hcov : ∀ x y x' y', (∑ i, B x y i * B x' y' i) ≤ ∑ i, A x y i * A x' y' i)
    (c : ℝ) :
    gaussianProduct K
      {z | compactMinmaxValue (fun x y => (∑ i, A x y i * z i) + shift x y) < c} ≤
    gaussianProduct K
      {z | compactMinmaxValue (fun x y => (∑ i, B x y i * z i) + shift x y) ≤ c} := by
  classical
  let d := Fintype.card K - 1
  have hd : d+1 = Fintype.card K := Nat.sub_add_cancel (Fintype.card_pos : 0 < Fintype.card K)
  let e : Fin (d+1) ≃ K := (finCongr hd).trans (Fintype.equivFin K).symm
  let E := MeasurableEquiv.piCongrLeft (fun _ : K => ℝ) e
  have hm : MeasurePreserving E (standardGaussianPi (d+1)) (gaussianProduct K) :=
    measurePreserving_piCongrLeft (fun _ : K => gaussianReal 0 1) e
  have hsum (f : K → ℝ) : (∑ i : Fin (d+1), f (e i)) = ∑ i : K, f i :=
    Equiv.sum_comp e f
  have hval (C : X → Y → K → ℝ) (z : Fin (d+1) → ℝ) (x : X) (y : Y) :
      (∑ i : K, C x y i * E z i) =
        ∑ j : Fin (d+1), C x y (e j) * z j := by
    rw [← hsum (fun i => C x y i * E z i)]
    simp only [E, MeasurableEquiv.piCongrLeft_apply_apply]
  have hP (C : X → Y → K → ℝ) (z : Fin (d+1) → ℝ) :
      compactMinmaxValue (fun x y => (∑ i : K, C x y i * E z i) + shift x y) =
      compactMinmaxValue (fun x y => (∑ j : Fin (d+1), C x y (e j) * z j) + shift x y) := by
    congr 1
    funext x y
    rw [hval]
  rw [← hm.map_eq, E.map_apply, E.map_apply]
  change standardGaussianPi (d+1)
      {z | compactMinmaxValue (fun x y => (∑ i : K, A x y i * E z i) + shift x y) < c} ≤
    standardGaussianPi (d+1)
      {z | compactMinmaxValue (fun x y => (∑ i : K, B x y i * E z i) + shift x y) ≤ c}
  simp_rw [hP]
  apply gordonCompactLowerTailComparison
    (fun x y i => A x y (e i)) (fun x y i => B x y (e i)) shift
    (fun i => hcA (e i)) (fun i => hcB (e i)) hcS
  · intro x y x' y'
    exact (hsum (fun i => A x y i * B x' y' i)).trans (hAB x y x' y')
  · intro x y x' y'
    exact (hsum (fun i => B x y i * A x' y' i)).trans (hBA x y x' y')
  · intro x y y'
    rw [hsum (fun i => A x y i * A x y' i), hsum (fun i => B x y i * B x y' i)]
    exact hrow x y y'
  · intro x y x' y'
    rw [hsum (fun i => B x y i * B x' y' i), hsum (fun i => A x y i * A x' y' i)]
    exact hcov x y x' y'

/-- The matrix/auxiliary comparison for continuous compact index
spaces and any deterministic continuous payoff. The resource and
consumer maps need not be injective: deterministic slack coordinates
may be attached to either index. -/
theorem gordonAugmentedMatrixComparison {X Y I J : Type*}
    [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    [Nonempty X] [Nonempty Y] [Fintype I] [Fintype J]
    (r : X → EuclideanSpace ℝ J) (n : Y → EuclideanSpace ℝ I)
    (hr : Continuous r) (hn : Continuous n)
    (shift : X → Y → ℝ)
    (hs : Continuous (fun xy : X × Y => shift xy.1 xy.2))
    (c : ℝ) :
    gaussianProduct (GordonCoordinates I J)
      {z | compactMinmaxValue (fun x y =>
        (∑ i : I, ∑ j : J, n y i * z (.inl (.inl (i,j))) * r x j) +
        ‖r x‖ * ‖n y‖ * z (.inl (.inr ())) + shift x y) < c} ≤
    gaussianProduct (GordonCoordinates I J)
      {z | compactMinmaxValue (fun x y =>
        ‖r x‖ * (∑ i : I, z (.inr (.inl i)) * n y i) +
        ‖n y‖ * (∑ j : J, z (.inr (.inr j)) * r x j) + shift x y) ≤ c} := by
  classical
  let A := fun x y => gordonMatrixCoeff (r x) (n y)
  let B := fun x y => gordonVectorCoeff (r x) (n y)
  have hR : Continuous (fun xy : X × Y => r xy.1) := hr.comp continuous_fst
  have hN : Continuous (fun xy : X × Y => n xy.2) := hn.comp continuous_snd
  have hrc (j : J) : Continuous (fun xy : X × Y => r xy.1 j) :=
    (PiLp.continuous_apply 2 (fun _ : J => ℝ) j).comp hR
  have hnc (i : I) : Continuous (fun xy : X × Y => n xy.2 i) :=
    (PiLp.continuous_apply 2 (fun _ : I => ℝ) i).comp hN
  have hA (k : GordonCoordinates I J) : Continuous (fun xy : X × Y => A xy.1 xy.2 k) := by
    rcases k with (ij | u) | k
    · exact (hnc ij.1).mul (hrc ij.2)
    · exact hR.norm.mul hN.norm
    · exact continuous_const
  have hB (k : GordonCoordinates I J) : Continuous (fun xy : X × Y => B xy.1 xy.2 k) := by
    rcases k with k | i | j
    · exact continuous_const
    · exact hR.norm.mul (hnc i)
    · exact hN.norm.mul (hrc j)
  have hab (x : X) (y : Y) (x' : X) (y' : Y) :
      (∑ k, A x y k * B x' y' k) = 0 :=
    gordonMatrixVector_orthogonal (r x) (r x') (n y) (n y')
  have hba (x : X) (y : Y) (x' : X) (y' : Y) :
      (∑ k, B x y k * A x' y' k) = 0 := by
    simp_rw [mul_comm (B x y _)]
    exact hab x' y' x y
  have h := gordonCompactComparison_reindex A B shift hA hB hs hab hba
    (fun x y y' => gordonActualCovariance_same_min (r x) (n y) (n y'))
    (fun x y x' y' => gordonActualCovariance_order (r x) (r x') (n y) (n y')) c
  simpa only [A, B, gordonMatrixCoeff_expand, gordonVectorCoeff_expand] using h


/-- Splitting the standard Gaussian product over a disjoint union
of coordinate types preserves the actual probability measure. -/
theorem gaussianProduct_sum_rectangle {K L : Type*} [Fintype K] [Fintype L]
    (S : Set (K → ℝ)) (T : Set (L → ℝ)) :
    gaussianProduct (K ⊕ L)
      {z | (fun k : K => z (.inl k)) ∈ S ∧ (fun l : L => z (.inr l)) ∈ T} =
      gaussianProduct K S * gaussianProduct L T := by
  letI : IsProbabilityMeasure (gaussianProduct K) := by
    unfold gaussianProduct
    infer_instance
  letI : IsProbabilityMeasure (gaussianProduct L) := by
    unfold gaussianProduct
    infer_instance
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : K ⊕ L => ℝ)
  have hm : MeasurePreserving e (gaussianProduct (K ⊕ L))
      ((gaussianProduct K).prod (gaussianProduct L)) :=
    measurePreserving_sumPiEquivProdPi (fun _ : K ⊕ L => gaussianReal 0 1)
  have he :
      {z : K ⊕ L → ℝ | (fun k : K => z (.inl k)) ∈ S ∧
        (fun l : L => z (.inr l)) ∈ T} = e ⁻¹' (S ×ˢ T) := by
    rfl
  rw [he, ← e.map_apply, hm.map_eq, Measure.prod_prod]

theorem gaussianProduct_sum_left_event {K L : Type*} [Fintype K] [Fintype L]
    (S : Set (K → ℝ)) :
    gaussianProduct (K ⊕ L) {z | (fun k : K => z (.inl k)) ∈ S} =
      gaussianProduct K S := by
  letI : IsProbabilityMeasure (gaussianProduct L) := by
    unfold gaussianProduct
    infer_instance
  simpa only [Set.mem_univ, and_true, measure_univ, mul_one] using
    gaussianProduct_sum_rectangle (L := L) S Set.univ

theorem gaussianProduct_sum_right_event {K L : Type*} [Fintype K] [Fintype L]
    (T : Set (L → ℝ)) :
    gaussianProduct (K ⊕ L) {z | (fun l : L => z (.inr l)) ∈ T} =
      gaussianProduct L T := by
  letI : IsProbabilityMeasure (gaussianProduct K) := by
    unfold gaussianProduct
    infer_instance
  simpa only [Set.mem_univ, true_and, measure_univ, one_mul] using
    gaussianProduct_sum_rectangle (K := K) Set.univ T

theorem gaussianProduct_unit_nonpositive :
    (1 : ℝ≥0∞) / 2 ≤ gaussianProduct Unit {z | z () ≤ 0} := by
  let e := MeasurableEquiv.funUnique Unit ℝ
  have hm : MeasurePreserving e (gaussianProduct Unit) (gaussianReal 0 1) :=
    measurePreserving_funUnique (gaussianReal 0 1) Unit
  have he : {z : Unit → ℝ | z () ≤ 0} = e ⁻¹' Set.Iic (0 : ℝ) := by rfl
  rw [he, ← e.map_apply, hm.map_eq]
  exact standardGaussian_nonpositive_half

/-- Pointwise order of continuous payoffs passes to attained compact
min-max values, including the restriction to nonpositive scalar noise. -/
theorem compactMinmaxValue_mono {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    [Nonempty X] [Nonempty Y] (p q : X → Y → ℝ)
    (hp : Continuous (fun xy : X × Y => p xy.1 xy.2))
    (hq : Continuous (fun xy : X × Y => q xy.1 xy.2))
    (hle : ∀ x y, p x y ≤ q x y) :
    compactMinmaxValue p ≤ compactMinmaxValue q := by
  obtain ⟨r,V,_,hr,hm,hl,ha⟩ := compactMinmax_attainment p hp
  obtain ⟨s,W,_,hs,hms,hls,hb⟩ := compactMinmax_attainment q hq
  have hV := compactMinmaxValue_eq_of_attainment p r V hr hm hl ha
  have hW := compactMinmaxValue_eq_of_attainment q s W hs hms hls hb
  obtain ⟨x,hx⟩ := hb
  obtain ⟨y,hy⟩ := hm x
  rw [hV,hW]
  exact (hl x).trans (by rw [← hy, ← hx]; exact (hle x y).trans (hs x y))

/-- Complete one-sided Gaussian matrix min-max inequality on the
actual independent matrix and vector probability laws. The scalar
Gaussian has been removed with the factor two, rather than assuming
the comparison as an additional axiom. -/
theorem gordonMatrixLowerTailComparison {X Y I J : Type*}
    [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    [Nonempty X] [Nonempty Y] [Fintype I] [Fintype J]
    (r : X → EuclideanSpace ℝ J) (n : Y → EuclideanSpace ℝ I)
    (hr : Continuous r) (hn : Continuous n)
    (shift : X → Y → ℝ)
    (hs : Continuous (fun xy : X × Y => shift xy.1 xy.2))
    (c : ℝ) :
    gaussianProduct (I × J)
      {Z | compactMinmaxValue (fun x y =>
        (∑ i : I, ∑ j : J, n y i * Z (i,j) * r x j) + shift x y) < c} ≤
    2 * gaussianProduct (I ⊕ J)
      {z | compactMinmaxValue (fun x y =>
        ‖r x‖ * (∑ i : I, z (.inl i) * n y i) +
        ‖n y‖ * (∑ j : J, z (.inr j) * r x j) + shift x y) ≤ c} := by
  classical
  let P (Z : I × J → ℝ) (x : X) (y : Y) :=
    (∑ i : I, ∑ j : J, n y i * Z (i,j) * r x j) + shift x y
  let U (z : (I × J) ⊕ Unit → ℝ) (x : X) (y : Y) :=
    (∑ i : I, ∑ j : J, n y i * z (.inl (i,j)) * r x j) +
      ‖r x‖ * ‖n y‖ * z (.inr ()) + shift x y
  let Q (z : I ⊕ J → ℝ) (x : X) (y : Y) :=
    ‖r x‖ * (∑ i : I, z (.inl i) * n y i) +
      ‖n y‖ * (∑ j : J, z (.inr j) * r x j) + shift x y
  let S : Set (I × J → ℝ) := {Z | compactMinmaxValue (P Z) < c}
  let T : Set (Unit → ℝ) := {z | z () ≤ 0}
  let SU : Set (((I × J) ⊕ Unit) → ℝ) := {z | compactMinmaxValue (U z) < c}
  let SQ : Set (I ⊕ J → ℝ) := {z | compactMinmaxValue (Q z) ≤ c}
  have hcmp : gaussianProduct ((I × J) ⊕ Unit) SU ≤ gaussianProduct (I ⊕ J) SQ := by
    have h := gordonAugmentedMatrixComparison r n hr hn shift hs c
    change gaussianProduct (GordonCoordinates I J)
      {z | (fun k : (I × J) ⊕ Unit => z (.inl k)) ∈ SU} ≤
      gaussianProduct (GordonCoordinates I J)
      {z | (fun k : I ⊕ J => z (.inr k)) ∈ SQ} at h
    rwa [gaussianProduct_sum_left_event, gaussianProduct_sum_right_event] at h
  have hrc (j : J) : Continuous (fun xy : X × Y => r xy.1 j) :=
    (PiLp.continuous_apply 2 (fun _ : J => ℝ) j).comp (hr.comp continuous_fst)
  have hnc (i : I) : Continuous (fun xy : X × Y => n xy.2 i) :=
    (PiLp.continuous_apply 2 (fun _ : I => ℝ) i).comp (hn.comp continuous_snd)
  have hP (Z : I × J → ℝ) : Continuous (fun xy : X × Y => P Z xy.1 xy.2) := by
    unfold P
    apply Continuous.add _ hs
    apply continuous_finset_sum
    intro i _
    apply continuous_finset_sum
    intro j _
    exact ((hnc i).mul continuous_const).mul (hrc j)
  have hU (z : (I × J) ⊕ Unit → ℝ) : Continuous (fun xy : X × Y => U z xy.1 xy.2) := by
    unfold U
    apply Continuous.add _ hs
    apply Continuous.add
    · apply continuous_finset_sum
      intro i _
      apply continuous_finset_sum
      intro j _
      exact ((hnc i).mul continuous_const).mul (hrc j)
    · exact (((hr.comp continuous_fst).norm).mul ((hn.comp continuous_snd).norm)).mul continuous_const
  have hsub :
      {z : (I × J) ⊕ Unit → ℝ | (fun k : I × J => z (.inl k)) ∈ S ∧
        (fun l : Unit => z (.inr l)) ∈ T} ⊆ SU := by
    intro z hz
    change compactMinmaxValue (P (fun k => z (.inl k))) < c ∧ z (.inr ()) ≤ 0 at hz
    change compactMinmaxValue (U z) < c
    apply (compactMinmaxValue_mono (U z) (P (fun k => z (.inl k))) (hU z) (hP (fun k : I × J => z (.inl k))) ?_).trans_lt hz.1
    intro x y
    have hnoise : ‖r x‖ * ‖n y‖ * z (.inr ()) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hz.2
    unfold U P
    linarith
  have hprod : gaussianProduct (I × J) S * gaussianProduct Unit T ≤ gaussianProduct (I ⊕ J) SQ := by
    rw [← gaussianProduct_sum_rectangle S T]
    exact (measure_mono hsub).trans hcmp
  have hh : gaussianProduct (I × J) S / 2 ≤ gaussianProduct (I ⊕ J) SQ := by
    calc
      gaussianProduct (I × J) S / 2 = gaussianProduct (I × J) S * (1 / 2) := by
        simp [div_eq_mul_inv]
      _ ≤ gaussianProduct (I × J) S * gaussianProduct Unit T := by
        gcongr
        exact gaussianProduct_unit_nonpositive
      _ ≤ _ := hprod
  exact (ENNReal.div_le_iff' (by norm_num) (by norm_num)).mp hh


/-! Finite-dimensional existence without assuming a convex KKT theorem.
The log-dual objective is maximized by a continuous nonnegative score
on a compact box. The box is a proof device, not an ecological cutoff. -/

def dualLoad {I J : Type*} [Fintype I]
    (C : I → J → ℝ) (N : I → ℝ) (j : J) : ℝ :=
  1 + ∑ i, N i * C i j

noncomputable def dualLog {I J : Type*} [Fintype I] [Fintype J]
    (C : I → J → ℝ) (m : ℝ) (N : I → ℝ) : ℝ :=
  (∑ j, Real.log (dualLoad C N j)) - m * (∑ i, N i)

noncomputable def dualScore {I J : Type*} [Fintype I] [Fintype J]
    (C : I → J → ℝ) (m : ℝ) (N : I → ℝ) : ℝ :=
  Real.exp (-m * (∑ i, N i)) * ∏ j, max 0 (dualLoad C N j)

theorem dualLoad_continuous {I J : Type*} [Fintype I]
    (C : I → J → ℝ) (j : J) : Continuous (fun N : I → ℝ => dualLoad C N j) := by
  unfold dualLoad
  fun_prop

theorem dualScore_continuous {I J : Type*} [Fintype I] [Fintype J]
    (C : I → J → ℝ) (m : ℝ) : Continuous (dualScore C m) := by
  unfold dualScore dualLoad
  fun_prop

theorem dualScore_pos_load {I J : Type*} [Fintype I] [Fintype J]
    (C : I → J → ℝ) (m : ℝ) (N : I → ℝ)
    (h : 0 < dualScore C m N) (j : J) : 0 < dualLoad C N j := by
  classical
  by_contra! hj
  have hprod : (∏ k, max 0 (dualLoad C N k)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (max_eq_left hj)
  unfold dualScore at h
  rw [hprod, mul_zero] at h
  exact (lt_irrefl 0) h

theorem dualScore_log_eq {I J : Type*} [Fintype I] [Fintype J]
    (C : I → J → ℝ) (m : ℝ) (N : I → ℝ)
    (h : ∀ j, 0 < dualLoad C N j) :
    Real.log (dualScore C m N) = dualLog C m N := by
  classical
  have hp : 0 < ∏ j, dualLoad C N j := Finset.prod_pos (fun j _ => h j)
  unfold dualScore dualLog
  simp_rw [max_eq_right (le_of_lt (h _))]
  rw [Real.log_mul (Real.exp_ne_zero _) hp.ne', Real.log_exp,
    Real.log_prod (fun j _ => (h j).ne')]
  ring

/-- An affine upper bound on the log-dual objective on the positive-load
domain. It gives a bounded superlevel set even for signed C. -/
theorem dualLog_coercive_bound {I J : Type*} [Fintype I] [Fintype J]
    (C : I → J → ℝ) (m L α : ℝ) (N : I → ℝ)
    (hL : 0 ≤ L) (hC : ∀ i j, C i j ≤ L)
    (hα : 0 < α) (hm : 0 < m)
    (hscale : α * L * (Fintype.card J : ℝ) ≤ m / 2)
    (hn : ∀ i, 0 ≤ N i) (hp : ∀ j, 0 < dualLoad C N j) :
    dualLog C m N ≤ (Fintype.card J : ℝ) * (α - 1 - Real.log α) -
      (m / 2) * (∑ i, N i) := by
  have hs : 0 ≤ ∑ i, N i := Finset.sum_nonneg (fun i _ => hn i)
  have hload (j : J) : dualLoad C N j ≤ 1 + L * ∑ i, N i := by
    unfold dualLoad
    apply add_le_add_right
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (hC i j) (hn i)
  have hlog (j : J) : Real.log (dualLoad C N j) ≤
      α - 1 - Real.log α + α * L * ∑ i, N i := by
    have h := Real.log_le_sub_one_of_pos (mul_pos hα (hp j))
    rw [Real.log_mul hα.ne' (hp j).ne'] at h
    have h' := mul_le_mul_of_nonneg_left (hload j) hα.le
    linarith only [h,h']
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hlog j)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hsc := mul_le_mul_of_nonneg_right hscale hs
  unfold dualLog
  linarith only [hsum,hsc]

/-- Existence of a global maximizer of the finite log-dual problem.
The continuous score is extended by zero to nonpositive loads, so
there is no need to assume compactness of the open log domain. -/
theorem dualLog_exists_maximizer {I J : Type*} [Fintype I] [Fintype J]
    (C : I → J → ℝ) (m : ℝ) (hm : 0 < m) :
    ∃ N : I → ℝ, (∀ i, 0 ≤ N i) ∧ (∀ j, 0 < dualLoad C N j) ∧
      ∀ N' : I → ℝ, (∀ i, 0 ≤ N' i) → (∀ j, 0 < dualLoad C N' j) →
        dualLog C m N' ≤ dualLog C m N := by
  classical
  let L : ℝ := 1 + ∑ i : I, ∑ j : J, |C i j|
  have hL : 0 < L := by
    unfold L
    have h : 0 ≤ ∑ i : I, ∑ j : J, |C i j| :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg _))
    linarith
  have hC (i : I) (j : J) : C i j ≤ L := by
    have h1 : |C i j| ≤ ∑ k : J, |C i k| :=
      Finset.single_le_sum (fun k _ => abs_nonneg (C i k)) (Finset.mem_univ j)
    have h2 : (∑ k : J, |C i k|) ≤ ∑ a : I, ∑ k : J, |C a k| :=
      Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun k _ => abs_nonneg (C a k)))
        (Finset.mem_univ i)
    exact (le_abs_self _).trans (by unfold L; linarith)
  let M : ℝ := Fintype.card J
  have hM : 0 ≤ M := Nat.cast_nonneg _
  let α : ℝ := m / (2 * (M+1) * L)
  have ha : 0 < α := by unfold α; positivity
  have hscale : α * L * M ≤ m/2 := by
    have he : α * (2 * (M+1)*L) = m := by
      unfold α
      exact div_mul_cancel₀ _ (by positivity : (2 * (M+1)*L) ≠ 0)
    have h := mul_nonneg ha.le hL.le
    nlinarith only [he,h]
  let K : ℝ := α - 1 - Real.log α
  have hK : 0 ≤ K := by unfold K; linarith [Real.log_le_sub_one_of_pos ha]
  let B : ℝ := 2 * (M*K+1) / m
  have hB : 0 < B := by unfold B; positivity
  let box : Set (I → ℝ) := Set.Icc (fun _ => 0) (fun _ => B)
  have hzero : (0 : I → ℝ) ∈ box :=
    ⟨fun _ => le_rfl, fun _ => hB.le⟩
  obtain ⟨N,hN,hmax⟩ := (isCompact_Icc : IsCompact box).exists_isMaxOn
    ⟨0,hzero⟩ (dualScore_continuous C m).continuousOn
  have hscore0 : dualScore C m (0 : I → ℝ) = 1 := by simp [dualScore,dualLoad]
  have hscore : 1 ≤ dualScore C m N := by
    rw [← hscore0]
    exact isMaxOn_iff.mp hmax _ hzero
  have hn (i : I) : 0 ≤ N i := hN.1 i
  have hp (j : J) : 0 < dualLoad C N j :=
    dualScore_pos_load C m N (by linarith) j
  have hlog : 0 ≤ dualLog C m N := by
    rw [← dualScore_log_eq C m N hp, ← Real.log_one]
    exact Real.log_le_log (by norm_num) hscore
  refine ⟨N,hn,hp,?_⟩
  intro N' hn' hp'
  by_cases h : dualLog C m N' < 0
  · exact h.le.trans hlog
  have hbound := dualLog_coercive_bound C m L α N' hL.le hC ha hm hscale hn' hp'
  have hsum : (m/2) * ∑ i, N' i ≤ M*K := by
    change dualLog C m N' ≤ M*K - (m/2) * ∑ i,N' i at hbound
    linarith only [hbound, le_of_not_gt h]
  have hinside : N' ∈ box := by
    refine ⟨hn',fun i => ?_⟩
    have hi : N' i ≤ ∑ k, N' k :=
      Finset.single_le_sum (fun k _ => hn' k) (Finset.mem_univ i)
    have hi' := mul_le_mul_of_nonneg_left hi (show 0 ≤ m/2 by positivity)
    unfold B
    apply (le_div_iff₀ hm).mpr
    nlinarith only [hi',hsum]
  have hscore' : 0 < dualScore C m N' := by
    unfold dualScore
    apply mul_pos (Real.exp_pos _)
    exact Finset.prod_pos (fun j _ => (hp' j).trans_le (le_max_right _ _))
  rw [← dualScore_log_eq C m N' hp', ← dualScore_log_eq C m N hp]
  exact Real.log_le_log hscore' (isMaxOn_iff.mp hmax N' hinside)


/-- Directional derivative of the finite log-dual objective along a
single consumer coordinate. -/
theorem dualLog_coordinate_derivative {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (C : I → J → ℝ) (m : ℝ) (N : I → ℝ)
    (hp : ∀ j, 0 < dualLoad C N j) (i : I) :
    HasDerivAt (fun t => dualLog C m (Function.update N i (N i+t)))
      ((∑ j, C i j * (dualLoad C N j)⁻¹) - m) 0 := by
  have hsum (t : ℝ) : (∑ k, Function.update N i (N i+t) k) = (∑ k, N k)+t := by
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add Finset.univ N (Finset.mem_univ i)]
    have he : (∑ k ∈ Finset.univ.erase i, Function.update N i (N i+t) k) =
        ∑ k ∈ Finset.univ.erase i, N k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [he, Function.update_self]
    ring
  have hload (t : ℝ) (j : J) :
      dualLoad C (Function.update N i (N i+t)) j = dualLoad C N j + t*C i j := by
    unfold dualLoad
    rw [← Finset.sum_erase_add Finset.univ (fun k => Function.update N i (N i+t) k * C k j)
        (Finset.mem_univ i),
      ← Finset.sum_erase_add Finset.univ (fun k => N k * C k j) (Finset.mem_univ i)]
    have he : (∑ k ∈ Finset.univ.erase i, Function.update N i (N i+t) k*C k j) =
        ∑ k ∈ Finset.univ.erase i, N k*C k j := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [he, Function.update_self]
    ring
  have hderiv (j : J) :
      HasDerivAt (fun t : ℝ => Real.log (dualLoad C N j+t*C i j))
        (C i j*(dualLoad C N j)⁻¹) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => dualLoad C N j+t*C i j) (C i j) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (C i j)).const_add (dualLoad C N j)
    have hlog : HasDerivAt Real.log (dualLoad C N j)⁻¹
        ((fun t : ℝ => dualLoad C N j+t*C i j) 0) := by
      simpa using Real.hasDerivAt_log (hp j).ne'
    simpa only [Function.comp_def, smul_eq_mul, mul_comm] using hlog.scomp 0 hlin
  have hcost : HasDerivAt (fun t : ℝ => m*((∑ k, N k)+t)) m 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (∑ k,N k)).const_mul m
  have heq : (fun t => dualLog C m (Function.update N i (N i+t))) =
      (fun t => (∑ j, Real.log (dualLoad C N j+t*C i j))-m*((∑ k,N k)+t)) := by
    funext t
    simp only [dualLog,hsum,hload]
  rw [heq]
  exact (HasDerivAt.fun_sum (fun j _ => hderiv j)).sub hcost

/-- A finite nonnegative dual maximizer satisfies the exact invasion
and complementary-slackness conditions. -/
theorem dualLog_maximizer_equilibrium {M : ℕ}
    (C : Fin M → Fin M → ℝ) (N : Fin M → ℝ)
    (hn : ∀ i, 0 ≤ N i) (hp : ∀ j, 0 < dualLoad C N j)
    (hm : ∀ N' : Fin M → ℝ, (∀ i, 0 ≤ N' i) →
      (∀ j, 0 < dualLoad C N' j) → dualLog C (1/10) N' ≤ dualLog C (1/10) N) :
    Equilibrium C N (fun j => (dualLoad C N j)⁻¹) := by
  classical
  constructor
  · intro j
    constructor
    · exact inv_pos.mpr (hp j)
    · change (dualLoad C N j)⁻¹ * dualLoad C N j = 1
      exact inv_mul_cancel₀ (hp j).ne'
  · intro i
    let p : ℝ → Fin M → ℝ := fun t => Function.update N i (N i+t)
    let f : ℝ → ℝ := fun t => dualLog C (1/10) (p t)
    let d : ℝ := (∑ j, C i j * (dualLoad C N j)⁻¹) - 1/10
    have hp0 : p 0 = N := by
      unfold p
      simp
    have hpc : Continuous p := by
      apply continuous_pi
      intro k
      by_cases h : k=i
      · subst k
        simp only [p,Function.update_self]
        fun_prop
      · simp only [p,Function.update_of_ne h]
        exact continuous_const
    have hpos : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, 0 < dualLoad C (p t) j := by
      apply Filter.eventually_all.mpr
      intro j
      have hc : ContinuousAt (fun t : ℝ => dualLoad C (p t) j) 0 :=
        ((dualLoad_continuous C j).comp hpc).continuousAt
      have hz : 0 < dualLoad C (p 0) j := by rw [hp0]; exact hp j
      exact hc.eventually (eventually_gt_nhds hz)
    have hd : HasDerivAt f d 0 := dualLog_coordinate_derivative C (1/10) N hp i
    have hf0 : f 0 = dualLog C (1/10) N := by unfold f; rw [hp0]
    have hright : IsLocalMaxOn f (Set.Ici (0 : ℝ)) 0 := by
      change ∀ᶠ t : ℝ in 𝓝[Set.Ici (0 : ℝ)] 0, f t ≤ f 0
      filter_upwards [hpos.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ht'
      rw [hf0]
      apply hm (p t) _ ht
      intro k
      by_cases h : k=i
      · subst k
        simp only [p,Function.update_self]
        exact add_nonneg (hn i) ht'
      · simpa only [p,Function.update_of_ne h] using hn k
    have htan : (1 : ℝ) ∈ posTangentConeAt (Set.Ici (0 : ℝ)) 0 := by
      apply mem_posTangentConeAt_of_segment_subset
      rw [zero_add,segment_eq_Icc (by norm_num : (0 : ℝ) ≤ 1)]
      exact fun t ht => ht.1
    have hdle : d ≤ 0 := by
      simpa [ContinuousLinearMap.toSpanSingleton_apply] using
        hright.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt htan
    have hcomp : N i*d = 0 := by
      by_cases h : N i = 0
      · simp [h]
      · have hnpos : 0 < N i := lt_of_le_of_ne (hn i) (Ne.symm h)
        have hnear : ∀ᶠ t : ℝ in 𝓝 0, 0 < N i+t := by
          have hc : ContinuousAt (fun t : ℝ => N i+t) 0 := by fun_prop
          exact hc.eventually (eventually_gt_nhds (by simpa using hnpos))
        have hlocal : IsLocalMax f 0 := by
          change ∀ᶠ t : ℝ in 𝓝 0, f t ≤ f 0
          filter_upwards [hpos,hnear] with t ht hi
          rw [hf0]
          apply hm (p t) _ ht
          intro k
          by_cases hki : k=i
          · subst k
            simpa only [p,Function.update_self] using hi.le
          · simpa only [p,Function.update_of_ne hki] using hn k
        rw [hlocal.hasDerivAt_eq_zero hd,mul_zero]
    exact ⟨hn i,hdle,hcomp⟩

/-- Exact existence for every finite signed consumer-resource matrix,
with the official common maintenance value. No full-rank assumption
is needed, and the auxiliary optimization box is absent from the result. -/
theorem equilibrium_exists_signed (M : ℕ) (C : Fin M → Fin M → ℝ) :
    ∃ N R : Fin M → ℝ, Equilibrium C N R := by
  obtain ⟨N,hn,hp,hm⟩ := dualLog_exists_maximizer C (1/10) (by norm_num)
  exact ⟨N,fun j => (dualLoad C N j)⁻¹,dualLog_maximizer_equilibrium C N hn hp hm⟩


/-! Exact equivalence of finite equilibria and the slack Lagrangian. -/

noncomputable def resourceCost (x : ℝ) : ℝ := x - Real.log x

noncomputable def resourceObjective {J : Type*} [Fintype J] (r : J → ℝ) : ℝ :=
  ∑ j, resourceCost (r j)

def invasionSlack {I J : Type*} [Fintype J] (C : I → J → ℝ)
    (m : ℝ) (r : J → ℝ) (i : I) : ℝ :=
  m - ∑ j, C i j * r j

noncomputable def slackLagrangian {I J : Type*} [Fintype I] [Fintype J]
    (C : I → J → ℝ) (m : ℝ) (r : J → ℝ) (s n : I → ℝ) : ℝ :=
  resourceObjective r + ∑ i, n i * ((∑ j, C i j * r j) + s i - m)

theorem resourceCost_ge_one (x : ℝ) (hx : 0 < x) : 1 ≤ resourceCost x := by
  unfold resourceCost
  linarith [Real.log_le_sub_one_of_pos hx]

/-- Global supporting line of x-log x at a positive resource. -/
theorem resourceCost_tangent (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    resourceCost x ≥ resourceCost y + (1-y⁻¹)*(x-y) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have he : y⁻¹ * y = 1 := inv_mul_cancel₀ hy.ne'
  unfold resourceCost
  rw [div_eq_mul_inv] at h
  nlinarith only [h,he]

theorem slackLagrangian_expand {I J : Type*} [Fintype I] [Fintype J]
    (C : I → J → ℝ) (m : ℝ) (r : J → ℝ) (s n : I → ℝ) :
    slackLagrangian C m r s n =
      (∑ j : J, (resourceCost (r j) + r j * (∑ i : I, n i * C i j))) +
      ∑ i, n i * (s i-m) := by
  have hsplit (i : I) :
      n i * ((∑ j, C i j * r j)+s i-m) =
        (∑ j, n i * (C i j*r j))+n i*(s i-m) := by
    rw [← Finset.mul_sum]
    ring
  have hswap :
      (∑ i, ∑ j, n i*(C i j*r j)) =
      ∑ j, r j*(∑ i, n i*C i j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold slackLagrangian resourceObjective
  simp_rw [hsplit,Finset.sum_add_distrib,hswap]
  ring

theorem slackLagrangian_at_feasible {I J : Type*} [Fintype I] [Fintype J]
    (C : I → J → ℝ) (m : ℝ) (r : J → ℝ) (n : I → ℝ) :
    slackLagrangian C m r (invasionSlack C m r) n = resourceObjective r := by
  unfold slackLagrangian
  have hz (i : I) : n i * ((∑ j, C i j*r j) + invasionSlack C m r i - m) = 0 := by
    unfold invasionSlack
    ring
  simp [hz]

/-- A true equilibrium is a saddle of the untruncated equality-slack
Lagrangian, with an unrestricted signed multiplier in the max variable.
This is the direction needed to identify primary optimizers whenever
the equilibrium lies in the chosen compact sets. -/
theorem equilibrium_slack_saddle {M : ℕ}
    (C : Fin M → Fin M → ℝ) (N R : Fin M → ℝ)
    (h : Equilibrium C N R) :
    (∀ i, 0 ≤ invasionSlack C (1/10) R i) ∧
    (∀ n : Fin M → ℝ,
      slackLagrangian C (1/10) R (invasionSlack C (1/10) R) n = resourceObjective R) ∧
    (∀ r s : Fin M → ℝ, (∀ j, 0 < r j) → (∀ i, 0 ≤ s i) →
      resourceObjective R ≤ slackLagrangian C (1/10) r s N) := by
  have hs (i : Fin M) : 0 ≤ invasionSlack C (1/10) R i := by
    unfold invasionSlack
    linarith [(h.2 i).2.1]
  have hc (i : Fin M) : N i*invasionSlack C (1/10) R i = 0 := by
    unfold invasionSlack
    nlinarith only [(h.2 i).2.2]
  refine ⟨hs,fun n => slackLagrangian_at_feasible C (1/10) R n,?_⟩
  intro r s hr hs'
  have hload (j : Fin M) : (∑ i, N i*C i j) = (R j)⁻¹ - 1 := by
    simpa only [one_div] using equilibrium_load h j
  have hpt (j : Fin M) :
      resourceCost (R j) + R j*(∑ i,N i*C i j) ≤
      resourceCost (r j) + r j*(∑ i,N i*C i j) := by
    rw [hload]
    linarith only [resourceCost_tangent (r j) (R j) (hr j) (h.1 j).1]
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hpt j)
  have hslack (i : Fin M) :
      N i*(invasionSlack C (1/10) R i-1/10) ≤ N i*(s i-1/10) := by
    have hnon := mul_nonneg (h.2 i).1 (hs' i)
    nlinarith only [hc i,hnon]
  have hsum' := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hslack i)
  rw [← slackLagrangian_at_feasible C (1/10) R N,
    slackLagrangian_expand, slackLagrangian_expand]
  exact add_le_add hsum hsum'

/-- In particular, equilibrium resources globally minimize the actual
constrained resource objective. No convexity or KKT axiom is assumed. -/
theorem equilibrium_resource_optimal {M : ℕ}
    (C : Fin M → Fin M → ℝ) (N R : Fin M → ℝ)
    (h : Equilibrium C N R)
    (r : Fin M → ℝ) (hr : ∀ j, 0 < r j)
    (hf : ∀ i, ∑ j, C i j*r j ≤ 1/10) :
    resourceObjective R ≤ resourceObjective r := by
  have hs (i : Fin M) : 0 ≤ invasionSlack C (1/10) r i :=
    sub_nonneg.mpr (hf i)
  have hle := (equilibrium_slack_saddle C N R h).2.2 r
    (invasionSlack C (1/10) r) hr hs
  rwa [slackLagrangian_at_feasible] at hle

/-- The resource floor in the compact primary problem cannot bind
when the unnormalized objective is less than M². -/
theorem resource_floor_inactive {M : ℕ} (hM : 0 < M)
    (r : Fin M → ℝ) (hr : ∀ j, 0 < r j)
    (hF : resourceObjective r < (M : ℝ)^2) :
    ∀ j, Real.exp (-(M : ℝ)^2) < r j := by
  intro j
  have hnon (k : Fin M) : 0 ≤ resourceCost (r k) :=
    (by norm_num : (0 : ℝ) ≤ 1).trans (resourceCost_ge_one (r k) (hr k))
  have hsingle : resourceCost (r j) ≤ resourceObjective r :=
    Finset.single_le_sum (fun k _ => hnon k) (Finset.mem_univ j)
  by_contra! h
  have hl := Real.log_le_log (hr j) h
  rw [Real.log_exp] at hl
  unfold resourceCost at hsingle
  linarith only [hl,hsingle,hF,hr j]


/-- Add t to one coordinate, leaving every other coordinate unchanged. -/
def coordinatePerturb {I : Type*} [DecidableEq I]
    (x : I → ℝ) (i : I) (t : ℝ) : I → ℝ :=
  Function.update x i (x i+t)

theorem coordinatePerturb_zero {I : Type*} [DecidableEq I]
    (x : I → ℝ) (i : I) : coordinatePerturb x i 0 = x := by
  simp [coordinatePerturb]

theorem coordinatePerturb_continuous {I : Type*} [DecidableEq I]
    (x : I → ℝ) (i : I) : Continuous (coordinatePerturb x i) := by
  apply continuous_pi
  intro j
  by_cases h : j=i
  · subst j
    simp only [coordinatePerturb,Function.update_self]
    fun_prop
  · simp only [coordinatePerturb,Function.update_of_ne h]
    exact continuous_const

theorem coordinatePerturb_sum_mul {I : Type*} [Fintype I] [DecidableEq I]
    (x a : I → ℝ) (i : I) (t : ℝ) :
    (∑ j, coordinatePerturb x i t j*a j) = (∑ j, x j*a j)+t*a i := by
  rw [← Finset.sum_erase_add Finset.univ (fun j => coordinatePerturb x i t j*a j)
      (Finset.mem_univ i),
    ← Finset.sum_erase_add Finset.univ (fun j => x j*a j) (Finset.mem_univ i)]
  have he : (∑ j ∈ Finset.univ.erase i, coordinatePerturb x i t j*a j) =
      ∑ j ∈ Finset.univ.erase i, x j*a j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [coordinatePerturb,Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [he,coordinatePerturb,Function.update_self]
  ring

theorem resourceCost_coordinate_derivative (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => resourceCost (x+t)) (1-x⁻¹) 0 := by
  have h : HasDerivAt (fun t : ℝ => x+t) 1 0 :=
    (hasDerivAt_id' (0 : ℝ)).const_add x
  have hlog : HasDerivAt Real.log x⁻¹ ((fun t : ℝ => x+t) 0) := by
    simpa using Real.hasDerivAt_log hx.ne'
  have hl : HasDerivAt (fun t : ℝ => Real.log (x+t)) x⁻¹ 0 := by
    simpa only [Function.comp_def,smul_eq_mul,one_mul] using hlog.scomp 0 h
  exact h.sub hl

theorem resourceObjective_coordinate_derivative {I : Type*} [Fintype I] [DecidableEq I]
    (x : I → ℝ) (i : I) (hx : 0 < x i) :
    HasDerivAt (fun t : ℝ => resourceObjective (coordinatePerturb x i t)) (1-(x i)⁻¹) 0 := by
  have he : (fun t : ℝ => resourceObjective (coordinatePerturb x i t)) =
      (fun t : ℝ => (∑ j ∈ Finset.univ.erase i, resourceCost (x j)) +
        resourceCost (x i+t)) := by
    funext t
    unfold resourceObjective
    rw [← Finset.sum_erase_add Finset.univ (fun j => resourceCost (coordinatePerturb x i t j))
      (Finset.mem_univ i)]
    have h : (∑ j ∈ Finset.univ.erase i, resourceCost (coordinatePerturb x i t j)) =
        ∑ j ∈ Finset.univ.erase i, resourceCost (x j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [coordinatePerturb,Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [h,coordinatePerturb,Function.update_self]
  rw [he]
  exact (resourceCost_coordinate_derivative (x i) hx).const_add _

theorem slackLagrangian_multiplier_derivative {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (C : I → J → ℝ) (m : ℝ) (r : J → ℝ) (s n : I → ℝ) (i : I) :
    HasDerivAt (fun t : ℝ => slackLagrangian C m r s (coordinatePerturb n i t))
      ((∑ j, C i j*r j)+s i-m) 0 := by
  have he : (fun t : ℝ => slackLagrangian C m r s (coordinatePerturb n i t)) =
      (fun t : ℝ => slackLagrangian C m r s n + t*((∑ j, C i j*r j)+s i-m)) := by
    funext t
    unfold slackLagrangian
    rw [coordinatePerturb_sum_mul]
    ring
  rw [he]
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const ((∑ j : J,C i j*r j)+s i-m)).const_add (slackLagrangian C m r s n)

theorem slackLagrangian_slack_derivative {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (C : I → J → ℝ) (m : ℝ) (r : J → ℝ) (s n : I → ℝ) (i : I) :
    HasDerivAt (fun t : ℝ => slackLagrangian C m r (coordinatePerturb s i t) n)
      (n i) 0 := by
  have he : (fun t : ℝ => slackLagrangian C m r (coordinatePerturb s i t) n) =
      (fun t : ℝ => slackLagrangian C m r s n + t*n i) := by
    funext t
    rw [slackLagrangian_expand,slackLagrangian_expand]
    have h (t : ℝ) :
        (∑ j, n j*(coordinatePerturb s i t j-m)) =
          (∑ j, n j*(s j-m))+t*n i := by
      simp only [mul_sub,Finset.sum_sub_distrib]
      simp_rw [mul_comm (n _)]
      rw [coordinatePerturb_sum_mul]
      ring
    rw [h]
    ring
  rw [he]
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (n i)).const_add (slackLagrangian C m r s n)

theorem slackLagrangian_resource_derivative {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] (C : I → J → ℝ) (m : ℝ) (r : J → ℝ) (s n : I → ℝ)
    (j : J) (hr : 0 < r j) :
    HasDerivAt (fun t : ℝ => slackLagrangian C m (coordinatePerturb r j t) s n)
      (1-(r j)⁻¹+∑ i,n i*C i j) 0 := by
  let a : J → ℝ := fun k => ∑ i,n i*C i k
  have he : (fun t : ℝ => slackLagrangian C m (coordinatePerturb r j t) s n) =
      (fun t : ℝ => resourceObjective (coordinatePerturb r j t)+
        ((∑ k,r k*a k)+t*a j)+(∑ i,n i*(s i-m))) := by
    funext t
    rw [slackLagrangian_expand,Finset.sum_add_distrib]
    change (∑ k,resourceCost (coordinatePerturb r j t k))+
      (∑ k,coordinatePerturb r j t k*a k)+(∑ i,n i*(s i-m)) = _
    rw [coordinatePerturb_sum_mul]
    rfl
  rw [he]
  have hlin : HasDerivAt (fun t : ℝ => (∑ k,r k*a k)+t*a j) (a j) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (a j)).const_add (∑ k : J,r k*a k)
  exact ((resourceObjective_coordinate_derivative r j hr).add hlin).add_const _

/-- Squared Euclidean norm in ordinary finite coordinate notation. -/
def coordinateNormSq {I : Type*} [Fintype I] (x : I → ℝ) : ℝ := ∑ i,(x i)^2

theorem coordinateNormSq_continuous {I : Type*} [Fintype I] :
    Continuous (coordinateNormSq : (I → ℝ) → ℝ) := by
  unfold coordinateNormSq
  fun_prop

/-- Interior compact saddles are genuine ecological equilibria. All
three norm cutoffs are strictly inactive, and the resource floor is
strictly inactive. The slack coordinates themselves may be zero. -/
theorem interior_compact_slack_saddle_equilibrium {M : ℕ}
    (C : Fin M → Fin M → ℝ) (δ BR BS BN : ℝ) (hδ : 0 < δ)
    (r s n : Fin M → ℝ)
    (hr : ∀ j, δ < r j) (hs : ∀ i, 0 ≤ s i)
    (hrB : coordinateNormSq r < BR) (hsB : coordinateNormSq s < BS)
    (hnB : coordinateNormSq n < BN)
    (hmax : ∀ n' : Fin M → ℝ, coordinateNormSq n' ≤ BN →
      slackLagrangian C (1/10) r s n' ≤ slackLagrangian C (1/10) r s n)
    (hmin : ∀ r' s' : Fin M → ℝ, (∀ j, δ ≤ r' j) → (∀ i, 0 ≤ s' i) →
      coordinateNormSq r' ≤ BR → coordinateNormSq s' ≤ BS →
      slackLagrangian C (1/10) r s n ≤ slackLagrangian C (1/10) r' s' n) :
    Equilibrium C n r ∧ s = invasionSlack C (1/10) r := by
  classical
  let L := slackLagrangian C (1/10)
  have hB (x : Fin M → ℝ) (B : ℝ) (hx : coordinateNormSq x < B) (i : Fin M) :
      ∀ᶠ t : ℝ in 𝓝 0, coordinateNormSq (coordinatePerturb x i t) < B := by
    have hc : ContinuousAt (fun t : ℝ => coordinateNormSq (coordinatePerturb x i t)) 0 :=
      (coordinateNormSq_continuous.comp (coordinatePerturb_continuous x i)).continuousAt
    have hz : coordinateNormSq (coordinatePerturb x i 0) < B := by
      simpa only [coordinatePerturb_zero] using hx
    exact hc.eventually (eventually_lt_nhds hz)
  have hres (i : Fin M) : (∑ j,C i j*r j)+s i-1/10 = 0 := by
    have hlocal : IsLocalMax (fun t => L r s (coordinatePerturb n i t)) 0 := by
      change ∀ᶠ t : ℝ in 𝓝 0, L r s (coordinatePerturb n i t) ≤ L r s (coordinatePerturb n i 0)
      filter_upwards [hB n BN hnB i] with t ht
      rw [coordinatePerturb_zero]
      exact hmax _ ht.le
    exact hlocal.hasDerivAt_eq_zero (slackLagrangian_multiplier_derivative C (1/10) r s n i)
  have hstation (j : Fin M) : 1-(r j)⁻¹+∑ i,n i*C i j = 0 := by
    have hfloor : ∀ᶠ t : ℝ in 𝓝 0, δ < r j+t := by
      have hc : ContinuousAt (fun t : ℝ => r j+t) 0 := by fun_prop
      exact hc.eventually (eventually_gt_nhds (by simpa using hr j))
    have hlocal : IsLocalMin (fun t => L (coordinatePerturb r j t) s n) 0 := by
      change ∀ᶠ t : ℝ in 𝓝 0, L (coordinatePerturb r j 0) s n ≤ L (coordinatePerturb r j t) s n
      filter_upwards [hB r BR hrB j,hfloor] with t ht hf
      rw [coordinatePerturb_zero]
      apply hmin _ s _ hs ht.le hsB.le
      intro k
      by_cases h : k=j
      · subst k
        simpa only [coordinatePerturb,Function.update_self] using hf.le
      · simpa only [coordinatePerturb,Function.update_of_ne h] using (hr k).le
    exact hlocal.hasDerivAt_eq_zero
      (slackLagrangian_resource_derivative C (1/10) r s n j (hδ.trans (hr j)))
  have hslack (i : Fin M) : 0 ≤ n i ∧ n i*s i=0 := by
    have hlocal : IsLocalMinOn (fun t => L r (coordinatePerturb s i t) n) (Set.Ici (0 : ℝ)) 0 := by
      change ∀ᶠ t : ℝ in 𝓝[Set.Ici (0 : ℝ)] 0,
        L r (coordinatePerturb s i 0) n ≤ L r (coordinatePerturb s i t) n
      filter_upwards [(hB s BS hsB i).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hpos
      rw [coordinatePerturb_zero]
      apply hmin r _ (fun j => (hr j).le) _ hrB.le ht.le
      intro k
      by_cases h : k=i
      · subst k
        simp only [coordinatePerturb,Function.update_self]
        exact add_nonneg (hs i) hpos
      · simpa only [coordinatePerturb,Function.update_of_ne h] using hs k
    have hd := slackLagrangian_slack_derivative C (1/10) r s n i
    have htan : (1 : ℝ) ∈ posTangentConeAt (Set.Ici (0 : ℝ)) 0 := by
      apply mem_posTangentConeAt_of_segment_subset
      rw [zero_add,segment_eq_Icc (by norm_num : (0 : ℝ) ≤ 1)]
      exact fun t ht => ht.1
    have hn : 0 ≤ n i := by
      simpa [ContinuousLinearMap.toSpanSingleton_apply] using
        hlocal.hasFDerivWithinAt_nonneg hd.hasFDerivAt.hasFDerivWithinAt htan
    refine ⟨hn,?_⟩
    by_cases hz : s i=0
    · simp [hz]
    have hp : 0 < s i := lt_of_le_of_ne (hs i) (Ne.symm hz)
    have hnear : ∀ᶠ t : ℝ in 𝓝 0, 0 < s i+t := by
      have hc : ContinuousAt (fun t : ℝ => s i+t) 0 := by fun_prop
      exact hc.eventually (eventually_gt_nhds (by simpa using hp))
    have hlocal' : IsLocalMin (fun t => L r (coordinatePerturb s i t) n) 0 := by
      change ∀ᶠ t : ℝ in 𝓝 0,
        L r (coordinatePerturb s i 0) n ≤ L r (coordinatePerturb s i t) n
      filter_upwards [hB s BS hsB i,hnear] with t ht hpos
      rw [coordinatePerturb_zero]
      apply hmin r _ (fun j => (hr j).le) _ hrB.le ht.le
      intro k
      by_cases h : k=i
      · subst k
        simpa only [coordinatePerturb,Function.update_self] using hpos.le
      · simpa only [coordinatePerturb,Function.update_of_ne h] using hs k
    rw [hlocal'.hasDerivAt_eq_zero hd,zero_mul]
  refine ⟨?_,?_⟩
  · constructor
    · intro j
      have hp := hδ.trans (hr j)
      refine ⟨hp,?_⟩
      have he : 1+∑ i,n i*C i j = (r j)⁻¹ := by linarith only [hstation j]
      rw [he,mul_inv_cancel₀ hp.ne']
    · intro i
      refine ⟨(hslack i).1,?_,?_⟩
      · linarith only [hres i,hs i]
      · have he : (∑ j,C i j*r j)-1/10 = -s i := by linarith only [hres i]
        rw [he,mul_neg,(hslack i).2,neg_zero]
  · funext i
    unfold invasionSlack
    linarith only [hres i]


/-! Weak compactness tools for the population Hilbert-space problem.
The following results use the existing Frechet--Riesz and Banach--Alaoglu
proofs in Mathlib; neither weak compactness nor reflexivity is assumed. -/
open Module
open scoped Topology
open Bornology

/-- A real Hilbert space is reflexive: every continuous functional on
its strong dual is evaluation at a vector of the original space. -/
theorem hilbert_bidual_surjective (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := by
  intro F
  let D : E →L[ℝ] StrongDual ℝ E := innerSL ℝ
  let f : StrongDual ℝ E := F.comp D
  obtain ⟨x,hx⟩ := (InnerProductSpace.toDual ℝ E).surjective f
  refine ⟨x,?_⟩
  ext g
  obtain ⟨y,hy⟩ := (InnerProductSpace.toDual ℝ E).surjective g
  rw [← hy]
  change ⟪y,x⟫_ℝ = F (InnerProductSpace.toDual ℝ E y)
  have he : ⟪x,y⟫_ℝ = F (InnerProductSpace.toDual ℝ E y) := by
    have h := congrArg (fun l : StrongDual ℝ E => l y) hx
    exact h
  exact (real_inner_comm x y).trans he

/-- Every closed bounded convex subset of a real Hilbert space becomes
compact in its weak topology. This is the compactness needed for
the infinite-dimensional population saddle. -/
theorem hilbert_weakCompact_of_closed_bounded_convex (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (S : Set E) (hclosed : IsClosed S) (hbounded : IsBounded S)
    (hconvex : Convex ℝ S) :
    IsCompact (toWeakSpace ℝ E '' S) := by
  have hsurj : Function.Surjective (NormedSpace.inclusionInDoubleDualWeak ℝ E) := by
    intro F
    obtain ⟨x,hx⟩ := hilbert_bidual_surjective E F.toStrongDual
    refine ⟨toWeakSpace ℝ E x,?_⟩
    apply (WeakDual.toStrongDual (𝕜 := ℝ) (E := StrongDual ℝ E)).injective
    exact hx
  have hb : IsBounded ((toWeakSpace ℝ E) ⁻¹' (toWeakSpace ℝ E '' S)) := by
    rwa [Set.preimage_image_eq _ (toWeakSpace ℝ E).injective]
  have hcomp := NormedSpace.isCompact_closure_of_isBounded ℝ E
    (toWeakSpace ℝ E '' S) hb (by rw [hsurj.range_eq]; exact Set.subset_univ _)
  rw [← hconvex.toWeakSpace_closure ℝ,hclosed.closure_eq] at hcomp
  exact hcomp

/-- Transfer the norm-closed convex sublevels of a lower semicontinuous
function to closed sublevels in the weak topology. This also applies
to extended-real resource costs taking the value positive infinity. -/
theorem hilbert_weak_lsc_of_closed_convex_sublevels {E β : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [LinearOrder β] [TopologicalSpace β] [OrderTopology β]
    (F : E → β)
    (hc : ∀ t : β, IsClosed {x | F x ≤ t})
    (hv : ∀ t : β, Convex ℝ {x | F x ≤ t}) :
    LowerSemicontinuous (fun x : WeakSpace ℝ E => F ((toWeakSpace ℝ E).symm x)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro t
  have he : (fun x : WeakSpace ℝ E => F ((toWeakSpace ℝ E).symm x)) ⁻¹' Set.Iic t =
      toWeakSpace ℝ E '' {x | F x ≤ t} := by
    ext x
    constructor
    · intro hx
      exact ⟨(toWeakSpace ℝ E).symm x,hx,(toWeakSpace ℝ E).apply_symm_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      simpa only [Set.mem_preimage,Set.mem_Iic,Set.mem_setOf_eq,LinearEquiv.symm_apply_apply] using hy
  rw [he]
  have hclosure : closure (toWeakSpace ℝ E '' {x | F x ≤ t}) =
      toWeakSpace ℝ E '' {x | F x ≤ t} := by
    rw [← (hv t).toWeakSpace_closure ℝ,(hc t).closure_eq]
  rw [← hclosure]
  exact isClosed_closure

/-- A closed convex bounded set, on the weak topology, is a compact
domain for Sion's theorem. The payoff is extended-real to handle
resource costs that are infinite outside the positive domain.
The semicontinuity and quasiconvexity obligations are explicit. -/
theorem hilbert_population_saddle_of_sublevels (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (R N : Set E) (F : E → E → EReal)
    (hR : R.Nonempty) (hN : N.Nonempty)
    (hRc : IsClosed R) (hNc : IsClosed N)
    (hRb : IsBounded R) (hNb : IsBounded N)
    (hRv : Convex ℝ R) (hNv : Convex ℝ N)
    (hLower : ∀ n ∈ N, LowerSemicontinuousOn
      (fun r : WeakSpace ℝ E => F ((toWeakSpace ℝ E).symm r) n) (toWeakSpace ℝ E '' R))
    (hUpper : ∀ r ∈ R, UpperSemicontinuousOn
      (fun n : WeakSpace ℝ E => F r ((toWeakSpace ℝ E).symm n)) (toWeakSpace ℝ E '' N))
    (hMinConv : ∀ n ∈ N, QuasiconvexOn ℝ (toWeakSpace ℝ E '' R)
      (fun r : WeakSpace ℝ E => F ((toWeakSpace ℝ E).symm r) n))
    (hMaxConc : ∀ r ∈ R, QuasiconcaveOn ℝ (toWeakSpace ℝ E '' N)
      (fun n : WeakSpace ℝ E => F r ((toWeakSpace ℝ E).symm n))) :
    ∃ r ∈ R, ∃ n ∈ N, (∀ n' ∈ N, F r n' ≤ F r n) ∧
      (∀ r' ∈ R, F r n ≤ F r' n) := by
  let e := toWeakSpace ℝ E
  let X := e '' R
  let Y := e '' N
  let f : WeakSpace ℝ E → WeakSpace ℝ E → EReal :=
    fun r n => F (e.symm r) (e.symm n)
  have hX : IsCompact X := hilbert_weakCompact_of_closed_bounded_convex E R hRc hRb hRv
  have hY : IsCompact Y := hilbert_weakCompact_of_closed_bounded_convex E N hNc hNb hNv
  have hXv : Convex ℝ X := hRv.linear_image e.toLinearMap
  have hYv : Convex ℝ Y := hNv.linear_image e.toLinearMap
  have hl : ∀ n ∈ Y, LowerSemicontinuousOn (fun r => f r n) X := by
    rintro n ⟨n',hn',rfl⟩
    simpa only [f,LinearEquiv.symm_apply_apply] using hLower n' hn'
  have hu : ∀ r ∈ X, UpperSemicontinuousOn (fun n => f r n) Y := by
    rintro r ⟨r',hr',rfl⟩
    simpa only [f,LinearEquiv.symm_apply_apply] using hUpper r' hr'
  have hv : ∀ n ∈ Y, QuasiconvexOn ℝ X (fun r => f r n) := by
    rintro n ⟨n',hn',rfl⟩
    simpa only [f,LinearEquiv.symm_apply_apply] using hMinConv n' hn'
  have hw : ∀ r ∈ X, QuasiconcaveOn ℝ Y (fun n => f r n) := by
    rintro r ⟨r',hr',rfl⟩
    simpa only [f,LinearEquiv.symm_apply_apply] using hMaxConc r' hr'
  obtain ⟨a,ha,b,hb,hab⟩ := Sion.exists_saddlePointOn'
    (f := f) (hR.image e) hXv hX hl hv hYv (hN.image e) hY hu hw
  obtain ⟨r,hr,rfl⟩ := ha
  obtain ⟨n,hn,rfl⟩ := hb
  refine ⟨r,hr,n,hn,?_,?_⟩
  · intro n' hn'
    simpa only [f,LinearEquiv.symm_apply_apply] using
      hab (e r) ⟨r,hr,rfl⟩ (e n') ⟨n',hn',rfl⟩
  · intro r' hr'
    simpa only [f,LinearEquiv.symm_apply_apply] using
      hab (e r') ⟨r',hr',rfl⟩ (e n) ⟨n,hn,rfl⟩


/-- Exact maximization of the signed-multiplier part of the population
auxiliary objective over a Hilbert norm ball (PROOF.md, equation 22).
This is valid in infinite dimension and includes the zero-vector and
negative-coefficient cases. -/
theorem population_multiplier_ball_max {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    (c : E) (a K : ℝ) (hK : 0 ≤ K) :
    (∀ n : E, ‖n‖ ≤ K →
      ⟪n,c⟫_ℝ + a*‖n‖ ≤ K*max 0 (‖c‖+a)) ∧
    (∃ n : E, ‖n‖ ≤ K ∧ ⟪n,c⟫_ℝ + a*‖n‖ = K*max 0 (‖c‖+a)) := by
  have hupper (n : E) (hn : ‖n‖ ≤ K) :
      ⟪n,c⟫_ℝ + a*‖n‖ ≤ K*max 0 (‖c‖+a) := by
    calc
      _ ≤ ‖n‖*(‖c‖+a) := by linarith only [real_inner_le_norm n c]
      _ ≤ ‖n‖*max 0 (‖c‖+a) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
      _ ≤ K*max 0 (‖c‖+a) :=
        mul_le_mul_of_nonneg_right hn (le_max_left _ _)
  refine ⟨hupper,?_⟩
  by_cases ha : ‖c‖+a ≤ 0
  · refine ⟨0,by simpa using hK,?_⟩
    simp [max_eq_left ha]
  by_cases hc : c = 0
  · subst c
    have hp : 0 < a := by simpa using lt_of_not_ge ha
    obtain ⟨v,hv⟩ := exists_ne (0 : E)
    have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let n : E := (K/‖v‖) • v
    have hn : ‖n‖ = K := by
      unfold n
      rw [norm_smul,Real.norm_of_nonneg (div_nonneg hK hv'.le)]
      exact div_mul_cancel₀ _ hv'.ne'
    refine ⟨n,hn.le,?_⟩
    simp [hn,max_eq_right hp.le,mul_comm]
  · have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
    let n : E := (K/‖c‖) • c
    have hn : ‖n‖ = K := by
      unfold n
      rw [norm_smul,Real.norm_of_nonneg (div_nonneg hK hc'.le)]
      exact div_mul_cancel₀ _ hc'.ne'
    have hinner : ⟪n,c⟫_ℝ = K*‖c‖ := by
      unfold n
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
      field_simp [hc'.ne'] <;> ring
    refine ⟨n,hn.le,?_⟩
    rw [hn,hinner,max_eq_right (le_of_not_ge ha)]
    ring


/-- At the proposed population saddle, the signed multiplier objective
cannot exceed the resource cost. The equality at the saddle multiplier
follows from its norm and the exact coefficient identity. -/
theorem population_multiplier_saddle {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c nstar : E) (b d F : ℝ)
    (hb : 0 ≤ b) (hd : d=b*‖nstar‖) (hc : c=b • nstar) :
    (∀ n : E, F+⟪n,c⟫_ℝ-d*‖n‖ ≤ F) ∧
      F+⟪nstar,c⟫_ℝ-d*‖nstar‖ = F := by
  refine ⟨fun n => ?_,?_⟩
  · rw [hc,real_inner_smul_right,hd]
    have hi := mul_le_mul_of_nonneg_left (real_inner_le_norm n nstar) hb
    nlinarith only [hi]
  · rw [hc,real_inner_smul_right,real_inner_self_eq_norm_sq,hd]
    ring

/-- Explicit strict norm bounds for the population saddle once the
reference-test and resource-test estimates (11)--(12) have been
established. This arithmetic lemma does not claim to establish those
estimates or the existence of a Gaussian population saddle. -/
theorem population_saddle_norm_bounds
    (V Fref FR q p σ d0 m KR KN : ℝ)
    (hσ : 0 < σ) (hσsmall : σ < 1/6) (hd : 0 < d0)
    (hq : 0 ≤ q) (hp : 0 ≤ p)
    (hF : 1 ≤ FR) (hFV : FR ≤ V)
    (href : V ≤ Fref-σ*d0*p/2)
    (htest : FR+(1-3*σ)*q-3*m ≤ V)
    (hKR : 2*(Fref-1+3*m) < KR)
    (hKN : 2*(Fref-1)/(σ*d0) < KN) :
    q < KR ∧ p < KN := by
  have hsd : 0 < σ*d0 := mul_pos hσ hd
  have hV : V ≤ Fref := by
    have hnon : 0 ≤ σ*d0*p := mul_nonneg hsd.le hp
    linarith only [href,hnon]
  have hhalf : (1/2 : ℝ)*q ≤ (1-3*σ)*q := by
    apply mul_le_mul_of_nonneg_right _ hq
    linarith only [hσsmall]
  have hq' : q ≤ 2*(Fref-1+3*m) := by linarith only [hhalf,hF,htest,hV]
  have hp' : p ≤ 2*(Fref-1)/(σ*d0) := by
    apply (le_div_iff₀ hsd).mpr
    nlinarith only [hF,hFV,href]
  exact ⟨hq'.trans_lt hKR,hp'.trans_lt hKN⟩


/-! Extended resource energy on the actual L2 space. -/

noncomputable def extendedResourceCost (x : ℝ) : ℝ≥0∞ :=
  if 0 < x then ENNReal.ofReal (resourceCost x) else ⊤

theorem extendedResourceCost_lsc : LowerSemicontinuous extendedResourceCost := by
  intro x
  change LowerSemicontinuousAt extendedResourceCost x
  rw [lowerSemicontinuousAt_iff]
  intro t ht
  by_cases hx : 0 < x
  · have hc : ContinuousAt (fun y : ℝ => ENNReal.ofReal (resourceCost y)) x := by
      apply ENNReal.continuous_ofReal.continuousAt.comp
      exact continuousAt_id.sub (Real.continuousAt_log hx.ne')
    have ht' : t < ENNReal.ofReal (resourceCost x) := by
      simpa [extendedResourceCost,hx] using ht
    filter_upwards [hc.eventually (eventually_gt_nhds ht'), eventually_gt_nhds hx] with y hy hy'
    simpa [extendedResourceCost,hy'] using hy
  · have ht' : t < ⊤ := by simpa [extendedResourceCost,hx] using ht
    have hbound : x < Real.exp (-t.toReal) :=
      (le_of_not_gt hx).trans_lt (Real.exp_pos _)
    filter_upwards [eventually_lt_nhds hbound] with y hy
    by_cases hp : 0 < y
    · have hlog := Real.log_lt_log hp hy
      rw [Real.log_exp] at hlog
      have hcost : t.toReal < resourceCost y := by
        unfold resourceCost
        linarith only [hlog,hp]
      have hp' : 0 < resourceCost y := by
        linarith only [resourceCost_ge_one y hp]
      rw [extendedResourceCost,if_pos hp,← ENNReal.ofReal_toReal ht'.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hp').mpr hcost
    · simpa [extendedResourceCost,hp] using ht'

theorem extendedResourceCost_measurable : Measurable extendedResourceCost :=
  extendedResourceCost_lsc.measurable

/-- Jensen inequality for the extended integrand, including infinite
cost at nonpositive arguments. Multiplication by zero is handled
explicitly before using the positive-coefficient infinite cases. -/
theorem extendedResourceCost_convex (x y a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    extendedResourceCost (a*x+b*y) ≤
      ENNReal.ofReal a*extendedResourceCost x + ENNReal.ofReal b*extendedResourceCost y := by
  by_cases ha0 : a=0
  · have hb1 : b=1 := by linarith
    simp [ha0,hb1]
  by_cases hb0 : b=0
  · have ha1 : a=1 := by linarith
    simp [ha1,hb0]
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  by_cases hx : 0 < x
  · by_cases hy : 0 < y
    · have hp : 0 < a*x+b*y := add_pos (mul_pos ha' hx) (mul_pos hb' hy)
      have hlog := strictConcaveOn_log_Ioi.concaveOn.2
        (show x ∈ Set.Ioi (0 : ℝ) from hx) (show y ∈ Set.Ioi (0 : ℝ) from hy) ha hb hab
      simp only [smul_eq_mul] at hlog
      have hcost : resourceCost (a*x+b*y) ≤ a*resourceCost x+b*resourceCost y := by
        unfold resourceCost
        linarith only [hlog]
      simp only [extendedResourceCost,if_pos hx,if_pos hy,if_pos hp]
      calc
        _ ≤ ENNReal.ofReal (a*resourceCost x+b*resourceCost y) := ENNReal.ofReal_le_ofReal hcost
        _ = _ := by
          rw [ENNReal.ofReal_add
            (mul_nonneg ha (by linarith only [resourceCost_ge_one x hx]))
            (mul_nonneg hb (by linarith only [resourceCost_ge_one y hy])),
            ENNReal.ofReal_mul ha,ENNReal.ofReal_mul hb]
    · have htop : ENNReal.ofReal b * (⊤ : ℝ≥0∞) = ⊤ :=
        ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hb'))
      simp only [extendedResourceCost,if_neg hy,htop,add_top,le_top]
  · have htop : ENNReal.ofReal a * (⊤ : ℝ≥0∞) = ⊤ :=
      ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr ha'))
    simp only [extendedResourceCost,if_neg hx,htop,top_add,le_top]

noncomputable def populationResourceEnergy {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (r : Lp ℝ 2 μ) : ℝ≥0∞ :=
  ∫⁻ ω, extendedResourceCost (r ω) ∂μ

/-- Finite energy forces strictly positive resources almost everywhere. -/
theorem populationResourceEnergy_positive_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (r : Lp ℝ 2 μ) (h : populationResourceEnergy μ r ≠ ⊤) :
    ∀ᵐ ω ∂μ, 0 < r ω := by
  have hm : AEMeasurable (fun ω => extendedResourceCost (r ω)) μ :=
    extendedResourceCost_measurable.comp_aemeasurable (Lp.aestronglyMeasurable r).aemeasurable
  filter_upwards [ae_lt_top' hm h] with ω hw
  by_contra! hn
  simp [extendedResourceCost,not_lt.mpr hn] at hw

/-- Closed energy sublevels in the norm topology of L2. The proof
uses an a.e.-convergent subsequence of an L2-convergent sequence,
scalar lower semicontinuity, and the actual Fatou lemma. -/
theorem populationResourceEnergy_closed_sublevel {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (t : ℝ≥0∞) :
    IsClosed {r : Lp ℝ 2 μ | populationResourceEnergy μ r ≤ t} := by
  apply IsSeqClosed.isClosed
  intro u r hu hur
  have hmeasure := tendstoInMeasure_of_tendsto_Lp hur
  obtain ⟨ns,hns,hae⟩ := hmeasure.exists_seq_tendsto_ae
  have hpt : ∀ᵐ ω ∂μ, extendedResourceCost (r ω) ≤
      liminf (fun n => extendedResourceCost (u (ns n) ω)) atTop := by
    filter_upwards [hae] with ω hω
    by_contra! hn
    obtain ⟨s,hs,hs'⟩ := exists_between hn
    have he : ∀ᶠ n in atTop, s ≤ extendedResourceCost (u (ns n) ω) :=
      (hω.eventually ((lowerSemicontinuousAt_iff.mp (extendedResourceCost_lsc (r ω))) s hs')).mono
        (fun _ h => h.le)
    exact (not_le_of_gt hs) (le_liminf_of_le (h := he))
  change populationResourceEnergy μ r ≤ t
  calc
    populationResourceEnergy μ r ≤
        ∫⁻ ω, liminf (fun n => extendedResourceCost (u (ns n) ω)) atTop ∂μ :=
      lintegral_mono_ae hpt
    _ ≤ liminf (fun n => populationResourceEnergy μ (u (ns n))) atTop := by
      exact lintegral_liminf_le' (fun n =>
        extendedResourceCost_measurable.comp_aemeasurable
          (Lp.aestronglyMeasurable (u (ns n))).aemeasurable)
    _ ≤ t := liminf_le_of_frequently_le' (Eventually.of_forall (fun n => hu (ns n))).frequently

/-- Full Jensen inequality for the extended L2 resource energy. -/
theorem populationResourceEnergy_jensen {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (x y : Lp ℝ 2 μ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    populationResourceEnergy μ (a • x+b • y) ≤
      ENNReal.ofReal a * populationResourceEnergy μ x +
      ENNReal.ofReal b * populationResourceEnergy μ y := by
  have hpt : ∀ᵐ ω ∂μ,
      extendedResourceCost ((a • x+b • y : Lp ℝ 2 μ) ω) ≤
      ENNReal.ofReal a*extendedResourceCost (x ω) +
        ENNReal.ofReal b*extendedResourceCost (y ω) := by
    filter_upwards [Lp.coeFn_add (a • x) (b • y),Lp.coeFn_smul a x,Lp.coeFn_smul b y] with ω h1 h2 h3
    rw [h1]
    change extendedResourceCost ((a • x : Lp ℝ 2 μ) ω + (b • y : Lp ℝ 2 μ) ω) ≤ _
    rw [h2,h3]
    exact extendedResourceCost_convex (x ω) (y ω) a b ha hb hab
  have hxmeas : AEMeasurable (fun ω => extendedResourceCost (x ω)) μ :=
    extendedResourceCost_measurable.comp_aemeasurable (Lp.aestronglyMeasurable x).aemeasurable
  have hymeas : AEMeasurable (fun ω => extendedResourceCost (y ω)) μ :=
    extendedResourceCost_measurable.comp_aemeasurable (Lp.aestronglyMeasurable y).aemeasurable
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal a*extendedResourceCost (x ω) +
      ENNReal.ofReal b*extendedResourceCost (y ω) ∂μ := lintegral_mono_ae hpt
    _ = ENNReal.ofReal a*populationResourceEnergy μ x +
      ENNReal.ofReal b*populationResourceEnergy μ y := by
      have hm : AEMeasurable (fun ω => ENNReal.ofReal a * extendedResourceCost (x ω)) μ :=
        aemeasurable_const.mul hxmeas
      rw [lintegral_add_left' hm]
      unfold populationResourceEnergy
      rw [lintegral_const_mul'' _ hxmeas,lintegral_const_mul'' _ hymeas]

/-- Convex sublevels follow from the full integral Jensen inequality. -/
theorem populationResourceEnergy_convex_sublevel {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (t : ℝ≥0∞) :
    Convex ℝ {r : Lp ℝ 2 μ | populationResourceEnergy μ r ≤ t} := by
  intro x hx y hy a b ha hb hab
  change populationResourceEnergy μ (a • x+b • y) ≤ t
  calc
    _ ≤ ENNReal.ofReal a * populationResourceEnergy μ x +
        ENNReal.ofReal b * populationResourceEnergy μ y :=
      populationResourceEnergy_jensen μ x y a b ha hb hab
    _ ≤ ENNReal.ofReal a*t + ENNReal.ofReal b*t :=
      by
        change populationResourceEnergy μ x ≤ t at hx
        change populationResourceEnergy μ y ≤ t at hy
        gcongr
    _ = t := by rw [← add_mul,← ENNReal.ofReal_add ha hb,hab,ENNReal.ofReal_one,one_mul]

/-- The extended population resource energy is weakly lower
semicontinuous on the actual L2 Hilbert space. -/
theorem populationResourceEnergy_weak_lsc {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) :
    LowerSemicontinuous (fun r : WeakSpace ℝ (Lp ℝ 2 μ) =>
      populationResourceEnergy μ ((toWeakSpace ℝ (Lp ℝ 2 μ)).symm r)) :=
  hilbert_weak_lsc_of_closed_convex_sublevels (populationResourceEnergy μ)
    (populationResourceEnergy_closed_sublevel μ) (populationResourceEnergy_convex_sublevel μ)


/-- The actual almost-everywhere nonnegative cone in L2. -/
def populationPositiveCone {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    Set (Lp ℝ 2 μ) :=
  {r | ∀ᵐ ω ∂μ, 0 ≤ r ω}

theorem populationPositiveCone_closed {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    IsClosed (populationPositiveCone μ) := by
  apply IsSeqClosed.isClosed
  intro u r hu hur
  obtain ⟨ns,hns,hae⟩ := (tendstoInMeasure_of_tendsto_Lp hur).exists_seq_tendsto_ae
  have hnon : ∀ᵐ ω ∂μ, ∀ n : ℕ, 0 ≤ u (ns n) ω :=
    ae_all_iff.mpr (fun n => hu (ns n))
  change ∀ᵐ ω ∂μ, 0 ≤ r ω
  filter_upwards [hae,hnon] with ω hw hω
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hw hω

theorem populationPositiveCone_convex {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    Convex ℝ (populationPositiveCone μ) := by
  intro x hx y hy a b ha hb hab
  change ∀ᵐ ω ∂μ, 0 ≤ x ω at hx
  change ∀ᵐ ω ∂μ, 0 ≤ y ω at hy
  change ∀ᵐ ω ∂μ, 0 ≤ (a • x+b • y : Lp ℝ 2 μ) ω
  filter_upwards [hx,hy,Lp.coeFn_add (a • x) (b • y),
    Lp.coeFn_smul a x,Lp.coeFn_smul b y] with ω h1 h2 h3 h4 h5
  rw [h3]
  change 0 ≤ (a • x : Lp ℝ 2 μ) ω+(b • y : Lp ℝ 2 μ) ω
  rw [h4,h5]
  exact add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h2)

theorem populationPositiveCone_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    (0 : Lp ℝ 2 μ) ∈ populationPositiveCone μ := by
  change ∀ᵐ ω ∂μ, 0 ≤ (0 : Lp ℝ 2 μ) ω
  filter_upwards [Lp.coeFn_zero (E := ℝ) (p := (2 : ℝ≥0∞)) (μ := μ)] with ω h
  rw [h]
  exact le_rfl

/-- The norm-bounded positive cone cut by a linear halfspace. For
resources use direction -h; for consumers use g. -/
def populationDomain {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w : Lp ℝ 2 μ) (K : ℝ) : Set (Lp ℝ 2 μ) :=
  {r | r ∈ populationPositiveCone μ ∧ ‖r‖ ≤ K ∧ 0 ≤ ⟪w,r⟫_ℝ}

theorem populationDomain_closed {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w : Lp ℝ 2 μ) (K : ℝ) :
    IsClosed (populationDomain μ w K) := by
  have hn : IsClosed {r : Lp ℝ 2 μ | ‖r‖ ≤ K} :=
    isClosed_le continuous_norm continuous_const
  have hi : IsClosed {r : Lp ℝ 2 μ | 0 ≤ ⟪w,r⟫_ℝ} :=
    isClosed_le continuous_const (by fun_prop)
  exact (populationPositiveCone_closed μ).inter (hn.inter hi)

theorem populationDomain_bounded {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w : Lp ℝ 2 μ) (K : ℝ) :
    IsBounded (populationDomain μ w K) := by
  have hb : IsBounded (Metric.closedBall (0 : Lp ℝ 2 μ) K) := Metric.isBounded_closedBall
  apply hb.subset
  intro x hx
  change dist x 0 ≤ K
  simpa only [dist_zero_right] using hx.2.1

theorem populationDomain_convex {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w : Lp ℝ 2 μ) (K : ℝ) :
    Convex ℝ (populationDomain μ w K) := by
  intro x hx y hy a b ha hb hab
  change (a • x+b • y : Lp ℝ 2 μ) ∈ populationPositiveCone μ ∧
    ‖a • x+b • y‖ ≤ K ∧ 0 ≤ ⟪w,a • x+b • y⟫_ℝ
  refine ⟨populationPositiveCone_convex μ hx.1 hy.1 ha hb hab,?_,?_⟩
  · calc
      ‖a • x+b • y‖ ≤ ‖a • x‖+‖b • y‖ := norm_add_le _ _
      _ = a*‖x‖+b*‖y‖ := by rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
      _ ≤ a*K+b*K := add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha)
        (mul_le_mul_of_nonneg_left hy.2.1 hb)
      _ = K := by rw [← add_mul,hab,one_mul]
  · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    exact add_nonneg (mul_nonneg ha hx.2.2) (mul_nonneg hb hy.2.2)

theorem populationDomain_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w : Lp ℝ 2 μ) (K : ℝ) (hK : 0 ≤ K) :
    (0 : Lp ℝ 2 μ) ∈ populationDomain μ w K := by
  exact ⟨populationPositiveCone_zero μ,by simpa using hK,by simp⟩

theorem populationDomain_weakCompact {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w : Lp ℝ 2 μ) (K : ℝ) :
    IsCompact (toWeakSpace ℝ (Lp ℝ 2 μ) '' populationDomain μ w K) :=
  hilbert_weakCompact_of_closed_bounded_convex (Lp ℝ 2 μ) (populationDomain μ w K)
    (populationDomain_closed μ w K) (populationDomain_bounded μ w K)
    (populationDomain_convex μ w K)


/-- Jensen inequality in real values on the finite-energy domain,
together with preservation of finiteness under convex combinations. -/
theorem populationResourceEnergy_finite_jensen {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (x y : Lp ℝ 2 μ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hx : populationResourceEnergy μ x ≠ ⊤)
    (hy : populationResourceEnergy μ y ≠ ⊤) :
    populationResourceEnergy μ (a • x+b • y) ≠ ⊤ ∧
    (populationResourceEnergy μ (a • x+b • y)).toReal ≤
      a*(populationResourceEnergy μ x).toReal + b*(populationResourceEnergy μ y).toReal := by
  have hj := populationResourceEnergy_jensen μ x y a b ha hb hab
  have hax : ENNReal.ofReal a * populationResourceEnergy μ x ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx
  have hby : ENNReal.ofReal b * populationResourceEnergy μ y ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy
  have hf : ENNReal.ofReal a * populationResourceEnergy μ x +
      ENNReal.ofReal b * populationResourceEnergy μ y ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hax,hby⟩
  refine ⟨ne_top_of_le_ne_top hf hj,?_⟩
  have h := ENNReal.toReal_mono hf hj
  rwa [ENNReal.toReal_add hax hby,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb] at h

/-- A linear functional plus a nonnegative multiple of the norm is
convex on the whole Hilbert space. -/
theorem linear_norm_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : E) (k c : ℝ) (hk : 0 ≤ k) :
    ConvexOn ℝ Set.univ (fun x : E => ⟪v,x⟫_ℝ + k*‖x‖+c) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  have hn : ‖a • x+b • y‖ ≤ a*‖x‖+b*‖y‖ := by
    calc
      _ ≤ ‖a • x‖+‖b • y‖ := norm_add_le _ _
      _ = _ := by rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
  have h := mul_le_mul_of_nonneg_left hn hk
  simp only [inner_add_right,real_inner_smul_right,smul_eq_mul]
  nlinarith only [h,congrArg (fun z : ℝ => z*c) hab]

/-- A norm-continuous convex real perturbation preserves the closed
convex sublevels of the extended resource energy. This treats
infinite cost correctly rather than replacing it by toReal = 0. -/
theorem populationResourceEnergy_perturbed_sublevels {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p : Lp ℝ 2 μ → ℝ) (hp : Continuous p)
    (hconv : ConvexOn ℝ Set.univ p) (t : EReal) :
    IsClosed {r : Lp ℝ 2 μ | (populationResourceEnergy μ r : EReal)+(p r : EReal) ≤ t} ∧
    Convex ℝ {r : Lp ℝ 2 μ | (populationResourceEnergy μ r : EReal)+(p r : EReal) ≤ t} := by
  let F : Lp ℝ 2 μ → EReal := fun r =>
    (populationResourceEnergy μ r : EReal)+(p r : EReal)
  have henergy : LowerSemicontinuous (populationResourceEnergy μ) :=
    lowerSemicontinuous_iff_isClosed_preimage.mpr (populationResourceEnergy_closed_sublevel μ)
  have he : LowerSemicontinuous (fun r => (populationResourceEnergy μ r : EReal)) :=
    continuous_coe_ennreal_ereal.comp_lowerSemicontinuous henergy EReal.coe_ennreal_strictMono.monotone
  have hp' : Continuous (fun r => (p r : EReal)) :=
    continuous_coe_real_ereal.comp hp
  have hl : LowerSemicontinuous F := by
    apply he.add' hp'.lowerSemicontinuous
    intro r
    by_cases h : populationResourceEnergy μ r = ⊤
    · rw [h,EReal.coe_ennreal_top]
      exact EReal.continuousAt_add_top_coe (p r)
    · rw [← EReal.coe_ennreal_toReal h]
      exact EReal.continuousAt_add_coe_coe _ _
  refine ⟨(lowerSemicontinuous_iff_isClosed_preimage.mp hl) t,?_⟩
  intro x hx y hy a b ha hb hab
  change F x ≤ t at hx
  change F y ≤ t at hy
  change F (a • x+b • y) ≤ t
  by_cases ht : t=⊤
  · rw [ht]
    exact le_top
  have hxf : populationResourceEnergy μ x ≠ ⊤ := by
    intro h
    unfold F at hx
    rw [h,EReal.coe_ennreal_top,EReal.top_add_coe] at hx
    exact ht (top_le_iff.mp hx)
  have hyf : populationResourceEnergy μ y ≠ ⊤ := by
    intro h
    unfold F at hy
    rw [h,EReal.coe_ennreal_top,EReal.top_add_coe] at hy
    exact ht (top_le_iff.mp hy)
  have htb : t ≠ ⊥ := by
    intro h
    unfold F at hx
    rw [← EReal.coe_ennreal_toReal hxf,← EReal.coe_add,h] at hx
    exact (not_le_of_gt (EReal.bot_lt_coe _)) hx
  have hreal : (t.toReal : EReal) = t := EReal.coe_toReal ht htb
  obtain ⟨hzf,hj⟩ := populationResourceEnergy_finite_jensen μ x y a b ha hb hab hxf hyf
  have hxp : (populationResourceEnergy μ x).toReal+p x ≤ t.toReal := by
    unfold F at hx
    rw [← EReal.coe_ennreal_toReal hxf,← EReal.coe_add,← hreal,EReal.coe_le_coe_iff] at hx
    exact hx
  have hyp : (populationResourceEnergy μ y).toReal+p y ≤ t.toReal := by
    unfold F at hy
    rw [← EReal.coe_ennreal_toReal hyf,← EReal.coe_add,← hreal,EReal.coe_le_coe_iff] at hy
    exact hy
  have hjp := hconv.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hjp
  unfold F
  rw [← EReal.coe_ennreal_toReal hzf,← EReal.coe_add,← hreal,EReal.coe_le_coe_iff]
  have hx' := mul_le_mul_of_nonneg_left hxp ha
  have hy' := mul_le_mul_of_nonneg_left hyp hb
  nlinarith only [hj,hjp,hx',hy',congrArg (fun z : ℝ => z*t.toReal) hab]

/-- Convex sublevels are preserved by the linear equivalence defining
the weak topology. This transfers quasiconvexity without a new
topological or compactness assumption. -/
theorem weak_quasiconvex_of_sublevels {E β : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Preorder β]
    (f : E → β) (h : ∀ t, Convex ℝ {x | f x ≤ t}) :
    QuasiconvexOn ℝ Set.univ (fun x : WeakSpace ℝ E => f ((toWeakSpace ℝ E).symm x)) := by
  intro t
  have he : {x : WeakSpace ℝ E | x ∈ Set.univ ∧ f ((toWeakSpace ℝ E).symm x) ≤ t} =
      toWeakSpace ℝ E '' {x | f x ≤ t} := by
    ext x
    constructor
    · intro hx
      exact ⟨(toWeakSpace ℝ E).symm x,hx.2,(toWeakSpace ℝ E).apply_symm_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨Set.mem_univ _,by simpa only [LinearEquiv.symm_apply_apply, Set.mem_setOf_eq] using hy⟩
  rw [he]
  exact (h t).linear_image (toWeakSpace ℝ E).toLinearMap

/-- Both weak lower semicontinuity and quasiconvexity of the
resource energy with any continuous convex real perturbation. -/
theorem populationResourceEnergy_perturbed_weak {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p : Lp ℝ 2 μ → ℝ) (hp : Continuous p)
    (hc : ConvexOn ℝ Set.univ p) :
    LowerSemicontinuous (fun r : WeakSpace ℝ (Lp ℝ 2 μ) =>
      (populationResourceEnergy μ ((toWeakSpace ℝ (Lp ℝ 2 μ)).symm r) : EReal) +
      (p ((toWeakSpace ℝ (Lp ℝ 2 μ)).symm r) : EReal)) ∧
    QuasiconvexOn ℝ Set.univ (fun r : WeakSpace ℝ (Lp ℝ 2 μ) =>
      (populationResourceEnergy μ ((toWeakSpace ℝ (Lp ℝ 2 μ)).symm r) : EReal) +
      (p ((toWeakSpace ℝ (Lp ℝ 2 μ)).symm r) : EReal)) := by
  let f : Lp ℝ 2 μ → EReal := fun r => (populationResourceEnergy μ r : EReal)+(p r : EReal)
  exact ⟨hilbert_weak_lsc_of_closed_convex_sublevels f
    (fun t => (populationResourceEnergy_perturbed_sublevels μ p hp hc t).1)
    (fun t => (populationResourceEnergy_perturbed_sublevels μ p hp hc t).2),
    weak_quasiconvex_of_sublevels f
      (fun t => (populationResourceEnergy_perturbed_sublevels μ p hp hc t).2)⟩


/-- The population payoff from equation (9) of PROOF.md. The
vectors e, g and h represent the constant one and the two Gaussian
coordinates in L2. Infinite resource energy is kept as +infinity. -/
noncomputable def populationPayoff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (e g h : Lp ℝ 2 μ) (m σ : ℝ)
    (r n : Lp ℝ 2 μ) : EReal :=
  (populationResourceEnergy μ r : EReal) +
    ((⟪n,r⟫_ℝ + (⟪e,r⟫_ℝ-m)*⟪e,n⟫_ℝ +
      σ*‖r‖*⟪g,n⟫_ℝ + σ*‖n‖*⟪h,r⟫_ℝ : ℝ) : EReal)

/-- The resource-side sign condition G(n) >= 0 is exactly what makes
the population payoff convex and weakly lower semicontinuous in r. -/
theorem populationPayoff_resource_weak {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (e g h n : Lp ℝ 2 μ) (m σ : ℝ)
    (hσ : 0 ≤ σ) (hn : 0 ≤ ⟪g,n⟫_ℝ) :
    LowerSemicontinuous (fun r : WeakSpace ℝ (Lp ℝ 2 μ) =>
      populationPayoff μ e g h m σ ((toWeakSpace ℝ (Lp ℝ 2 μ)).symm r) n) ∧
    QuasiconvexOn ℝ Set.univ (fun r : WeakSpace ℝ (Lp ℝ 2 μ) =>
      populationPayoff μ e g h m σ ((toWeakSpace ℝ (Lp ℝ 2 μ)).symm r) n) := by
  let v := n + ⟪e,n⟫_ℝ • e + (σ*‖n‖) • h
  let k := σ*⟪g,n⟫_ℝ
  let c := -m*⟪e,n⟫_ℝ
  let p : Lp ℝ 2 μ → ℝ := fun r => ⟪v,r⟫_ℝ+k*‖r‖+c
  have hp : Continuous p := by
    unfold p
    fun_prop
  have hc : ConvexOn ℝ Set.univ p := linear_norm_convex v k c (mul_nonneg hσ hn)
  have hform (r : Lp ℝ 2 μ) : populationPayoff μ e g h m σ r n =
      (populationResourceEnergy μ r : EReal)+(p r : EReal) := by
    unfold populationPayoff p v k c
    congr 1
    apply EReal.coe_eq_coe_iff.mpr
    simp only [inner_add_left,real_inner_smul_left]
    ring
  simp_rw [hform]
  exact populationResourceEnergy_perturbed_weak μ p hp hc

/-- The consumer-side sign condition H(r) <= 0 gives the negative
of a convex continuous norm perturbation. Therefore the payoff
is weakly upper semicontinuous and quasiconcave in n, also when
the resource cost is infinite. -/
theorem populationPayoff_consumer_weak {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (e g h r : Lp ℝ 2 μ) (m σ : ℝ)
    (hσ : 0 ≤ σ) (hr : ⟪h,r⟫_ℝ ≤ 0) :
    UpperSemicontinuous (fun n : WeakSpace ℝ (Lp ℝ 2 μ) =>
      populationPayoff μ e g h m σ r ((toWeakSpace ℝ (Lp ℝ 2 μ)).symm n)) ∧
    QuasiconcaveOn ℝ Set.univ (fun n : WeakSpace ℝ (Lp ℝ 2 μ) =>
      populationPayoff μ e g h m σ r ((toWeakSpace ℝ (Lp ℝ 2 μ)).symm n)) := by
  let v := -r - (⟪e,r⟫_ℝ-m) • e - (σ*‖r‖) • g
  let k := -(σ*⟪h,r⟫_ℝ)
  let p : Lp ℝ 2 μ → ℝ := fun n => ⟪v,n⟫_ℝ+k*‖n‖+0
  have hp : Continuous p := by unfold p; fun_prop
  have hk : 0 ≤ k := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hσ hr)
  have hc : ConvexOn ℝ Set.univ p := linear_norm_convex v k 0 hk
  by_cases hF : populationResourceEnergy μ r = ⊤
  · have hform (n : Lp ℝ 2 μ) : populationPayoff μ e g h m σ r n = ⊤ := by
      unfold populationPayoff
      rw [hF,EReal.coe_ennreal_top,EReal.top_add_coe]
    simp_rw [hform]
    refine ⟨continuous_const.upperSemicontinuous,?_⟩
    exact quasiconcaveOn_iff_min_le.mpr ⟨convex_univ,fun x _ y _ a b _ _ _ => by simp⟩
  have hform (n : Lp ℝ 2 μ) : populationPayoff μ e g h m σ r n =
      (((populationResourceEnergy μ r).toReal-p n : ℝ) : EReal) := by
    unfold populationPayoff p v k
    rw [← EReal.coe_ennreal_toReal hF,← EReal.coe_add]
    apply EReal.coe_eq_coe_iff.mpr
    simp only [inner_sub_left,inner_neg_left,real_inner_smul_left]
    rw [show ⟪n,r⟫_ℝ = ⟪r,n⟫_ℝ from real_inner_comm r n]
    ring
  have hclosed (t : ℝ) : IsClosed {x | p x ≤ t} :=
    isClosed_le hp continuous_const
  have hconv (t : ℝ) : Convex ℝ {x | p x ≤ t} := by
    have h := hc.quasiconvexOn t
    simpa only [Set.mem_univ,true_and] using h
  let pw : WeakSpace ℝ (Lp ℝ 2 μ) → ℝ := fun x => p ((toWeakSpace ℝ (Lp ℝ 2 μ)).symm x)
  have hl : LowerSemicontinuous pw := hilbert_weak_lsc_of_closed_convex_sublevels p hclosed hconv
  have hq : QuasiconvexOn ℝ Set.univ pw := weak_quasiconvex_of_sublevels p hconv
  let T : ℝ → EReal := fun x => (((populationResourceEnergy μ r).toReal-x : ℝ) : EReal)
  have hT : Continuous T := continuous_coe_real_ereal.comp (continuous_const.sub continuous_id)
  have hanti : Antitone T := by
    intro x y hxy
    exact EReal.coe_le_coe_iff.mpr (sub_le_sub_left hxy _)
  simp_rw [hform]
  change UpperSemicontinuous (T ∘ pw) ∧ QuasiconcaveOn ℝ Set.univ (T ∘ pw)
  exact ⟨hT.comp_lowerSemicontinuous_antitone hl hanti,QuasiconvexOn.antitone_comp hanti hq⟩

/-- Existence of the actual finite-valued population saddle (9)--(10)
on L2. The hypothesis is only a finite-energy feasible reference
resource and nonnegative norm cutoffs. The Gaussian-specific bounded
reference will be constructed separately. In particular, no saddle
existence, quasiconvexity, semicontinuity or weak compactness of these
particular domains is assumed. -/
theorem populationPayoff_exists_saddle {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (e g h : Lp ℝ 2 μ) (m σ KR KN : ℝ)
    (hσ : 0 ≤ σ) (hKN : 0 ≤ KN)
    (rref : Lp ℝ 2 μ)
    (hRef : rref ∈ populationDomain μ (-h) KR)
    (hRefFinite : populationResourceEnergy μ rref ≠ ⊤) :
    ∃ r ∈ populationDomain μ (-h) KR, ∃ n ∈ populationDomain μ g KN,
      populationResourceEnergy μ r ≠ ⊤ ∧
      (∀ n' ∈ populationDomain μ g KN,
        populationPayoff μ e g h m σ r n' ≤ populationPayoff μ e g h m σ r n) ∧
      (∀ r' ∈ populationDomain μ (-h) KR,
        populationPayoff μ e g h m σ r n ≤ populationPayoff μ e g h m σ r' n) := by
  let R := populationDomain μ (-h) KR
  let N := populationDomain μ g KN
  let F := populationPayoff μ e g h m σ
  let W := toWeakSpace ℝ (Lp ℝ 2 μ)
  have hRv : Convex ℝ R := populationDomain_convex μ (-h) KR
  have hNv : Convex ℝ N := populationDomain_convex μ g KN
  have hRwv : Convex ℝ (W '' R) := hRv.linear_image W.toLinearMap
  have hNwv : Convex ℝ (W '' N) := hNv.linear_image W.toLinearMap
  have hsR (r : Lp ℝ 2 μ) (hr : r ∈ R) : ⟪h,r⟫_ℝ ≤ 0 := by
    have hn := hr.2.2
    rw [inner_neg_left] at hn
    exact neg_nonneg.mp hn
  have hl (n : Lp ℝ 2 μ) (hn : n ∈ N) :
      LowerSemicontinuousOn (fun r => F (W.symm r) n) (W '' R) :=
    (populationPayoff_resource_weak μ e g h n m σ hσ hn.2.2).1.lowerSemicontinuousOn _
  have hu (r : Lp ℝ 2 μ) (hr : r ∈ R) :
      UpperSemicontinuousOn (fun n => F r (W.symm n)) (W '' N) :=
    (populationPayoff_consumer_weak μ e g h r m σ hσ (hsR r hr)).1.upperSemicontinuousOn _
  have hv (n : Lp ℝ 2 μ) (hn : n ∈ N) :
      QuasiconvexOn ℝ (W '' R) (fun r => F (W.symm r) n) :=
    Convex.quasiconvexOn_restrict (populationPayoff_resource_weak μ e g h n m σ hσ hn.2.2).2
      (Set.subset_univ _) hRwv
  have hw (r : Lp ℝ 2 μ) (hr : r ∈ R) :
      QuasiconcaveOn ℝ (W '' N) (fun n => F r (W.symm n)) :=
    Convex.quasiconcaveOn_restrict (populationPayoff_consumer_weak μ e g h r m σ hσ (hsR r hr)).2
      (Set.subset_univ _) hNwv
  obtain ⟨r,hr,n,hn,hmax,hmin⟩ := hilbert_population_saddle_of_sublevels
    (Lp ℝ 2 μ) R N F ⟨rref,hRef⟩ ⟨0,populationDomain_zero μ g KN hKN⟩
    (populationDomain_closed μ (-h) KR) (populationDomain_closed μ g KN)
    (populationDomain_bounded μ (-h) KR) (populationDomain_bounded μ g KN)
    hRv hNv hl hu hv hw
  have hf : populationResourceEnergy μ r ≠ ⊤ := by
    intro ht
    have h := hmin rref hRef
    unfold F populationPayoff at h
    rw [ht,EReal.coe_ennreal_top,EReal.top_add_coe,
      ← EReal.coe_ennreal_toReal hRefFinite,← EReal.coe_add] at h
    exact (not_le_of_gt (EReal.coe_lt_top _)) h
  exact ⟨r,hr,n,hn,hf,hmax,hmin⟩


/-! Actual independent pair of standard Gaussian coordinates in L2. -/

noncomputable def populationGaussianLaw : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).prod (gaussianReal 0 1)

noncomputable instance populationGaussianLaw_probability : IsProbabilityMeasure populationGaussianLaw := by
  unfold populationGaussianLaw
  infer_instance

theorem populationGaussian_fst_memLp : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 populationGaussianLaw := by
  have hm := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving
    (measurePreserving_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1))
  exact hm

theorem populationGaussian_snd_memLp : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 populationGaussianLaw := by
  have hm := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving
    (measurePreserving_snd (μ := gaussianReal 0 1) (ν := gaussianReal 0 1))
  exact hm

noncomputable def populationGaussianG : Lp ℝ 2 populationGaussianLaw :=
  populationGaussian_fst_memLp.toLp Prod.fst

noncomputable def populationGaussianH : Lp ℝ 2 populationGaussianLaw :=
  populationGaussian_snd_memLp.toLp Prod.snd

noncomputable def populationGaussianOne : Lp ℝ 2 populationGaussianLaw :=
  (memLp_const (1 : ℝ)).toLp (fun _ => 1)

theorem populationGaussianG_ae : populationGaussianG =ᵐ[populationGaussianLaw] Prod.fst :=
  MemLp.coeFn_toLp populationGaussian_fst_memLp

theorem populationGaussianH_ae : populationGaussianH =ᵐ[populationGaussianLaw] Prod.snd :=
  MemLp.coeFn_toLp populationGaussian_snd_memLp

theorem populationGaussianOne_ae :
    populationGaussianOne =ᵐ[populationGaussianLaw] (fun _ => 1) :=
  MemLp.coeFn_toLp (memLp_const (1 : ℝ))

theorem populationGaussian_fst_integral :
    (∫ z : ℝ × ℝ, z.1 ∂populationGaussianLaw) = 0 := by
  have hm := measurePreserving_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
  have he := integral_map_of_stronglyMeasurable (μ := populationGaussianLaw)
    (φ := Prod.fst) measurable_fst (f := id) continuous_id.stronglyMeasurable
  rw [show populationGaussianLaw.map Prod.fst = gaussianReal 0 1 from hm.map_eq] at he
  simpa only [id_eq,integral_id_gaussianReal] using he.symm

theorem populationGaussian_snd_integral :
    (∫ z : ℝ × ℝ, z.2 ∂populationGaussianLaw) = 0 := by
  have hm := measurePreserving_snd (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
  have he := integral_map_of_stronglyMeasurable (μ := populationGaussianLaw)
    (φ := Prod.snd) measurable_snd (f := id) continuous_id.stronglyMeasurable
  rw [show populationGaussianLaw.map Prod.snd = gaussianReal 0 1 from hm.map_eq] at he
  simpa only [id_eq,integral_id_gaussianReal] using he.symm

theorem standardGaussian_second_moment : (∫ x : ℝ, x^2 ∂gaussianReal 0 1) = 1 := by
  have hv := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at hv
  simpa [integral_id_gaussianReal] using hv

theorem populationGaussian_fst_second_moment :
    (∫ z : ℝ × ℝ, z.1^2 ∂populationGaussianLaw) = 1 := by
  have hm := measurePreserving_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
  have he := integral_map_of_stronglyMeasurable (μ := populationGaussianLaw)
    (φ := Prod.fst) measurable_fst (f := fun x : ℝ => x^2)
    (by fun_prop : StronglyMeasurable (fun x : ℝ => x^2))
  rw [show populationGaussianLaw.map Prod.fst = gaussianReal 0 1 from hm.map_eq] at he
  exact he.symm.trans standardGaussian_second_moment

theorem populationGaussian_snd_second_moment :
    (∫ z : ℝ × ℝ, z.2^2 ∂populationGaussianLaw) = 1 := by
  have hm := measurePreserving_snd (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
  have he := integral_map_of_stronglyMeasurable (μ := populationGaussianLaw)
    (φ := Prod.snd) measurable_snd (f := fun x : ℝ => x^2)
    (by fun_prop : StronglyMeasurable (fun x : ℝ => x^2))
  rw [show populationGaussianLaw.map Prod.snd = gaussianReal 0 1 from hm.map_eq] at he
  exact he.symm.trans standardGaussian_second_moment

theorem populationGaussianG_norm : ‖populationGaussianG‖ = 1 := by
  have hs : ‖populationGaussianG‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    calc
      _ = ∫ z : ℝ × ℝ, z.1^2 ∂populationGaussianLaw := by
        apply integral_congr_ae
        filter_upwards [populationGaussianG_ae] with z hz
        simp only [hz,RCLike.inner_apply',RCLike.conj_to_real,pow_two]
      _ = 1 := populationGaussian_fst_second_moment
  nlinarith only [hs,norm_nonneg populationGaussianG]

theorem populationGaussianH_norm : ‖populationGaussianH‖ = 1 := by
  have hs : ‖populationGaussianH‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    calc
      _ = ∫ z : ℝ × ℝ, z.2^2 ∂populationGaussianLaw := by
        apply integral_congr_ae
        filter_upwards [populationGaussianH_ae] with z hz
        simp only [hz,RCLike.inner_apply',RCLike.conj_to_real,pow_two]
      _ = 1 := populationGaussian_snd_second_moment
  nlinarith only [hs,norm_nonneg populationGaussianH]

theorem populationGaussianOne_norm : ‖populationGaussianOne‖ = 1 := by
  have hs : ‖populationGaussianOne‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    calc
      _ = ∫ _ : ℝ × ℝ, (1 : ℝ) ∂populationGaussianLaw := by
        apply integral_congr_ae
        filter_upwards [populationGaussianOne_ae] with z hz
        simp [hz,RCLike.inner_apply']
      _ = 1 := by simp
  nlinarith only [hs,norm_nonneg populationGaussianOne]

theorem populationGaussianG_centered : ⟪populationGaussianG,populationGaussianOne⟫_ℝ = 0 := by
  rw [L2.inner_def]
  calc
    _ = ∫ z : ℝ × ℝ, z.1 ∂populationGaussianLaw := by
      apply integral_congr_ae
      filter_upwards [populationGaussianG_ae,populationGaussianOne_ae] with z hg he
      simp [hg,he,RCLike.inner_apply']
    _ = 0 := populationGaussian_fst_integral

theorem populationGaussianH_centered : ⟪populationGaussianH,populationGaussianOne⟫_ℝ = 0 := by
  rw [L2.inner_def]
  calc
    _ = ∫ z : ℝ × ℝ, z.2 ∂populationGaussianLaw := by
      apply integral_congr_ae
      filter_upwards [populationGaussianH_ae,populationGaussianOne_ae] with z hh he
      simp [hh,he,RCLike.inner_apply']
    _ = 0 := populationGaussian_snd_integral

/-- The constant-one function is a finite-energy feasible resource
for the temporary signed domain, for KR >= 1. -/
theorem populationGaussianOne_feasible (KR : ℝ) (hKR : 1 ≤ KR) :
    populationGaussianOne ∈ populationDomain populationGaussianLaw (-populationGaussianH) KR := by
  refine ⟨?_,?_,?_⟩
  · change ∀ᵐ z ∂populationGaussianLaw, 0 ≤ populationGaussianOne z
    filter_upwards [populationGaussianOne_ae] with z hz
    rw [hz]
    norm_num
  · rwa [populationGaussianOne_norm]
  · rw [inner_neg_left,populationGaussianH_centered,neg_zero]

theorem populationGaussianOne_energy :
    populationResourceEnergy populationGaussianLaw populationGaussianOne = 1 := by
  unfold populationResourceEnergy
  calc
    _ = ∫⁻ _ : ℝ × ℝ, (1 : ℝ≥0∞) ∂populationGaussianLaw := by
      apply lintegral_congr_ae
      filter_upwards [populationGaussianOne_ae] with z hz
      simp [hz,extendedResourceCost,resourceCost]
    _ = 1 := by simp

/-- Actual Gaussian population saddle existence, with no abstract
reference resource hypothesis. The stricter reference for weak
disorder bounds is a separate next step. -/
theorem gaussianPopulation_exists_saddle (m σ KR KN : ℝ)
    (hσ : 0 ≤ σ) (hKR : 1 ≤ KR) (hKN : 0 ≤ KN) :
    ∃ r ∈ populationDomain populationGaussianLaw (-populationGaussianH) KR,
    ∃ n ∈ populationDomain populationGaussianLaw populationGaussianG KN,
      populationResourceEnergy populationGaussianLaw r ≠ ⊤ ∧
      (∀ n' ∈ populationDomain populationGaussianLaw populationGaussianG KN,
        populationPayoff populationGaussianLaw populationGaussianOne populationGaussianG
          populationGaussianH m σ r n' ≤
        populationPayoff populationGaussianLaw populationGaussianOne populationGaussianG
          populationGaussianH m σ r n) ∧
      (∀ r' ∈ populationDomain populationGaussianLaw (-populationGaussianH) KR,
        populationPayoff populationGaussianLaw populationGaussianOne populationGaussianG
          populationGaussianH m σ r n ≤
        populationPayoff populationGaussianLaw populationGaussianOne populationGaussianG
          populationGaussianH m σ r' n) :=
  populationPayoff_exists_saddle populationGaussianLaw populationGaussianOne
    populationGaussianG populationGaussianH m σ KR KN hσ hKN populationGaussianOne
    (populationGaussianOne_feasible KR hKR) (by rw [populationGaussianOne_energy]; simp)


/-- Explicit real sign, including its value zero at the origin. -/
noncomputable def populationSign (x : ℝ) : ℝ :=
  if x < 0 then -1 else if 0 < x then 1 else 0

theorem populationSign_measurable : Measurable populationSign := by
  unfold populationSign
  exact measurable_const.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_const.ite (measurableSet_lt measurable_const measurable_id) measurable_const)

theorem populationSign_bounds (x : ℝ) : -1 ≤ populationSign x ∧ populationSign x ≤ 1 := by
  unfold populationSign
  by_cases hx : x < 0
  · rw [if_pos hx]
    norm_num
  · rw [if_neg hx]
    by_cases hp : 0 < x <;> simp [hp]

theorem populationSign_mul (x : ℝ) : x*populationSign x = |x| := by
  unfold populationSign
  by_cases hx : x < 0
  · rw [if_pos hx,abs_of_neg hx]
    ring
  · rw [if_neg hx]
    by_cases hp : 0 < x
    · rw [if_pos hp,abs_of_pos hp,mul_one]
    · have hz : x=0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hx)
      simp [hz]

/-- The strict reference resource from the mathematical proof, with
the exact sign convention and scale m/8. -/
noncomputable def populationReferenceFn (m : ℝ) (z : ℝ × ℝ) : ℝ :=
  (m/8)*(1-(1/2)*populationSign z.2)

theorem populationReferenceFn_measurable (m : ℝ) : Measurable (populationReferenceFn m) := by
  unfold populationReferenceFn
  exact measurable_const.mul (measurable_const.sub
    (measurable_const.mul (populationSign_measurable.comp measurable_snd)))

theorem populationReferenceFn_bounds (m : ℝ) (hm : 0 < m) (z : ℝ × ℝ) :
    m/16 ≤ populationReferenceFn m z ∧ populationReferenceFn m z ≤ 3*m/16 := by
  have h := populationSign_bounds z.2
  unfold populationReferenceFn
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left h.2 hm.le]
  · nlinarith only [mul_le_mul_of_nonneg_left h.1 hm.le]

theorem populationReferenceFn_memLp (m : ℝ) (hm : 0 < m) :
    MemLp (populationReferenceFn m) 2 populationGaussianLaw := by
  apply MemLp.of_bound (populationReferenceFn_measurable m).aestronglyMeasurable (3*m/16)
  apply ae_of_all
  intro z
  have h := populationReferenceFn_bounds m hm z
  rw [Real.norm_of_nonneg (by linarith only [h.1,hm])]
  exact h.2

noncomputable def populationReference (m : ℝ) (hm : 0 < m) :
    Lp ℝ 2 populationGaussianLaw :=
  (populationReferenceFn_memLp m hm).toLp (populationReferenceFn m)

theorem populationReference_ae (m : ℝ) (hm : 0 < m) :
    populationReference m hm =ᵐ[populationGaussianLaw] populationReferenceFn m :=
  MemLp.coeFn_toLp (populationReferenceFn_memLp m hm)

theorem populationReference_positive_bounded (m : ℝ) (hm : 0 < m) :
    ∀ᵐ z ∂populationGaussianLaw,
      m/16 ≤ populationReference m hm z ∧ populationReference m hm z ≤ 3*m/16 := by
  filter_upwards [populationReference_ae m hm] with z hz
  rw [hz]
  exact populationReferenceFn_bounds m hm z

theorem populationReference_norm_bound (m : ℝ) (hm : 0 < m) :
    ‖populationReference m hm‖ ≤ 3*m/16 := by
  have hi : ‖populationReference m hm‖^2 =
      ∫ z, (populationReferenceFn m z)^2 ∂populationGaussianLaw := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [populationReference_ae m hm] with z hz
    simp only [hz,RCLike.inner_apply',RCLike.conj_to_real,pow_two]
  have hInt : Integrable (fun z => (populationReferenceFn m z)^2) populationGaussianLaw := by
    apply (integrable_const ((3*m/16)^2 : ℝ)).mono'
      ((populationReferenceFn_measurable m).pow_const 2).aestronglyMeasurable
    apply ae_of_all
    intro z
    have h := populationReferenceFn_bounds m hm z
    have hp : 0 ≤ populationReferenceFn m z := by linarith only [h.1,hm]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hp h.2 2
  have hbound : (∫ z, (populationReferenceFn m z)^2 ∂populationGaussianLaw) ≤
      (3*m/16)^2 := by
    have h := integral_mono hInt (integrable_const ((3*m/16)^2 : ℝ)) (fun z => by
      have hz := populationReferenceFn_bounds m hm z
      exact pow_le_pow_left₀ (by linarith only [hz.1,hm]) hz.2 2)
    simpa using h
  nlinarith only [hi,hbound,norm_nonneg (populationReference m hm),hm]

theorem populationReference_mean_bound (m : ℝ) (hm : 0 < m) :
    ⟪populationGaussianOne,populationReference m hm⟫_ℝ ≤ 3*m/16 := by
  have h := real_inner_le_norm populationGaussianOne (populationReference m hm)
  rw [populationGaussianOne_norm,one_mul] at h
  exact h.trans (populationReference_norm_bound m hm)

theorem populationReference_energy_finite (m : ℝ) (hm : 0 < m) :
    populationResourceEnergy populationGaussianLaw (populationReference m hm) ≠ ⊤ := by
  have hbound : populationResourceEnergy populationGaussianLaw (populationReference m hm) ≤
      ENNReal.ofReal (3*m/16-Real.log (m/16)) := by
    unfold populationResourceEnergy
    calc
      _ ≤ ∫⁻ _ : ℝ × ℝ, ENNReal.ofReal (3*m/16-Real.log (m/16)) ∂populationGaussianLaw := by
        apply lintegral_mono_ae
        filter_upwards [populationReference_positive_bounded m hm] with z hz
        have hp : 0 < populationReference m hm z := (by linarith : 0 < m/16).trans_le hz.1
        rw [extendedResourceCost,if_pos hp]
        apply ENNReal.ofReal_le_ofReal
        have hlog := Real.log_le_log (show 0 < m/16 by linarith) hz.1
        unfold resourceCost
        linarith only [hlog,hz.2]
      _ = _ := by simp
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound

theorem populationGaussian_abs_snd_integral_pos :
    0 < ∫ z : ℝ × ℝ, |z.2| ∂populationGaussianLaw := by
  have hi : Integrable (Prod.snd : ℝ × ℝ → ℝ) populationGaussianLaw :=
    populationGaussian_snd_memLp.integrable (by norm_num)
  have ha : Integrable (fun z : ℝ × ℝ => |z.2|) populationGaussianLaw := hi.abs
  have hn : 0 ≤ ∫ z : ℝ × ℝ, |z.2| ∂populationGaussianLaw :=
    integral_nonneg (fun z => abs_nonneg _)
  by_contra! h
  have hzero := le_antisymm h hn
  have hae := (integral_eq_zero_iff_of_nonneg (fun z : ℝ × ℝ => abs_nonneg z.2) ha).mp hzero
  have hs : (∫ z : ℝ × ℝ, z.2^2 ∂populationGaussianLaw) = 0 := by
    calc
      _ = ∫ _ : ℝ × ℝ, (0 : ℝ) ∂populationGaussianLaw := by
        apply integral_congr_ae
        filter_upwards [hae] with z hz
        have hz' : z.2 = 0 := abs_eq_zero.mp hz
        simp [hz']
      _ = 0 := integral_zero _ _
  rw [populationGaussian_snd_second_moment] at hs
  norm_num at hs

/-- Exact negative Gaussian reference correlation, as in the paper. -/
theorem populationReference_H (m : ℝ) (hm : 0 < m) :
    ⟪populationGaussianH,populationReference m hm⟫_ℝ =
      -(m/16)*(∫ z : ℝ × ℝ, |z.2| ∂populationGaussianLaw) := by
  have hi : Integrable (Prod.snd : ℝ × ℝ → ℝ) populationGaussianLaw :=
    populationGaussian_snd_memLp.integrable (by norm_num)
  have ha : Integrable (fun z : ℝ × ℝ => |z.2|) populationGaussianLaw := hi.abs
  rw [L2.inner_def]
  calc
    _ = ∫ z : ℝ × ℝ, (m/8)*z.2-(m/16)*|z.2| ∂populationGaussianLaw := by
      apply integral_congr_ae
      filter_upwards [populationGaussianH_ae,populationReference_ae m hm] with z hz hr
      simp only [hz,hr,RCLike.inner_apply',RCLike.conj_to_real,populationReferenceFn]
      have h := populationSign_mul z.2
      nlinarith only [congrArg (fun t : ℝ => (m/16)*t) h]
    _ = _ := by
      rw [integral_sub (hi.const_mul _) (ha.const_mul _),integral_const_mul,integral_const_mul,
        populationGaussian_snd_integral]
      ring

theorem populationReference_H_neg (m : ℝ) (hm : 0 < m) :
    ⟪populationGaussianH,populationReference m hm⟫_ℝ < 0 := by
  rw [populationReference_H m hm]
  exact mul_neg_of_neg_of_pos (by linarith) populationGaussian_abs_snd_integral_pos

theorem populationReference_feasible (m : ℝ) (hm : 0 < m) (KR : ℝ)
    (hKR : 3*m/16 ≤ KR) :
    populationReference m hm ∈ populationDomain populationGaussianLaw (-populationGaussianH) KR := by
  refine ⟨?_,(populationReference_norm_bound m hm).trans hKR,?_⟩
  · change ∀ᵐ z ∂populationGaussianLaw, 0 ≤ populationReference m hm z
    filter_upwards [populationReference_positive_bounded m hm] with z hz
    linarith only [hz.1,hm]
  · rw [inner_neg_left]
    exact neg_nonneg.mpr (populationReference_H_neg m hm).le


/-- Real L2 inner products are exactly expectations of products. -/
theorem population_inner_integral_mul {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (x y : Lp ℝ 2 μ) :
    ⟪x,y⟫_ℝ = ∫ ω, x ω*y ω ∂μ := by
  rw [L2.inner_def]
  simp only [RCLike.inner_apply',RCLike.conj_to_real]

theorem population_inner_mul_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (x y : Lp ℝ 2 μ) :
    Integrable (fun ω => x ω*y ω) μ := by
  have hi : Integrable (fun ω => ⟪x ω,y ω⟫_ℝ) μ := L2.integrable_inner x y
  simpa only [RCLike.inner_apply',RCLike.conj_to_real] using hi

theorem population_inner_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (x y : Lp ℝ 2 μ)
    (hx : x ∈ populationPositiveCone μ) (hy : y ∈ populationPositiveCone μ) :
    0 ≤ ⟪x,y⟫_ℝ := by
  rw [population_inner_integral_mul]
  apply integral_nonneg_of_ae
  filter_upwards [hx,hy] with ω h1 h2
  exact mul_nonneg h1 h2

theorem populationResourceEnergy_ge_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r : Lp ℝ 2 μ) :
    1 ≤ populationResourceEnergy μ r := by
  unfold populationResourceEnergy
  calc
    1 = ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ := by simp
    _ ≤ _ := by
      apply lintegral_mono
      intro x
      change (1 : ℝ≥0∞) ≤ extendedResourceCost (r x)
      by_cases hx : 0 < r x
      · rw [extendedResourceCost,if_pos hx,← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (resourceCost_ge_one _ hx)
      · simp [extendedResourceCost,hx]

theorem populationResourceEnergy_real_ge_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r : Lp ℝ 2 μ)
    (hr : populationResourceEnergy μ r ≠ ⊤) :
    1 ≤ (populationResourceEnergy μ r).toReal := by
  simpa using ENNReal.toReal_mono hr (populationResourceEnergy_ge_one μ r)

theorem populationPayoff_real_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (e g h : Lp ℝ 2 μ) (m σ : ℝ) (r n : Lp ℝ 2 μ)
    (hr : populationResourceEnergy μ r ≠ ⊤) :
    populationPayoff μ e g h m σ r n =
      (((populationResourceEnergy μ r).toReal + ⟪n,r⟫_ℝ +
        (⟪e,r⟫_ℝ-m)*⟪e,n⟫_ℝ + σ*‖r‖*⟪g,n⟫_ℝ +
        σ*‖n‖*⟪h,r⟫_ℝ : ℝ) : EReal) := by
  unfold populationPayoff
  rw [← EReal.coe_ennreal_toReal hr,← EReal.coe_add]
  congr 1
  ring

/-- The nonnegative Gaussian tail (g-T)_+ is square-integrable. -/
theorem populationGaussianTail_memLp (T : ℝ) (hT : 0 ≤ T) :
    MemLp (fun z : ℝ × ℝ => max 0 (z.1-T)) 2 populationGaussianLaw := by
  apply populationGaussian_fst_memLp.of_le (by fun_prop : AEStronglyMeasurable
    (fun z : ℝ × ℝ => max 0 (z.1-T)) populationGaussianLaw)
  apply ae_of_all
  intro z
  rw [Real.norm_of_nonneg (le_max_left _ _),Real.norm_eq_abs]
  exact max_le (abs_nonneg _) (by linarith only [le_abs_self z.1,hT])

noncomputable def populationGaussianTail (T : ℝ) (hT : 0 ≤ T) :
    Lp ℝ 2 populationGaussianLaw :=
  (populationGaussianTail_memLp T hT).toLp (fun z => max 0 (z.1-T))

theorem populationGaussianTail_ae (T : ℝ) (hT : 0 ≤ T) :
    populationGaussianTail T hT =ᵐ[populationGaussianLaw] (fun z => max 0 (z.1-T)) :=
  MemLp.coeFn_toLp (populationGaussianTail_memLp T hT)

theorem populationGaussianTail_positive (T : ℝ) (hT : 0 ≤ T) :
    populationGaussianTail T hT ∈ populationPositiveCone populationGaussianLaw := by
  change ∀ᵐ z ∂populationGaussianLaw, 0 ≤ populationGaussianTail T hT z
  filter_upwards [populationGaussianTail_ae T hT] with z hz
  rw [hz]
  exact le_max_left _ _

theorem populationGaussianTail_norm_sq (T : ℝ) (hT : 0 ≤ T) :
    ‖populationGaussianTail T hT‖^2 =
      ∫ z : ℝ × ℝ, (max 0 (z.1-T))^2 ∂populationGaussianLaw := by
  rw [← real_inner_self_eq_norm_sq,population_inner_integral_mul]
  apply integral_congr_ae
  filter_upwards [populationGaussianTail_ae T hT] with z hz
  rw [hz,pow_two]

theorem populationGaussianTail_antitone (T U : ℝ) (hT : 0 ≤ T) (hU : 0 ≤ U) (h : T ≤ U) :
    ‖populationGaussianTail U hU‖ ≤ ‖populationGaussianTail T hT‖ := by
  have he := integral_mono (populationGaussianTail_memLp U hU).integrable_sq
    (populationGaussianTail_memLp T hT).integrable_sq (fun z => by
      apply pow_le_pow_left₀ (le_max_left _ _)
      exact max_le_max le_rfl (sub_le_sub_left h _))
  rw [← populationGaussianTail_norm_sq U hU,← populationGaussianTail_norm_sq T hT] at he
  nlinarith only [he,norm_nonneg (populationGaussianTail U hU),norm_nonneg (populationGaussianTail T hT)]

/-- Vanishing L2 tail from actual dominated convergence, not a
postulated Gaussian tail asymptotic. -/
theorem populationGaussianTail_nat_norm_sq_limit :
    Tendsto (fun N : ℕ => ‖populationGaussianTail (N : ℝ) (Nat.cast_nonneg N)‖^2)
      atTop (𝓝 0) := by
  simp_rw [populationGaussianTail_norm_sq]
  have h := tendsto_integral_of_dominated_convergence (μ := populationGaussianLaw)
    (F := fun N : ℕ => fun z : ℝ × ℝ => (max 0 (z.1-(N : ℝ)))^2)
    (f := fun _ : ℝ × ℝ => (0 : ℝ)) (fun z : ℝ × ℝ => z.1^2)
    (fun N => ((populationGaussianTail_memLp (N : ℝ) (Nat.cast_nonneg N)).integrable_sq).aestronglyMeasurable)
    populationGaussian_fst_memLp.integrable_sq
    (fun N => ae_of_all _ (fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
      have hb : max 0 (z.1-(N : ℝ)) ≤ |z.1| :=
        max_le (abs_nonneg _) (by linarith only [hN,le_abs_self z.1])
      calc
        _ ≤ |z.1|^2 := pow_le_pow_left₀ (le_max_left _ _) hb 2
        _ = _ := sq_abs _))
    (ae_of_all _ (fun z => by
      obtain ⟨N,hN⟩ := exists_nat_gt z.1
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [eventually_ge_atTop N] with k hk
      have hc : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hs : z.1-(k : ℝ) ≤ 0 := by linarith only [hN,hc]
      simp [max_eq_left hs]))
  simpa using h

theorem populationGaussianTail_small (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ U : ℝ, T ≤ U → ∀ hU : 0 ≤ U,
      ‖populationGaussianTail U hU‖ < ε := by
  have hsq : 0 < ε^2 := by positivity
  have he := populationGaussianTail_nat_norm_sq_limit.eventually (eventually_lt_nhds hsq)
  obtain ⟨N,hN⟩ := he.exists
  have hN' : ‖populationGaussianTail (N : ℝ) (Nat.cast_nonneg N)‖ < ε := by
    nlinarith only [hN,norm_nonneg (populationGaussianTail (N : ℝ) (Nat.cast_nonneg N)),hε]
  refine ⟨N,Nat.cast_nonneg _,fun U hU hu => ?_⟩
  exact (populationGaussianTail_antitone (N : ℝ) U (Nat.cast_nonneg N) hu hU).trans_lt hN'

/-- Cauchy-Schwarz tail decomposition underlying estimate (11). -/
theorem populationGaussian_tail_split (n : Lp ℝ 2 populationGaussianLaw)
    (hn : n ∈ populationPositiveCone populationGaussianLaw) (T : ℝ) (hT : 0 ≤ T) :
    ⟪populationGaussianG,n⟫_ℝ ≤
      T*⟪populationGaussianOne,n⟫_ℝ+‖populationGaussianTail T hT‖*‖n‖ := by
  let u := populationGaussianTail T hT
  have hsplit : ⟪populationGaussianG,n⟫_ℝ ≤ ⟪T • populationGaussianOne+u,n⟫_ℝ := by
    rw [population_inner_integral_mul,population_inner_integral_mul]
    apply integral_mono_ae (population_inner_mul_integrable _ _ _) (population_inner_mul_integrable _ _ _)
    filter_upwards [populationGaussianG_ae,populationGaussianOne_ae,populationGaussianTail_ae T hT,
      Lp.coeFn_add (T • populationGaussianOne) u,Lp.coeFn_smul T populationGaussianOne,hn]
      with z hg he hu hsum hsm hz
    rw [hg,hsum]
    change z.1*n z ≤ ((T • populationGaussianOne : Lp ℝ 2 populationGaussianLaw) z+u z)*n z
    rw [hsm]
    change z.1*n z ≤ (T*populationGaussianOne z+u z)*n z
    rw [he,mul_one]
    change u z = max 0 (z.1-T) at hu
    rw [hu]
    apply mul_le_mul_of_nonneg_right _ hz
    have hh := le_max_right (0 : ℝ) (z.1-T)
    linarith only [hh]
  rw [inner_add_left,real_inner_smul_left] at hsplit
  have hc := real_inner_le_norm u n
  linarith only [hsplit,hc]


/-- L2 norm of the positive part of a centered unit Gaussian.
The half second moment follows from reflection invariance. -/
theorem standardGaussian_positive_second_moment :
    (∫ x : ℝ, (max 0 x)^2 ∂gaussianReal 0 1) = 1/2 := by
  let γ := gaussianReal 0 1
  have hM : MemLp (fun x : ℝ => max 0 x) 2 γ := by
    apply (memLp_id_gaussianReal (μ := 0) (v := 1) 2).of_le (by fun_prop)
    apply ae_of_all
    intro x
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le (norm_nonneg _) (by simpa [Real.norm_eq_abs] using le_abs_self x)
  have hN : MemLp (fun x : ℝ => max 0 (-x)) 2 γ := by
    apply (memLp_id_gaussianReal (μ := 0) (v := 1) 2).of_le (by fun_prop)
    apply ae_of_all
    intro x
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le (norm_nonneg _) (by simpa [Real.norm_eq_abs] using neg_le_abs x)
  have he := integral_map_of_stronglyMeasurable (μ := γ)
    (φ := fun x : ℝ => -x) (by fun_prop : Measurable (fun x : ℝ => -x))
    (f := fun x : ℝ => (max 0 x)^2) (by fun_prop)
  have hmap : γ.map (fun x : ℝ => -x) = γ := by
    simpa [γ] using (gaussianReal_map_neg (μ := 0) (v := 1))
  rw [hmap] at he
  have hsum : (∫ x : ℝ, (max 0 x)^2 ∂γ)+(∫ x : ℝ, (max 0 (-x))^2 ∂γ)=1 := by
    rw [← integral_add hM.integrable_sq hN.integrable_sq]
    calc
      _ = ∫ x : ℝ, x^2 ∂γ := by
        apply integral_congr_ae
        apply ae_of_all
        intro x
        change (max 0 x)^2+(max 0 (-x))^2=x^2
        by_cases h : 0 ≤ x
        · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h)]
          ring
        · have h' := le_of_not_ge h
          rw [max_eq_left h',max_eq_right (neg_nonneg.mpr h')]
          ring
      _ = 1 := standardGaussian_second_moment
  linarith only [he,hsum]

theorem populationGaussian_positive_norm_sq :
    ‖populationGaussianTail 0 (by norm_num)‖^2 = 1/2 := by
  rw [populationGaussianTail_norm_sq]
  have hm := measurePreserving_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
  have he := integral_map_of_stronglyMeasurable (μ := populationGaussianLaw)
    (φ := Prod.fst) measurable_fst (f := fun x : ℝ => (max 0 x)^2) (by fun_prop)
  rw [show populationGaussianLaw.map Prod.fst = gaussianReal 0 1 from hm.map_eq] at he
  simpa only [sub_zero] using he.symm.trans standardGaussian_positive_second_moment

theorem populationGaussian_positive_correlation :
    ⟪populationGaussianG,populationGaussianTail 0 (by norm_num)⟫_ℝ = 1/2 := by
  rw [← populationGaussian_positive_norm_sq,← real_inner_self_eq_norm_sq,
    population_inner_integral_mul,population_inner_integral_mul]
  apply integral_congr_ae
  filter_upwards [populationGaussianG_ae,populationGaussianTail_ae 0 (by norm_num)] with z hg ht
  rw [hg,ht,sub_zero]
  by_cases h : 0 ≤ z.1
  · simp [max_eq_right h]
  · simp [max_eq_left (le_of_not_ge h)]

theorem populationPositiveCone_add {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x y : Lp ℝ 2 μ) (hx : x ∈ populationPositiveCone μ) (hy : y ∈ populationPositiveCone μ) :
    x+y ∈ populationPositiveCone μ := by
  change ∀ᵐ z ∂μ, 0 ≤ x z at hx
  change ∀ᵐ z ∂μ, 0 ≤ y z at hy
  change ∀ᵐ z ∂μ, 0 ≤ (x+y : Lp ℝ 2 μ) z
  filter_upwards [hx,hy,Lp.coeFn_add x y] with z h1 h2 hz
  rw [hz]
  exact add_nonneg h1 h2

theorem populationPositiveCone_smul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x : Lp ℝ 2 μ) (hx : x ∈ populationPositiveCone μ) (a : ℝ) (ha : 0 ≤ a) :
    a • x ∈ populationPositiveCone μ := by
  change ∀ᵐ z ∂μ, 0 ≤ x z at hx
  change ∀ᵐ z ∂μ, 0 ≤ (a • x : Lp ℝ 2 μ) z
  filter_upwards [hx,Lp.coeFn_smul a x] with z hz hs
  rw [hs]
  exact mul_nonneg ha hz

theorem populationGaussianOne_positive :
    populationGaussianOne ∈ populationPositiveCone populationGaussianLaw :=
  (populationGaussianOne_feasible 1 le_rfl).1

theorem populationGaussian_mean_nonneg (x : Lp ℝ 2 populationGaussianLaw)
    (hx : x ∈ populationPositiveCone populationGaussianLaw) :
    0 ≤ ⟪populationGaussianOne,x⟫_ℝ :=
  population_inner_nonneg _ _ _ populationGaussianOne_positive hx

theorem populationGaussian_mean_le_norm (x : Lp ℝ 2 populationGaussianLaw) :
    ⟪populationGaussianOne,x⟫_ℝ ≤ ‖x‖ := by
  simpa only [populationGaussianOne_norm,one_mul] using real_inner_le_norm populationGaussianOne x

theorem populationResourceEnergy_nonzero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r : Lp ℝ 2 μ)
    (hr : populationResourceEnergy μ r ≠ ⊤) : r ≠ 0 := by
  intro hz
  subst r
  have h := populationResourceEnergy_positive_ae μ 0 hr
  have hfalse : ∀ᵐ z ∂μ, False := by
    filter_upwards [h,Lp.coeFn_zero (E := ℝ) (p := (2 : ℝ≥0∞)) (μ := μ)] with z hz hz0
    rw [hz0] at hz
    exact (lt_irrefl 0) hz
  have hz : μ = 0 := by simpa using hfalse
  have hu : μ Set.univ = 1 := measure_univ
  rw [hz] at hu
  simp at hu

/-- The paper's actual test multiplier r/||r||+2g_+ is feasible,
and supplies the lower bound in (12). -/
theorem populationGaussian_resource_test (m σ KN : ℝ)
    (hm : 0 ≤ m) (hσ : 0 ≤ σ) (hKN : 3 ≤ KN)
    (r : Lp ℝ 2 populationGaussianLaw)
    (hr : r ∈ populationPositiveCone populationGaussianLaw)
    (hf : populationResourceEnergy populationGaussianLaw r ≠ ⊤) :
    ∃ n ∈ populationDomain populationGaussianLaw populationGaussianG KN,
      (((populationResourceEnergy populationGaussianLaw r).toReal +
        (1-3*σ)*‖r‖-3*m : ℝ) : EReal) ≤
      populationPayoff populationGaussianLaw populationGaussianOne populationGaussianG
        populationGaussianH m σ r n := by
  let u := populationGaussianTail 0 (by norm_num)
  let q := ‖r‖
  let n : Lp ℝ 2 populationGaussianLaw := q⁻¹ • r+ (2 : ℝ) • u
  have hq : 0 < q := norm_pos_iff.mpr (populationResourceEnergy_nonzero _ r hf)
  have h1 : ‖q⁻¹ • r‖=1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hq.le)]
    exact inv_mul_cancel₀ hq.ne'
  have hu : ‖u‖ < 1 := by
    have hs : ‖u‖^2=1/2 := populationGaussian_positive_norm_sq
    nlinarith only [hs,norm_nonneg u]
  have hn : ‖n‖ < 3 := by
    calc
      ‖n‖ ≤ ‖q⁻¹ • r‖+‖(2 : ℝ) • u‖ := norm_add_le _ _
      _ = 1+2*‖u‖ := by rw [h1,norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ < 3 := by linarith
  have hup : u ∈ populationPositiveCone populationGaussianLaw :=
    populationGaussianTail_positive 0 (by norm_num)
  have hnp : n ∈ populationPositiveCone populationGaussianLaw :=
    populationPositiveCone_add _ _ _
      (populationPositiveCone_smul _ r hr _ (inv_nonneg.mpr hq.le))
      (populationPositiveCone_smul _ u hup 2 (by norm_num))
  have hG : 0 ≤ ⟪populationGaussianG,n⟫_ℝ := by
    have h := real_inner_le_norm (-populationGaussianG) r
    rw [inner_neg_left,norm_neg,populationGaussianG_norm,one_mul] at h
    have hl : -q ≤ ⟪populationGaussianG,r⟫_ℝ := by linarith only [h]
    have h' := mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hq.le)
    have hmul : q⁻¹*q=1 := inv_mul_cancel₀ hq.ne'
    have hc : ⟪populationGaussianG,u⟫_ℝ=1/2 := populationGaussian_positive_correlation
    unfold n
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hc]
    nlinarith only [h',hmul]
  refine ⟨n,⟨hnp,hn.le.trans hKN,hG⟩,?_⟩
  have hnr : q ≤ ⟪n,r⟫_ℝ := by
    have h := population_inner_nonneg populationGaussianLaw u r hup hr
    have he : q⁻¹*‖r‖^2=q := by
      change q⁻¹*q^2=q
      field_simp [hq.ne']
    unfold n
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,he]
    linarith
  have hmeans := populationGaussian_mean_nonneg r hr
  have hmeann := populationGaussian_mean_nonneg n hnp
  have hmeanb := (populationGaussian_mean_le_norm n).trans hn.le
  have hH := real_inner_le_norm (-populationGaussianH) r
  rw [inner_neg_left,norm_neg,populationGaussianH_norm,one_mul] at hH
  have hH' : -q ≤ ⟪populationGaussianH,r⟫_ℝ := by linarith only [hH]
  have htail : -3*σ*q ≤ σ*‖n‖*⟪populationGaussianH,r⟫_ℝ := by
    have hA := mul_le_mul_of_nonneg_left hH' (mul_nonneg hσ (norm_nonneg n))
    have hB := mul_le_mul_of_nonneg_right hn.le (mul_nonneg hσ hq.le)
    nlinarith only [hA,hB]
  have hnoise := mul_nonneg (mul_nonneg hσ hq.le) hG
  have hmprod := mul_nonneg hmeans hmeann
  have hmb := mul_le_mul_of_nonneg_left hmeanb hm
  rw [populationPayoff_real_eq _ _ _ _ _ _ _ _ hf,EReal.coe_le_coe_iff]
  nlinarith only [hnr,htail,hnoise,hmprod,hmb]


/-- Positive reference correlation magnitude d0 in equation (11). -/
noncomputable def populationReferenceD (m : ℝ) (hm : 0 < m) : ℝ :=
  -⟪populationGaussianH,populationReference m hm⟫_ℝ

theorem populationReferenceD_pos (m : ℝ) (hm : 0 < m) :
    0 < populationReferenceD m hm := neg_pos.mpr (populationReference_H_neg m hm)

/-- The deterministic reference part is bounded by -m/2 times the
mean abundance. The pointwise reference and its mean are both
bounded by 3m/16. -/
theorem populationReference_linear_bound (m : ℝ) (hm : 0 < m)
    (n : Lp ℝ 2 populationGaussianLaw)
    (hn : n ∈ populationPositiveCone populationGaussianLaw) :
    ⟪n,populationReference m hm⟫_ℝ +
      (⟪populationGaussianOne,populationReference m hm⟫_ℝ-m)*
        ⟪populationGaussianOne,n⟫_ℝ ≤ -(m/2)*⟪populationGaussianOne,n⟫_ℝ := by
  have hmean := populationGaussian_mean_nonneg n hn
  have hr : ⟪n,populationReference m hm⟫_ℝ ≤ (3*m/16)*⟪populationGaussianOne,n⟫_ℝ := by
    rw [real_inner_comm (populationReference m hm) n,
      ← real_inner_smul_left,population_inner_integral_mul,population_inner_integral_mul]
    apply integral_mono_ae (population_inner_mul_integrable _ _ _) (population_inner_mul_integrable _ _ _)
    filter_upwards [populationReference_positive_bounded m hm,populationGaussianOne_ae,
      Lp.coeFn_smul (3*m/16) populationGaussianOne,hn] with z hr he hs hnz
    rw [hs]
    change populationReference m hm z * n z ≤ ((3*m/16)*populationGaussianOne z)*n z
    rw [he]
    simpa using mul_le_mul_of_nonneg_right hr.2 hnz
  have hb := mul_le_mul_of_nonneg_right (populationReference_mean_bound m hm) hmean
  have hpos := mul_nonneg hm.le hmean
  nlinarith only [hr,hb,hpos]

/-- The actual weak-disorder reference upper bound (11).
Using the explicit upper bound Q=3m/16 on the reference norm instead
of q0 makes the choice of tail threshold elementary and only
strengthens the sufficient small-disorder condition. -/
theorem populationReference_weakDisorder_upper (m : ℝ) (hm : 0 < m) :
    ∃ σ0 > 0, ∀ σ, 0 < σ → σ < σ0 →
      ∀ n : Lp ℝ 2 populationGaussianLaw,
      n ∈ populationPositiveCone populationGaussianLaw →
      populationPayoff populationGaussianLaw populationGaussianOne populationGaussianG
        populationGaussianH m σ (populationReference m hm) n ≤
      ((((populationResourceEnergy populationGaussianLaw (populationReference m hm)).toReal -
        (m/4)*⟪populationGaussianOne,n⟫_ℝ -
        σ*populationReferenceD m hm*‖n‖/2) : ℝ) : EReal) := by
  let Q : ℝ := 3*m/16
  let d := populationReferenceD m hm
  have hQ : 0 < Q := by unfold Q; positivity
  have hd : 0 < d := populationReferenceD_pos m hm
  obtain ⟨A,hA,htail⟩ := populationGaussianTail_small (d/(2*Q)) (by positivity)
  let σ0 := m/(4*Q*(A+1))
  have hσ0 : 0 < σ0 := by unfold σ0; positivity
  refine ⟨σ0,hσ0,?_⟩
  intro σ hσ hσlt n hn
  let T := m/(4*σ*Q)
  have hT : 0 < T := by unfold T; positivity
  have hTA : A ≤ T := by
    have h := (lt_div_iff₀ (by positivity : 0 < 4*Q*(A+1))).mp hσlt
    unfold T
    apply (le_div_iff₀ (by positivity : 0 < 4*σ*Q)).mpr
    have hp : 0 ≤ 4*σ*Q := by positivity
    nlinarith only [h,hp]
  have hTail := htail T hTA hT.le
  have htailQ : Q*‖populationGaussianTail T hT.le‖ ≤ d/2 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2*Q)).mp hTail
    nlinarith only [h]
  let r := populationReference m hm
  have hq : ‖r‖ ≤ Q := populationReference_norm_bound m hm
  have hMean := populationGaussian_mean_nonneg n hn
  have hsplit := populationGaussian_tail_split n hn T hT.le
  have hsplit' := mul_le_mul_of_nonneg_left hsplit (mul_nonneg hσ.le (norm_nonneg r))
  have he : 4*σ*Q*T=m := by
    unfold T
    field_simp
  have hFirst : σ*‖r‖*T*⟪populationGaussianOne,n⟫_ℝ ≤
      (m/4)*⟪populationGaussianOne,n⟫_ℝ := by
    have h := mul_le_mul_of_nonneg_right hq (show 0 ≤ σ*T*⟪populationGaussianOne,n⟫_ℝ by positivity)
    have he' := congrArg (fun x : ℝ => x*⟪populationGaussianOne,n⟫_ℝ) he
    nlinarith only [h,he']
  have hSecond : σ*‖r‖*‖populationGaussianTail T hT.le‖*‖n‖ ≤ σ*d*‖n‖/2 := by
    have h := mul_le_mul_of_nonneg_right hq (norm_nonneg (populationGaussianTail T hT.le))
    have h' := mul_le_mul_of_nonneg_right (h.trans htailQ) (mul_nonneg hσ.le (norm_nonneg n))
    nlinarith only [h']
  have hnoise : σ*‖r‖*⟪populationGaussianG,n⟫_ℝ ≤
      (m/4)*⟪populationGaussianOne,n⟫_ℝ+σ*d*‖n‖/2 := by
    nlinarith only [hsplit',hFirst,hSecond]
  have hlin := populationReference_linear_bound m hm n hn
  have hcorr : ⟪populationGaussianH,r⟫_ℝ = -d := by
    unfold d populationReferenceD r
    ring
  rw [populationPayoff_real_eq _ _ _ _ _ _ _ _ (populationReference_energy_finite m hm),
    EReal.coe_le_coe_iff]
  change (populationResourceEnergy populationGaussianLaw r).toReal + ⟪n,r⟫_ℝ +
      (⟪populationGaussianOne,r⟫_ℝ-m)*⟪populationGaussianOne,n⟫_ℝ +
      σ*‖r‖*⟪populationGaussianG,n⟫_ℝ + σ*‖n‖*⟪populationGaussianH,r⟫_ℝ ≤
    (populationResourceEnergy populationGaussianLaw r).toReal -
      (m/4)*⟪populationGaussianOne,n⟫_ℝ-σ*d*‖n‖/2
  rw [hcorr]
  nlinarith only [hlin,hnoise]

/-- The real value of the population payoff, used only when resource
energy is finite. -/
noncomputable def populationRealPayoff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (e g h : Lp ℝ 2 μ) (m σ : ℝ)
    (r n : Lp ℝ 2 μ) : ℝ :=
  (populationResourceEnergy μ r).toReal + ⟪n,r⟫_ℝ +
  (⟪e,r⟫_ℝ-m)*⟪e,n⟫_ℝ + σ*‖r‖*⟪g,n⟫_ℝ + σ*‖n‖*⟪h,r⟫_ℝ

theorem populationPayoff_coe_real {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (e g h : Lp ℝ 2 μ) (m σ : ℝ)
    (r n : Lp ℝ 2 μ) (hr : populationResourceEnergy μ r ≠ ⊤) :
    populationPayoff μ e g h m σ r n = (populationRealPayoff μ e g h m σ r n : EReal) :=
  populationPayoff_real_eq μ e g h m σ r n hr

/-- Strict norm interiority of the actual Gaussian population saddle.
KR is fixed before sigma is chosen; KN may depend on sigma, as in
the proof. The sign-boundary and nonzero-multiplier arguments are
not part of this theorem. -/
theorem gaussianPopulation_exists_normInterior_saddle_ge_one (m : ℝ) (hm : 0 < m) :
    ∃ KR ≥ 1, ∃ σ0 > 0, ∀ σ, 0 < σ → σ < σ0 →
      ∃ KN > 0, ∃ r ∈ populationDomain populationGaussianLaw (-populationGaussianH) KR,
      ∃ n ∈ populationDomain populationGaussianLaw populationGaussianG KN,
      populationResourceEnergy populationGaussianLaw r ≠ ⊤ ∧
      ‖r‖ < KR ∧ ‖n‖ < KN ∧
      (∀ n' ∈ populationDomain populationGaussianLaw populationGaussianG KN,
        populationPayoff populationGaussianLaw populationGaussianOne populationGaussianG
          populationGaussianH m σ r n' ≤
        populationPayoff populationGaussianLaw populationGaussianOne populationGaussianG
          populationGaussianH m σ r n) ∧
      (∀ r' ∈ populationDomain populationGaussianLaw (-populationGaussianH) KR,
        populationPayoff populationGaussianLaw populationGaussianOne populationGaussianG
          populationGaussianH m σ r n ≤
        populationPayoff populationGaussianLaw populationGaussianOne populationGaussianG
          populationGaussianH m σ r' n) := by
  let rref := populationReference m hm
  let Fref := (populationResourceEnergy populationGaussianLaw rref).toReal
  let d := populationReferenceD m hm
  let KR := max 1 (2*(Fref-1+3*m))+1
  have hKR1 : 1 ≤ KR := by
    unfold KR
    linarith only [le_max_left (1 : ℝ) (2*(Fref-1+3*m))]
  have hKR : 2*(Fref-1+3*m) < KR := by
    unfold KR
    linarith only [le_max_right (1 : ℝ) (2*(Fref-1+3*m))]
  have hFref := populationResourceEnergy_real_ge_one _ rref (populationReference_energy_finite m hm)
  have hRef : rref ∈ populationDomain populationGaussianLaw (-populationGaussianH) KR :=
    populationReference_feasible m hm KR (by linarith only [hKR,hFref,hm])
  obtain ⟨s,hs,hupper⟩ := populationReference_weakDisorder_upper m hm
  refine ⟨KR,hKR1,min s (1/6),lt_min hs (by norm_num),?_⟩
  intro σ hσ hσlt
  have hs' : σ < s := hσlt.trans_le (min_le_left _ _)
  have hsmall : σ < 1/6 := hσlt.trans_le (min_le_right _ _)
  let KN := max 3 (2*(Fref-1)/(σ*d))+1
  have hKN3 : 3 ≤ KN := by
    unfold KN
    linarith only [le_max_left (3 : ℝ) (2*(Fref-1)/(σ*d))]
  have hKN : 2*(Fref-1)/(σ*d) < KN := by
    unfold KN
    linarith only [le_max_right (3 : ℝ) (2*(Fref-1)/(σ*d))]
  obtain ⟨r,hr,n,hn,hf,hmax,hmin⟩ :=
    gaussianPopulation_exists_saddle m σ KR KN hσ.le hKR1 (by linarith)
  let V := populationRealPayoff populationGaussianLaw populationGaussianOne populationGaussianG
    populationGaussianH m σ r n
  let FR := (populationResourceEnergy populationGaussianLaw r).toReal
  have hF := populationResourceEnergy_real_ge_one _ r hf
  have hFR : FR ≤ V := by
    have h := hmax 0 (populationDomain_zero _ _ KN (by linarith))
    rw [populationPayoff_coe_real _ _ _ _ _ _ _ _ hf,
      populationPayoff_coe_real _ _ _ _ _ _ _ _ hf,EReal.coe_le_coe_iff] at h
    change _ ≤ V at h
    simpa [populationRealPayoff,FR] using h
  have hVupper : V ≤ Fref-σ*d*‖n‖/2 := by
    have h := (hmin rref hRef).trans (hupper σ hσ hs' n hn.1)
    rw [populationPayoff_coe_real _ _ _ _ _ _ _ _ hf,EReal.coe_le_coe_iff] at h
    change V ≤ Fref-(m/4)*⟪populationGaussianOne,n⟫_ℝ-σ*d*‖n‖/2 at h
    have hnon := mul_nonneg (show 0 ≤ m/4 by positivity) (populationGaussian_mean_nonneg n hn.1)
    linarith only [h,hnon]
  obtain ⟨nt,hnt,ht⟩ := populationGaussian_resource_test m σ KN hm.le hσ.le hKN3 r hr.1 hf
  have hVlower : FR+(1-3*σ)*‖r‖-3*m ≤ V := by
    have h := ht.trans (hmax nt hnt)
    rw [populationPayoff_coe_real _ _ _ _ _ _ _ _ hf,EReal.coe_le_coe_iff] at h
    exact h
  have hnorm := population_saddle_norm_bounds V Fref FR ‖r‖ ‖n‖ σ d m KR KN
    hσ hsmall (populationReferenceD_pos m hm) (norm_nonneg r) (norm_nonneg n)
    hF hFR hVupper hVlower hKR hKN
  exact ⟨KN,by linarith,r,hr,n,hn,hf,hnorm.1,hnorm.2,hmax,hmin⟩


theorem gaussianPopulation_exists_normInterior_saddle (m : ℝ) (hm : 0 < m) :
    ∃ KR > 0, ∃ σ0 > 0, ∀ σ, 0 < σ → σ < σ0 →
      ∃ KN > 0, ∃ r ∈ populationDomain populationGaussianLaw (-populationGaussianH) KR,
      ∃ n ∈ populationDomain populationGaussianLaw populationGaussianG KN,
      populationResourceEnergy populationGaussianLaw r ≠ ⊤ ∧
      ‖r‖ < KR ∧ ‖n‖ < KN ∧
      (∀ n' ∈ populationDomain populationGaussianLaw populationGaussianG KN,
        populationPayoff populationGaussianLaw populationGaussianOne populationGaussianG
          populationGaussianH m σ r n' ≤
        populationPayoff populationGaussianLaw populationGaussianOne populationGaussianG
          populationGaussianH m σ r n) ∧
      (∀ r' ∈ populationDomain populationGaussianLaw (-populationGaussianH) KR,
        populationPayoff populationGaussianLaw populationGaussianOne populationGaussianG
          populationGaussianH m σ r n ≤
        populationPayoff populationGaussianLaw populationGaussianOne populationGaussianG
          populationGaussianH m σ r' n) := by
  obtain ⟨KR,hKR,σ0,hσ0,h⟩ := gaussianPopulation_exists_normInterior_saddle_ge_one m hm
  exact ⟨KR,by linarith,σ0,hσ0,h⟩


theorem extendedResourceCost_ge_one (x : ℝ) : 1 ≤ extendedResourceCost x := by
  by_cases hx : 0 < x
  · rw [extendedResourceCost,if_pos hx,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (resourceCost_ge_one x hx)
  · simp [extendedResourceCost,hx]

theorem extendedResourceCost_eq_one_iff (x : ℝ) :
    extendedResourceCost x=1 ↔ x=1 := by
  constructor
  · intro h
    by_cases hx : 0 < x
    · by_contra hn
      have hstrict : 1 < resourceCost x := by
        unfold resourceCost
        linarith only [Real.log_lt_sub_one_of_pos hx hn]
      have ht : (1 : ℝ≥0∞) < ENNReal.ofReal (resourceCost x) := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < resourceCost x)).mpr hstrict
      rw [extendedResourceCost,if_pos hx] at h
      rw [h] at ht
      exact (lt_irrefl 1) ht
    · simp [extendedResourceCost,hx] at h
  · rintro rfl
    norm_num [extendedResourceCost,resourceCost]

/-- The unique energy minimizer on a probability space has resources
equal to one almost everywhere. -/
theorem populationResourceEnergy_eq_one_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r : Lp ℝ 2 μ)
    (h : populationResourceEnergy μ r = 1) :
    ∀ᵐ ω ∂μ, r ω=1 := by
  have hm : AEMeasurable (fun ω => extendedResourceCost (r ω)) μ :=
    extendedResourceCost_measurable.comp_aemeasurable (Lp.aestronglyMeasurable r).aemeasurable
  have hnon : (fun _ : Ω => (1 : ℝ≥0∞)) ≤ᵐ[μ] (fun ω => extendedResourceCost (r ω)) :=
    ae_of_all _ (fun ω => extendedResourceCost_ge_one (r ω))
  have hzero : (∫⁻ ω, extendedResourceCost (r ω)-1 ∂μ)=0 := by
    have hs := lintegral_sub' (μ := μ) (f := fun ω => extendedResourceCost (r ω))
      (g := fun _ : Ω => (1 : ℝ≥0∞)) aemeasurable_const (by simp) hnon
    change (∫⁻ ω, extendedResourceCost (r ω)-1 ∂μ) =
      populationResourceEnergy μ r - (∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ) at hs
    simpa [h] using hs
  have hEq := (lintegral_eq_zero_iff' (hm.sub aemeasurable_const)).mp hzero
  filter_upwards [hEq] with ω hω
  have hle : extendedResourceCost (r ω) ≤ 1 := tsub_eq_zero_iff_le.mp hω
  exact (extendedResourceCost_eq_one_iff _).mp
    (le_antisymm hle (extendedResourceCost_ge_one _))

theorem populationGaussian_energy_one_unique (r : Lp ℝ 2 populationGaussianLaw)
    (h : populationResourceEnergy populationGaussianLaw r = 1) :
    r=populationGaussianOne := by
  apply Lp.ext
  filter_upwards [populationResourceEnergy_eq_one_ae _ r h,populationGaussianOne_ae] with z hz ho
  exact hz.trans ho.symm

/-- The Gaussian tail direction is nonzero at every finite threshold,
using equivalence of the Gaussian and Lebesgue null sets. -/
theorem populationGaussianTail_nonzero (T : ℝ) (hT : 0 ≤ T) :
    populationGaussianTail T hT ≠ 0 := by
  intro hz
  have hzero := Lp.eq_zero_iff_ae_eq_zero.mp hz
  have hae : ∀ᵐ z ∂populationGaussianLaw, z.1 ≤ T := by
    filter_upwards [hzero,populationGaussianTail_ae T hT] with z h0 h1
    have hm : max 0 (z.1-T)=0 := h1.symm.trans h0
    have hl := le_max_right (0 : ℝ) (z.1-T)
    linarith only [hm,hl]
  have hp : populationGaussianLaw {z : ℝ × ℝ | T < z.1}=0 := by
    simpa only [ae_iff,not_le] using hae
  have hm := measurePreserving_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
  have hγ : gaussianReal 0 1 (Set.Ioi T)=0 := by
    rw [← hm.map_eq,Measure.map_apply measurable_fst measurableSet_Ioi]
    exact hp
  have hv := (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : NNReal) ≠ 0)) hγ
  rw [Real.volume_Ioi] at hv
  exact ENNReal.top_ne_zero hv

/-- The positive-part tail obeys the exact identity
<G,w> - T<1,w> = ||w||². -/
theorem populationGaussianTail_correlation (T : ℝ) (hT : 0 ≤ T) :
    ⟪populationGaussianG,populationGaussianTail T hT⟫_ℝ -
      T*⟪populationGaussianOne,populationGaussianTail T hT⟫_ℝ =
      ‖populationGaussianTail T hT‖^2 := by
  let w := populationGaussianTail T hT
  rw [← real_inner_smul_left,← inner_sub_left,← real_inner_self_eq_norm_sq]
  rw [population_inner_integral_mul,population_inner_integral_mul]
  apply integral_congr_ae
  filter_upwards [populationGaussianG_ae,populationGaussianOne_ae,populationGaussianTail_ae T hT,
    Lp.coeFn_sub populationGaussianG (T • populationGaussianOne),Lp.coeFn_smul T populationGaussianOne]
    with z hg he hw hsub hsm
  rw [hsub]
  change (populationGaussianG z-(T • populationGaussianOne : Lp ℝ 2 populationGaussianLaw) z)*w z =
    w z*w z
  rw [hsm]
  change (populationGaussianG z-T*populationGaussianOne z)*w z=w z*w z
  rw [hg,he,mul_one]
  change w z=max 0 (z.1-T) at hw
  rw [hw]
  by_cases h : 0 ≤ z.1-T
  · simp [max_eq_right h]
  · simp [max_eq_left (le_of_not_ge h)]

/-- A finite-valued Gaussian saddle cannot have zero abundance when
0 < m < 2 and a nonzero constant multiplier is feasible. -/
theorem gaussianPopulation_saddle_consumer_nonzero (m σ KR KN : ℝ)
    (hm : m < 2) (hKR : 1 ≤ KR) (hKN : 0 < KN)
    (r n : Lp ℝ 2 populationGaussianLaw)
    (hf : populationResourceEnergy populationGaussianLaw r ≠ ⊤)
    (hmax : ∀ n' ∈ populationDomain populationGaussianLaw populationGaussianG KN,
      populationPayoff populationGaussianLaw populationGaussianOne populationGaussianG populationGaussianH m σ r n' ≤
      populationPayoff populationGaussianLaw populationGaussianOne populationGaussianG populationGaussianH m σ r n)
    (hmin : ∀ r' ∈ populationDomain populationGaussianLaw (-populationGaussianH) KR,
      populationPayoff populationGaussianLaw populationGaussianOne populationGaussianG populationGaussianH m σ r n ≤
      populationPayoff populationGaussianLaw populationGaussianOne populationGaussianG populationGaussianH m σ r' n) :
    n ≠ 0 := by
  intro hz
  subst n
  have h := hmin populationGaussianOne (populationGaussianOne_feasible KR hKR)
  have h1 : populationResourceEnergy populationGaussianLaw r ≤ 1 := by
    apply EReal.coe_ennreal_le_coe_ennreal_iff.mp
    simpa [populationPayoff,populationGaussianOne_energy] using h
  have he : populationResourceEnergy populationGaussianLaw r = 1 :=
    le_antisymm h1 (populationResourceEnergy_ge_one _ r)
  have hr := populationGaussian_energy_one_unique r he
  subst r
  let t := KN/2
  have ht : 0 < t := by unfold t; positivity
  let n' := t • populationGaussianOne
  have hn' : n' ∈ populationDomain populationGaussianLaw populationGaussianG KN := by
    refine ⟨populationPositiveCone_smul _ _ populationGaussianOne_positive _ ht.le,?_,?_⟩
    · unfold n' t
      rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ KN/2),populationGaussianOne_norm,mul_one]
      linarith
    · unfold n'
      rw [real_inner_smul_right,populationGaussianG_centered,mul_zero]
  have h := hmax n' hn'
  have hi : ⟪populationGaussianOne,populationGaussianOne⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq,populationGaussianOne_norm]
    norm_num
  rw [populationPayoff_coe_real _ _ _ _ _ _ _ _ (by rw [populationGaussianOne_energy]; simp),
    populationPayoff_coe_real _ _ _ _ _ _ _ _ (by rw [populationGaussianOne_energy]; simp),
    EReal.coe_le_coe_iff] at h
  unfold populationRealPayoff n' at h
  simp only [populationGaussianOne_energy,ENNReal.toReal_one,hi,real_inner_smul_left,
    real_inner_smul_right,populationGaussianG_centered,populationGaussianH_centered,
    inner_zero_left,inner_zero_right,norm_zero,mul_zero,zero_mul,add_zero] at h
  have hp := mul_pos (sub_pos.mpr hm) ht
  nlinarith only [h,hp]

/-- Strict negativity of the resource Gaussian correlation once the
consumer norm bound is inactive. A positive tail direction increases
the linear consumer payoff if the H constraint were active. -/
theorem gaussianPopulation_saddle_H_strict (m σ KN : ℝ)
    (hm : 0 < m) (hσ : 0 < σ)
    (r n : Lp ℝ 2 populationGaussianLaw)
    (hr : r ∈ populationPositiveCone populationGaussianLaw)
    (hf : populationResourceEnergy populationGaussianLaw r ≠ ⊤)
    (hH : ⟪populationGaussianH,r⟫_ℝ ≤ 0)
    (hn : n ∈ populationDomain populationGaussianLaw populationGaussianG KN)
    (hnB : ‖n‖ < KN)
    (hmax : ∀ n' ∈ populationDomain populationGaussianLaw populationGaussianG KN,
      populationPayoff populationGaussianLaw populationGaussianOne populationGaussianG populationGaussianH m σ r n' ≤
      populationPayoff populationGaussianLaw populationGaussianOne populationGaussianG populationGaussianH m σ r n) :
    ⟪populationGaussianH,r⟫_ℝ < 0 := by
  by_contra! hnot
  have h0 := le_antisymm hH hnot
  let q := ‖r‖
  have hq : 0 < q := norm_pos_iff.mpr (populationResourceEnergy_nonzero _ r hf)
  let T := m/(σ*q)
  have hT : 0 < T := by unfold T; positivity
  let w := populationGaussianTail T hT.le
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr (populationGaussianTail_nonzero T hT.le)
  have hwp : w ∈ populationPositiveCone populationGaussianLaw := populationGaussianTail_positive T hT.le
  have hwmean := populationGaussian_mean_nonneg w hwp
  have hcorr : ⟪populationGaussianG,w⟫_ℝ-T*⟪populationGaussianOne,w⟫_ℝ=‖w‖^2 :=
    populationGaussianTail_correlation T hT.le
  have hwG : 0 ≤ ⟪populationGaussianG,w⟫_ℝ := by
    have hp := mul_nonneg hT.le hwmean
    nlinarith only [hcorr,hp,sq_nonneg ‖w‖]
  let δ := (KN-‖n‖)/(2*‖w‖)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδw : δ*(2*‖w‖)=KN-‖n‖ := by
    unfold δ
    exact div_mul_cancel₀ _ (by positivity : 2*‖w‖ ≠ 0)
  let n' := n+δ • w
  have hn' : n' ∈ populationDomain populationGaussianLaw populationGaussianG KN := by
    refine ⟨populationPositiveCone_add _ _ _ hn.1 (populationPositiveCone_smul _ _ hwp _ hδ.le),?_,?_⟩
    · calc
        ‖n'‖ ≤ ‖n‖+‖δ • w‖ := norm_add_le _ _
        _ = ‖n‖+δ*‖w‖ := by rw [norm_smul,Real.norm_of_nonneg hδ.le]
        _ ≤ KN := by nlinarith only [hδw,hnB]
    · unfold n'
      rw [inner_add_right,real_inner_smul_right]
      exact add_nonneg hn.2.2 (mul_nonneg hδ.le hwG)
  have hmax' := hmax n' hn'
  rw [populationPayoff_coe_real _ _ _ _ _ _ _ _ hf,
    populationPayoff_coe_real _ _ _ _ _ _ _ _ hf,EReal.coe_le_coe_iff] at hmax'
  have hwr := population_inner_nonneg populationGaussianLaw w r hwp hr
  have hrmean := populationGaussian_mean_nonneg r hr
  have hTmul : σ*q*T=m := by unfold T; field_simp
  have hnoise : σ*q*⟪populationGaussianG,w⟫_ℝ =
      m*⟪populationGaussianOne,w⟫_ℝ+σ*q*‖w‖^2 := by
    have h1 := congrArg (fun x : ℝ => σ*q*x) hcorr
    have h2 := congrArg (fun x : ℝ => x*⟪populationGaussianOne,w⟫_ℝ) hTmul
    nlinarith only [h1,h2]
  have hgain : 0 < ⟪w,r⟫_ℝ +
      (⟪populationGaussianOne,r⟫_ℝ-m)*⟪populationGaussianOne,w⟫_ℝ +
      σ*q*⟪populationGaussianG,w⟫_ℝ := by
    rw [hnoise]
    have hmprod := mul_nonneg hrmean hwmean
    have hstrict : 0 < σ*q*‖w‖^2 := by positivity
    linarith only [hwr,hmprod,hstrict]
  unfold populationRealPayoff n' at hmax'
  simp only [h0,mul_zero,add_zero,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right] at hmax'
  have hc := mul_pos hδ hgain
  nlinarith only [hmax',hc]


/-- Finite extended energy is the integral of the actual real cost,
and in particular the real cost is integrable. -/
theorem populationResourceEnergy_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (r : Lp ℝ 2 μ) (hr : populationResourceEnergy μ r ≠ ⊤) :
    Integrable (fun z => resourceCost (r z)) μ ∧
      (populationResourceEnergy μ r).toReal = ∫ z, resourceCost (r z) ∂μ := by
  have hp := populationResourceEnergy_positive_ae μ r hr
  have hm : AEMeasurable (fun z => resourceCost (r z)) μ := by
    unfold resourceCost
    exact (Lp.aestronglyMeasurable r).aemeasurable.sub
      (Real.measurable_log.comp_aemeasurable (Lp.aestronglyMeasurable r).aemeasurable)
  have hn : 0 ≤ᵐ[μ] (fun z => resourceCost (r z)) := by
    filter_upwards [hp] with z hz
    exact (by norm_num : (0 : ℝ) ≤ 1).trans (resourceCost_ge_one _ hz)
  have he : (∫⁻ z, ENNReal.ofReal (resourceCost (r z)) ∂μ) = populationResourceEnergy μ r := by
    unfold populationResourceEnergy
    apply lintegral_congr_ae
    filter_upwards [hp] with z hz
    simp [extendedResourceCost,hz]
  have hi : Integrable (fun z => resourceCost (r z)) μ :=
    ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr (by rw [he]; exact hr.lt_top)⟩
  refine ⟨hi,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hi.1,he]

/-- A bounded relative perturbation keeps the multiplicative factor
strictly positive for |t| < 1/2. -/
theorem relative_log_factor_bounds (t b : ℝ) (ht : |t| < 1/2) (hb : |b| ≤ 1) :
    1/2 < 1+t*b ∧ 1+t*b < 3/2 := by
  have ha : |t*b| < 1/2 := by
    rw [abs_mul]
    calc
      |t| * |b| ≤ |t| * 1 := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ < 1/2 := by simpa using ht
  have hh := abs_lt.mp ha
  constructor <;> linarith only [hh.1,hh.2]

theorem relative_log_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (b : Ω → ℝ)
    (hbmeas : AEStronglyMeasurable b μ) (hb : ∀ᵐ z ∂μ, |b z| ≤ 1)
    (t : ℝ) (ht : |t| < 1/2) :
    Integrable (fun z => Real.log (1+t*b z)) μ := by
  let B : ℝ := 1+|Real.log (1/2)|+|Real.log (3/2)|
  apply (integrable_const B).mono'
    (Real.measurable_log.comp_aemeasurable
      (aemeasurable_const.add (aemeasurable_const.mul hbmeas.aemeasurable))).aestronglyMeasurable
  filter_upwards [hb] with z hz
  have h := relative_log_factor_bounds t (b z) ht hz
  have hlow := Real.log_le_log (by norm_num : (0 : ℝ) < 1/2) h.1.le
  have hhigh := Real.log_le_log (by linarith only [h.1] : 0 < 1+t*b z) h.2.le
  change ‖Real.log (1+t*b z)‖ ≤ B
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  unfold B
  constructor
  · linarith only [hlow,neg_le_abs (Real.log (1/2)),abs_nonneg (Real.log (3/2))]
  · linarith only [hhigh,le_abs_self (Real.log (3/2)),abs_nonneg (Real.log (1/2))]

/-- Differentiation under the expectation for the logarithmic
multiplicative perturbation. The uniform derivative bound on
(-1/2,1/2) is 2. -/
theorem relative_log_integral_derivative {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (b : Ω → ℝ)
    (hbmeas : AEStronglyMeasurable b μ) (hb : ∀ᵐ z ∂μ, |b z| ≤ 1) :
    HasDerivAt (fun t : ℝ => ∫ z, Real.log (1+t*b z) ∂μ) (∫ z,b z ∂μ) 0 := by
  let F : ℝ → Ω → ℝ := fun t z => Real.log (1+t*b z)
  let F' : ℝ → Ω → ℝ := fun t z => b z/(1+t*b z)
  let s := Set.Ioo (-(1/2 : ℝ)) (1/2)
  have hs : s ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hFm (t : ℝ) : AEStronglyMeasurable (F t) μ := by
    unfold F
    exact (Real.measurable_log.comp_aemeasurable
      (aemeasurable_const.add (aemeasurable_const.mul hbmeas.aemeasurable))).aestronglyMeasurable
  have hF0 : Integrable (F 0) μ := by simp [F]
  have hF'0 : AEStronglyMeasurable (F' 0) μ := by simpa [F'] using hbmeas
  have hBound : ∀ᵐ z ∂μ, ∀ t ∈ s, ‖F' t z‖ ≤ (2 : ℝ) := by
    filter_upwards [hb] with z hz
    intro t ht
    have h := relative_log_factor_bounds t (b z) (abs_lt.mpr (show -(1/2 : ℝ) < t ∧ t < 1/2 from ht)) hz
    have hp : 0 < 1+t*b z := by linarith only [h.1]
    unfold F'
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hp]
    apply (div_le_iff₀ hp).mpr
    linarith only [h.1,hz]
  have hDiff : ∀ᵐ z ∂μ, ∀ t ∈ s, HasDerivAt (fun u => F u z) (F' t z) t := by
    filter_upwards [hb] with z hz
    intro t ht
    have h := relative_log_factor_bounds t (b z) (abs_lt.mpr (show -(1/2 : ℝ) < t ∧ t < 1/2 from ht)) hz
    have hp : 0 < 1+t*b z := by linarith only [h.1]
    have hl : HasDerivAt (fun u : ℝ => 1+u*b z) (b z) t :=
      by simpa using ((hasDerivAt_id' t).mul_const (b z)).const_add 1
    have hd : HasDerivAt Real.log ((1+t*b z)⁻¹) ((fun u : ℝ => 1+u*b z) t) :=
      Real.hasDerivAt_log hp.ne'
    change HasDerivAt (fun u : ℝ => Real.log (1+u*b z)) (b z/(1+t*b z)) t
    simpa only [Function.comp_def,smul_eq_mul,div_eq_mul_inv,mul_comm] using hd.scomp t hl
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := s) (F := F) (F' := F') (bound := fun _ : Ω => (2 : ℝ))
    hs (Eventually.of_forall hFm) hF0 hF'0 hBound (integrable_const _) hDiff).2
  simpa [F,F'] using h

/-- A bounded relative direction r*b lies in L2 without assuming
that r is bounded away from zero. -/
theorem relativeDirection_memLp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (r : Lp ℝ 2 μ) (b : Ω → ℝ)
    (hbmeas : AEStronglyMeasurable b μ) (hb : ∀ᵐ z ∂μ, |b z| ≤ 1) :
    MemLp (fun z => r z*b z) 2 μ := by
  apply (Lp.memLp r).of_le ((Lp.aestronglyMeasurable r).mul hbmeas)
  filter_upwards [hb] with z hz
  change ‖r z*b z‖ ≤ ‖r z‖
  rw [norm_mul,Real.norm_eq_abs (b z)]
  simpa using mul_le_mul_of_nonneg_left hz (norm_nonneg (r z))

noncomputable def relativeDirection {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (r : Lp ℝ 2 μ) (b : Ω → ℝ)
    (hbmeas : AEStronglyMeasurable b μ) (hb : ∀ᵐ z ∂μ, |b z| ≤ 1) :
    Lp ℝ 2 μ := (relativeDirection_memLp μ r b hbmeas hb).toLp (fun z => r z*b z)

theorem relativeDirection_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (r : Lp ℝ 2 μ) (b : Ω → ℝ)
    (hbmeas : AEStronglyMeasurable b μ) (hb : ∀ᵐ z ∂μ, |b z| ≤ 1) :
    relativeDirection μ r b hbmeas hb =ᵐ[μ] (fun z => r z*b z) :=
  MemLp.coeFn_toLp (relativeDirection_memLp μ r b hbmeas hb)

theorem relativeDirection_perturb_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (r : Lp ℝ 2 μ) (b : Ω → ℝ)
    (hbmeas : AEStronglyMeasurable b μ) (hb : ∀ᵐ z ∂μ, |b z| ≤ 1) (t : ℝ) :
    (r+t • relativeDirection μ r b hbmeas hb : Lp ℝ 2 μ) =ᵐ[μ]
      (fun z => r z*(1+t*b z)) := by
  let d := relativeDirection μ r b hbmeas hb
  filter_upwards [relativeDirection_ae μ r b hbmeas hb,Lp.coeFn_add r (t • d),Lp.coeFn_smul t d]
    with z hd ha hs
  change (r+t • d : Lp ℝ 2 μ) z=r z*(1+t*b z)
  rw [ha]
  change r z+(t • d : Lp ℝ 2 μ) z=r z*(1+t*b z)
  rw [hs]
  change r z+t*d z=r z*(1+t*b z)
  change d z=r z*b z at hd
  rw [hd]
  ring


/-- Exact energy change along a relative resource direction.
All logarithms are integrated only after proving positivity and
integrability of the perturbed real cost. -/
theorem populationRelativeEnergy_formula {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (r : Lp ℝ 2 μ)
    (hr : populationResourceEnergy μ r ≠ ⊤)
    (b : Ω → ℝ) (hbmeas : AEStronglyMeasurable b μ)
    (hb : ∀ᵐ z ∂μ, |b z| ≤ 1) (t : ℝ) (ht : |t| < 1/2) :
    populationResourceEnergy μ (r+t • relativeDirection μ r b hbmeas hb) ≠ ⊤ ∧
    (populationResourceEnergy μ (r+t • relativeDirection μ r b hbmeas hb)).toReal =
      (populationResourceEnergy μ r).toReal+t*(∫ z,r z*b z ∂μ) -
        ∫ z,Real.log (1+t*b z) ∂μ := by
  let d := relativeDirection μ r b hbmeas hb
  let r' := r+t • d
  have hp := populationResourceEnergy_positive_ae μ r hr
  have hpert := relativeDirection_perturb_ae μ r b hbmeas hb t
  have hp' : ∀ᵐ z ∂μ, 0 < r' z := by
    filter_upwards [hp,hb,hpert] with z hz hB hR
    change r' z=r z*(1+t*b z) at hR
    rw [hR]
    have hh := relative_log_factor_bounds t (b z) ht hB
    exact mul_pos hz (by linarith only [hh.1])
  have hcost : (fun z => resourceCost (r' z)) =ᵐ[μ]
      (fun z => resourceCost (r z)+t*(r z*b z)-Real.log (1+t*b z)) := by
    filter_upwards [hp,hb,hpert] with z hz hB hR
    change r' z=r z*(1+t*b z) at hR
    change resourceCost (r' z)=resourceCost (r z)+t*(r z*b z)-Real.log (1+t*b z)
    rw [hR]
    unfold resourceCost
    have hh := relative_log_factor_bounds t (b z) ht hB
    rw [Real.log_mul hz.ne' (by linarith only [hh.1] : 1+t*b z ≠ 0)]
    ring
  obtain ⟨hi,hI⟩ := populationResourceEnergy_integrable μ r hr
  have hd : Integrable (fun z => r z*b z) μ :=
    (relativeDirection_memLp μ r b hbmeas hb).integrable (by norm_num)
  have hl := relative_log_integrable μ b hbmeas hb t ht
  have hi' : Integrable (fun z => resourceCost (r' z)) μ :=
    ((hi.add (hd.const_mul t)).sub hl).congr hcost.symm
  have hn' : 0 ≤ᵐ[μ] (fun z => resourceCost (r' z)) := by
    filter_upwards [hp'] with z hz
    exact (by norm_num : (0 : ℝ) ≤ 1).trans (resourceCost_ge_one _ hz)
  have he : populationResourceEnergy μ r' =
      ENNReal.ofReal (∫ z,resourceCost (r' z) ∂μ) := by
    unfold populationResourceEnergy
    calc
      _ = ∫⁻ z, ENNReal.ofReal (resourceCost (r' z)) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hp'] with z hz
        simp [extendedResourceCost,hz]
      _ = _ := (ofReal_integral_eq_lintegral_ofReal hi' hn').symm
  change populationResourceEnergy μ r' ≠ ⊤ ∧
    (populationResourceEnergy μ r').toReal = _
  refine ⟨by rw [he]; exact ENNReal.ofReal_ne_top,?_⟩
  rw [he,ENNReal.toReal_ofReal (integral_nonneg_of_ae hn'),integral_congr_ae hcost]
  have hadd : Integrable (fun z => resourceCost (r z)+t*(r z*b z)) μ :=
    hi.add (hd.const_mul t)
  rw [integral_sub hadd hl]
  have headd : (∫ z, resourceCost (r z)+t*(r z*b z) ∂μ) =
      (∫ z, resourceCost (r z) ∂μ) + (∫ z,t*(r z*b z) ∂μ) :=
    integral_add hi (hd.const_mul t)
  rw [headd,integral_const_mul,← hI]

theorem populationRelativeEnergy_derivative {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (r : Lp ℝ 2 μ)
    (hr : populationResourceEnergy μ r ≠ ⊤)
    (b : Ω → ℝ) (hbmeas : AEStronglyMeasurable b μ)
    (hb : ∀ᵐ z ∂μ, |b z| ≤ 1) :
    HasDerivAt (fun t : ℝ =>
      (populationResourceEnergy μ (r+t • relativeDirection μ r b hbmeas hb)).toReal)
      ((∫ z,r z*b z ∂μ)-(∫ z,b z ∂μ)) 0 := by
  have ha : HasDerivAt (fun t : ℝ =>
      (populationResourceEnergy μ r).toReal+t*(∫ z,r z*b z ∂μ))
      (∫ z,r z*b z ∂μ) 0 :=
    by simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const
      (∫ z,r z*b z ∂μ)).const_add ((populationResourceEnergy μ r).toReal)
  have hd := ha.sub (relative_log_integral_derivative μ b hbmeas hb)
  apply hd.congr_of_eventuallyEq
  have he : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1/2 := by
    have hc : ContinuousAt (fun t : ℝ => |t|) 0 := continuous_abs.continuousAt
    exact hc.eventually (eventually_lt_nhds (by norm_num))
  filter_upwards [he] with t ht
  exact (populationRelativeEnergy_formula μ r hr b hbmeas hb t ht).2

/-- Norm derivative at a nonzero vector, proved by differentiating
the exact squared Hilbert norm. -/
theorem hilbert_norm_affine_derivative {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (r d : E) (hr : r ≠ 0) :
    HasDerivAt (fun t : ℝ => ‖r+t • d‖) (⟪r,d⟫_ℝ /‖r‖) 0 := by
  let f : ℝ → ℝ := fun t => ‖r‖^2+2 * ⟪r,d⟫_ℝ *t+t^2*‖d‖^2
  have hf (t : ℝ) : f t = ‖r+t • d‖^2 := by
    unfold f
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  have hlin : HasDerivAt (fun t : ℝ => ‖r‖^2+2 * ⟪r,d⟫_ℝ *t) (2 * ⟪r,d⟫_ℝ) 0 :=
    by simpa only [mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * ⟪r,d⟫_ℝ)).const_add (‖r‖^2)
  have hquad : HasDerivAt (fun t : ℝ => t^2*‖d‖^2) 0 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (‖d‖^2)
  have hd : HasDerivAt f (2 * ⟪r,d⟫_ℝ) 0 := by
    convert hlin.add hquad using 1 <;> simp [f,Pi.add_apply]
  have hp : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have h0 : f 0=‖r‖^2 := by simp [f]
  have hder := hd.sqrt (by rw [h0]; positivity)
  have he : (fun t : ℝ => Real.sqrt (f t)) = (fun t : ℝ => ‖r+t • d‖) := by
    funext t
    rw [hf,Real.sqrt_sq (norm_nonneg _)]
  rw [he,h0,Real.sqrt_sq (norm_nonneg _)] at hder
  convert hder using 1
  field_simp [hp.ne']

/-- Exact directional derivative of the real population objective
under bounded multiplicative resource variations. -/
theorem populationRelativePayoff_derivative {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e g h r n : Lp ℝ 2 μ) (m σ : ℝ)
    (hr : populationResourceEnergy μ r ≠ ⊤)
    (b : Ω → ℝ) (hbmeas : AEStronglyMeasurable b μ)
    (hb : ∀ᵐ z ∂μ, |b z| ≤ 1) :
    let d := relativeDirection μ r b hbmeas hb
    HasDerivAt (fun t : ℝ => populationRealPayoff μ e g h m σ (r+t • d) n)
      ((∫ z,r z*b z ∂μ)-(∫ z,b z ∂μ)+ ⟪n,d⟫_ℝ +
        ⟪e,d⟫_ℝ * ⟪e,n⟫_ℝ +
        σ* ⟪g,n⟫_ℝ *(⟪r,d⟫_ℝ /‖r‖)+σ*‖n‖* ⟪h,d⟫_ℝ) 0 := by
  dsimp only
  let d := relativeDirection μ r b hbmeas hb
  have hE := populationRelativeEnergy_derivative μ r hr b hbmeas hb
  have hN := hilbert_norm_affine_derivative r d (populationResourceEnergy_nonzero μ r hr)
  have hlin (x : Lp ℝ 2 μ) :
      HasDerivAt (fun t : ℝ => ⟪x,r+t • d⟫_ℝ) ⟪x,d⟫_ℝ 0 := by
    simp_rw [inner_add_right,real_inner_smul_right]
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const ⟪x,d⟫_ℝ).const_add ⟪x,r⟫_ℝ
  have hL := (((hE.add (hlin n)).add (((hlin e).sub_const m).mul_const ⟪e,n⟫_ℝ)).add
    ((hN.const_mul σ).mul_const ⟪g,n⟫_ℝ)).add
    ((hlin h).const_mul (σ*‖n‖))
  unfold populationRealPayoff
  convert hL using 1 <;> ring


/-- A genuine finite-energy interior resource minimizer has vanishing
derivative in every bounded multiplicative direction. -/
theorem populationRelativePayoff_stationary {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e g h r n : Lp ℝ 2 μ) (m σ KR : ℝ)
    (hf : populationResourceEnergy μ r ≠ ⊤)
    (hrB : ‖r‖ < KR) (hrH : ⟪h,r⟫_ℝ < 0)
    (hmin : ∀ r' ∈ populationDomain μ (-h) KR,
      populationPayoff μ e g h m σ r n ≤ populationPayoff μ e g h m σ r' n)
    (b : Ω → ℝ) (hbmeas : AEStronglyMeasurable b μ)
    (hb : ∀ᵐ z ∂μ, |b z| ≤ 1) :
    let d := relativeDirection μ r b hbmeas hb
    (∫ z,r z*b z ∂μ)-(∫ z,b z ∂μ)+ ⟪n,d⟫_ℝ +
      ⟪e,d⟫_ℝ * ⟪e,n⟫_ℝ +
      σ* ⟪g,n⟫_ℝ *(⟪r,d⟫_ℝ /‖r‖)+σ*‖n‖* ⟪h,d⟫_ℝ = 0 := by
  let d := relativeDirection μ r b hbmeas hb
  let R : ℝ → Lp ℝ 2 μ := fun t => r+t • d
  have hR0 : R 0=r := by simp [R]
  have hRc : Continuous R := by unfold R; fun_prop
  have hB : ∀ᶠ t : ℝ in 𝓝 0, ‖R t‖ < KR := by
    have hc : ContinuousAt (fun t => ‖R t‖) 0 := hRc.norm.continuousAt
    exact hc.eventually (eventually_lt_nhds (by change ‖R 0‖ < KR; rwa [hR0]))
  have hH : ∀ᶠ t : ℝ in 𝓝 0, ⟪h,R t⟫_ℝ < 0 := by
    have hc : ContinuousAt (fun t => ⟪h,R t⟫_ℝ) 0 := by fun_prop
    exact hc.eventually (eventually_lt_nhds (by change ⟪h,R 0⟫_ℝ < 0; rwa [hR0]))
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1/2 := by
    have hc : ContinuousAt (fun t : ℝ => |t|) 0 := continuous_abs.continuousAt
    exact hc.eventually (eventually_lt_nhds (by norm_num))
  have hlocal : IsLocalMin (fun t => populationRealPayoff μ e g h m σ (R t) n) 0 := by
    change ∀ᶠ t : ℝ in 𝓝 0, populationRealPayoff μ e g h m σ (R 0) n ≤
      populationRealPayoff μ e g h m σ (R t) n
    filter_upwards [hB,hH,hsmall] with t htB htH ht
    have hfinite : populationResourceEnergy μ (R t) ≠ ⊤ :=
      (populationRelativeEnergy_formula μ r hf b hbmeas hb t ht).1
    have hpos : R t ∈ populationPositiveCone μ := by
      change ∀ᵐ z ∂μ, 0 ≤ R t z
      exact (populationResourceEnergy_positive_ae μ (R t) hfinite).mono
        (fun _ hz => hz.le)
    have hfeas : R t ∈ populationDomain μ (-h) KR := by
      refine ⟨hpos,htB.le,?_⟩
      rw [inner_neg_left]
      exact neg_nonneg.mpr htH.le
    have h := hmin (R t) hfeas
    rw [populationPayoff_coe_real _ _ _ _ _ _ _ _ hf,
      populationPayoff_coe_real _ _ _ _ _ _ _ _ hfinite,EReal.coe_le_coe_iff] at h
    rwa [hR0]
  exact hlocal.hasDerivAt_eq_zero (populationRelativePayoff_derivative μ e g h r n m σ hf b hbmeas hb)

/-- The multiplicative-direction coefficient in the Gaussian resource
Euler equation is integrable, even before proving that 1/r is L2. -/
theorem gaussianPopulation_resource_coefficient_integrable
    (r n : Lp ℝ 2 populationGaussianLaw) (a v t : ℝ) :
    Integrable (fun z => r z-1+n z*r z+v*r z+a*(r z)^2+
      t*populationGaussianH z*r z) populationGaussianLaw := by
  have hr : Integrable r populationGaussianLaw := (Lp.memLp r).integrable (by norm_num)
  have hnr := population_inner_mul_integrable populationGaussianLaw n r
  have hs := (Lp.memLp r).integrable_sq
  have hh := population_inner_mul_integrable populationGaussianLaw populationGaussianH r
  have ht : Integrable (fun z => t*(populationGaussianH z*r z)) populationGaussianLaw :=
    hh.const_mul t
  have hi := ((((hr.sub (integrable_const 1)).add hnr).add (hr.const_mul v)).add
    (hs.const_mul a)).add ht
  simp only [mul_assoc]
  exact hi

/-- The actual Euler equation (14) follows almost everywhere by
testing the sign of its integrable multiplicative coefficient.
The argument avoids assuming the integrability of 1/r. -/
theorem gaussianPopulation_resource_euler
    (r n : Lp ℝ 2 populationGaussianLaw) (m σ KR : ℝ)
    (hf : populationResourceEnergy populationGaussianLaw r ≠ ⊤)
    (hrB : ‖r‖ < KR) (hrH : ⟪populationGaussianH,r⟫_ℝ < 0)
    (hmin : ∀ r' ∈ populationDomain populationGaussianLaw (-populationGaussianH) KR,
      populationPayoff populationGaussianLaw populationGaussianOne populationGaussianG
        populationGaussianH m σ r n ≤
      populationPayoff populationGaussianLaw populationGaussianOne populationGaussianG
        populationGaussianH m σ r' n) :
    ∀ᵐ z ∂populationGaussianLaw,
      1-(r z)⁻¹+n z+ ⟪populationGaussianOne,n⟫_ℝ +
        (σ* ⟪populationGaussianG,n⟫_ℝ /‖r‖)*r z+
        σ*‖n‖*z.2=0 := by
  let μ := populationGaussianLaw
  let a := σ* ⟪populationGaussianG,n⟫_ℝ /‖r‖
  let v := ⟪populationGaussianOne,n⟫_ℝ
  let t := σ*‖n‖
  let F : ℝ × ℝ → ℝ := fun z => r z-1+n z*r z+v*r z+a*(r z)^2+
    t*populationGaussianH z*r z
  have hF : Integrable F μ := gaussianPopulation_resource_coefficient_integrable r n a v t
  let b : ℝ × ℝ → ℝ := fun z => populationSign (F z)
  have hbmeas : AEStronglyMeasurable b μ :=
    (populationSign_measurable.comp_aemeasurable hF.aemeasurable).aestronglyMeasurable
  have hb : ∀ᵐ z ∂μ, |b z| ≤ 1 := ae_of_all _ (fun z =>
    abs_le.mpr (populationSign_bounds (F z)))
  let d := relativeDirection μ r b hbmeas hb
  have hstat := populationRelativePayoff_stationary μ populationGaussianOne populationGaussianG
    populationGaussianH r n m σ KR hf hrB hrH hmin b hbmeas hb
  change (∫ z,r z*b z ∂μ)-(∫ z,b z ∂μ)+ ⟪n,d⟫_ℝ +
    ⟪populationGaussianOne,d⟫_ℝ *v+
    σ* ⟪populationGaussianG,n⟫_ℝ *(⟪r,d⟫_ℝ /‖r‖)+t* ⟪populationGaussianH,d⟫_ℝ =0 at hstat
  have hd := relativeDirection_ae μ r b hbmeas hb
  have hpair (x : Lp ℝ 2 μ) :
      ⟪x,d⟫_ℝ = ∫ z,(x z*r z)*b z ∂μ := by
    rw [population_inner_integral_mul]
    apply integral_congr_ae
    filter_upwards [hd] with z hz
    change d z=r z*b z at hz
    rw [hz]
    ring
  have hone : ⟪populationGaussianOne,d⟫_ℝ =∫ z,r z*b z ∂μ := by
    rw [hpair]
    apply integral_congr_ae
    filter_upwards [populationGaussianOne_ae] with z hz
    simp [hz]
  have hsquare : ⟪r,d⟫_ℝ =∫ z,(r z)^2*b z ∂μ := by
    rw [hpair]
    simp only [pow_two]
  have hA : σ* ⟪populationGaussianG,n⟫_ℝ *(⟪r,d⟫_ℝ /‖r‖) = a* ⟪r,d⟫_ℝ := by
    unfold a
    ring
  rw [hA,hone,hsquare,hpair n,hpair populationGaussianH] at hstat
  have hI (f : ℝ × ℝ → ℝ) (hi : Integrable f μ) :
      Integrable (fun z => f z*b z) μ := by
    apply hi.norm.mono' (hi.aestronglyMeasurable.mul hbmeas)
    filter_upwards [hb] with z hz
    change ‖f z*b z‖ ≤ ‖f z‖
    rw [norm_mul,Real.norm_eq_abs (b z)]
    simpa using mul_le_mul_of_nonneg_left hz (norm_nonneg (f z))
  have hR : Integrable (fun z => r z*b z) μ :=
    hI _ ((Lp.memLp r).integrable (by norm_num))
  have hB : Integrable b μ := by
    apply (integrable_const (1 : ℝ)).mono' hbmeas
    simpa only [Real.norm_eq_abs] using hb
  have hNR := hI _ (population_inner_mul_integrable μ n r)
  have hSQ := hI _ (Lp.memLp r).integrable_sq
  have hHH := hI _ (population_inner_mul_integrable μ populationGaussianH r)
  have heq :
      (∫ z,F z*b z ∂μ)=
      (∫ z,r z*b z ∂μ)-(∫ z,b z ∂μ)+(∫ z,(n z*r z)*b z ∂μ)+
        (∫ z,r z*b z ∂μ)*v+a*(∫ z,(r z)^2*b z ∂μ)+t*(∫ z,(populationGaussianH z*r z)*b z ∂μ) := by
    have he : (fun z => F z*b z) =
        (fun z => r z*b z-b z+(n z*r z)*b z+
          v*(r z*b z)+a*((r z)^2*b z)+t*((populationGaussianH z*r z)*b z)) := by
      funext z
      unfold F
      ring
    have h1 : Integrable (fun z => r z*b z-b z) μ := hR.sub hB
    have h2 : Integrable (fun z => r z*b z-b z+(n z*r z)*b z) μ := h1.add hNR
    have h3 : Integrable (fun z => r z*b z-b z+(n z*r z)*b z+v*(r z*b z)) μ :=
      h2.add (hR.const_mul v)
    have h4 : Integrable (fun z => r z*b z-b z+(n z*r z)*b z+
        v*(r z*b z)+a*((r z)^2*b z)) μ := h3.add (hSQ.const_mul a)
    rw [he,integral_add h4 (hHH.const_mul t),integral_add h3 (hSQ.const_mul a),
      integral_add h2 (hR.const_mul v),integral_add h1 hNR,
      integral_sub hR hB,integral_const_mul,integral_const_mul,integral_const_mul]
    ring
  have hzero : (∫ z, |F z| ∂μ)=0 := by
    have hi : (∫ z, |F z| ∂μ)=∫ z,F z*b z ∂μ := by
      apply integral_congr_ae
      apply ae_of_all
      intro z
      exact (populationSign_mul (F z)).symm
    rw [hi,heq]
    exact hstat
  have hEq := (integral_eq_zero_iff_of_nonneg (fun z => abs_nonneg (F z)) hF.abs).mp hzero
  filter_upwards [hEq,populationResourceEnergy_positive_ae μ r hf,populationGaussianH_ae]
    with z hz hr hg
  have hz' : F z=0 := abs_eq_zero.mp hz
  unfold F at hz'
  rw [hg] at hz'
  change 1-(r z)⁻¹+n z+v+a*r z+t*z.2=0
  have hi : r z*(r z)⁻¹=1 := mul_inv_cancel₀ hr.ne'
  have hh : r z * (1-(r z)⁻¹+n z+v+a*r z+t*z.2)=0 := by
    nlinarith only [hz',hi]
  exact (mul_eq_zero.mp hh).resolve_left hr.ne'


/-- Elementary one-constraint cone multiplier theorem.
A strict feasible direction bounds the slopes of all negative-sign
directions, so taking their supremum produces a finite nonnegative
multiplier. This is a proof, not an assumed KKT principle. -/
theorem hilbert_single_constraint_multiplier {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (g u : E)
    (hadd : ∀ x ∈ C, ∀ y ∈ C, x+y ∈ C)
    (hsmul : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C)
    (hpolar : ∀ x ∈ C, 0 ≤ ⟪g,x⟫_ℝ → ⟪u,x⟫_ℝ ≤ 0)
    (w : E) (hw : w ∈ C) (hwG : 0 < ⟪g,w⟫_ℝ) :
    ∃ μ : ℝ, 0 ≤ μ ∧ ∀ x ∈ C, ⟪u+μ • g,x⟫_ℝ ≤ 0 := by
  let G : E → ℝ := fun x => ⟪g,x⟫_ℝ
  let U : E → ℝ := fun x => ⟪u,x⟫_ℝ
  let S : Set ℝ := {s | s=0 ∨ ∃ x ∈ C, G x<0 ∧ s=U x/(-G x)}
  have hne : S.Nonempty := ⟨0,Or.inl rfl⟩
  have hupper (y : E) (hy : y ∈ C) (hyG : 0 < G y) :
      ∀ s ∈ S, s ≤ -U y/G y := by
    intro s hs
    rcases hs with hs | ⟨x,hx,hxG,hs⟩
    · rw [hs]
      exact div_nonneg (neg_nonneg.mpr (hpolar y hy hyG.le)) hyG.le
    let z := G y • x+(-G x) • y
    have hz : z ∈ C := hadd _ (hsmul x hx _ hyG.le) _
      (hsmul y hy _ (neg_nonneg.mpr hxG.le))
    have hzG : G z=0 := by
      unfold z G
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
      ring
    have hzU := hpolar z hz (by change 0 ≤ G z; rw [hzG])
    change U z ≤ 0 at hzU
    unfold z U at hzU
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right] at hzU
    rw [hs]
    apply (div_le_div_iff₀ (neg_pos.mpr hxG) hyG).mpr
    change G y * ⟪u,x⟫_ℝ +(-G x)* ⟪u,y⟫_ℝ ≤ 0 at hzU
    change ⟪u,x⟫_ℝ *G y ≤ (- ⟪u,y⟫_ℝ)*(-G x)
    linarith only [hzU]
  have hbdd : BddAbove S := ⟨-U w/G w,hupper w hw hwG⟩
  let μ := sSup S
  have hμ : 0 ≤ μ := le_csSup hbdd (show (0 : ℝ) ∈ S from Or.inl rfl)
  refine ⟨μ,hμ,?_⟩
  intro x hx
  rw [inner_add_left,real_inner_smul_left]
  change U x+μ*G x ≤ 0
  by_cases hp : 0 < G x
  · have h := csSup_le hne (hupper x hx hp)
    have h' := (le_div_iff₀ hp).mp h
    linarith only [h']
  by_cases hn : G x < 0
  · have he : U x/(-G x) ∈ S := Or.inr ⟨x,hx,hn,rfl⟩
    have h := le_csSup hbdd he
    have h' := (div_le_iff₀ (neg_pos.mpr hn)).mp h
    linarith only [h']
  have hz : G x=0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
  have h := hpolar x hx (by change 0 ≤ G x; rw [hz])
  change U x ≤ 0 at h
  simpa [hz] using h

/-- Directional derivative with respect to the population multiplier.
The vector u is the exact derivative of the concave norm-penalized
consumer objective. -/
theorem populationConsumerPayoff_derivative {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (e g h r n d : Lp ℝ 2 μ) (m σ : ℝ) (hn : n ≠ 0) :
    let u := r+(⟪e,r⟫_ℝ -m) • e+(σ*‖r‖) • g+
      (σ* ⟪h,r⟫_ℝ /‖n‖) • n
    HasDerivAt (fun t : ℝ => populationRealPayoff μ e g h m σ r (n+t • d))
      ⟪u,d⟫_ℝ 0 := by
  dsimp only
  have hlin (x : Lp ℝ 2 μ) :
      HasDerivAt (fun t : ℝ => ⟪x,n+t • d⟫_ℝ) ⟪x,d⟫_ℝ 0 := by
    simp_rw [inner_add_right,real_inner_smul_right]
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const ⟪x,d⟫_ℝ).const_add ⟪x,n⟫_ℝ
  have hnorm := hilbert_norm_affine_derivative n d hn
  have hd := (((hlin r).const_add (populationResourceEnergy μ r).toReal).add
    ((hlin e).const_mul (⟪e,r⟫_ℝ -m))).add
      ((hlin g).const_mul (σ*‖r‖)) |>.add ((hnorm.const_mul σ).mul_const ⟪h,r⟫_ℝ)
  have hfun : (fun t : ℝ => populationRealPayoff μ e g h m σ r (n+t • d)) =
      (fun t : ℝ => (populationResourceEnergy μ r).toReal+ ⟪r,n+t • d⟫_ℝ +
        (⟪e,r⟫_ℝ -m)* ⟪e,n+t • d⟫_ℝ +σ*‖r‖* ⟪g,n+t • d⟫_ℝ +
        σ*‖n+t • d‖* ⟪h,r⟫_ℝ) := by
    funext t
    unfold populationRealPayoff
    rw [real_inner_comm r (n+t • d)]
  rw [hfun]
  convert hd using 1
  simp only [inner_add_left,real_inner_smul_left]
  ring

/-- The derivative at a norm-interior consumer maximizer is in the
polar of the sign-restricted nonnegative cone. -/
theorem populationConsumer_polar {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (e g h r n : Lp ℝ 2 μ) (m σ KN : ℝ)
    (hf : populationResourceEnergy μ r ≠ ⊤)
    (hn : n ∈ populationDomain μ g KN) (hn0 : n ≠ 0) (hnB : ‖n‖<KN)
    (hmax : ∀ n' ∈ populationDomain μ g KN,
      populationPayoff μ e g h m σ r n' ≤ populationPayoff μ e g h m σ r n) :
    let u := r+(⟪e,r⟫_ℝ -m) • e+(σ*‖r‖) • g+
      (σ* ⟪h,r⟫_ℝ /‖n‖) • n
    (∀ x ∈ populationPositiveCone μ, 0 ≤ ⟪g,x⟫_ℝ → ⟪u,x⟫_ℝ ≤ 0) ∧
      ⟪u,n⟫_ℝ =0 := by
  let u := r+(⟪e,r⟫_ℝ -m) • e+(σ*‖r‖) • g+
    (σ* ⟪h,r⟫_ℝ /‖n‖) • n
  have hvar (x : Lp ℝ 2 μ) (hx : x ∈ populationPositiveCone μ)
      (hxG : 0 ≤ ⟪g,x⟫_ℝ) : ⟪u,x-n⟫_ℝ ≤ 0 := by
    let N : ℝ → Lp ℝ 2 μ := fun t => n+t • (x-n)
    have hN0 : N 0=n := by simp [N]
    have hNc : Continuous N := by unfold N; fun_prop
    have hB : ∀ᶠ t : ℝ in 𝓝 0, ‖N t‖ < KN := by
      have hc : ContinuousAt (fun t => ‖N t‖) 0 := hNc.norm.continuousAt
      exact hc.eventually (eventually_lt_nhds (by change ‖N 0‖ < KN; rwa [hN0]))
    have hsmall : ∀ᶠ t : ℝ in 𝓝 0, t < 1 := eventually_lt_nhds (by norm_num)
    have hlocal : IsLocalMaxOn (fun t => populationRealPayoff μ e g h m σ r (N t))
        (Set.Ici (0 : ℝ)) 0 := by
      change ∀ᶠ t : ℝ in 𝓝[Set.Ici (0 : ℝ)] 0,
        populationRealPayoff μ e g h m σ r (N t) ≤ populationRealPayoff μ e g h m σ r (N 0)
      filter_upwards [hB.filter_mono nhdsWithin_le_nhds,
        hsmall.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t htB ht ht0
      have he : N t=(1-t) • n+t • x := by unfold N; module
      have hfeas : N t ∈ populationDomain μ g KN := by
        refine ⟨?_,htB.le,?_⟩
        · rw [he]
          exact populationPositiveCone_convex μ hn.1 hx (sub_nonneg.mpr ht.le) ht0 (by ring)
        · rw [he,inner_add_right,real_inner_smul_right,real_inner_smul_right]
          exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.le) hn.2.2) (mul_nonneg ht0 hxG)
      have h := hmax (N t) hfeas
      rw [populationPayoff_coe_real _ _ _ _ _ _ _ _ hf,
        populationPayoff_coe_real _ _ _ _ _ _ _ _ hf,EReal.coe_le_coe_iff] at h
      rwa [hN0]
    have hd : HasDerivAt (fun t => populationRealPayoff μ e g h m σ r (N t))
        ⟪u,x-n⟫_ℝ 0 := populationConsumerPayoff_derivative μ e g h r n (x-n) m σ hn0
    have htan : (1 : ℝ) ∈ posTangentConeAt (Set.Ici (0 : ℝ)) 0 := by
      apply mem_posTangentConeAt_of_segment_subset
      rw [zero_add,segment_eq_Icc (by norm_num : (0 : ℝ) ≤ 1)]
      exact fun t ht => ht.1
    simpa [ContinuousLinearMap.toSpanSingleton_apply] using
      hlocal.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt htan
  have h0 := hvar 0 (populationPositiveCone_zero μ) (by simp)
  have h2 := hvar ((2 : ℝ) • n) (populationPositiveCone_smul μ n hn.1 2 (by norm_num))
    (by rw [real_inner_smul_right]; exact mul_nonneg (by norm_num) hn.2.2)
  rw [zero_sub,inner_neg_right] at h0
  rw [inner_sub_right,real_inner_smul_right] at h2
  have he : ⟪u,n⟫_ℝ =0 := by linarith only [h0,h2]
  refine ⟨?_,he⟩
  intro x hx hxG
  have h := hvar x hx hxG
  rwa [inner_sub_right,he,sub_zero] at h


/-- Positive part of an arbitrary real L2 vector. -/
theorem populationPositivePart_memLp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (x : Lp ℝ 2 μ) :
    MemLp (fun z => max 0 (x z)) 2 μ := by
  have hm : AEStronglyMeasurable (fun z => max 0 (x z)) μ :=
    ((continuous_const.max continuous_id : Continuous (fun y : ℝ => max 0 y)).comp_aestronglyMeasurable (Lp.aestronglyMeasurable x))
  apply (Lp.memLp x).of_le hm
  apply ae_of_all
  intro z
  rw [Real.norm_of_nonneg (le_max_left _ _),Real.norm_eq_abs]
  exact max_le (abs_nonneg _) (le_abs_self _)

noncomputable def populationPositivePart {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (x : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (populationPositivePart_memLp μ x).toLp (fun z => max 0 (x z))

theorem populationPositivePart_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (x : Lp ℝ 2 μ) :
    populationPositivePart μ x =ᵐ[μ] (fun z => max 0 (x z)) :=
  MemLp.coeFn_toLp (populationPositivePart_memLp μ x)

theorem populationPositivePart_positive {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (x : Lp ℝ 2 μ) :
    populationPositivePart μ x ∈ populationPositiveCone μ := by
  change ∀ᵐ z ∂μ, 0 ≤ populationPositivePart μ x z
  filter_upwards [populationPositivePart_ae μ x] with z hz
  rw [hz]
  exact le_max_left _ _

/-- The polar of the positive L2 cone is exactly the almost-everywhere
nonpositive cone. The proof uses the actual positive-part test. -/
theorem populationPositiveCone_polar_nonpositive {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (w : Lp ℝ 2 μ)
    (hp : ∀ x ∈ populationPositiveCone μ, ⟪w,x⟫_ℝ≤0) :
    ∀ᵐ z ∂μ, w z≤0 := by
  let p := populationPositivePart μ w
  have h := hp p (populationPositivePart_positive μ w)
  have he : ⟪w,p⟫_ℝ =‖p‖^2 := by
    rw [← real_inner_self_eq_norm_sq,population_inner_integral_mul,population_inner_integral_mul]
    apply integral_congr_ae
    filter_upwards [populationPositivePart_ae μ w] with z hz
    change p z=max 0 (w z) at hz
    rw [hz]
    by_cases h : 0 ≤ w z
    · simp [max_eq_right h]
    · simp [max_eq_left (le_of_not_ge h)]
  rw [he] at h
  have hn : ‖p‖=0 := by nlinarith only [h,norm_nonneg p]
  have hz : p=0 := norm_eq_zero.mp hn
  filter_upwards [Lp.eq_zero_iff_ae_eq_zero.mp hz,populationPositivePart_ae μ w] with z hp0 hpp
  have hmax : max 0 (w z)=0 := hpp.symm.trans hp0
  have hh := le_max_right (0 : ℝ) (w z)
  linarith only [hh,hmax]

/-- Pointwise normal-cone complementarity yields an exact positive-part
formula, with no additional KKT assumption. -/
theorem populationPositiveCone_projection_formula {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (c n : Lp ℝ 2 μ) (b : ℝ) (hb : 0 < b)
    (hn : n ∈ populationPositiveCone μ)
    (hp : ∀ x ∈ populationPositiveCone μ, ⟪c-b • n,x⟫_ℝ≤0)
    (hc : ⟪c-b • n,n⟫_ℝ =0) :
    ∀ᵐ z ∂μ, n z=max 0 (c z)/b := by
  let w := c-b • n
  have hw := populationPositiveCone_polar_nonpositive μ w hp
  have hi := population_inner_mul_integrable μ w n
  have hnon : 0 ≤ᵐ[μ] (fun z => -(w z*n z)) := by
    filter_upwards [hw,hn] with z h1 h2
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg h1 h2)
  have hzero : (∫ z,-(w z*n z) ∂μ)=0 := by
    rw [integral_neg,← population_inner_integral_mul]
    change - ⟪c-b • n,n⟫_ℝ =0
    rw [hc,neg_zero]
  have hcomp := (integral_eq_zero_iff_of_nonneg_ae hnon hi.neg).mp hzero
  filter_upwards [hw,hn,hcomp,Lp.coeFn_sub c (b • n),Lp.coeFn_smul b n] with z hwz hnz hcz hsub hsm
  have he : w z=c z-b*n z := by
    unfold w
    rw [hsub]
    change c z-(b • n : Lp ℝ 2 μ) z=c z-b*n z
    rw [hsm]
    rfl
  have hle : c z≤b*n z := by rw [he] at hwz; linarith
  have hproduct : (c z-b*n z)*n z=0 := by
    change -(w z*n z)=0 at hcz
    rw [he] at hcz
    linarith
  by_cases hz : n z=0
  · rw [hz,mul_zero] at hle
    simp [hz,max_eq_left hle]
  · have h : c z-b*n z=0 := (mul_eq_zero.mp hproduct).resolve_right hz
    have hpos : 0 ≤ c z := by
      have hh := mul_nonneg hb.le hnz
      linarith
    rw [max_eq_right hpos]
    apply (eq_div_iff hb.ne').mpr
    linarith only [h]

/-- The actual consumer stationarity equation (15) with a nonnegative
multiplier for G(n)>=0 and its complementarity relation. -/
theorem gaussianPopulation_consumer_euler
    (r n : Lp ℝ 2 populationGaussianLaw) (m σ KN : ℝ)
    (hσ : 0 < σ)
    (hf : populationResourceEnergy populationGaussianLaw r ≠ ⊤)
    (hH : ⟪populationGaussianH,r⟫_ℝ <0)
    (hn : n ∈ populationDomain populationGaussianLaw populationGaussianG KN)
    (hn0 : n≠0) (hnB : ‖n‖<KN)
    (hmax : ∀ n' ∈ populationDomain populationGaussianLaw populationGaussianG KN,
      populationPayoff populationGaussianLaw populationGaussianOne populationGaussianG populationGaussianH m σ r n' ≤
      populationPayoff populationGaussianLaw populationGaussianOne populationGaussianG populationGaussianH m σ r n) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam* ⟪populationGaussianG,n⟫_ℝ =0 ∧
      ∀ᵐ z ∂populationGaussianLaw,
        n z=max 0 (r z+ ⟪populationGaussianOne,r⟫_ℝ -m+
          (σ*‖r‖+lam)*z.1)/(-σ* ⟪populationGaussianH,r⟫_ℝ /‖n‖) := by
  let μ := populationGaussianLaw
  let g := populationGaussianG
  let e := populationGaussianOne
  let h := populationGaussianH
  let b := -σ* ⟪h,r⟫_ℝ /‖n‖
  have hb : 0 < b := by
    unfold b
    apply div_pos _ (norm_pos_iff.mpr hn0)
    nlinarith only [mul_neg_of_pos_of_neg hσ hH]
  let u := r+(⟪e,r⟫_ℝ -m) • e+(σ*‖r‖) • g+
    (σ* ⟪h,r⟫_ℝ /‖n‖) • n
  have hp : (∀ x ∈ populationPositiveCone μ, 0 ≤ ⟪g,x⟫_ℝ → ⟪u,x⟫_ℝ ≤ 0) ∧
      ⟪u,n⟫_ℝ =0 :=
    populationConsumer_polar μ e g h r n m σ KN hf hn hn0 hnB hmax
  let w := populationGaussianTail 0 (by norm_num)
  have hwG : 0 < ⟪g,w⟫_ℝ := by
    change 0 < ⟪populationGaussianG,populationGaussianTail 0 (by norm_num)⟫_ℝ
    rw [populationGaussian_positive_correlation]
    norm_num
  obtain ⟨lam,hlam,hpol⟩ := hilbert_single_constraint_multiplier (populationPositiveCone μ) g u
    (fun x hx y hy => populationPositiveCone_add μ x y hx hy)
    (fun x hx t ht => populationPositiveCone_smul μ x hx t ht)
    hp.1 w (populationGaussianTail_positive 0 (by norm_num)) hwG
  have hc : lam* ⟪g,n⟫_ℝ =0 := by
    have hh := hpol n hn.1
    rw [inner_add_left,real_inner_smul_left,hp.2,zero_add] at hh
    exact le_antisymm hh (mul_nonneg hlam hn.2.2)
  let c := r+(⟪e,r⟫_ℝ -m) • e+(σ*‖r‖+lam) • g
  have he : c-b • n=u+lam • g := by
    unfold c b u
    module
  have hnormal := populationPositiveCone_projection_formula μ c n b hb hn.1
    (fun x hx => by rw [he]; exact hpol x hx)
    (by rw [he,inner_add_left,real_inner_smul_left,hp.2,hc,add_zero])
  refine ⟨lam,hlam,hc,?_⟩
  filter_upwards [hnormal,populationGaussianOne_ae,populationGaussianG_ae,
    Lp.coeFn_add r ((⟪e,r⟫_ℝ -m) • e),
    Lp.coeFn_add (r+(⟪e,r⟫_ℝ -m) • e) ((σ*‖r‖+lam) • g),
    Lp.coeFn_smul (⟪e,r⟫_ℝ -m) e,Lp.coeFn_smul (σ*‖r‖+lam) g]
    with z hz he1 hg h1 h2 h3 h4
  have hval : c z=r z+ ⟪e,r⟫_ℝ -m+(σ*‖r‖+lam)*z.1 := by
    unfold c
    rw [h2]
    change (r+(⟪e,r⟫_ℝ -m) • e : Lp ℝ 2 μ) z+((σ*‖r‖+lam) • g : Lp ℝ 2 μ) z=_
    rw [h1,h4]
    change r z+((⟪e,r⟫_ℝ -m) • e : Lp ℝ 2 μ) z+(σ*‖r‖+lam)*g z=_
    rw [h3]
    change r z+(⟪e,r⟫_ℝ -m)*e z+(σ*‖r‖+lam)*g z=_
    change e z=1 at he1
    change g z=z.1 at hg
    rw [he1,hg]
    ring
  change n z=max 0 (c z)/b at hz
  rw [hval] at hz
  exact hz

/-- Monotonicity of the consumer abundance in the Gaussian consumer
coordinate, deduced directly from the two scalar Euler equations.
No differentiability or selection theorem for the positive root is needed. -/
theorem populationScalar_consumer_mono
    (r₁ r₂ n₁ n₂ a b c u m v H g₁ g₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c) (hg : g₁ ≤ g₂)
    (he₁ : 1-r₁⁻¹+n₁+v+a*r₁+H=0)
    (he₂ : 1-r₂⁻¹+n₂+v+a*r₂+H=0)
    (hn₁ : b*n₁=max 0 (r₁+u-m+c*g₁))
    (hn₂ : b*n₂=max 0 (r₂+u-m+c*g₂)) :
    n₁ ≤ n₂ := by
  by_contra! hlt
  have hrlt : r₁ < r₂ := by
    by_contra! hrge
    have hi : r₁⁻¹ ≤ r₂⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hr₂ hrge
    have ham := mul_le_mul_of_nonneg_left hrge ha
    linarith only [he₁,he₂,hi,ham,hlt]
  have hcg := mul_le_mul_of_nonneg_left hg hc
  have hmax : max 0 (r₁+u-m+c*g₁) ≤ max 0 (r₂+u-m+c*g₂) :=
    max_le_max le_rfl (by linarith only [hrlt,hcg])
  rw [← hn₁,← hn₂] at hmax
  exact (not_le.mpr (mul_lt_mul_of_pos_left hlt hb)) hmax

/-- An affine positive-tail bound follows from the consumer Euler
equation alone. It is used to prove strict, not merely weak, covariance. -/
theorem populationScalar_consumer_tail
    (r n b c u m g : ℝ) (hr : 0 ≤ r) (hb : 0 < b)
    (hn : b*n=max 0 (r+u-m+c*g)) :
    (u-m+c*g)/b ≤ n := by
  apply (div_le_iff₀ hb).mpr
  have he := le_max_right (0 : ℝ) (r+u-m+c*g)
  rw [← hn] at he
  linarith only [he,hr]

/-- Strict positive covariance for an almost-everywhere nondecreasing
function with a positive affine lower bound and an unbounded right
tail. The proof is by an explicit iterated-integral calculation. -/
theorem positive_covariance_of_ae_mono_tail
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (w : ℝ → ℝ) (P : ℝ → Prop) (d c : ℝ)
    (hd : 0 < d) (hP : ∀ᵐ x ∂μ, P x)
    (hmono : ∀ x y, P x → P y → x ≤ y → w x ≤ w y)
    (htail : ∀ x, P x → d*x+c ≤ w x)
    (hunbounded : ∀ T : ℝ, μ (Set.Ioi T) ≠ 0)
    (hx : Integrable (fun x : ℝ => x) μ)
    (hw : Integrable w μ)
    (hxw : Integrable (fun x => x*w x) μ)
    (hcenter : (∫ x, x ∂μ)=0) :
    0 < ∫ x, x*w x ∂μ := by
  let W : ℝ := ∫ x,w x ∂μ
  let Z : ℝ := ∫ x,x*w x ∂μ
  let J : ℝ → ℝ := fun x => x*w x-x*W+Z
  have hJ (x : ℝ) (hgood : P x) : 0 < J x := by
    let K : ℝ → ℝ := fun y => (x-y)*(w x-w y)
    have h1 : Integrable (fun y : ℝ => x*w x-x*w y) μ :=
      (integrable_const (x*w x)).sub (hw.const_mul x)
    have h2 : Integrable (fun y : ℝ => x*w x-x*w y-y*w x) μ :=
      h1.sub (hx.mul_const (w x))
    have he : K = (fun y => x*w x-x*w y-y*w x+y*w y) := by
      funext y
      unfold K
      ring
    have hKi : Integrable K μ := by
      rw [he]
      exact h2.add hxw
    have hnonneg : ∀ᵐ y ∂μ, 0 ≤ K y := by
      filter_upwards [hP] with y hy
      unfold K
      rcases le_total x y with hxy | hyx
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy)
          (sub_nonpos.mpr (hmono x y hgood hy hxy))
      · exact mul_nonneg (sub_nonneg.mpr hyx)
          (sub_nonneg.mpr (hmono y x hy hgood hyx))
    have hpos : 0 < ∫ y,K y ∂μ := by
      by_contra! hle
      have hz : (∫ y,K y ∂μ)=0 :=
        le_antisymm hle (integral_nonneg_of_ae hnonneg)
      have hzero := (integral_eq_zero_iff_of_nonneg_ae hnonneg hKi).mp hz
      let T := max x ((w x-c)/d)
      have hbound : ∀ᵐ y ∂μ, y ≤ T := by
        filter_upwards [hP,hzero] with y hy hy0
        by_contra! hgt
        have hxy : x < y := lt_of_le_of_lt (le_max_left _ _) hgt
        have hy' : (w x-c)/d < y := lt_of_le_of_lt (le_max_right _ _) hgt
        have hh := (div_lt_iff₀ hd).mp hy'
        have hwxy : w x < w y := by linarith only [hh,htail y hy]
        have hstrict : 0 < K y := mul_pos_of_neg_of_neg
          (sub_neg.mpr hxy) (sub_neg.mpr hwxy)
        exact (ne_of_gt hstrict) hy0
      have hzT : μ (Set.Ioi T)=0 := by
        change μ {y : ℝ | T < y}=0
        simpa only [ae_iff,not_le] using hbound
      exact hunbounded T hzT
    have hcalc : (∫ y,K y ∂μ)=J x := by
      have h0 : Integrable (fun y : ℝ => x*w y) μ := hw.const_mul x
      rw [he,integral_add h2 hxw,integral_sub h1 (hx.mul_const (w x)),
        integral_sub (integrable_const (x*w x)) h0,integral_const,integral_const_mul,
        integral_mul_const,hcenter]
      simp [J,W,Z]
    rwa [hcalc] at hpos
  have hJi : Integrable J μ := by
    unfold J
    exact (hxw.sub (hx.mul_const W)).add (integrable_const Z)
  have hpos : ∀ᵐ x ∂μ, 0 < J x := hP.mono hJ
  have hstrict : 0 < ∫ x,J x ∂μ := by
    by_contra! hle
    have hn : ∀ᵐ x ∂μ, 0 ≤ J x := hpos.mono (fun _ h => h.le)
    have hz := le_antisymm hle (integral_nonneg_of_ae hn)
    have hae := (integral_eq_zero_iff_of_nonneg_ae hn hJi).mp hz
    obtain ⟨x,hxpos,hxz⟩ := (hpos.and hae).exists
    exact (ne_of_gt hxpos) hxz
  have hcalc : (∫ x,J x ∂μ)=2*Z := by
    have hi : Integrable (fun x => x*w x-x*W) μ := hxw.sub (hx.mul_const W)
    unfold J
    rw [integral_add hi (integrable_const Z),integral_sub hxw (hx.mul_const W),
      integral_mul_const,hcenter,integral_const]
    simp [Z]
    ring
  rw [hcalc] at hstrict
  change 0 < Z
  linarith only [hstrict]

theorem standardGaussian_unbounded_right (T : ℝ) :
    gaussianReal 0 1 (Set.Ioi T) ≠ 0 := by
  intro hzero
  have hv := (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : NNReal) ≠ 0)) hzero
  rw [Real.volume_Ioi] at hv
  exact ENNReal.top_ne_zero hv

/-- Strict correlation from the two scalar Euler equations on the
actual independent pair of standard Gaussian variables. This proof
uses Fubini on almost-everywhere equations and does not require a
pointwise root-selection theorem. -/
theorem gaussianPopulation_strict_correlation_of_euler
    (r n : Lp ℝ 2 populationGaussianLaw) (a b c u m v t : ℝ)
    (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c)
    (hr : ∀ᵐ z ∂populationGaussianLaw, 0 < r z)
    (he : ∀ᵐ z ∂populationGaussianLaw,
      1-(r z)⁻¹+n z+v+a*r z+t*z.2=0)
    (hn : ∀ᵐ z ∂populationGaussianLaw,
      b*n z=max 0 (r z+u-m+c*z.1)) :
    0 < ⟪populationGaussianG,n⟫_ℝ := by
  let γ := gaussianReal 0 1
  let P : ℝ → ℝ → Prop := fun h g => 0 < r (g,h) ∧
    1-(r (g,h))⁻¹+n (g,h)+v+a*r (g,h)+t*h=0 ∧
    b*n (g,h)=max 0 (r (g,h)+u-m+c*g)
  have hP : ∀ᵐ z ∂populationGaussianLaw, P z.2 z.1 := by
    filter_upwards [hr,he,hn] with z hz h1 h2
    exact ⟨hz,h1,h2⟩
  have hswap : ∀ᵐ z ∂γ.prod γ, P z.1 z.2 := by
    have hm : MeasurePreserving Prod.swap (γ.prod γ) (γ.prod γ) :=
      Measure.measurePreserving_swap
    have h := hP
    change ∀ᵐ z ∂γ.prod γ, P z.2 z.1 at h
    have h' : ∀ᵐ z ∂Measure.map Prod.swap (γ.prod γ), P z.2 z.1 := by
      rw [hm.map_eq]
      exact h
    exact ae_of_ae_map measurable_swap.aemeasurable h'
  have hslice : ∀ᵐ h ∂γ, ∀ᵐ g ∂γ, P h g := Measure.ae_ae_of_ae_prod hswap
  have hni : Integrable n populationGaussianLaw := (Lp.memLp n).integrable (by norm_num)
  have hgn : Integrable (fun z : ℝ × ℝ => z.1*n z) populationGaussianLaw := by
    apply (population_inner_mul_integrable populationGaussianLaw populationGaussianG n).congr
    filter_upwards [populationGaussianG_ae] with z hz
    rw [hz]
  have hni' : Integrable (fun z : ℝ × ℝ => n z) (γ.prod γ) := hni
  have hgn' : Integrable (fun z : ℝ × ℝ => z.1*n z) (γ.prod γ) := hgn
  have hgi : Integrable (fun g : ℝ => g) γ :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable (by norm_num)
  have hcenter : (∫ g, g ∂γ)=0 := by
    simpa [γ] using (integral_id_gaussianReal (μ := 0) (v := 1))
  have hcond : ∀ᵐ h ∂γ, 0 < ∫ g,g*n (g,h) ∂γ := by
    filter_upwards [hslice,hni'.prod_left_ae,hgn'.prod_left_ae] with h hP' hN hGN
    apply positive_covariance_of_ae_mono_tail γ (fun g => n (g,h)) (P h)
      (c/b) ((u-m)/b) (div_pos hc hb) hP'
    · intro g₁ g₂ hg₁ hg₂ hle
      exact populationScalar_consumer_mono (r (g₁,h)) (r (g₂,h)) (n (g₁,h)) (n (g₂,h))
        a b c u m v (t*h) g₁ g₂ hg₁.1 hg₂.1 ha hb hc.le hle
        hg₁.2.1 hg₂.2.1 hg₁.2.2 hg₂.2.2
    · intro g hg
      have h := populationScalar_consumer_tail (r (g,h)) (n (g,h)) b c u m g
        hg.1.le hb hg.2.2
      have heq : c/b*g+(u-m)/b=(u-m+c*g)/b := by ring
      rwa [heq]
    · exact standardGaussian_unbounded_right
    · exact hgi
    · exact hN
    · exact hGN
    · exact hcenter
  have hIi : Integrable (fun h => ∫ g,g*n (g,h) ∂γ) γ :=
    hgn'.integral_prod_right
  have hstrict : 0 < ∫ h, ∫ g,g*n (g,h) ∂γ ∂γ := by
    by_contra! hle
    have hnon : ∀ᵐ h ∂γ, 0 ≤ ∫ g,g*n (g,h) ∂γ :=
      hcond.mono (fun _ h => h.le)
    have hz := le_antisymm hle (integral_nonneg_of_ae hnon)
    have hae := (integral_eq_zero_iff_of_nonneg_ae hnon hIi).mp hz
    obtain ⟨h,hpos,hzero⟩ := (hcond.and hae).exists
    exact (ne_of_gt hpos) hzero
  rw [population_inner_integral_mul]
  have hcalc : (∫ z, populationGaussianG z*n z ∂populationGaussianLaw) =
      ∫ z : ℝ × ℝ,z.1*n z ∂populationGaussianLaw := by
    apply integral_congr_ae
    filter_upwards [populationGaussianG_ae] with z hz
    rw [hz]
  rw [hcalc]
  change 0 < ∫ z : ℝ × ℝ,z.1*n z ∂γ.prod γ
  rwa [integral_prod_symm _ hgn']

/-- Once strict Gaussian covariance has been established, the
auxiliary sign constraint has zero multiplier. Thus the equations
are exactly the unconstrained population equations (17). -/
theorem gaussianPopulation_euler_no_multiplier
    (r n : Lp ℝ 2 populationGaussianLaw) (m σ KR KN : ℝ)
    (hσ : 0 < σ)
    (hf : populationResourceEnergy populationGaussianLaw r ≠ ⊤)
    (hrB : ‖r‖ < KR) (hH : ⟪populationGaussianH,r⟫_ℝ < 0)
    (hn : n ∈ populationDomain populationGaussianLaw populationGaussianG KN)
    (hn0 : n ≠ 0) (hnB : ‖n‖ < KN)
    (hmax : ∀ n' ∈ populationDomain populationGaussianLaw populationGaussianG KN,
      populationPayoff populationGaussianLaw populationGaussianOne populationGaussianG
        populationGaussianH m σ r n' ≤
      populationPayoff populationGaussianLaw populationGaussianOne populationGaussianG
        populationGaussianH m σ r n)
    (hmin : ∀ r' ∈ populationDomain populationGaussianLaw (-populationGaussianH) KR,
      populationPayoff populationGaussianLaw populationGaussianOne populationGaussianG
        populationGaussianH m σ r n ≤
      populationPayoff populationGaussianLaw populationGaussianOne populationGaussianG
        populationGaussianH m σ r' n) :
    0 < ⟪populationGaussianG,n⟫_ℝ ∧
    (∀ᵐ z ∂populationGaussianLaw,
      1-(r z)⁻¹+n z+ ⟪populationGaussianOne,n⟫_ℝ +
        (σ * ⟪populationGaussianG,n⟫_ℝ /‖r‖)*r z+
        σ*‖n‖*z.2=0) ∧
    (∀ᵐ z ∂populationGaussianLaw,
      n z=max 0 (r z+ ⟪populationGaussianOne,r⟫_ℝ -m+
        σ*‖r‖*z.1)/(-σ * ⟪populationGaussianH,r⟫_ℝ /‖n‖)) := by
  let a := σ * ⟪populationGaussianG,n⟫_ℝ / ‖r‖
  let b := -σ * ⟪populationGaussianH,r⟫_ℝ / ‖n‖
  have hr := populationResourceEnergy_positive_ae populationGaussianLaw r hf
  have hr0 : r ≠ 0 := by
    intro hz
    have hzero := Lp.eq_zero_iff_ae_eq_zero.mp hz
    obtain ⟨z,hp,hz'⟩ := (hr.and hzero).exists
    exact (ne_of_gt hp) hz'
  have hq : 0 < ‖r‖ := norm_pos_iff.mpr hr0
  have ha : 0 ≤ a := div_nonneg (mul_nonneg hσ.le hn.2.2) (norm_nonneg r)
  have hb : 0 < b := by
    unfold b
    exact div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos hσ) hH) (norm_pos_iff.mpr hn0)
  have he := gaussianPopulation_resource_euler r n m σ KR hf hrB hH hmin
  obtain ⟨lam,hlam,hcomp,hnEq⟩ :=
    gaussianPopulation_consumer_euler r n m σ KN hσ hf hH hn hn0 hnB hmax
  have hc : 0 < σ*‖r‖+lam := add_pos_of_pos_of_nonneg (mul_pos hσ hq) hlam
  have hnMul : ∀ᵐ z ∂populationGaussianLaw,
      b*n z=max 0 (r z+ ⟪populationGaussianOne,r⟫_ℝ -m+(σ*‖r‖+lam)*z.1) := by
    filter_upwards [hnEq] with z hz
    change n z=max 0 (r z+ ⟪populationGaussianOne,r⟫_ℝ -m+(σ*‖r‖+lam)*z.1)/b at hz
    rw [hz]
    field_simp [hb.ne']
  have hG := gaussianPopulation_strict_correlation_of_euler r n a b (σ*‖r‖+lam)
    ⟪populationGaussianOne,r⟫_ℝ m ⟪populationGaussianOne,n⟫_ℝ (σ*‖n‖)
    ha hb hc hr he hnMul
  have h0 : lam=0 := (mul_eq_zero.mp hcomp).resolve_right hG.ne'
  rw [h0,add_zero] at hnEq
  exact ⟨hG,he,hnEq⟩


/-- The L2 supporting hyperplane for the logarithmic resource energy.
The gradient is represented by an actual L2 vector, not an extra axiom. -/
theorem populationEnergy_tangent {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (r x w : Lp ℝ 2 μ)
    (hr : populationResourceEnergy μ r ≠ ⊤)
    (hx : populationResourceEnergy μ x ≠ ⊤)
    (he : ∀ᵐ z ∂μ, 1-(r z)⁻¹ = -w z) :
    (populationResourceEnergy μ r).toReal - ⟪w,x-r⟫_ℝ ≤
      (populationResourceEnergy μ x).toReal := by
  obtain ⟨hir,her⟩ := populationResourceEnergy_integrable μ r hr
  obtain ⟨hix,hex⟩ := populationResourceEnergy_integrable μ x hx
  have hi := population_inner_mul_integrable μ w (x-r)
  have hpoint : ∀ᵐ z ∂μ, resourceCost (r z)-w z*(x-r : Lp ℝ 2 μ) z ≤
      resourceCost (x z) := by
    filter_upwards [populationResourceEnergy_positive_ae μ r hr,
      populationResourceEnergy_positive_ae μ x hx,he,Lp.coeFn_sub x r]
      with z hrz hxz hez hsub
    have h := resourceCost_tangent (x z) (r z) hxz hrz
    rw [hez] at h
    rw [hsub]
    change resourceCost (r z)-w z*(x z-r z)≤resourceCost (x z)
    nlinarith only [h]
  have h := integral_mono_ae (hir.sub hi) hix hpoint
  change (∫ z,resourceCost (r z)-w z*(x-r : Lp ℝ 2 μ) z ∂μ)≤
    ∫ z,resourceCost (x z) ∂μ at h
  rw [integral_sub hir hi,← population_inner_integral_mul,← her,← hex] at h
  exact h

/-- The exact signed invasion coefficient in (18)--(19). -/
noncomputable def populationSlackCoeff (r : Lp ℝ 2 populationGaussianLaw)
    (m σ : ℝ) : Lp ℝ 2 populationGaussianLaw :=
  r+(⟪populationGaussianOne,r⟫_ℝ-m) • populationGaussianOne+
    (σ*‖r‖) • populationGaussianG

theorem populationSlackCoeff_ae (r : Lp ℝ 2 populationGaussianLaw) (m σ : ℝ) :
    ∀ᵐ z ∂populationGaussianLaw,
      populationSlackCoeff r m σ z =
      r z+⟪populationGaussianOne,r⟫_ℝ-m+σ*‖r‖*z.1 := by
  let e := populationGaussianOne
  let g := populationGaussianG
  let u := ⟪e,r⟫_ℝ-m
  let t := σ*‖r‖
  filter_upwards [populationGaussianOne_ae,populationGaussianG_ae,
    Lp.coeFn_add r (u • e),Lp.coeFn_add (r+u • e) (t • g),
    Lp.coeFn_smul u e,Lp.coeFn_smul t g] with z he hg h1 h2 h3 h4
  change (r+u • e+t • g : Lp ℝ 2 populationGaussianLaw) z=_
  rw [h2]
  change (r+u • e : Lp ℝ 2 populationGaussianLaw) z+(t • g : Lp ℝ 2 populationGaussianLaw) z=_
  rw [h1,h4]
  change r z+(u • e : Lp ℝ 2 populationGaussianLaw) z+t*g z=_
  rw [h3]
  change r z+u*e z+t*g z=_
  change e z=1 at he
  change g z=z.1 at hg
  rw [he,hg]
  unfold u t e
  ring

/-- Construct the true nonnegative invasion slack from the consumer
Euler equation, with vector equality and pointwise complementarity. -/
theorem gaussianPopulation_slack_of_euler
    (r n : Lp ℝ 2 populationGaussianLaw) (m σ b : ℝ) (hb : 0 < b)
    (he : ∀ᵐ z ∂populationGaussianLaw,
      n z=max 0 (r z+⟪populationGaussianOne,r⟫_ℝ-m+σ*‖r‖*z.1)/b) :
    ∃ s ∈ populationPositiveCone populationGaussianLaw,
      populationSlackCoeff r m σ+s=b • n ∧
      (∀ᵐ z ∂populationGaussianLaw, n z*s z=0) ∧ ⟪n,s⟫_ℝ=0 := by
  let μ := populationGaussianLaw
  let c := populationSlackCoeff r m σ
  let s := populationPositivePart μ (-c)
  have hs : ∀ᵐ z ∂μ, s z=max 0 (-(c z)) := by
    filter_upwards [populationPositivePart_ae μ (-c),Lp.coeFn_neg c] with z h1 h2
    change s z=max 0 ((-c : Lp ℝ 2 μ) z) at h1
    rw [h1,h2]
    rfl
  have hn : ∀ᵐ z ∂μ, b*n z=max 0 (c z) := by
    filter_upwards [he,populationSlackCoeff_ae r m σ] with z h1 h2
    change c z=_ at h2
    rw [h2,h1]
    field_simp [hb.ne']
  have hc : c+s=b • n := by
    apply Lp.ext
    filter_upwards [hs,hn,Lp.coeFn_add c s,Lp.coeFn_smul b n] with z h1 h2 h3 h4
    rw [h3,h4]
    change c z+s z=b*n z
    rw [h1,h2]
    by_cases hz : 0 ≤ c z
    · rw [max_eq_right hz,max_eq_left (neg_nonpos.mpr hz),add_zero]
    · rw [max_eq_left (le_of_not_ge hz),max_eq_right (neg_nonneg.mpr (le_of_not_ge hz))]
      ring
  have hcomp : ∀ᵐ z ∂μ, n z*s z=0 := by
    filter_upwards [hs,hn] with z h1 h2
    rw [h1]
    by_cases hz : 0 ≤ c z
    · rw [max_eq_left (neg_nonpos.mpr hz),mul_zero]
    · rw [max_eq_left (le_of_not_ge hz)] at h2
      rw [(mul_eq_zero.mp h2).resolve_left hb.ne',zero_mul]
  refine ⟨s,populationPositivePart_positive μ (-c),hc,hcomp,?_⟩
  rw [population_inner_integral_mul]
  calc
    (∫ z,n z*s z ∂μ) = ∫ _ : ℝ × ℝ, (0 : ℝ) ∂μ := integral_congr_ae hcomp
    _ = 0 := by simp

/-- Quantitative Hilbert supporting inequality for the norm. The
nonnegative remainder will also be used for strong localization. -/
theorem population_norm_support_gap {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r x : E) (a : ℝ) (ha : 0 ≤ a) (hr : 0 < ‖r‖) :
    0 ≤ a*(‖r‖*‖x‖-⟪r,x⟫_ℝ) := by
  exact mul_nonneg ha (sub_nonneg.mpr (real_inner_le_norm r x))

/-- Signed population slack payoff on the finite-energy resource domain. -/
noncomputable def populationSignedSlackPayoff
    (r s n : Lp ℝ 2 populationGaussianLaw) (m σ : ℝ) : ℝ :=
  (populationResourceEnergy populationGaussianLaw r).toReal+
    ⟪n,populationSlackCoeff r m σ+s⟫_ℝ+
    σ*‖n‖*⟪populationGaussianH,r⟫_ℝ

/-- Equation (20) of PROOF.md: all signed multipliers are allowed,
and the optimum is attained at the consumer abundance. -/
theorem gaussianPopulation_signed_multiplier_saddle
    (r s n : Lp ℝ 2 populationGaussianLaw) (m σ b : ℝ)
    (hb : 0 ≤ b) (hd : -σ*⟪populationGaussianH,r⟫_ℝ=b*‖n‖)
    (hc : populationSlackCoeff r m σ+s=b • n) :
    (∀ y : Lp ℝ 2 populationGaussianLaw,
      populationSignedSlackPayoff r s y m σ ≤
      (populationResourceEnergy populationGaussianLaw r).toReal) ∧
    populationSignedSlackPayoff r s n m σ =
      (populationResourceEnergy populationGaussianLaw r).toReal := by
  have h := population_multiplier_saddle (populationSlackCoeff r m σ+s) n b
    (-σ*⟪populationGaussianH,r⟫_ℝ)
    (populationResourceEnergy populationGaussianLaw r).toReal hb hd hc
  constructor
  · intro y
    have hy := h.1 y
    unfold populationSignedSlackPayoff
    linarith only [hy]
  · have hy := h.2
    unfold populationSignedSlackPayoff
    linarith only [hy]


/-- L2 representation of the resource Euler coefficient. -/
noncomputable def populationResourceGradient
    (r n : Lp ℝ 2 populationGaussianLaw) (σ : ℝ) :
    Lp ℝ 2 populationGaussianLaw :=
  n+⟪populationGaussianOne,n⟫_ℝ • populationGaussianOne+
    (σ*⟪populationGaussianG,n⟫_ℝ/‖r‖) • r+
    (σ*‖n‖) • populationGaussianH

theorem populationResourceGradient_ae
    (r n : Lp ℝ 2 populationGaussianLaw) (σ : ℝ)
    (he : ∀ᵐ z ∂populationGaussianLaw,
      1-(r z)⁻¹+n z+⟪populationGaussianOne,n⟫_ℝ+
        (σ*⟪populationGaussianG,n⟫_ℝ/‖r‖)*r z+σ*‖n‖*z.2=0) :
    ∀ᵐ z ∂populationGaussianLaw, 1-(r z)⁻¹= -populationResourceGradient r n σ z := by
  let e := populationGaussianOne
  let h := populationGaussianH
  let v := ⟪e,n⟫_ℝ
  let a := σ*⟪populationGaussianG,n⟫_ℝ/‖r‖
  let t := σ*‖n‖
  filter_upwards [he,populationGaussianOne_ae,populationGaussianH_ae,
    Lp.coeFn_add n (v • e),Lp.coeFn_add (n+v • e) (a • r),
    Lp.coeFn_add (n+v • e+a • r) (t • h),
    Lp.coeFn_smul v e,Lp.coeFn_smul a r,Lp.coeFn_smul t h]
    with z hz he1 hh h1 h2 h3 h4 h5 h6
  change 1-(r z)⁻¹= -(n+v • e+a • r+t • h : Lp ℝ 2 populationGaussianLaw) z
  rw [h3]
  change 1-(r z)⁻¹= -((n+v • e+a • r : Lp ℝ 2 populationGaussianLaw) z+(t • h : Lp ℝ 2 populationGaussianLaw) z)
  rw [h2,h6]
  change 1-(r z)⁻¹= -((n+v • e : Lp ℝ 2 populationGaussianLaw) z+(a • r : Lp ℝ 2 populationGaussianLaw) z+t*h z)
  rw [h1,h5]
  change 1-(r z)⁻¹= -(n z+(v • e : Lp ℝ 2 populationGaussianLaw) z+a*r z+t*h z)
  rw [h4]
  change 1-(r z)⁻¹= -(n z+v*e z+a*r z+t*h z)
  change e z=1 at he1
  change h z=z.2 at hh
  rw [he1,hh]
  change 1-(r z)⁻¹+n z+v+a*r z+t*z.2=0 at hz
  linarith only [hz]

/-- Exact algebraic expansion of the population signed slack payoff. -/
theorem populationSignedSlackPayoff_expand
    (r s n : Lp ℝ 2 populationGaussianLaw) (m σ : ℝ) :
    populationSignedSlackPayoff r s n m σ =
      populationRealPayoff populationGaussianLaw populationGaussianOne
        populationGaussianG populationGaussianH m σ r n+⟪n,s⟫_ℝ := by
  unfold populationSignedSlackPayoff populationSlackCoeff populationRealPayoff
  simp only [inner_add_right,real_inner_smul_right]
  rw [real_inner_comm n populationGaussianOne,real_inner_comm n populationGaussianG]
  ring

/-- Global resource minimization with a quantitative norm-support gap,
on the full finite-energy domain rather than the sign-constrained domain.
This is the minimizing half of equation (21). -/
theorem gaussianPopulation_signed_resource_gap
    (r n x s : Lp ℝ 2 populationGaussianLaw) (m σ : ℝ)
    (hσ : 0 < σ) (hG : 0 < ⟪populationGaussianG,n⟫_ℝ)
    (hr : populationResourceEnergy populationGaussianLaw r ≠ ⊤)
    (hx : populationResourceEnergy populationGaussianLaw x ≠ ⊤)
    (hn : n ∈ populationPositiveCone populationGaussianLaw)
    (hs : s ∈ populationPositiveCone populationGaussianLaw)
    (he : ∀ᵐ z ∂populationGaussianLaw,
      1-(r z)⁻¹+n z+⟪populationGaussianOne,n⟫_ℝ+
        (σ*⟪populationGaussianG,n⟫_ℝ/‖r‖)*r z+σ*‖n‖*z.2=0) :
    populationSignedSlackPayoff r 0 n m σ+
      (σ*⟪populationGaussianG,n⟫_ℝ/‖r‖)*(‖r‖*‖x‖-⟪r,x⟫_ℝ)+⟪n,s⟫_ℝ
      ≤ populationSignedSlackPayoff x s n m σ := by
  let e := populationGaussianOne
  let g := populationGaussianG
  let h := populationGaussianH
  let w := populationResourceGradient r n σ
  let a := σ*⟪g,n⟫_ℝ/‖r‖
  have hq : 0 < ‖r‖ :=
    norm_pos_iff.mpr (populationResourceEnergy_nonzero populationGaussianLaw r hr)
  have hqa : a*‖r‖=σ*⟪g,n⟫_ℝ := by
    unfold a
    field_simp [hq.ne']
  have htan := populationEnergy_tangent populationGaussianLaw r x w hr hx
    (populationResourceGradient_ae r n σ he)
  have hi : ⟪w,x-r⟫_ℝ =
      ⟪n,x⟫_ℝ-⟪n,r⟫_ℝ+
      ⟪e,n⟫_ℝ *(⟪e,x⟫_ℝ-⟪e,r⟫_ℝ)+
      a*(⟪r,x⟫_ℝ-‖r‖^2)+σ*‖n‖*(⟪h,x⟫_ℝ-⟪h,r⟫_ℝ) := by
    change ⟪n+⟪e,n⟫_ℝ • e+a • r+(σ*‖n‖) • h,x-r⟫_ℝ=_
    simp only [inner_add_left,real_inner_smul_left,inner_sub_right,real_inner_self_eq_norm_sq]
    ring
  rw [hi] at htan
  rw [populationSignedSlackPayoff_expand,populationSignedSlackPayoff_expand,inner_zero_right,add_zero]
  change populationRealPayoff populationGaussianLaw e g h m σ r n+
    a*(‖r‖*‖x‖-⟪r,x⟫_ℝ)+⟪n,s⟫_ℝ ≤
      populationRealPayoff populationGaussianLaw e g h m σ x n+⟪n,s⟫_ℝ
  unfold populationRealPayoff
  have hqa1 : a*(‖r‖*‖x‖)=σ*⟪g,n⟫_ℝ *‖x‖ := by
    rw [← mul_assoc,hqa]
  have hqa2 : a*‖r‖^2=σ*⟪g,n⟫_ℝ *‖r‖ := by
    rw [pow_two,← mul_assoc,hqa]
  nlinarith only [htan,hqa1,hqa2]

/-- A genuine signed population saddle constructed from the two Euler
equations, including the slack and the exact value. No sign restriction
on competing multipliers or resource correlation is retained. -/
theorem gaussianPopulation_signed_slack_saddle
    (r n : Lp ℝ 2 populationGaussianLaw) (m σ : ℝ)
    (hσ : 0 < σ) (hG : 0 < ⟪populationGaussianG,n⟫_ℝ)
    (hH : ⟪populationGaussianH,r⟫_ℝ < 0)
    (hr : populationResourceEnergy populationGaussianLaw r ≠ ⊤)
    (hn : n ∈ populationPositiveCone populationGaussianLaw)
    (hn0 : n ≠ 0)
    (he : ∀ᵐ z ∂populationGaussianLaw,
      1-(r z)⁻¹+n z+⟪populationGaussianOne,n⟫_ℝ+
        (σ*⟪populationGaussianG,n⟫_ℝ/‖r‖)*r z+σ*‖n‖*z.2=0)
    (hN : ∀ᵐ z ∂populationGaussianLaw,
      n z=max 0 (r z+⟪populationGaussianOne,r⟫_ℝ-m+σ*‖r‖*z.1)/
        (-σ*⟪populationGaussianH,r⟫_ℝ/‖n‖)) :
    ∃ s ∈ populationPositiveCone populationGaussianLaw,
      (∀ᵐ z ∂populationGaussianLaw, n z*s z=0) ∧
      populationSignedSlackPayoff r s n m σ=(populationResourceEnergy populationGaussianLaw r).toReal ∧
      (∀ y : Lp ℝ 2 populationGaussianLaw,
        populationSignedSlackPayoff r s y m σ≤populationSignedSlackPayoff r s n m σ) ∧
      (∀ x u : Lp ℝ 2 populationGaussianLaw,
        populationResourceEnergy populationGaussianLaw x ≠ ⊤ →
        u ∈ populationPositiveCone populationGaussianLaw →
        populationSignedSlackPayoff r s n m σ≤populationSignedSlackPayoff x u n m σ) := by
  let b := -σ*⟪populationGaussianH,r⟫_ℝ/‖n‖
  have hp : 0 < ‖n‖ := norm_pos_iff.mpr hn0
  have hb : 0 < b := div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos hσ) hH) hp
  have hd : -σ*⟪populationGaussianH,r⟫_ℝ=b*‖n‖ := by
    unfold b
    field_simp [hp.ne']
  obtain ⟨s,hs,hc,hcomp,hzero⟩ := gaussianPopulation_slack_of_euler r n m σ b hb hN
  have hmax := gaussianPopulation_signed_multiplier_saddle r s n m σ b hb.le hd hc
  refine ⟨s,hs,hcomp,hmax.2,?_,?_⟩
  · intro y
    rw [hmax.2]
    exact hmax.1 y
  · intro x u hx hu
    have hgap := gaussianPopulation_signed_resource_gap r n x u m σ hσ hG hr hx hn hu he
    have ha : 0 ≤ σ*⟪populationGaussianG,n⟫_ℝ/‖r‖ :=
      div_nonneg (mul_nonneg hσ.le hG.le) (norm_nonneg r)
    have hq := population_norm_support_gap r x _ ha
      (norm_pos_iff.mpr (populationResourceEnergy_nonzero populationGaussianLaw r hr))
    have hpos := population_inner_nonneg populationGaussianLaw n u hn hu
    have heq : populationSignedSlackPayoff r s n m σ=populationSignedSlackPayoff r 0 n m σ := by
      rw [populationSignedSlackPayoff_expand,populationSignedSlackPayoff_expand,hzero,inner_zero_right]
    rw [heq]
    linarith only [hgap,hq,hpos]


/-- A continuous graph over the second coordinate has zero mass under
the actual independent standard Gaussian pair. -/
theorem populationGaussian_graph_null (f : ℝ → ℝ) (hf : Continuous f) :
    ∀ᵐ z ∂populationGaussianLaw, z.1 ≠ f z.2 := by
  let γ := gaussianReal 0 1
  let S : Set (ℝ × ℝ) := {z | z.1 = f z.2}
  have hm : MeasurableSet S :=
    (isClosed_eq continuous_fst (hf.comp continuous_snd)).measurableSet
  letI : NullSingletonClass γ := nullSingletonClass_gaussianReal (by norm_num : (1 : NNReal) ≠ 0)
  have hz : (γ.prod γ) S=0 := by
    rw [Measure.prod_apply_symm hm]
    have hsec : ∀ y : ℝ, (fun x : ℝ => (x,y)) ⁻¹' S = {f y} := by
      intro y
      ext x
      rfl
    simp only [hsec,measure_singleton,lintegral_zero]
  change ∀ᵐ z ∂γ.prod γ, z.1 ≠ f z.2
  rw [ae_iff]
  simpa only [not_ne_iff] using hz

/-- The zero abundance / zero slack boundary is null. The proof gives
the measurable graph explicitly using the unique positive quadratic
root of the resource Euler equation at zero abundance (equation 29). -/
theorem gaussianPopulation_zero_boundary_null
    (r n s : Lp ℝ 2 populationGaussianLaw) (a c u m v t : ℝ)
    (ha : 0 < a) (hc : 0 < c)
    (hr : ∀ᵐ z ∂populationGaussianLaw, 0 < r z)
    (he : ∀ᵐ z ∂populationGaussianLaw,
      1-(r z)⁻¹+n z+v+a*r z+t*z.2=0)
    (hs : ∀ᵐ z ∂populationGaussianLaw, n z=0 → s z=0 →
      r z+u-m+c*z.1=0) :
    ∀ᵐ z ∂populationGaussianLaw, ¬(n z=0 ∧ s z=0) := by
  let D : ℝ → ℝ := fun y => 1+v+t*y
  let R : ℝ → ℝ := fun y => (Real.sqrt ((D y)^2+4*a)-D y)/(2*a)
  let f : ℝ → ℝ := fun y => (m-u-R y)/c
  have hD : Continuous D := by unfold D; fun_prop
  have hR : Continuous R := by unfold R; fun_prop
  have hf : Continuous f := by unfold f; fun_prop
  filter_upwards [hr,he,hs,populationGaussian_graph_null f hf] with z hz hez hsz hg
  rintro ⟨hn0,hs0⟩
  have hpol := hsz hn0 hs0
  have hInv : (r z)⁻¹*r z=1 := inv_mul_cancel₀ hz.ne'
  have hI : 0 < (r z)⁻¹ := inv_pos.mpr hz
  rw [hn0] at hez
  have hDval : D z.2 + a*r z=(r z)⁻¹ := by
    unfold D
    linarith only [hez]
  have hQ : a*(r z)^2+D z.2*r z=1 := by
    calc
      _ = (D z.2+a*r z)*r z := by ring
      _ = 1 := by rw [hDval,hInv]
  have hp : 0 < 2*a*r z+D z.2 := by
    linarith only [hDval,hI,mul_pos ha hz]
  have hsq : (2*a*r z+D z.2)^2=(D z.2)^2+4*a := by
    nlinarith only [congrArg (fun x : ℝ => 4*a*x) hQ]
  have hsqrt : Real.sqrt ((D z.2)^2+4*a)=2*a*r z+D z.2 := by
    rw [← hsq,Real.sqrt_sq hp.le]
  have hroot : r z=R z.2 := by
    unfold R
    rw [hsqrt]
    field_simp [ha.ne']
    <;> ring
  apply hg
  unfold f
  apply (eq_div_iff hc.ne').mpr
  rw [← hroot]
  linarith only [hpol]


/-- The mean of an actual Gaussian L2 vector, expressed by its
inner product with the constant-one vector. -/
theorem populationGaussian_mean_integral (x : Lp ℝ 2 populationGaussianLaw) :
    ⟪populationGaussianOne,x⟫_ℝ=∫ z,x z ∂populationGaussianLaw := by
  rw [population_inner_integral_mul]
  apply integral_congr_ae
  filter_upwards [populationGaussianOne_ae] with z hz
  rw [hz]
  simp

/-- Exact resource Euler equation integrated after multiplication by
the resource. This avoids requiring any separate reciprocal moment. -/
theorem gaussianPopulation_resource_inner_balance
    (r n : Lp ℝ 2 populationGaussianLaw) (σ : ℝ)
    (hr : populationResourceEnergy populationGaussianLaw r ≠ ⊤)
    (he : ∀ᵐ z ∂populationGaussianLaw,
      1-(r z)⁻¹+n z+⟪populationGaussianOne,n⟫_ℝ+
        (σ*⟪populationGaussianG,n⟫_ℝ/‖r‖)*r z+σ*‖n‖*z.2=0) :
    ⟪populationResourceGradient r n σ,r⟫_ℝ=1-⟪populationGaussianOne,r⟫_ℝ := by
  have hi : Integrable r populationGaussianLaw := (Lp.memLp r).integrable (by norm_num)
  rw [population_inner_integral_mul,populationGaussian_mean_integral]
  have hpoint : (fun z => populationResourceGradient r n σ z*r z) =ᵐ[populationGaussianLaw]
      (fun z => 1-r z) := by
    filter_upwards [populationResourceGradient_ae r n σ he,
      populationResourceEnergy_positive_ae populationGaussianLaw r hr] with z hz hp
    have hi := inv_mul_cancel₀ hp.ne'
    have h := congrArg (fun y : ℝ => y*r z) hz
    change (1-(r z)⁻¹)*r z=(-populationResourceGradient r n σ z)*r z at h
    nlinarith only [h,hi]
  rw [integral_congr_ae hpoint,integral_sub (integrable_const 1) hi,integral_const]
  simp

/-- The population mass balance (31), obtained from both actual
Euler equations and complementarity, not assumed as a new constraint. -/
theorem gaussianPopulation_mass_balance
    (r n s : Lp ℝ 2 populationGaussianLaw) (m σ b : ℝ)
    (hr : populationResourceEnergy populationGaussianLaw r ≠ ⊤)
    (he : ∀ᵐ z ∂populationGaussianLaw,
      1-(r z)⁻¹+n z+⟪populationGaussianOne,n⟫_ℝ+
        (σ*⟪populationGaussianG,n⟫_ℝ/‖r‖)*r z+σ*‖n‖*z.2=0)
    (hc : populationSlackCoeff r m σ+s=b • n)
    (hzero : ⟪n,s⟫_ℝ=0)
    (hd : -σ*⟪populationGaussianH,r⟫_ℝ=b*‖n‖) :
    ⟪populationGaussianOne,r⟫_ℝ-1+m*⟪populationGaussianOne,n⟫_ℝ=0 := by
  let e := populationGaussianOne
  let g := populationGaussianG
  let h := populationGaussianH
  let a := σ*⟪g,n⟫_ℝ/‖r‖
  have hq : 0 < ‖r‖ :=
    norm_pos_iff.mpr (populationResourceEnergy_nonzero populationGaussianLaw r hr)
  have hqa : a*‖r‖^2=σ*⟪g,n⟫_ℝ *‖r‖ := by
    unfold a
    field_simp [hq.ne']
    <;> ring
  have hR := gaussianPopulation_resource_inner_balance r n σ hr he
  change ⟪n+⟪e,n⟫_ℝ • e+a • r+(σ*‖n‖) • h,r⟫_ℝ=1-⟪e,r⟫_ℝ at hR
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at hR
  rw [hqa] at hR
  have hN := congrArg (fun x : Lp ℝ 2 populationGaussianLaw => ⟪n,x⟫_ℝ) hc
  change ⟪n,r+(⟪e,r⟫_ℝ-m) • e+(σ*‖r‖) • g+s⟫_ℝ=⟪n,b • n⟫_ℝ at hN
  simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hzero,add_zero] at hN
  rw [real_inner_comm e n,real_inner_comm g n] at hN
  change -σ*⟪h,r⟫_ℝ=b*‖n‖ at hd
  have hD := congrArg (fun x : ℝ => x*‖n‖) hd
  change ⟪e,r⟫_ℝ-1+m*⟪e,n⟫_ℝ=0
  nlinarith only [hR,hN,hD]

/-- The fixed-population limiting support is exactly complementary:
both abundance and slack positive is impossible, and both zero is
excluded by the Gaussian-null boundary theorem. -/
theorem gaussianPopulation_support_complement
    (n s : Lp ℝ 2 populationGaussianLaw)
    (hn : n ∈ populationPositiveCone populationGaussianLaw)
    (hs : s ∈ populationPositiveCone populationGaussianLaw)
    (hcomp : ∀ᵐ z ∂populationGaussianLaw, n z*s z=0)
    (hnull : ∀ᵐ z ∂populationGaussianLaw, ¬(n z=0 ∧ s z=0)) :
    ∀ᵐ z ∂populationGaussianLaw, (0 < n z ↔ ¬ 0 < s z) := by
  filter_upwards [hn,hs,hcomp,hnull] with z h1 h2 h3 h4
  constructor
  · intro hnz hsz
    exact (ne_of_gt (mul_pos hnz hsz)) h3
  · intro hsz
    have hs0 : s z=0 := le_antisymm (le_of_not_gt hsz) h2
    exact lt_of_le_of_ne h1 (Ne.symm (fun hn0 => h4 ⟨hn0,hs0⟩))


/-- The logarithmic Bregman divergence controls the square-root ratio.
This bound is global on the positive half-line. -/
theorem resource_ratio_sqrt_gap (y : ℝ) (hy : 0 < y) :
    (Real.sqrt y-1)^2≤y-1-Real.log y := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hy)
  rw [Real.log_sqrt hy.le] at h
  nlinarith only [h,Real.sq_sqrt hy.le]

/-- An arbitrary positive tangent point for the scalar log ratio. -/
theorem resource_ratio_tangent (x r w k : ℝ) (hx : 0 < x) (hr : 0 < r)
    (hk : 0 < k) (hw : 1-r⁻¹ = -w) :
    (1-k⁻¹)*(1+w)*x-Real.log k≤resourceCost x-resourceCost r+w*(x-r) := by
  have h := Real.log_le_sub_one_of_pos (div_pos (div_pos hx hr) hk)
  rw [Real.log_div (div_ne_zero hx.ne' hr.ne') hk.ne',Real.log_div hx.ne' hr.ne'] at h
  have hwr : 1+w=r⁻¹ := by linarith only [hw]
  have hi : r⁻¹*r=1 := inv_mul_cancel₀ hr.ne'
  have h1 : w*r=1-r := by
    have hh := congrArg (fun z : ℝ => z*r) hwr
    change (1+w)*r=r⁻¹*r at hh
    nlinarith only [hh,hi]
  have hprod : (1+w)*x=r⁻¹*x := congrArg (fun z : ℝ => z*x) hwr
  rw [hwr]
  unfold resourceCost
  simp only [div_eq_mul_inv] at h
  nlinarith only [h,h1,hprod]

/-- A quantitative energy tangent bound using the mean resource ratio.
No transport or compactness is needed for this deterministic estimate. -/
theorem populationEnergy_ratio_gap
    (r x w : Lp ℝ 2 populationGaussianLaw)
    (hr : populationResourceEnergy populationGaussianLaw r ≠ ⊤)
    (hx : populationResourceEnergy populationGaussianLaw x ≠ ⊤)
    (he : ∀ᵐ z ∂populationGaussianLaw, 1-(r z)⁻¹ = -w z) :
    let M := ⟪populationGaussianOne+w,x⟫_ℝ
    0 < M ∧ (Real.sqrt M-1)^2≤
      (populationResourceEnergy populationGaussianLaw x).toReal-
        (populationResourceEnergy populationGaussianLaw r).toReal+⟪w,x-r⟫_ℝ := by
  let μ := populationGaussianLaw
  let u := populationGaussianOne+w
  let M := ⟪u,x⟫_ℝ
  have hu : ∀ᵐ z ∂μ, u z=(r z)⁻¹ := by
    filter_upwards [he,populationGaussianOne_ae,Lp.coeFn_add populationGaussianOne w] with z h1 h2 h3
    change u z=_ 
    rw [h3]
    change populationGaussianOne z+w z=(r z)⁻¹
    rw [h2]
    linarith only [h1]
  have hi := population_inner_mul_integrable μ u x
  have hpos : ∀ᵐ z ∂μ, 0 < u z*x z := by
    filter_upwards [hu,populationResourceEnergy_positive_ae μ r hr,
      populationResourceEnergy_positive_ae μ x hx] with z h1 h2 h3
    rw [h1]
    exact mul_pos (inv_pos.mpr h2) h3
  have hM : 0 < M := by
    by_contra! hle
    have hn : ∀ᵐ z ∂μ, 0 ≤ u z*x z := hpos.mono (fun _ h => h.le)
    have hz : (∫ z,u z*x z ∂μ)=0 := by
      apply le_antisymm _ (integral_nonneg_of_ae hn)
      rw [← population_inner_integral_mul]
      exact hle
    have hae := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz
    obtain ⟨z,hz1,hz2⟩ := (hpos.and hae).exists
    exact (ne_of_gt hz1) hz2
  obtain ⟨hir,her⟩ := populationResourceEnergy_integrable μ r hr
  obtain ⟨hix,hex⟩ := populationResourceEnergy_integrable μ x hx
  have hwi := population_inner_mul_integrable μ w (x-r)
  have hpoint : ∀ᵐ z ∂μ,
      (1-M⁻¹)*(u z*x z)-Real.log M≤
        resourceCost (x z)-resourceCost (r z)+w z*(x-r : Lp ℝ 2 μ) z := by
    filter_upwards [populationResourceEnergy_positive_ae μ r hr,
      populationResourceEnergy_positive_ae μ x hx,he,hu,Lp.coeFn_sub x r]
      with z hrz hxz h1 h2 h3
    have h := resource_ratio_tangent (x z) (r z) (w z) M hxz hrz hM h1
    rw [h2,h3]
    change (1-M⁻¹)*((r z)⁻¹*x z)-Real.log M≤
      resourceCost (x z)-resourceCost (r z)+w z*(x z-r z)
    have hw : 1+w z=(r z)⁻¹ := by linarith only [h1]
    rw [hw] at h
    nlinarith only [h]
  have hL : Integrable (fun z => (1-M⁻¹)*(u z*x z)-Real.log M) μ :=
    (hi.const_mul _).sub (integrable_const _)
  have h12 : Integrable (fun z => resourceCost (x z)-resourceCost (r z)) μ := hix.sub hir
  have hR : Integrable (fun z => resourceCost (x z)-resourceCost (r z)+
      w z*(x-r : Lp ℝ 2 μ) z) μ := h12.add hwi
  have h := integral_mono_ae hL hR hpoint
  rw [integral_sub (hi.const_mul _) (integrable_const _),integral_const_mul,integral_const,
    integral_add h12 hwi,integral_sub hix hir,
    ← population_inner_integral_mul μ u x,← population_inner_integral_mul μ w (x-r),← her,← hex] at h
  simp at h
  change (1-M⁻¹)*M≤(populationResourceEnergy μ x).toReal-
    (populationResourceEnergy μ r).toReal+⟪w,x-r⟫_ℝ+Real.log M at h
  have hiM : M⁻¹*M=1 := inv_mul_cancel₀ hM.ne'
  change 0 < M ∧ (Real.sqrt M-1)^2≤_
  refine ⟨hM,?_⟩
  have hh := resource_ratio_sqrt_gap M hM
  nlinarith only [h,hiM,hh]

/-- A ray-localization inequality anchored by a continuous linear
functional. It works uniformly in Hilbert spaces, including the
normalized finite sample spaces. -/
theorem population_ray_anchor_bound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r x u : E) (hr : 0 < ‖r‖) (hu : ⟪u,r⟫_ℝ=1) :
    ‖x-r‖≤(1+‖r‖*‖u‖)*‖x-(‖x‖/‖r‖) • r‖+
      ‖r‖*|⟪u,x⟫_ℝ-1| := by
  let k := ‖x‖/‖r‖
  let d := x-k • r
  have hInner : ⟪u,d⟫_ℝ=⟪u,x⟫_ℝ-k := by
    unfold d
    rw [inner_sub_right,real_inner_smul_right,hu,mul_one]
  have hC := abs_real_inner_le_norm u d
  rw [hInner] at hC
  have hk : |k-1|≤‖u‖*‖d‖+|⟪u,x⟫_ℝ-1| := by
    calc
      _ = |-(⟪u,x⟫_ℝ-k)+(⟪u,x⟫_ℝ-1)| := by congr 1; ring
      _ ≤ |-(⟪u,x⟫_ℝ-k)|+|⟪u,x⟫_ℝ-1| := abs_add_le _ _
      _ ≤ _ := by rw [abs_neg]; exact add_le_add hC le_rfl
  have he : x-r=d+(k-1) • r := by unfold d; module
  calc
    ‖x-r‖≤‖d‖+‖(k-1) • r‖ := by rw [he]; exact norm_add_le _ _
    _ = ‖d‖+|k-1| * ‖r‖ := by rw [norm_smul,Real.norm_eq_abs]
    _ ≤ ‖d‖+(‖u‖*‖d‖+|⟪u,x⟫_ℝ-1|)*‖r‖ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hk (norm_nonneg r))
    _ = _ := by change _=(1+‖r‖*‖u‖)*‖d‖+‖r‖*|⟪u,x⟫_ℝ-1|; ring


/-- The actual Gaussian population solution with all Euler equations,
signed slack saddle inequalities and complementary support included.
This structure records proved properties, not axioms of the model. -/
structure GaussianPopulationSolution (m σ : ℝ) where
  r : Lp ℝ 2 populationGaussianLaw
  n : Lp ℝ 2 populationGaussianLaw
  s : Lp ℝ 2 populationGaussianLaw
  energy_finite : populationResourceEnergy populationGaussianLaw r ≠ ⊤
  consumer_pos : n ∈ populationPositiveCone populationGaussianLaw
  slack_pos : s ∈ populationPositiveCone populationGaussianLaw
  consumer_nonzero : n ≠ 0
  G_pos : 0 < ⟪populationGaussianG,n⟫_ℝ
  H_neg : ⟪populationGaussianH,r⟫_ℝ < 0
  resource_euler : ∀ᵐ z ∂populationGaussianLaw,
    1-(r z)⁻¹+n z+⟪populationGaussianOne,n⟫_ℝ+
      (σ*⟪populationGaussianG,n⟫_ℝ/‖r‖)*r z+σ*‖n‖*z.2=0
  consumer_euler : ∀ᵐ z ∂populationGaussianLaw,
    n z=max 0 (r z+⟪populationGaussianOne,r⟫_ℝ-m+σ*‖r‖*z.1)/
      (-σ*⟪populationGaussianH,r⟫_ℝ/‖n‖)
  slack_eq : populationSlackCoeff r m σ+s=(-σ*⟪populationGaussianH,r⟫_ℝ/‖n‖) • n
  complementary : ∀ᵐ z ∂populationGaussianLaw, n z*s z=0
  complementary_inner : ⟪n,s⟫_ℝ=0
  value_eq : populationSignedSlackPayoff r s n m σ=(populationResourceEnergy populationGaussianLaw r).toReal
  max_signed : ∀ y : Lp ℝ 2 populationGaussianLaw,
    populationSignedSlackPayoff r s y m σ≤populationSignedSlackPayoff r s n m σ
  min_resource : ∀ x u : Lp ℝ 2 populationGaussianLaw,
    populationResourceEnergy populationGaussianLaw x ≠ ⊤ →
    u ∈ populationPositiveCone populationGaussianLaw →
    populationSignedSlackPayoff r s n m σ≤populationSignedSlackPayoff x u n m σ

/-- Unconditional existence of the actual Gaussian population solution
for every sufficiently small fixed positive disorder strength and
0<m<2. The resource radius is uniform in sigma. The other two
radii are strictly inactive at the resulting saddle. -/
theorem gaussianPopulation_exists_signed_solution (m : ℝ) (hm : 0 < m) (hm2 : m < 2) :
    ∃ KR ≥ 1, ∃ σ0 > 0, ∀ σ, 0 < σ → σ < σ0 →
      ∃ KN > 0, ∃ KS > 0, ∃ p : GaussianPopulationSolution m σ,
        ‖p.r‖ < KR ∧ ‖p.n‖ < KN ∧ ‖p.s‖ < KS := by
  obtain ⟨KR,hKR,σ0,hσ0,h⟩ := gaussianPopulation_exists_normInterior_saddle_ge_one m hm
  refine ⟨KR,hKR,σ0,hσ0,?_⟩
  intro σ hσ hs
  obtain ⟨KN,hKN,r,hr,n,hn,hf,hrB,hnB,hmax,hmin⟩ := h σ hσ hs
  have hn0 := gaussianPopulation_saddle_consumer_nonzero m σ KR KN hm2 hKR hKN r n hf hmax hmin
  have hHle : ⟪populationGaussianH,r⟫_ℝ≤0 := by
    have hh := hr.2.2
    rw [inner_neg_left] at hh
    linarith only [hh]
  have hH := gaussianPopulation_saddle_H_strict m σ KN hm hσ r n hr.1 hf hHle hn hnB hmax
  obtain ⟨hG,hR,hN⟩ := gaussianPopulation_euler_no_multiplier r n m σ KR KN hσ hf hrB hH hn hn0 hnB hmax hmin
  let b := -σ*⟪populationGaussianH,r⟫_ℝ/‖n‖
  have hp : 0 < ‖n‖ := norm_pos_iff.mpr hn0
  have hb : 0 < b := div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos hσ) hH) hp
  have hd : -σ*⟪populationGaussianH,r⟫_ℝ=b*‖n‖ := by
    unfold b
    field_simp [hp.ne']
  obtain ⟨s,hsPos,hc,hcomp,hzero⟩ := gaussianPopulation_slack_of_euler r n m σ b hb hN
  have hMax := gaussianPopulation_signed_multiplier_saddle r s n m σ b hb.le hd hc
  have hmin' : ∀ x u : Lp ℝ 2 populationGaussianLaw,
      populationResourceEnergy populationGaussianLaw x ≠ ⊤ →
      u ∈ populationPositiveCone populationGaussianLaw →
      populationSignedSlackPayoff r s n m σ≤populationSignedSlackPayoff x u n m σ := by
    intro x u hx hu
    have hgap := gaussianPopulation_signed_resource_gap r n x u m σ hσ hG hf hx hn.1 hu hR
    have ha : 0 ≤ σ*⟪populationGaussianG,n⟫_ℝ/‖r‖ :=
      div_nonneg (mul_nonneg hσ.le hG.le) (norm_nonneg r)
    have hq := population_norm_support_gap r x _ ha
      (norm_pos_iff.mpr (populationResourceEnergy_nonzero populationGaussianLaw r hf))
    have hpos := population_inner_nonneg populationGaussianLaw n u hn.1 hu
    have heq : populationSignedSlackPayoff r s n m σ=populationSignedSlackPayoff r 0 n m σ := by
      rw [populationSignedSlackPayoff_expand,populationSignedSlackPayoff_expand,hzero,inner_zero_right]
    rw [heq]
    linarith only [hgap,hq,hpos]
  let p : GaussianPopulationSolution m σ :=
    { r := r, n := n, s := s, energy_finite := hf,
      consumer_pos := hn.1, slack_pos := hsPos, consumer_nonzero := hn0,
      G_pos := hG, H_neg := hH, resource_euler := hR, consumer_euler := hN,
      slack_eq := hc, complementary := hcomp, complementary_inner := hzero,
      value_eq := hMax.2,
      max_signed := fun y => (hMax.1 y).trans_eq hMax.2.symm,
      min_resource := hmin' }
  exact ⟨KN,hKN,‖s‖+1,by positivity,p,hrB,hnB,by change ‖s‖<‖s‖+1; linarith⟩

/-- The actual population solution has no ambiguous zero boundary. -/
theorem GaussianPopulationSolution.zero_boundary_null {m σ : ℝ}
    (p : GaussianPopulationSolution m σ) (hσ : 0 < σ) :
    ∀ᵐ z ∂populationGaussianLaw, ¬(p.n z=0 ∧ p.s z=0) := by
  have hq : 0 < ‖p.r‖ :=
    norm_pos_iff.mpr (populationResourceEnergy_nonzero _ p.r p.energy_finite)
  have ha : 0 < σ*⟪populationGaussianG,p.n⟫_ℝ/‖p.r‖ :=
    div_pos (mul_pos hσ p.G_pos) hq
  have hc : 0 < σ*‖p.r‖ := mul_pos hσ hq
  have heq : (populationSlackCoeff p.r m σ+p.s : Lp ℝ 2 populationGaussianLaw) =ᵐ[populationGaussianLaw]
      ((-σ*⟪populationGaussianH,p.r⟫_ℝ/‖p.n‖) • p.n : Lp ℝ 2 populationGaussianLaw) := by
    rw [p.slack_eq]
  have hslack : ∀ᵐ z ∂populationGaussianLaw, p.n z=0 → p.s z=0 →
      p.r z+⟪populationGaussianOne,p.r⟫_ℝ-m+(σ*‖p.r‖)*z.1=0 := by
    let b := -σ*⟪populationGaussianH,p.r⟫_ℝ/‖p.n‖
    filter_upwards [heq,populationSlackCoeff_ae p.r m σ,
      Lp.coeFn_add (populationSlackCoeff p.r m σ) p.s,Lp.coeFn_smul b p.n]
      with z h1 h2 h3 h4
    intro hn hs
    change (populationSlackCoeff p.r m σ+p.s : Lp ℝ 2 populationGaussianLaw) z=
      (b • p.n : Lp ℝ 2 populationGaussianLaw) z at h1
    rw [h3,h4] at h1
    change populationSlackCoeff p.r m σ z+p.s z=b*p.n z at h1
    rw [h2,hn,hs,mul_zero,add_zero] at h1
    exact h1
  exact gaussianPopulation_zero_boundary_null p.r p.n p.s _ _ _ m _ _ ha hc
    (populationResourceEnergy_positive_ae _ p.r p.energy_finite) p.resource_euler hslack


/-- Exact decomposition into the logarithmic Bregman divergence,
the norm-support deficit and slack pairing. This strengthens the
global minimizing inequality for localization. -/
theorem GaussianPopulationSolution.resource_gap_decomposition {m σ : ℝ}
    (p : GaussianPopulationSolution m σ) (hσ : 0 < σ)
    (x s : Lp ℝ 2 populationGaussianLaw) :
    let a := σ*⟪populationGaussianG,p.n⟫_ℝ/‖p.r‖
    let w := populationResourceGradient p.r p.n σ
    populationSignedSlackPayoff x s p.n m σ-populationSignedSlackPayoff p.r p.s p.n m σ =
      ((populationResourceEnergy populationGaussianLaw x).toReal-
        (populationResourceEnergy populationGaussianLaw p.r).toReal+⟪w,x-p.r⟫_ℝ)+
      a*(‖p.r‖*‖x‖-⟪p.r,x⟫_ℝ)+⟪p.n,s⟫_ℝ := by
  let r := p.r
  let n := p.n
  let e := populationGaussianOne
  let g := populationGaussianG
  let h := populationGaussianH
  let a := σ*⟪g,n⟫_ℝ/‖r‖
  let w := populationResourceGradient r n σ
  have hq : 0 < ‖r‖ :=
    norm_pos_iff.mpr (populationResourceEnergy_nonzero populationGaussianLaw r p.energy_finite)
  have hqa : a*‖r‖=σ*⟪g,n⟫_ℝ := by
    unfold a
    field_simp [hq.ne']
  have hi : ⟪w,x-r⟫_ℝ =
      ⟪n,x⟫_ℝ-⟪n,r⟫_ℝ+
      ⟪e,n⟫_ℝ * (⟪e,x⟫_ℝ-⟪e,r⟫_ℝ)+
      a*(⟪r,x⟫_ℝ-‖r‖^2)+σ*‖n‖*(⟪h,x⟫_ℝ-⟪h,r⟫_ℝ) := by
    change ⟪n+⟪e,n⟫_ℝ • e+a • r+(σ*‖n‖) • h,x-r⟫_ℝ=_
    simp only [inner_add_left,real_inner_smul_left,inner_sub_right,real_inner_self_eq_norm_sq]
    ring
  have hqa1 : a*(‖r‖*‖x‖)=σ*⟪g,n⟫_ℝ * ‖x‖ := by
    rw [← mul_assoc,hqa]
  have hqa2 : a*‖r‖^2=σ*⟪g,n⟫_ℝ * ‖r‖ := by
    rw [pow_two,← mul_assoc,hqa]
  change populationSignedSlackPayoff x s n m σ-populationSignedSlackPayoff r p.s n m σ=
    ((populationResourceEnergy populationGaussianLaw x).toReal-
      (populationResourceEnergy populationGaussianLaw r).toReal+⟪w,x-r⟫_ℝ)+
    a*(‖r‖*‖x‖-⟪r,x⟫_ℝ)+⟪n,s⟫_ℝ
  rw [populationSignedSlackPayoff_expand,populationSignedSlackPayoff_expand]
  have hzero : ⟪n,p.s⟫_ℝ=0 := p.complementary_inner
  rw [hzero,hi]
  unfold populationRealPayoff
  change _=_
  nlinarith only [hqa1,hqa2]

/-- The reciprocal L2 vector anchors the resource ray at scale one. -/
theorem GaussianPopulationSolution.reciprocal_anchor {m σ : ℝ}
    (p : GaussianPopulationSolution m σ) :
    ⟪populationGaussianOne+populationResourceGradient p.r p.n σ,p.r⟫_ℝ=1 := by
  rw [inner_add_left,gaussianPopulation_resource_inner_balance p.r p.n σ p.energy_finite p.resource_euler]
  ring

/-- Uniform quantitative control of the resource coordinate in the
forward orientation. The estimate needs only bounded norms and the
signed saddle gap, not weak compactness of a sequence. -/
theorem GaussianPopulationSolution.forward_resource_bound {m σ : ℝ}
    (p : GaussianPopulationSolution m σ) (hσ : 0 < σ)
    (x s : Lp ℝ 2 populationGaussianLaw) (K : ℝ) (hK : 0 ≤ K)
    (hxB : ‖x‖≤K)
    (hx : populationResourceEnergy populationGaussianLaw x ≠ ⊤)
    (hs : s ∈ populationPositiveCone populationGaussianLaw) :
    let Δ := populationSignedSlackPayoff x s p.n m σ-populationSignedSlackPayoff p.r p.s p.n m σ
    let a := σ*⟪populationGaussianG,p.n⟫_ℝ/‖p.r‖
    let u := populationGaussianOne+populationResourceGradient p.r p.n σ
    0 ≤ Δ ∧ ‖x-p.r‖≤
      (1+‖p.r‖*‖u‖)*Real.sqrt (2*K*Δ/(a*‖p.r‖))+
      ‖p.r‖*(Real.sqrt (‖u‖*K)+1)*Real.sqrt Δ := by
  let r := p.r
  let n := p.n
  let w := populationResourceGradient r n σ
  let u := populationGaussianOne+w
  let a := σ*⟪populationGaussianG,n⟫_ℝ/‖r‖
  let Δ := populationSignedSlackPayoff x s n m σ-populationSignedSlackPayoff r p.s n m σ
  let D := (populationResourceEnergy populationGaussianLaw x).toReal-
    (populationResourceEnergy populationGaussianLaw r).toReal+⟪w,x-r⟫_ℝ
  let M := ⟪u,x⟫_ℝ
  have hq : 0 < ‖r‖ := norm_pos_iff.mpr (populationResourceEnergy_nonzero _ r p.energy_finite)
  have ha : 0 < a := div_pos (mul_pos hσ p.G_pos) hq
  have hdecomp := p.resource_gap_decomposition hσ x s
  change Δ=D+a*(‖r‖*‖x‖-⟪r,x⟫_ℝ)+⟪n,s⟫_ℝ at hdecomp
  have hrat := populationEnergy_ratio_gap r x w p.energy_finite hx
    (populationResourceGradient_ae r n σ p.resource_euler)
  change 0 < M ∧ (Real.sqrt M-1)^2≤D at hrat
  have hD : 0 ≤ D := (sq_nonneg _).trans hrat.2
  have hnorm := population_norm_support_gap r x a ha.le hq
  have hslack := population_inner_nonneg populationGaussianLaw n s p.consumer_pos hs
  have hΔ : 0 ≤ Δ := by linarith only [hdecomp,hD,hnorm,hslack]
  have hB : (Real.sqrt M-1)^2≤Δ := by linarith only [hrat.2,hdecomp,hnorm,hslack]
  have hN : a*(‖r‖*‖x‖-⟪r,x⟫_ℝ)≤Δ := by linarith only [hdecomp,hD,hslack]
  have hden := mul_pos ha hq
  have hδ : ‖x‖-⟪r,x⟫_ℝ/‖r‖≤Δ/(a*‖r‖) := by
    apply (le_div_iff₀ hden).mpr
    have he : (‖x‖-⟪r,x⟫_ℝ/‖r‖)*(a*‖r‖)=a*(‖r‖*‖x‖-⟪r,x⟫_ℝ) := by
      field_simp [hq.ne']
      <;> ring
    rwa [he]
  have hRaySq : ‖x-(‖x‖/‖r‖) • r‖^2≤2*K*Δ/(a*‖r‖) := by
    rw [ray_distance_sq r x hq]
    calc
      _ ≤ 2*‖x‖*(Δ/(a*‖r‖)) :=
        mul_le_mul_of_nonneg_left hδ (by positivity)
      _ ≤ 2*K*(Δ/(a*‖r‖)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hxB]) (div_nonneg hΔ hden.le)
      _ = _ := by ring
  have hRay : ‖x-(‖x‖/‖r‖) • r‖≤Real.sqrt (2*K*Δ/(a*‖r‖)) := by
    rw [← Real.sqrt_sq (norm_nonneg (x-(‖x‖/‖r‖) • r))]
    exact Real.sqrt_le_sqrt hRaySq
  have hM : M≤‖u‖*K :=
    (real_inner_le_norm u x).trans (mul_le_mul_of_nonneg_left hxB (norm_nonneg u))
  have hAbs : |Real.sqrt M-1|≤Real.sqrt Δ := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hB
  have hAbsM : |M-1|≤(Real.sqrt (‖u‖*K)+1)*Real.sqrt Δ := by
    have hEq : M-1=(Real.sqrt M-1)*(Real.sqrt M+1) := by
      nlinarith only [Real.sq_sqrt hrat.1.le]
    rw [hEq,abs_mul,abs_of_nonneg (by positivity : 0≤Real.sqrt M+1)]
    have hh : Real.sqrt M+1≤Real.sqrt (‖u‖*K)+1 :=
      add_le_add (Real.sqrt_le_sqrt hM) le_rfl
    simpa only [mul_comm] using mul_le_mul hAbs hh (by positivity) (by positivity)
  have hAnchor : ⟪u,r⟫_ℝ=1 := p.reciprocal_anchor
  change 0≤Δ ∧ ‖x-r‖≤_
  refine ⟨hΔ,?_⟩
  calc
    _ ≤ (1+‖r‖*‖u‖)*‖x-(‖x‖/‖r‖) • r‖+‖r‖*|M-1| :=
      population_ray_anchor_bound r x u hq hAnchor
    _ ≤ _ := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hRay (by positivity)
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hAbsM (norm_nonneg r)


/-- Exact scalar formula for the forward auxiliary value (22). -/
theorem populationSignedSlackPayoff_ball
    (r s : Lp ℝ 2 populationGaussianLaw) (m σ K : ℝ) (hK : 0≤K) :
    let U := (populationResourceEnergy populationGaussianLaw r).toReal+
      K*max 0 (‖populationSlackCoeff r m σ+s‖+σ*⟪populationGaussianH,r⟫_ℝ)
    (∀ n : Lp ℝ 2 populationGaussianLaw, ‖n‖≤K →
      populationSignedSlackPayoff r s n m σ≤U) ∧
    (∃ n : Lp ℝ 2 populationGaussianLaw, ‖n‖≤K ∧
      populationSignedSlackPayoff r s n m σ=U) := by
  let c := populationSlackCoeff r m σ+s
  have hOne : populationGaussianOne≠0 := by
    intro hz
    have hh := congrArg norm hz
    rw [populationGaussianOne_norm,norm_zero] at hh
    norm_num at hh
  letI : Nontrivial (Lp ℝ 2 populationGaussianLaw) := nontrivial_of_ne populationGaussianOne 0 hOne
  have h := population_multiplier_ball_max c (σ*⟪populationGaussianH,r⟫_ℝ) K hK
  constructor
  · intro n hn
    have hi := h.1 n hn
    unfold populationSignedSlackPayoff
    change _≤(populationResourceEnergy populationGaussianLaw r).toReal+K*max 0 (‖c‖+σ*⟪populationGaussianH,r⟫_ℝ)
    nlinarith only [hi]
  · obtain ⟨n,hn,he⟩ := h.2
    refine ⟨n,hn,?_⟩
    unfold populationSignedSlackPayoff
    change _=(populationResourceEnergy populationGaussianLaw r).toReal+K*max 0 (‖c‖+σ*⟪populationGaussianH,r⟫_ℝ)
    nlinarith only [he]

/-- Lipschitz bound for the actual invasion coefficient. -/
theorem populationSlackCoeff_lipschitz
    (r x : Lp ℝ 2 populationGaussianLaw) (m σ : ℝ) (hσ : 0≤σ) :
    ‖populationSlackCoeff x m σ-populationSlackCoeff r m σ‖≤(2+σ)*‖x-r‖ := by
  let e := populationGaussianOne
  let g := populationGaussianG
  have he : populationSlackCoeff x m σ-populationSlackCoeff r m σ=
      (x-r)+⟪e,x-r⟫_ℝ • e+(σ*(‖x‖-‖r‖)) • g := by
    unfold populationSlackCoeff
    change _=(x-r)+⟪e,x-r⟫_ℝ • e+(σ*(‖x‖-‖r‖)) • g
    rw [inner_sub_right]
    module
  have hE : |⟪e,x-r⟫_ℝ|≤‖x-r‖ := by
    have h := abs_real_inner_le_norm e (x-r)
    simpa [e,populationGaussianOne_norm] using h
  have hN : |‖x‖-‖r‖|≤‖x-r‖ := by
    exact abs_norm_sub_norm_le x r
  have hG : |σ*(‖x‖-‖r‖)|≤σ*‖x-r‖ := by
    rw [abs_mul,abs_of_nonneg hσ]
    exact mul_le_mul_of_nonneg_left hN hσ
  rw [he]
  calc
    _ ≤ ‖(x-r)+⟪e,x-r⟫_ℝ • e‖+‖(σ*(‖x‖-‖r‖)) • g‖ := norm_add_le _ _
    _ ≤ ‖x-r‖+‖⟪e,x-r⟫_ℝ • e‖+‖(σ*(‖x‖-‖r‖)) • g‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ = ‖x-r‖+|⟪e,x-r⟫_ℝ|+|σ*(‖x‖-‖r‖)| := by
      simp only [norm_smul,Real.norm_eq_abs,e,g,populationGaussianOne_norm,populationGaussianG_norm,mul_one]
    _ ≤ _ := by linarith only [hE,hG]

/-- Exact logarithmic energy change under a small uniform scaling. -/
theorem populationResourceEnergy_scale_near
    (r : Lp ℝ 2 populationGaussianLaw)
    (hr : populationResourceEnergy populationGaussianLaw r ≠ ⊤)
    (t : ℝ) (ht : |t|<1/2) :
    populationResourceEnergy populationGaussianLaw ((1+t) • r) ≠ ⊤ ∧
    (populationResourceEnergy populationGaussianLaw ((1+t) • r)).toReal=
      (populationResourceEnergy populationGaussianLaw r).toReal+
        t*⟪populationGaussianOne,r⟫_ℝ-Real.log (1+t) := by
  let μ := populationGaussianLaw
  let b : ℝ × ℝ → ℝ := fun _ => 1
  have hbmeas : AEStronglyMeasurable b μ := aestronglyMeasurable_const
  have hb : ∀ᵐ z ∂μ, |b z|≤1 := ae_of_all _ (fun z => by simp [b])
  have hd : relativeDirection μ r b hbmeas hb=r := by
    apply Lp.ext
    filter_upwards [relativeDirection_ae μ r b hbmeas hb] with z hz
    change relativeDirection μ r b hbmeas hb z=r z*b z at hz
    simpa [b] using hz
  have h := populationRelativeEnergy_formula μ r hr b hbmeas hb t ht
  have he : r+t • r=(1+t) • r := by module
  rw [hd,he] at h
  simp [b] at h
  simpa [μ,populationGaussian_mean_integral] using h

/-- A strict nonzero consumer abundance has positive mean under the
actual probability law. -/
theorem populationGaussian_mean_pos
    (n : Lp ℝ 2 populationGaussianLaw)
    (hn : n ∈ populationPositiveCone populationGaussianLaw) (hn0 : n≠0) :
    0<⟪populationGaussianOne,n⟫_ℝ := by
  rw [populationGaussian_mean_integral]
  by_contra! h
  have hz : (∫ z,n z ∂populationGaussianLaw)=0 :=
    le_antisymm h (integral_nonneg_of_ae hn)
  have hi : Integrable n populationGaussianLaw := (Lp.memLp n).integrable (by norm_num)
  exact hn0 (Lp.eq_zero_iff_ae_eq_zero.mpr ((integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz))


/-- The actual population saddle obeys the exact mass identity. -/
theorem GaussianPopulationSolution.mass_balance {m σ : ℝ}
    (p : GaussianPopulationSolution m σ) :
    ⟪populationGaussianOne,p.r⟫_ℝ-1+m*⟪populationGaussianOne,p.n⟫_ℝ=0 := by
  let b := -σ*⟪populationGaussianH,p.r⟫_ℝ/‖p.n‖
  have hp : 0<‖p.n‖ := norm_pos_iff.mpr p.consumer_nonzero
  have hd : -σ*⟪populationGaussianH,p.r⟫_ℝ=b*‖p.n‖ := by
    unfold b
    field_simp [hp.ne']
  exact gaussianPopulation_mass_balance p.r p.n p.s m σ b p.energy_finite
    p.resource_euler p.slack_eq p.complementary_inner hd

/-- For a positive mortality the population resource mean is strictly
below one. This lets the reverse-localization witness use a uniform
resource scaling instead of a measurable direction selection. -/
theorem GaussianPopulationSolution.resource_mean_lt_one {m σ : ℝ}
    (p : GaussianPopulationSolution m σ) (hm : 0 < m) :
    ⟪populationGaussianOne,p.r⟫_ℝ < 1 := by
  have hn := populationGaussian_mean_pos p.n p.consumer_pos p.consumer_nonzero
  have h := p.mass_balance
  linarith only [h,mul_pos hm hn]

/-- Exact value along the nonnegative multiplier ray and a uniformly
scaled resource. It supplies the strict reverse-localization test
for every ray scale k different from one. -/
theorem GaussianPopulationSolution.reverse_ray_test_formula {m σ : ℝ}
    (p : GaussianPopulationSolution m σ) (k t : ℝ) (hk : 0≤k) (ht : |t|<1/2) :
    populationSignedSlackPayoff ((1+t) • p.r) p.s (k • p.n) m σ=
      populationSignedSlackPayoff p.r p.s p.n m σ+
        t*(⟪populationGaussianOne,p.r⟫_ℝ+k*(1-⟪populationGaussianOne,p.r⟫_ℝ))-
        Real.log (1+t) := by
  let r := p.r
  let n := p.n
  let e := populationGaussianOne
  let g := populationGaussianG
  let h := populationGaussianH
  let a := σ*⟪g,n⟫_ℝ/‖r‖
  let u := ⟪e,r⟫_ℝ
  let v := ⟪e,n⟫_ℝ
  have hq : 0<‖r‖ := norm_pos_iff.mpr (populationResourceEnergy_nonzero _ r p.energy_finite)
  have htpos : 0<1+t := by
    have ht' := (abs_lt.mp ht).1
    linarith only [ht']
  have hE := (populationResourceEnergy_scale_near r p.energy_finite t ht).2
  have hR := gaussianPopulation_resource_inner_balance r n σ p.energy_finite p.resource_euler
  change ⟪n+v • e+a • r+(σ*‖n‖) • h,r⟫_ℝ=1-u at hR
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at hR
  have ha : a*‖r‖^2=σ*⟪g,n⟫_ℝ * ‖r‖ := by
    unfold a
    field_simp [hq.ne']
    <;> ring
  rw [ha] at hR
  have hN := p.value_eq
  rw [populationSignedSlackPayoff_expand] at hN
  unfold populationRealPayoff at hN
  rw [p.complementary_inner,add_zero] at hN
  change (populationResourceEnergy populationGaussianLaw r).toReal+⟪n,r⟫_ℝ+
    (u-m)*v+σ*‖r‖*⟪g,n⟫_ℝ+σ*‖n‖*⟪h,r⟫_ℝ=
    (populationResourceEnergy populationGaussianLaw r).toReal at hN
  have hlinear : ⟪n,r⟫_ℝ+u*v+σ*‖r‖*⟪g,n⟫_ℝ+σ*‖n‖*⟪h,r⟫_ℝ=1-u := by
    change ⟪n,r⟫_ℝ+v*⟪e,r⟫_ℝ+σ*⟪g,n⟫_ℝ * ‖r‖+
      σ*‖n‖*⟪h,r⟫_ℝ=1-u at hR
    change ⟪n,r⟫_ℝ+⟪e,r⟫_ℝ *v+σ*‖r‖*⟪g,n⟫_ℝ+σ*‖n‖*⟪h,r⟫_ℝ=1-u
    nlinarith only [hR]
  have hL : ⟪n,r⟫_ℝ+u*v+σ*‖r‖*⟪g,n⟫_ℝ+σ*‖n‖*⟪h,r⟫_ℝ=m*v := by
    linarith only [hN]
  have h0 : ⟪n,p.s⟫_ℝ=0 := p.complementary_inner
  change populationSignedSlackPayoff ((1+t) • r) p.s (k • n) m σ=
    populationSignedSlackPayoff r p.s n m σ+t*(u+k*(1-u))-Real.log (1+t)
  rw [p.value_eq,populationSignedSlackPayoff_expand]
  unfold populationRealPayoff
  simp only [real_inner_smul_right,real_inner_smul_left,norm_smul,
    Real.norm_of_nonneg hk,Real.norm_of_nonneg htpos.le,h0,mul_zero,add_zero]
  rw [hE]
  change (populationResourceEnergy populationGaussianLaw r).toReal + t*u - Real.log (1+t) +
    (1+t)*(k*⟪n,r⟫_ℝ) + ((1+t)*u-m)*(k*v) +
    σ*((1+t)*‖r‖)*(k*⟪g,n⟫_ℝ) + σ*(k*‖n‖)*((1+t)*⟪h,r⟫_ℝ) =
    (populationResourceEnergy populationGaussianLaw r).toReal + t*(u+k*(1-u))-Real.log (1+t)
  have hmv : m*v=1-u := hL.symm.trans hlinear
  calc
    _ = (populationResourceEnergy populationGaussianLaw r).toReal+t*u-Real.log (1+t)+
        k*(1+t)*(⟪n,r⟫_ℝ+u*v+σ*‖r‖*⟪g,n⟫_ℝ+σ*‖n‖*⟪h,r⟫_ℝ)-k*(m*v) := by ring
    _ = _ := by rw [hlinear,hmv]; ring


/-- Norm and inner-product localization of the combined invasion
coefficient in any real Hilbert space. -/
theorem population_slack_distance_sq_bound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z n : E) (b e δ : ℝ) (hb : 0≤b) (he : 0≤e)
    (hNorm : ‖z‖≤b*‖n‖+e) (hInner : b*‖n‖^2-δ≤⟪n,z⟫_ℝ) :
    ‖z-b • n‖^2≤2*(b*‖n‖)*e+e^2+2*b*δ := by
  rw [norm_sub_sq_real,norm_smul,Real.norm_of_nonneg hb,real_inner_smul_right,
    real_inner_comm n z]
  have hs : ‖z‖^2≤(b*‖n‖+e)^2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hNorm) (show 0≤b*‖n‖+e+‖z‖ by positivity)
    nlinarith only [hp]
  have hh := mul_le_mul_of_nonneg_left hInner (show 0≤2*b by positivity)
  nlinarith only [hs,hh]

/-- Quantitative slack localization in the forward orientation from
the exact ball maximum, the resource tangent and the actual saddle. -/
theorem GaussianPopulationSolution.forward_slack_bound {m σ : ℝ}
    (p : GaussianPopulationSolution m σ) (hσ : 0<σ)
    (x s : Lp ℝ 2 populationGaussianLaw) (K : ℝ)
    (hK : 0<K) (hnK : ‖p.n‖≤K)
    (hx : populationResourceEnergy populationGaussianLaw x≠⊤)
    (hs : s ∈ populationPositiveCone populationGaussianLaw) :
    let U := (populationResourceEnergy populationGaussianLaw x).toReal+
      K*max 0 (‖populationSlackCoeff x m σ+s‖+σ*⟪populationGaussianH,x⟫_ℝ)
    let Δ := U-populationSignedSlackPayoff p.r p.s p.n m σ
    let ε := ‖x-p.r‖
    let b := -σ*⟪populationGaussianH,p.r⟫_ℝ/‖p.n‖
    let E := σ*ε+(Δ+‖populationResourceGradient p.r p.n σ‖*ε)/K
    let δ := Δ+σ*‖p.n‖*ε
    0≤Δ ∧ ‖s-p.s‖≤Real.sqrt (2*(b*‖p.n‖)*E+E^2+2*b*δ)+(2+σ)*ε := by
  let r := p.r
  let n := p.n
  let h := populationGaussianH
  let w := populationResourceGradient r n σ
  let V := populationSignedSlackPayoff r p.s n m σ
  let F := (populationResourceEnergy populationGaussianLaw x).toReal
  let z := populationSlackCoeff x m σ+s
  let U := F+K*max 0 (‖z‖+σ*⟪h,x⟫_ℝ)
  let Δ := U-V
  let ε := ‖x-r‖
  let b := -σ*⟪h,r⟫_ℝ/‖n‖
  let E := σ*ε+(Δ+‖w‖*ε)/K
  let δ := Δ+σ*‖n‖*ε
  have hp : 0<‖n‖ := norm_pos_iff.mpr p.consumer_nonzero
  have hb : 0<b := div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos hσ) p.H_neg) hp
  have hd : -σ*⟪h,r⟫_ℝ=b*‖n‖ := by unfold b; field_simp [hp.ne']
  have hV : V=(populationResourceEnergy populationGaussianLaw r).toReal := p.value_eq
  have hA : V≤populationSignedSlackPayoff x s n m σ := p.min_resource x s hx hs
  have hAU : populationSignedSlackPayoff x s n m σ≤U :=
    (populationSignedSlackPayoff_ball x s m σ K hK.le).1 n hnK
  have hΔ : 0≤Δ := sub_nonneg.mpr (hA.trans hAU)
  have hF : F≤U := by
    unfold U
    have hp := mul_nonneg hK.le (le_max_left 0 (‖z‖+σ*⟪h,x⟫_ℝ))
    linarith only [hp]
  have htan := populationEnergy_tangent populationGaussianLaw r x w p.energy_finite hx
    (populationResourceGradient_ae r n σ p.resource_euler)
  have hW : ⟪w,x-r⟫_ℝ≤‖w‖*ε := real_inner_le_norm _ _
  have hF' : V-‖w‖*ε≤F := by
    change (populationResourceEnergy populationGaussianLaw r).toReal-⟪w,x-r⟫_ℝ≤F at htan
    linarith only [hV,htan,hW]
  have hH : |⟪h,x⟫_ℝ-⟪h,r⟫_ℝ|≤ε := by
    have hh := abs_real_inner_le_norm h (x-r)
    rw [inner_sub_right] at hh
    simpa [h,populationGaussianH_norm,ε] using hh
  have hH' := (abs_le.mp hH)
  have hmax : K*(‖z‖+σ*⟪h,x⟫_ℝ)≤Δ+‖w‖*ε := by
    have hh := mul_le_mul_of_nonneg_left (le_max_right 0 (‖z‖+σ*⟪h,x⟫_ℝ)) hK.le
    have heq : U=F+K*max 0 (‖z‖+σ*⟪h,x⟫_ℝ) := rfl
    have hDeq : Δ=U-V := rfl
    linarith only [hh,heq,hDeq,hF']
  have hN : ‖z‖≤b*‖n‖+E := by
    have hh : ‖z‖+σ*⟪h,x⟫_ℝ ≤ (Δ+‖w‖*ε)/K :=
      (le_div_iff₀ hK).mpr (by simpa only [mul_comm K] using hmax)
    have hhh := mul_le_mul_of_nonneg_left hH'.1 hσ.le
    unfold E
    nlinarith only [hh,hhh,hd]
  have hI : b*‖n‖^2-δ≤⟪n,z⟫_ℝ := by
    change V≤F+⟪n,z⟫_ℝ+σ*‖n‖*⟪h,x⟫_ℝ at hA
    have hhh := mul_le_mul_of_nonneg_left hH'.2 (show 0≤σ*‖n‖ by positivity)
    have hdd := congrArg (fun y : ℝ => y*‖n‖) hd
    have hDeq : Δ=U-V := rfl
    unfold δ
    nlinarith only [hA,hF,hhh,hdd,hDeq]
  have hE : 0≤E := by
    unfold E ε
    positivity
  have hsq := population_slack_distance_sq_bound z n b E δ hb.le hE hN hI
  have hZ : ‖z-b • n‖≤Real.sqrt (2*(b*‖n‖)*E+E^2+2*b*δ) := by
    rw [← Real.sqrt_sq (norm_nonneg (z-b • n))]
    exact Real.sqrt_le_sqrt hsq
  have hc : populationSlackCoeff r m σ+p.s=b • n := p.slack_eq
  have heq : s-p.s=(z-b • n)-(populationSlackCoeff x m σ-populationSlackCoeff r m σ) := by
    rw [← hc]
    unfold z
    abel
  change 0≤Δ ∧ ‖s-p.s‖≤_
  refine ⟨hΔ,?_⟩
  calc
    ‖s-p.s‖≤‖z-b • n‖+‖populationSlackCoeff x m σ-populationSlackCoeff r m σ‖ := by
      rw [heq]
      exact norm_sub_le _ _
    _≤_ := add_le_add hZ (populationSlackCoeff_lipschitz r x m σ hσ.le)

/-- Every wrong nonnegative multiplier-ray scale admits a strictly
improving feasible test resource. The radius remains strictly interior. -/
theorem GaussianPopulationSolution.reverse_ray_strict_test {m σ : ℝ}
    (p : GaussianPopulationSolution m σ) (hm : 0 < m)
    (KR k : ℝ) (hr : ‖p.r‖ < KR) (hk : 0 ≤ k) (hk1 : k ≠ 1) :
    ∃ t : ℝ, |t| < 1/2 ∧ ‖(1+t) • p.r‖ < KR ∧
      populationResourceEnergy populationGaussianLaw ((1+t) • p.r) ≠ ⊤ ∧
      populationSignedSlackPayoff ((1+t) • p.r) p.s (k • p.n) m σ <
      populationSignedSlackPayoff p.r p.s p.n m σ := by
  let u := ⟪populationGaussianOne,p.r⟫_ℝ
  let c := u+k*(1-u)
  let F : ℝ → ℝ := fun t => t*c-Real.log (1+t)
  have hu : u < 1 := p.resource_mean_lt_one hm
  have hc : c-1 ≠ 0 := by
    intro h
    apply hk1
    have he : (k-1)*(1-u)=0 := by
      change u+k*(1-u)-1=0 at h
      nlinarith only [h]
    rcases mul_eq_zero.mp he with h | h
    · linarith
    · linarith
  have hlin : HasDerivAt (fun t : ℝ => t*c) c 0 := by
    simpa only [one_mul] using (hasDerivAt_id' (0 : ℝ)).mul_const c
  have hlog : HasDerivAt (fun t : ℝ => Real.log (1+t)) 1 0 := by
    have ha := (hasDerivAt_id' (0 : ℝ)).const_add 1
    have hb : HasDerivAt Real.log ((1+(0 : ℝ))⁻¹) (1+0) :=
      Real.hasDerivAt_log (by norm_num)
    simpa [Function.comp_def,add_comm] using hb.scomp (0 : ℝ) ha
  have hd : HasDerivAt F (c-1) 0 := hlin.sub hlog
  by_contra! h
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1/2 := by
    have hcont : ContinuousAt (fun t : ℝ => |t|) 0 := continuous_abs.continuousAt
    exact hcont.eventually (eventually_lt_nhds (by norm_num))
  have hball : ∀ᶠ t : ℝ in 𝓝 0, ‖(1+t) • p.r‖ < KR := by
    have hcont : ContinuousAt (fun t : ℝ => ‖(1+t) • p.r‖) 0 := by fun_prop
    exact hcont.eventually (eventually_lt_nhds (by simpa using hr))
  have hloc : IsLocalMin F 0 := by
    change ∀ᶠ t : ℝ in 𝓝 0, F 0 ≤ F t
    filter_upwards [hsmall,hball] with t ht htB
    have hfin := (populationResourceEnergy_scale_near p.r p.energy_finite t ht).1
    have hh := h t ht htB hfin
    rw [p.reverse_ray_test_formula k t hk ht] at hh
    change _ ≤ _ at hh
    simp only [F,zero_mul,add_zero,Real.log_one,sub_zero]
    change 0 ≤ t*(u+k*(1-u))-Real.log (1+t)
    change populationSignedSlackPayoff p.r p.s p.n m σ ≤
      populationSignedSlackPayoff p.r p.s p.n m σ+t*(u+k*(1-u))-Real.log (1+t) at hh
    linarith only [hh]
  exact hc (hloc.hasDerivAt_eq_zero hd)

/-- The exact dual deficit of the signed population saddle is its
Cauchy-Schwarz deficit. A near-maximizer with bounded norm lies near
the nonnegative ray generated by the true consumer abundance. -/
theorem GaussianPopulationSolution.reverse_ray_distance_bound {m σ : ℝ}
    (p : GaussianPopulationSolution m σ) (hσ : 0 < σ)
    (y : Lp ℝ 2 populationGaussianLaw) (K : ℝ) (hK : ‖y‖ ≤ K) :
    ‖y-(‖y‖/‖p.n‖) • p.n‖^2 ≤
      2*K*(populationSignedSlackPayoff p.r p.s p.n m σ-
        populationSignedSlackPayoff p.r p.s y m σ)/
        (-σ*⟪populationGaussianH,p.r⟫_ℝ) := by
  let n := p.n
  let h := populationGaussianH
  let d := -σ*⟪h,p.r⟫_ℝ
  let b := d/‖n‖
  let Δ := populationSignedSlackPayoff p.r p.s n m σ-
        populationSignedSlackPayoff p.r p.s y m σ
  have hp : 0 < ‖n‖ := norm_pos_iff.mpr p.consumer_nonzero
  have hd : 0 < d := mul_pos_of_neg_of_neg (neg_neg_of_pos hσ) p.H_neg
  have hb : b*‖n‖=d := by
    dsimp [b]
    field_simp [hp.ne']
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (p.max_signed y)
  have he : Δ=d*(‖y‖-⟪n,y⟫_ℝ/‖n‖) := by
    change populationSignedSlackPayoff p.r p.s p.n m σ-
      populationSignedSlackPayoff p.r p.s y m σ=_
    rw [p.value_eq]
    unfold populationSignedSlackPayoff
    rw [p.slack_eq,real_inner_smul_right]
    have hcomm : ⟪y,p.n⟫_ℝ=⟪p.n,y⟫_ℝ := real_inner_comm p.n y
    rw [hcomm]
    change _ = d*(‖y‖-⟪n,y⟫_ℝ/‖n‖)
    unfold d h n
    ring
  have hq : ‖y‖-⟪n,y⟫_ℝ/‖n‖=Δ/d := by
    apply (eq_div_iff hd.ne').mpr
    rw [he]
    ring
  change ‖y-(‖y‖/‖n‖) • n‖^2 ≤ 2*K*Δ/d
  rw [ray_distance_sq n y hp,hq]
  have hmul := mul_le_mul_of_nonneg_right hK (div_nonneg hΔ hd.le)
  calc
    2*‖y‖*(Δ/d) = 2*(‖y‖*(Δ/d)) := by ring
    _ ≤ 2*(K*(Δ/d)) := mul_le_mul_of_nonneg_left hmul (by norm_num)
    _ = 2*K*Δ/d := by ring


/-- For each fixed resource and slack, the signed objective is
continuous in the unrestricted multiplier. -/
theorem populationSignedSlackPayoff_continuous_multiplier
    (r s : Lp ℝ 2 populationGaussianLaw) (m σ : ℝ) :
    Continuous (fun y : Lp ℝ 2 populationGaussianLaw =>
      populationSignedSlackPayoff r s y m σ) := by
  unfold populationSignedSlackPayoff
  fun_prop

/-- Reverse strong localization for bounded approximate optimizers.
The comparison with each fixed interior scaled resource is precisely
the test inequality that empirical step approximations must supply.
No compactness of an infinite-dimensional norm ball is assumed. -/
theorem GaussianPopulationSolution.reverse_localization_sequence {m σ : ℝ}
    (p : GaussianPopulationSolution m σ) (hm : 0 < m) (hσ : 0 < σ)
    (KR KN : ℝ) (hr : ‖p.r‖ < KR)
    (y : ℕ → Lp ℝ 2 populationGaussianLaw)
    (hy : ∀ j, ‖y j‖ ≤ KN)
    (hBase : Tendsto (fun j => populationSignedSlackPayoff p.r p.s p.n m σ -
      populationSignedSlackPayoff p.r p.s (y j) m σ) atTop (𝓝 0))
    (hTest : ∀ t : ℝ, |t| < 1/2 → ‖(1+t) • p.r‖ < KR →
      ∀ ε > 0, ∀ᶠ j in atTop,
      populationSignedSlackPayoff p.r p.s p.n m σ - ε ≤
      populationSignedSlackPayoff ((1+t) • p.r) p.s (y j) m σ) :
    Tendsto y atTop (𝓝 p.n) := by
  let n := p.n
  let d := -σ*⟪populationGaussianH,p.r⟫_ℝ
  let V := populationSignedSlackPayoff p.r p.s n m σ
  let k : ℕ → ℝ := fun j => ‖y j‖/‖n‖
  let e : ℕ → Lp ℝ 2 populationGaussianLaw := fun j => y j-k j • n
  have hp : 0 < ‖n‖ := norm_pos_iff.mpr p.consumer_nonzero
  have hd : 0 < d := mul_pos_of_neg_of_neg (neg_neg_of_pos hσ) p.H_neg
  have hK : 0 ≤ KN := (norm_nonneg (y 0)).trans (hy 0)
  have hUpper : Tendsto (fun j => Real.sqrt
      (2*KN*(V-populationSignedSlackPayoff p.r p.s (y j) m σ)/d)) atTop (𝓝 0) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp
      (((tendsto_const_nhds.mul hBase).div_const d) :
        Tendsto (fun j => (2*KN)*(V-populationSignedSlackPayoff p.r p.s (y j) m σ)/d)
          atTop (𝓝 ((2*KN)*0/d)))
    simpa only [mul_zero,zero_div,Real.sqrt_zero,Function.comp_def] using hh
  have hNorm : Tendsto (fun j => ‖e j‖) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hUpper (fun _ => norm_nonneg _) 
    intro j
    have hh := p.reverse_ray_distance_bound hσ (y j) KN (hy j)
    change ‖e j‖^2 ≤ 2*KN*(V-populationSignedSlackPayoff p.r p.s (y j) m σ)/d at hh
    change ‖e j‖ ≤ Real.sqrt (2*KN*(V-populationSignedSlackPayoff p.r p.s (y j) m σ)/d)
    rw [← Real.sqrt_sq (norm_nonneg (e j))]
    exact Real.sqrt_le_sqrt hh
  have hErr : Tendsto e atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hNorm.eventually (eventually_lt_nhds hε)] with j hj
    simpa [dist_eq_norm] using hj
  by_contra hbad
  rw [Metric.tendsto_nhds] at hbad
  obtain ⟨ε,hε'⟩ := not_forall.mp hbad
  have hε : 0 < ε := (not_imp.mp hε').1
  have hbad : ¬ (∀ᶠ j in atTop, dist (y j) p.n < ε) := (not_imp.mp hε').2
  have hf : ∃ᶠ j in atTop, ε ≤ dist (y j) n := by
    change ¬ (∀ᶠ j in atTop, ¬ ε ≤ dist (y j) n)
    simpa only [not_le] using hbad
  obtain ⟨ψ,hψ,hfar⟩ := extraction_of_frequently_atTop hf
  have hk : ∀ j, (k ∘ ψ) j ∈ Set.Icc 0 (KN/‖n‖) := by
    intro j
    exact ⟨div_nonneg (norm_nonneg _) hp.le,div_le_div_of_nonneg_right (hy _) hp.le⟩
  obtain ⟨a,ha,χ,hχ,hlim⟩ := isCompact_Icc.tendsto_subseq hk
  let φ := ψ ∘ χ
  have hφ : Tendsto φ atTop atTop := (hψ.comp hχ).tendsto_atTop
  have hScale : Tendsto (fun j => k (φ j) • n) atTop (𝓝 (a • n)) :=
    hlim.smul tendsto_const_nhds
  have hNear : Tendsto (fun j => y (φ j)) atTop (𝓝 (a • n)) := by
    have hh := (hErr.comp hφ).add hScale
    simpa [Function.comp_def,e,sub_add_cancel] using hh
  have ha1 : a = 1 := by
    by_contra hne
    obtain ⟨t,ht,htR,htF,hstrict⟩ := p.reverse_ray_strict_test hm KR a hr ha.1 hne
    let L := populationSignedSlackPayoff ((1+t) • p.r) p.s (a • n) m σ
    have hgap : 0 < (V-L)/2 := by change L < V at hstrict; linarith
    have hPay : Tendsto (fun j => populationSignedSlackPayoff ((1+t) • p.r) p.s
        (y (φ j)) m σ) atTop (𝓝 L) :=
      (populationSignedSlackPayoff_continuous_multiplier ((1+t) • p.r) p.s m σ).continuousAt.tendsto.comp hNear
    have hb := hφ.eventually (hTest t ht htR ((V-L)/2) hgap)
    have hle : V-(V-L)/2 ≤ L := ge_of_tendsto hPay hb
    linarith only [hle,hgap]
  have hNear' : Tendsto (fun j => y (φ j)) atTop (𝓝 n) := by simpa [ha1] using hNear
  have hclose := (Metric.tendsto_nhds.mp hNear') ε hε
  obtain ⟨j,hj⟩ := hclose.exists
  exact (not_lt_of_ge (hfar (χ j))) hj



/-- Scalar cutoff continuity and its exact uniform bound. -/
theorem softSupport_continuous (δ : ℝ) : Continuous (softSupport δ) := by
  unfold softSupport
  fun_prop

theorem softSupport_le_one (δ x : ℝ) : softSupport δ x ≤ 1 :=
  min_le_left _ _

theorem softSupport_ordered_gap (δ x y : ℝ) (hδ : 0 < δ) (hxy : x ≤ y) :
    0 ≤ softSupport δ y-softSupport δ x ∧
    softSupport δ y-softSupport δ x ≤ (y-x)/δ := by
  let a := x/δ
  let b := y/δ
  have hab : a ≤ b := div_le_div_of_nonneg_right hxy hδ.le
  have hm : max 0 a ≤ max 0 b := max_le_max le_rfl hab
  have hmax : max 0 b-max 0 a ≤ b-a := by
    by_cases ha : 0 ≤ a
    · rw [max_eq_right ha,max_eq_right (ha.trans hab)]
    · by_cases hb : 0 ≤ b
      · rw [max_eq_left (le_of_not_ge ha),max_eq_right hb]
        linarith
      · rw [max_eq_left (le_of_not_ge ha),max_eq_left (le_of_not_ge hb)]
        linarith
  have hmin : min 1 (max 0 b)-min 1 (max 0 a) ≤ max 0 b-max 0 a := by
    by_cases hb : max 0 b ≤ 1
    · rw [min_eq_right hb,min_eq_right (hm.trans hb)]
    · by_cases ha : max 0 a ≤ 1
      · rw [min_eq_left (le_of_not_ge hb),min_eq_right ha]
        linarith
      · rw [min_eq_left (le_of_not_ge hb),min_eq_left (le_of_not_ge ha)]
        linarith
  change 0 ≤ min 1 (max 0 b)-min 1 (max 0 a) ∧
    min 1 (max 0 b)-min 1 (max 0 a) ≤ (y-x)/δ
  refine ⟨sub_nonneg.mpr (min_le_min le_rfl hm),?_⟩
  calc
    _ ≤ b-a := hmin.trans hmax
    _ = _ := by unfold a b; rw [sub_div]

/-- The cutoff is genuinely Lipschitz, including at its two corners. -/
theorem softSupport_abs_gap (δ x y : ℝ) (hδ : 0 < δ) :
    |softSupport δ x-softSupport δ y| ≤ |x-y|/δ := by
  rcases le_total y x with h | h
  · obtain ⟨h1,h2⟩ := softSupport_ordered_gap δ y x hδ h
    rwa [abs_of_nonneg h1,abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [abs_sub_comm (softSupport δ x),abs_sub_comm x]
    obtain ⟨h1,h2⟩ := softSupport_ordered_gap δ x y hδ h
    rwa [abs_of_nonneg h1,abs_of_nonneg (sub_nonneg.mpr h)]

/-- A fixed positive number eventually passes the shrinking cutoff. -/
theorem softSupport_nat_pointwise (x : ℝ) :
    Tendsto (fun j : ℕ => softSupport (1/((j : ℝ)+1)) x) atTop
      (𝓝 (positiveIndicator x)) := by
  apply tendsto_nhds_of_eventually_eq
  by_cases hx : 0 < x
  · obtain ⟨N,hN⟩ := exists_nat_gt (1/x)
    filter_upwards [eventually_ge_atTop N] with j hj
    have hnj : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hjp : 0 < (j : ℝ)+1 := by positivity
    have hmul : 1 ≤ x*((j : ℝ)+1) := by
      have hh := (div_lt_iff₀ hx).mp hN
      have hmul := mul_le_mul_of_nonneg_right hnj hx.le
      nlinarith only [hh,hmul,hx]
    have heq : x/(1/((j : ℝ)+1))=x*((j : ℝ)+1) := by
      field_simp [hjp.ne']
    simp [softSupport,positiveIndicator,hx,heq,max_eq_right (by linarith only [hmul] : 0≤x*((j : ℝ)+1)),min_eq_left hmul]
  · apply Eventually.of_forall
    intro j
    have hδ : 0 < (1:ℝ)/((j : ℝ)+1) := by positivity
    have hnon := div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hx) hδ.le
    rw [softSupport,max_eq_left hnon,positiveIndicator,if_neg hx]
    norm_num

/-- Exact support probability of the chosen measurable L2 representative.
It is invariant under almost-everywhere equality. -/
noncomputable def populationPacking (x : Lp ℝ 2 populationGaussianLaw) : ℝ :=
    populationGaussianLaw.real {z | 0 < x z}

theorem populationPacking_integral (x : Lp ℝ 2 populationGaussianLaw) :
    populationPacking x=∫ z,positiveIndicator (x z) ∂populationGaussianLaw := by
  let S : Set (ℝ × ℝ) := {z | 0 < x z}
  have hm : MeasurableSet S := measurableSet_lt measurable_const (Lp.stronglyMeasurable x).measurable
  have he : (fun z => positiveIndicator (x z)) = S.indicator (fun _ => (1:ℝ)) := by
    funext z
    by_cases hz : 0 < x z <;> simp [S,positiveIndicator,hz,Set.indicator]
  rw [he,integral_indicator_const 1 hm,smul_eq_mul,mul_one]
  rfl

theorem populationPositiveIndicator_integrable (x : Lp ℝ 2 populationGaussianLaw) :
    Integrable (fun z => positiveIndicator (x z)) populationGaussianLaw := by
  have hm : MeasurableSet {z | 0 < x z} :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable x).measurable
  have hmeas : Measurable (fun z => positiveIndicator (x z)) := by
    exact measurable_const.piecewise hm measurable_const
  apply (integrable_const (1:ℝ)).mono' hmeas.aestronglyMeasurable
  apply ae_of_all
  intro z
  by_cases hz : 0 < x z <;> simp [positiveIndicator,hz]

/-- Dominated convergence for the actual Gaussian population cutoff,
with its limit identified as the strict support probability. -/
theorem populationSoftSupport_tendsto (x : Lp ℝ 2 populationGaussianLaw) :
    Tendsto (fun j : ℕ => ∫ z,softSupport (1/((j : ℝ)+1)) (x z) ∂populationGaussianLaw)
      atTop (𝓝 (populationPacking x)) := by
  rw [populationPacking_integral]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun j => (softSupport_continuous _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable x))
    (integrable_const _)
  · intro j
    apply ae_of_all
    intro z
    rw [Real.norm_of_nonneg (softSupport_nonneg _ _)]
    exact softSupport_le_one _ _
  · exact ae_of_all _ (fun z => softSupport_nat_pointwise (x z))

/-- The true population packing and positive-slack probabilities sum
to one. This invokes the previously established Gaussian-null boundary. -/
theorem GaussianPopulationSolution.packing_complement {m σ : ℝ}
    (p : GaussianPopulationSolution m σ) (hσ : 0 < σ) :
    populationPacking p.n+populationPacking p.s=1 := by
  rw [populationPacking_integral p.n,populationPacking_integral p.s,
    ← integral_add (populationPositiveIndicator_integrable p.n)
      (populationPositiveIndicator_integrable p.s)]
  have he : (fun z => positiveIndicator (p.n z)+positiveIndicator (p.s z)) =ᵐ[populationGaussianLaw]
      (fun _ => (1 : ℝ)) := by
    filter_upwards [gaussianPopulation_support_complement p.n p.s p.consumer_pos p.slack_pos
      p.complementary (p.zero_boundary_null hσ)] with z hz
    by_cases hn : 0 < p.n z
    · simp [positiveIndicator,hn,hz.mp hn]
    · have hs : 0 < p.s z := by
        by_contra h
        exact hn (hz.mpr h)
      simp [positiveIndicator,hn,hs]
  rw [integral_congr_ae he]
  simp

/-- The exact cutoff approximation hypothesis required by the support
squeeze is now proved for the actual Gaussian solution. -/
theorem GaussianPopulationSolution.packing_cutoffs_close {m σ : ℝ}
    (p : GaussianPopulationSolution m σ) (hσ : 0 < σ) :
    ∀ ε > 0, ∃ δ > 0,
      populationPacking p.n-ε < (∫ z,softSupport δ (p.n z) ∂populationGaussianLaw) ∧
      1-populationPacking p.n-ε < (∫ z,softSupport δ (p.s z) ∂populationGaussianLaw) := by
  intro ε hε
  have hn := (populationSoftSupport_tendsto p.n).eventually
    (eventually_gt_nhds (by linarith : populationPacking p.n-ε < populationPacking p.n))
  have hs := (populationSoftSupport_tendsto p.s).eventually
    (eventually_gt_nhds (by linarith : populationPacking p.s-ε < populationPacking p.s))
  obtain ⟨j,hj,hsj⟩ := (hn.and hs).exists
  refine ⟨1/((j : ℝ)+1),by positivity,hj,?_⟩
  have he := p.packing_complement hσ
  have ht : 1-populationPacking p.n-ε=populationPacking p.s-ε := by linarith
  rw [ht]
  exact hsj



/-- A simple uniform upper bound for the unit Gaussian density. -/
theorem standardGaussian_pdf_le_one (x : ℝ) : gaussianPDF 0 1 x ≤ 1 := by
  have hs : 1 ≤ Real.sqrt (2*Real.pi) := by
    have hh := Real.sqrt_le_sqrt (show (1:ℝ) ≤ 2*Real.pi by linarith [Real.pi_gt_three])
    simpa using hh
  have hinv : (Real.sqrt (2*Real.pi))⁻¹ ≤ 1 := by
    apply (inv_le_one₀ (by linarith : 0 < Real.sqrt (2*Real.pi))).2
    exact hs
  have hexp : Real.exp (-x^2/2) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    nlinarith only [sq_nonneg x]
  unfold gaussianPDF
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  calc
    _ ≤ 1*1 := mul_le_mul hinv hexp (Real.exp_nonneg _) (by norm_num)
    _ = _ := by norm_num

/-- The mass of a real interval is at most its length under the
standard Gaussian. This uses the actual density, not an axiom. -/
theorem standardGaussian_interval_real_le (a b : ℝ) (hab : a ≤ b) :
    (gaussianReal 0 1).real (Set.Icc a b) ≤ b-a := by
  have h : gaussianReal 0 1 (Set.Icc a b) ≤ ENNReal.ofReal (b-a) := by
    rw [gaussianReal_apply 0 (by norm_num : (1:NNReal) ≠ 0)]
    calc
      _ ≤ ∫⁻ _ : ℝ in Set.Icc a b, (1:ℝ≥0∞) := lintegral_mono standardGaussian_pdf_le_one
      _ = _ := by simp [Real.volume_Icc]
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  simpa [Measure.real,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] using hh

/-- Exact marginal real probability under the actual Gaussian pair. -/
theorem populationGaussian_snd_measureReal (S : Set ℝ) (hS : MeasurableSet S) :
    populationGaussianLaw.real (Prod.snd ⁻¹' S) = (gaussianReal 0 1).real S := by
  have hm := measurePreserving_snd (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
  have he : populationGaussianLaw (Prod.snd ⁻¹' S) = gaussianReal 0 1 S := by
    rw [← Measure.map_apply measurable_snd hS]
    exact congrArg (fun μ : Measure ℝ => μ S) hm.map_eq
  exact congrArg ENNReal.toReal he

/-- A uniform anti-concentration bound for the extinction derivative.
The small-scale regime uses the second moment; the large-scale regime
uses the Gaussian density bound. The constants are deliberately loose. -/
theorem populationGaussian_extinction_smallball (v t : ℝ)
    (hv : v ≤ 10) (ht : 0 ≤ t) :
    populationGaussianLaw.real {z | |-19+v+t*z.2| ≤ 1/4} ≤ 1/5 := by
  let S : Set (ℝ × ℝ) := {z | |-19+v+t*z.2| ≤ 1/4}
  change populationGaussianLaw.real S ≤ 1/5
  by_cases ht3 : t ≤ 3
  · have hsub : S ⊆ {z : ℝ × ℝ | (25:ℝ)/4 ≤ z.2^2} := by
      intro z hz
      change |-19+v+t*z.2| ≤ 1/4 at hz
      have hl := (abs_le.mp hz).1
      have hp : (5:ℝ)/2 ≤ z.2 := by
        by_contra! hh
        have hm := mul_le_mul_of_nonneg_left hh.le ht
        have hm' := mul_le_mul_of_nonneg_right ht3 (by norm_num : (0:ℝ) ≤ 5/2)
        nlinarith only [hl,hv,hm,hm']
      change (25:ℝ)/4 ≤ z.2^2
      nlinarith only [hp,mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ z.2+5/2 by linarith)]
    have hMark := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all populationGaussianLaw (fun z : ℝ × ℝ => sq_nonneg z.2))
      populationGaussian_snd_memLp.integrable_sq (25/4 : ℝ)
    rw [populationGaussian_snd_second_moment] at hMark
    have hh := measureReal_mono (μ := populationGaussianLaw) hsub
    linarith only [hMark,hh]
  · have ht0 : 0 < t := by linarith
    let a := (19-v-1/4)/t
    let b := (19-v+1/4)/t
    have hab : a ≤ b := by
      unfold a b
      exact div_le_div_of_nonneg_right (by linarith) ht
    have hsub : S ⊆ Prod.snd ⁻¹' Set.Icc a b := by
      intro z hz
      change |-19+v+t*z.2| ≤ 1/4 at hz
      obtain ⟨hl,hu⟩ := abs_le.mp hz
      change a ≤ z.2 ∧ z.2 ≤ b
      unfold a b
      exact ⟨(div_le_iff₀ ht0).mpr (by linarith),
        (le_div_iff₀ ht0).mpr (by linarith)⟩
    have hlen : b-a=(1/2)/t := by unfold a b; ring
    have hlen' : b-a ≤ 1/6 := by
      rw [hlen]
      apply (div_le_iff₀ ht0).mpr
      linarith
    calc
      _ ≤ populationGaussianLaw.real (Prod.snd ⁻¹' Set.Icc a b) :=
        measureReal_mono hsub
      _ = (gaussianReal 0 1).real (Set.Icc a b) :=
        populationGaussian_snd_measureReal _ measurableSet_Icc
      _ ≤ b-a := standardGaussian_interval_real_le a b hab
      _ ≤ 1/5 := hlen'.trans (by norm_num)

/-- Real-probability Chebyshev bound for every actual population L2
vector, with no independence requirement. -/
theorem population_square_tail (x : Lp ℝ 2 populationGaussianLaw)
    (ε : ℝ) (hε : 0 < ε) :
    populationGaussianLaw.real {z | ε ≤ |x z|} ≤ ‖x‖^2/ε^2 := by
  have hi : Integrable (fun z => (x z)^2) populationGaussianLaw := (Lp.memLp x).integrable_sq
  have hMark := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all populationGaussianLaw (fun z => sq_nonneg (x z))) hi (ε^2)
  have hnorm : ‖x‖^2=∫ z,(x z)^2 ∂populationGaussianLaw := by
    rw [← real_inner_self_eq_norm_sq,population_inner_integral_mul]
    simp_rw [pow_two]
  rw [← hnorm] at hMark
  have hsub : {z | ε ≤ |x z|} ⊆ {z | ε^2 ≤ (x z)^2} := by
    intro z hz
    change ε ≤ |x z| at hz
    change ε^2 ≤ (x z)^2
    rw [← sq_abs (x z)]
    exact pow_le_pow_left₀ hε.le hz 2
  have hm := measureReal_mono (μ := populationGaussianLaw) hsub
  apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
  have hh := mul_le_mul_of_nonneg_left hm (sq_nonneg ε)
  nlinarith only [hh,hMark]



/-- The mass identity bounds the consumer mean uniformly, even though
the L2 norm of the consumer need not have a uniform bound in sigma. -/
theorem GaussianPopulationSolution.consumer_mean_bound {m σ : ℝ}
    (p : GaussianPopulationSolution m σ) (hm : 0 < m) :
    ⟪populationGaussianOne,p.n⟫_ℝ ≤ 1/m := by
  have hu : 0 ≤ ⟪populationGaussianOne,p.r⟫_ℝ :=
    populationGaussian_mean_nonneg p.r
      ((populationResourceEnergy_positive_ae _ p.r p.energy_finite).mono (fun _ h => h.le))
  have h := p.mass_balance
  apply (le_div_iff₀ hm).mpr
  nlinarith only [h,hu]

/-- The reference resource controls sigma times the consumer norm for
all genuine signed population saddles, uniformly at small disorder. -/
theorem gaussianPopulation_signed_noise_norm_uniform (m : ℝ) (hm : 0 < m) :
    ∃ T > 0, ∃ σ0 > 0, ∀ σ, 0 < σ → σ < σ0 →
      ∀ p : GaussianPopulationSolution m σ, σ*‖p.n‖ ≤ T := by
  let r := populationReference m hm
  let F := (populationResourceEnergy populationGaussianLaw r).toReal
  let d := populationReferenceD m hm
  let T := max 1 (2*(F-1)/d)
  have hd : 0 < d := populationReferenceD_pos m hm
  have hT : 0 < T := (by norm_num : (0:ℝ) < 1).trans_le (le_max_left _ _)
  obtain ⟨σ0,hσ0,hupper⟩ := populationReference_weakDisorder_upper m hm
  refine ⟨T,hT,σ0,hσ0,?_⟩
  intro σ hσ hs p
  have hv := populationGaussian_mean_nonneg p.n p.consumer_pos
  have hF := populationResourceEnergy_real_ge_one _ p.r p.energy_finite
  have hmin := p.min_resource r 0 (populationReference_energy_finite m hm) (populationPositiveCone_zero _)
  rw [p.value_eq,populationSignedSlackPayoff_expand r 0 p.n m σ,inner_zero_right,add_zero] at hmin
  have h := hupper σ hσ hs p.n p.consumer_pos
  rw [populationPayoff_coe_real _ _ _ _ _ _ _ _ (populationReference_energy_finite m hm),
    EReal.coe_le_coe_iff] at h
  change populationRealPayoff populationGaussianLaw populationGaussianOne populationGaussianG
    populationGaussianH m σ r p.n ≤ F-(m/4)*⟪populationGaussianOne,p.n⟫_ℝ-σ*d*‖p.n‖/2 at h
  have hnon : 0 ≤ (m/4)*⟪populationGaussianOne,p.n⟫_ℝ := by positivity
  have hb : σ*‖p.n‖ ≤ 2*(F-1)/d := by
    apply (le_div_iff₀ hd).mpr
    nlinarith only [hF,hmin,h,hnon]
  exact hb.trans (le_max_right _ _)

/-- Uniform vanishing of the positive noise correlation as sigma goes
to zero, derived from the actual Gaussian L2 tail and mass identity. -/
theorem gaussianPopulation_signed_noise_uniform (m : ℝ) (hm : 0 < m) :
    ∀ ε > 0, ∃ σ0 > 0, ∀ σ, 0 < σ → σ < σ0 →
      ∀ p : GaussianPopulationSolution m σ, σ*⟪populationGaussianG,p.n⟫_ℝ < ε := by
  intro ε hε
  obtain ⟨T,hT,σ1,hσ1,hNorm⟩ := gaussianPopulation_signed_noise_norm_uniform m hm
  obtain ⟨A,hA,hTail⟩ := populationGaussianTail_small (ε/(2*T)) (by positivity)
  let σ2 := ε*m/(2*(A+1))
  have hσ2 : 0 < σ2 := by unfold σ2; positivity
  refine ⟨min σ1 σ2,lt_min hσ1 hσ2,?_⟩
  intro σ hσ hs p
  have hN := hNorm σ hσ (hs.trans_le (min_le_left _ _)) p
  have hv := p.consumer_mean_bound hm
  have hv0 := populationGaussian_mean_nonneg p.n p.consumer_pos
  have hs' : σ < σ2 := hs.trans_le (min_le_right _ _)
  have hσA : σ*(A+1) < ε*m/2 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2*(A+1))).mp hs'
    change σ*(2*(A+1)) < ε*m at h
    nlinarith only [h]
  have hfirst : σ*A*⟪populationGaussianOne,p.n⟫_ℝ < ε/2 := by
    have hh := mul_le_mul_of_nonneg_left hv (mul_nonneg hσ.le hA)
    have hh' : σ*A/m < ε/2 := by
      apply (div_lt_iff₀ hm).mpr
      nlinarith only [hσA,hσ]
    exact hh.trans_lt (by simpa [div_eq_mul_inv,mul_assoc] using hh')
  have htail := hTail A le_rfl hA
  have htailT : ‖populationGaussianTail A hA‖*T < ε/2 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 2*T)).mp htail
    nlinarith only [hh]
  have hsecond : ‖populationGaussianTail A hA‖*(σ*‖p.n‖) < ε/2 :=
    (mul_le_mul_of_nonneg_left hN (norm_nonneg _)).trans_lt htailT
  have hsplit := populationGaussian_tail_split p.n p.consumer_pos A hA
  have hh := mul_le_mul_of_nonneg_left hsplit hσ.le
  nlinarith only [hh,hfirst,hsecond]

/-- The actual L2 constant resource has the scalar logarithmic energy. -/
theorem populationConstantResource_energy (c : ℝ) (hc : 0 < c) :
    populationResourceEnergy populationGaussianLaw (c • populationGaussianOne) ≠ ⊤ ∧
    (populationResourceEnergy populationGaussianLaw (c • populationGaussianOne)).toReal =
      resourceCost c := by
  have hAE : ∀ᵐ z ∂populationGaussianLaw, (c • populationGaussianOne :
      Lp ℝ 2 populationGaussianLaw) z = c := by
    filter_upwards [Lp.coeFn_smul c populationGaussianOne,populationGaussianOne_ae] with z hz he
    rw [hz]
    change c*populationGaussianOne z=c
    rw [he,mul_one]
  have he : populationResourceEnergy populationGaussianLaw (c • populationGaussianOne)=
      ENNReal.ofReal (resourceCost c) := by
    unfold populationResourceEnergy
    calc
      _ = ∫⁻ _ : ℝ × ℝ, ENNReal.ofReal (resourceCost c) ∂populationGaussianLaw := by
        apply lintegral_congr_ae
        filter_upwards [hAE] with z hz
        rw [hz,extendedResourceCost,if_pos hc]
      _ = _ := by simp
  rw [he]
  exact ⟨ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal
    ((by norm_num : (0:ℝ) ≤ 1).trans (resourceCost_ge_one c hc))⟩

/-- Lower and upper saddle tests at the exact zero-disorder solution
bound the logarithmic Bregman divergence of the true resource. -/
theorem GaussianPopulationSolution.zero_disorder_energy_gap {σ : ℝ}
    (p : GaussianPopulationSolution (1/10) σ) (hσ : 0 ≤ σ) :
    (populationResourceEnergy populationGaussianLaw p.r).toReal-resourceCost (1/20)+
      19*(⟪populationGaussianOne,p.r⟫_ℝ-1/20) ≤
        σ*(19/2)*‖p.r‖+(σ*⟪populationGaussianG,p.n⟫_ℝ)/20 := by
  let e := populationGaussianOne
  let g := populationGaussianG
  let h := populationGaussianH
  let r0 := (1/20:ℝ) • e
  let n0 := (19/2:ℝ) • e
  have hr0 := populationConstantResource_energy (1/20) (by norm_num)
  have hn0 : n0 ∈ populationPositiveCone populationGaussianLaw :=
    populationPositiveCone_smul populationGaussianLaw populationGaussianOne
      populationGaussianOne_positive (19/2) (by norm_num)
  have hslack := population_inner_nonneg _ n0 p.s hn0 p.slack_pos
  have hmax := p.max_signed n0
  rw [p.value_eq,populationSignedSlackPayoff_expand p.r p.s n0 (1/10) σ] at hmax
  have hmin := p.min_resource r0 0 hr0.1 (populationPositiveCone_zero _)
  rw [p.value_eq,populationSignedSlackPayoff_expand r0 0 p.n (1/10) σ,inner_zero_right,add_zero] at hmin
  have he : ⟪e,e⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq]; simp [e,populationGaussianOne_norm]
  have hg : ⟪g,e⟫_ℝ=0 := populationGaussianG_centered
  have hh : ⟪h,e⟫_ℝ=0 := populationGaussianH_centered
  have heN : ‖e‖=1 := populationGaussianOne_norm
  have hcor : -‖p.r‖ ≤ ⟪h,p.r⟫_ℝ := by
    have hh := abs_real_inner_le_norm h p.r
    rw [show ‖h‖=1 from populationGaussianH_norm,one_mul] at hh
    exact (abs_le.mp hh).1
  have hcor' := mul_le_mul_of_nonneg_left hcor (show 0 ≤ σ*(19/2) by positivity)
  change (populationRealPayoff populationGaussianLaw e g h (1/10) σ p.r n0+
      ⟪n0,p.s⟫_ℝ) ≤ (populationResourceEnergy populationGaussianLaw p.r).toReal at hmax
  -- The right hand side of the preceding display is the saddle energy;
  -- the slack pairing remains nonnegative.
  change (populationResourceEnergy populationGaussianLaw p.r).toReal ≤
    populationRealPayoff populationGaussianLaw e g h (1/10) σ r0 p.n at hmin
  unfold populationRealPayoff n0 at hmax
  simp only [real_inner_smul_left,real_inner_smul_right,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ)≤19/2),he,heN,hg,mul_zero,zero_mul,mul_one,add_zero] at hmax
  unfold populationRealPayoff r0 at hmin
  simp only [real_inner_smul_left,real_inner_smul_right,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/20),he,heN,hh,mul_zero,zero_mul,mul_one,add_zero] at hmin
  have heR : (populationResourceEnergy populationGaussianLaw ((1/20:ℝ) • e)).toReal=
    resourceCost (1/20) := hr0.2
  rw [heR] at hmin
  have hs0 : 0 ≤ (19/2:ℝ)*⟪e,p.s⟫_ℝ := by
    simpa only [n0,real_inner_smul_left] using hslack
  change (populationResourceEnergy populationGaussianLaw p.r).toReal-resourceCost (1/20)+
      19*(⟪e,p.r⟫_ℝ-1/20) ≤ σ*(19/2)*‖p.r‖+(σ*⟪g,p.n⟫_ℝ)/20
  nlinarith only [hmax,hmin,hcor',hs0,real_inner_comm e p.n]



/-- Scalar zero-disorder Bregman divergence at the prescribed resource
r0=1/20. A substantial reciprocal error has a strictly positive cost. -/
theorem resourceCost_zeroDisorder_inverse_gap (x : ℝ) (hx : 0 < x) :
    (1/8:ℝ) ≤ |x⁻¹-20| →
      (1/1000000:ℝ) ≤ resourceCost x-resourceCost (1/20)+19*(x-1/20) := by
  intro hbad
  have hy : 0 < 20*x := by positivity
  have hlog : Real.log (20*x)=Real.log x-Real.log (1/20) := by
    have he : 20*x=x/(1/20) := by ring
    rw [he,Real.log_div hx.ne' (by norm_num)]
  have hg := resource_ratio_sqrt_gap (20*x) hy
  have he : resourceCost x-resourceCost (1/20)+19*(x-1/20)=20*x-1-Real.log (20*x) := by
    unfold resourceCost
    rw [hlog]
    ring
  rw [he]
  by_contra! hsmall
  have hsq : (Real.sqrt (20*x)-1)^2 < (1/1000:ℝ)^2 := by
    linarith only [hg,hsmall]
  have habs : |Real.sqrt (20*x)-1| < (1/1000:ℝ) := by
    by_contra! hh
    have hh' := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/1000) hh 2
    rw [sq_abs] at hh'
    exact (not_lt_of_ge hh') hsq
  obtain ⟨hl,hu⟩ := abs_lt.mp habs
  have hL : 0 < (Real.sqrt (20*x)-999/1000)*(Real.sqrt (20*x)+999/1000) :=
    mul_pos (by linarith only [hl]) (by positivity)
  have hU : 0 < (1001/1000-Real.sqrt (20*x))*(1001/1000+Real.sqrt (20*x)) :=
    mul_pos (by linarith only [hu]) (by positivity)
  have hs := Real.sq_sqrt hy.le
  have hxL : (199:ℝ)/4000 < x := by nlinarith only [hL,hs]
  have hxU : x < (201:ℝ)/4000 := by nlinarith only [hU,hs]
  have hiU : 1/x < 20+1/8 := (div_lt_iff₀ hx).mpr (by linarith only [hxL])
  have hiL : 20-1/8 < 1/x := (lt_div_iff₀ hx).mpr (by linarith only [hxU])
  have hiU' : x⁻¹ < 20+1/8 := by simpa only [one_div] using hiU
  have hiL' : 20-1/8 < x⁻¹ := by simpa only [one_div] using hiL
  have habs' : |x⁻¹-20| < 1/8 := abs_lt.mpr ⟨by linarith only [hiL'],by linarith only [hiU']⟩
  exact (not_lt_of_ge hbad) habs'

/-- The integral Bregman cost controls the probability of a reciprocal
resource error; the set inclusion uses only a.e. resource positivity. -/
theorem population_zero_disorder_inverse_tail
    (r : Lp ℝ 2 populationGaussianLaw)
    (hr : populationResourceEnergy populationGaussianLaw r ≠ ⊤) :
    populationGaussianLaw.real {z | (1/8:ℝ)≤|(r z)⁻¹-20|} ≤
      1000000*((populationResourceEnergy populationGaussianLaw r).toReal-resourceCost (1/20)+
        19*(⟪populationGaussianOne,r⟫_ℝ-1/20)) := by
  let μ := populationGaussianLaw
  let Q : ℝ × ℝ → ℝ := fun z => resourceCost (r z)-resourceCost (1/20)+19*(r z-1/20)
  obtain ⟨hi,hI⟩ := populationResourceEnergy_integrable μ r hr
  have hir : Integrable r μ := (Lp.memLp r).integrable (by norm_num)
  have h1 : Integrable (fun z => resourceCost (r z)-resourceCost (1/20)) μ :=
    hi.sub (integrable_const _)
  have h2 : Integrable (fun z => r z-1/20) μ := hir.sub (integrable_const _)
  have h3 : Integrable (fun z => 19*(r z-1/20)) μ := h2.const_mul 19
  have hQ : Integrable Q μ := h1.add h3
  have hQ0 : ∀ᵐ z ∂μ, 0 ≤ Q z := by
    filter_upwards [populationResourceEnergy_positive_ae μ r hr] with z hz
    have ht := resourceCost_tangent (r z) (1/20) hz (by norm_num)
    norm_num at ht
    change 0 ≤ resourceCost (r z)-resourceCost (1/20)+19*(r z-1/20)
    linarith only [ht]
  have hInt : (∫ z,Q z ∂μ)=
      (populationResourceEnergy μ r).toReal-resourceCost (1/20)+
        19*(⟪populationGaussianOne,r⟫_ℝ-1/20) := by
    unfold Q
    rw [integral_add h1 h3,integral_sub hi (integrable_const _),integral_const_mul,
      integral_sub hir (integrable_const _),← hI]
    change _=_
    simp [μ,populationGaussian_mean_integral]
  have hmark := mul_meas_ge_le_integral_of_nonneg hQ0 hQ (1/1000000:ℝ)
  rw [hInt] at hmark
  have hsub : {z | (1/8:ℝ)≤|(r z)⁻¹-20|} ≤ᵐ[μ] {z | (1/1000000:ℝ)≤Q z} := by
    filter_upwards [populationResourceEnergy_positive_ae μ r hr] with z hz
    intro h
    exact resourceCost_zeroDisorder_inverse_gap (r z) hz h
  have hle := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)
  change μ.real {z | (1/8:ℝ)≤|(r z)⁻¹-20|} ≤ μ.real {z | (1/1000000:ℝ)≤Q z} at hle
  change μ.real {z | (1/8:ℝ)≤|(r z)⁻¹-20|} ≤ _
  linarith only [hmark,hle]

/-- A quantitative extinction bound for the genuine population solution
at the official mortality 1/10. It follows from the Euler equation,
the preceding anti-concentration lemma, and two controlled tails. -/
theorem GaussianPopulationSolution.extinction_bound {σ : ℝ}
    (p : GaussianPopulationSolution (1/10) σ) (hσ : 0 < σ) :
    1-populationPacking p.n ≤ 1/5+
      1000000*((populationResourceEnergy populationGaussianLaw p.r).toReal-resourceCost (1/20)+
        19*(⟪populationGaussianOne,p.r⟫_ℝ-1/20))+
      64*(σ*⟪populationGaussianG,p.n⟫_ℝ)^2 := by
  let μ := populationGaussianLaw
  let r := p.r
  let n := p.n
  let v := ⟪populationGaussianOne,n⟫_ℝ
  let t := σ*‖n‖
  let a := σ*⟪populationGaussianG,n⟫_ℝ/‖r‖
  let w := a • r
  let S : Set (ℝ × ℝ) := {z | |-19+v+t*z.2|≤1/4}
  let A : Set (ℝ × ℝ) := {z | (1/8:ℝ)≤|(r z)⁻¹-20|}
  let B : Set (ℝ × ℝ) := {z | (1/8:ℝ)≤|w z|}
  let E : Set (ℝ × ℝ) := {z | ¬0<n z}
  have hv : v ≤ 10 := by
    have hh := p.consumer_mean_bound (by norm_num : (0:ℝ)<1/10)
    norm_num at hh
    exact hh
  have ht : 0 ≤ t := by unfold t; positivity
  have hS : μ.real S ≤ 1/5 := populationGaussian_extinction_smallball v t hv ht
  have hA := population_zero_disorder_inverse_tail r p.energy_finite
  have hB := population_square_tail w (1/8) (by norm_num)
  have hq : 0 < ‖r‖ := norm_pos_iff.mpr
    (populationResourceEnergy_nonzero _ r p.energy_finite)
  have ha : 0 ≤ a := div_nonneg (mul_nonneg hσ.le p.G_pos.le) (norm_nonneg _)
  have hw : ‖w‖=σ*⟪populationGaussianG,n⟫_ℝ := by
    unfold w
    rw [norm_smul,Real.norm_of_nonneg ha]
    unfold a
    field_simp [hq.ne']
  rw [hw] at hB
  have hsub : E ≤ᵐ[μ] S ∪ (A ∪ B) := by
    filter_upwards [p.resource_euler,p.consumer_pos,Lp.coeFn_smul a r] with z he hn hwz
    intro hz
    change ¬0<n z at hz
    have hn0 : n z=0 := le_antisymm (le_of_not_gt hz) hn
    by_cases ha' : z ∈ A
    · exact Or.inr (Or.inl ha')
    by_cases hb' : z ∈ B
    · exact Or.inr (Or.inr hb')
    left
    change |-19+v+t*z.2| ≤ 1/4
    change ¬(1/8:ℝ)≤|(r z)⁻¹-20| at ha'
    change ¬(1/8:ℝ)≤|w z| at hb'
    change w z=a*r z at hwz
    have ha'' := abs_lt.mp (lt_of_not_ge ha')
    have hb'' := abs_lt.mp (lt_of_not_ge hb')
    rw [hwz] at hb''
    change 1-(r z)⁻¹+n z+v+a*r z+t*z.2=0 at he
    rw [hn0] at he
    exact abs_le.mpr ⟨by linarith only [he,ha''.1,hb''.2],by linarith only [he,ha''.2,hb''.1]⟩
  have hle : μ.real E ≤ μ.real (S ∪ (A ∪ B)) :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)
  have hU := (measureReal_union_le (μ := μ) S (A ∪ B)).trans
    (add_le_add le_rfl (measureReal_union_le (μ := μ) A B))
  have hMeas : MeasurableSet {z | 0<n z} :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable n).measurable
  have hE : μ.real E=1-populationPacking n := by
    change μ.real ({z | 0<n z} : Set (ℝ × ℝ))ᶜ = _
    rw [measureReal_compl hMeas]
    simp [μ,populationPacking]
  change μ.real A ≤ _ at hA
  change μ.real B ≤ (σ*⟪populationGaussianG,n⟫_ℝ)^2/(1/8:ℝ)^2 at hB
  change 1-populationPacking n ≤ 1/5+
      1000000*((populationResourceEnergy populationGaussianLaw r).toReal-resourceCost (1/20)+
        19*(⟪populationGaussianOne,r⟫_ℝ-1/20))+
      64*(σ*⟪populationGaussianG,n⟫_ℝ)^2
  rw [← hE]
  have hB' : μ.real B ≤ 64*(σ*⟪populationGaussianG,n⟫_ℝ)^2 := by
    calc
      _ ≤ _ := hB
      _ = _ := by ring
  linarith only [hle,hU,hS,hA,hB']

/-- The strict majority packing conclusion holds uniformly at
sufficiently small positive disorder for the actual population saddle.
This establishes the existence of a threshold, not its explicit value. -/
theorem gaussianPopulation_exists_packing_majority :
    ∃ KR ≥ 1, ∃ σ0 > 0, ∀ σ, 0 < σ → σ < σ0 →
      ∃ KN > 0, ∃ KS > 0, ∃ p : GaussianPopulationSolution (1/10) σ,
        ‖p.r‖ < KR ∧ ‖p.n‖ < KN ∧ ‖p.s‖ < KS ∧ 1/2 < populationPacking p.n := by
  obtain ⟨KR,hKR,σ1,hσ1,hExist⟩ :=
    gaussianPopulation_exists_signed_solution (1/10) (by norm_num) (by norm_num)
  let ε : ℝ := 1/100000000
  have hε : 0 < ε := by norm_num [ε]
  obtain ⟨σ2,hσ2,hNoise⟩ := gaussianPopulation_signed_noise_uniform (1/10) (by norm_num) ε hε
  let σ3 := ε/(KR+1)
  have hσ3 : 0 < σ3 := by unfold σ3; apply div_pos hε; linarith
  refine ⟨KR,hKR,min σ1 (min σ2 σ3),lt_min hσ1 (lt_min hσ2 hσ3),?_⟩
  intro σ hσ hσlt
  have h1 := hσlt.trans_le (min_le_left _ _)
  have h2 := (hσlt.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have h3 := (hσlt.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  obtain ⟨KN,hKN,KS,hKS,p,hr,hn,hs⟩ := hExist σ hσ h1
  refine ⟨KN,hKN,KS,hKS,p,hr,hn,hs,?_⟩
  have hnoise := hNoise σ hσ h2 p
  have hnoise0 : 0 ≤ σ*⟪populationGaussianG,p.n⟫_ℝ := mul_nonneg hσ.le p.G_pos.le
  have hσr : σ*‖p.r‖ < ε := by
    have h := (lt_div_iff₀ (by linarith : 0<KR+1)).mp h3
    change σ*(KR+1)<ε at h
    have hh := mul_le_mul_of_nonneg_left hr.le hσ.le
    exact hh.trans_lt ((mul_lt_mul_of_pos_left (show KR<KR+1 by linarith) hσ).trans h)
  have hG := p.zero_disorder_energy_gap hσ.le
  have hE := p.extinction_bound hσ
  have hD : (populationResourceEnergy populationGaussianLaw p.r).toReal-resourceCost (1/20)+
      19*(⟪populationGaussianOne,p.r⟫_ℝ-1/20) ≤ 1/8000000 := by
    unfold ε at hnoise hσr
    nlinarith only [hG,hσr,hnoise]
  have hN : (σ*⟪populationGaussianG,p.n⟫_ℝ)^2 ≤ (1/32:ℝ)^2 := by
    apply pow_le_pow_left₀ hnoise0
    unfold ε at hnoise
    linarith only [hnoise]
  linarith only [hE,hD,hN]



/-- A measurable equal-mass partition of the actual Gaussian law.
The existence of sufficiently accurate partitions for Gaussian samples
is a separate theorem; it is not assumed as a property of every array. -/
structure GaussianEqualMassPartition (M : ℕ) where
  index : ℝ × ℝ → Fin M
  measurable_index : Measurable index
  mass : ∀ i : Fin M, populationGaussianLaw.real (index ⁻¹' {i}) = 1/(M:ℝ)

/-- Every finite array gives a square-integrable step function. -/
theorem GaussianEqualMassPartition.step_memLp {M : ℕ}
    (P : GaussianEqualMassPartition M) (x : Fin M → ℝ) :
    MemLp (fun z => x (P.index z)) 2 populationGaussianLaw := by
  classical
  have hm : Measurable (fun z => x (P.index z)) :=
    (measurable_of_finite x).comp P.measurable_index
  apply (memLp_const (∑ i : Fin M, |x i|)).of_le hm.aestronglyMeasurable
  apply ae_of_all
  intro z
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (Finset.sum_nonneg (fun i _ => abs_nonneg (x i)))]
  exact Finset.single_le_sum (fun i _ => abs_nonneg (x i)) (Finset.mem_univ (P.index z))

noncomputable def GaussianEqualMassPartition.step {M : ℕ}
    (P : GaussianEqualMassPartition M) (x : Fin M → ℝ) :
    Lp ℝ 2 populationGaussianLaw :=
  (P.step_memLp x).toLp (fun z => x (P.index z))

theorem GaussianEqualMassPartition.step_ae {M : ℕ}
    (P : GaussianEqualMassPartition M) (x : Fin M → ℝ) :
    P.step x =ᵐ[populationGaussianLaw] (fun z => x (P.index z)) :=
  MemLp.coeFn_toLp (P.step_memLp x)

/-- Integration over the partition is exactly the normalized empirical
sum, not an approximation. -/
theorem GaussianEqualMassPartition.integral_array {M : ℕ}
    (P : GaussianEqualMassPartition M) (x : Fin M → ℝ) :
    (∫ z,x (P.index z) ∂populationGaussianLaw)=(∑ i,x i)/(M:ℝ) := by
  classical
  let S : Fin M → Set (ℝ × ℝ) := fun i => P.index ⁻¹' {i}
  have hm (i : Fin M) : MeasurableSet (S i) :=
    P.measurable_index (measurableSet_singleton i)
  have he : (fun z => x (P.index z)) =
      (fun z => ∑ i : Fin M,(S i).indicator (fun _ => x i) z) := by
    funext z
    simp [S,Set.indicator]
  rw [he,integral_finsetSum Finset.univ (fun i _ =>
    (integrable_const (x i)).indicator (hm i))]
  calc
    _ = ∑ i : Fin M,(1/(M:ℝ))*x i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_indicator_const (x i) (hm i),smul_eq_mul]
      change populationGaussianLaw.real (P.index ⁻¹' {i}) * x i = _
      rw [P.mass i]
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- Exact normalized finite inner product. -/
noncomputable def empiricalInner {M : ℕ} (x y : Fin M → ℝ) : ℝ :=
  (∑ i,x i*y i)/(M:ℝ)

noncomputable def empiricalMean {M : ℕ} (x : Fin M → ℝ) : ℝ :=
  (∑ i,x i)/(M:ℝ)

noncomputable def empiricalNorm {M : ℕ} (x : Fin M → ℝ) : ℝ :=
  Real.sqrt (empiricalInner x x)

noncomputable def empiricalResourceEnergy {M : ℕ} (r : Fin M → ℝ) : ℝ :=
  (∑ i,resourceCost (r i))/(M:ℝ)

theorem GaussianEqualMassPartition.inner_step {M : ℕ}
    (P : GaussianEqualMassPartition M) (x y : Fin M → ℝ) :
    ⟪P.step x,P.step y⟫_ℝ=empiricalInner x y := by
  rw [population_inner_integral_mul]
  calc
    _ = ∫ z,x (P.index z)*y (P.index z) ∂populationGaussianLaw := by
      apply integral_congr_ae
      filter_upwards [P.step_ae x,P.step_ae y] with z hx hy
      rw [hx,hy]
    _ = _ := P.integral_array (fun i => x i*y i)

theorem GaussianEqualMassPartition.norm_step {M : ℕ}
    (P : GaussianEqualMassPartition M) (x : Fin M → ℝ) :
    ‖P.step x‖=empiricalNorm x := by
  unfold empiricalNorm
  rw [← P.inner_step x x,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

theorem GaussianEqualMassPartition.mean_step {M : ℕ}
    (P : GaussianEqualMassPartition M) (x : Fin M → ℝ) :
    ⟪populationGaussianOne,P.step x⟫_ℝ=empiricalMean x := by
  rw [populationGaussian_mean_integral]
  calc
    _ = ∫ z,x (P.index z) ∂populationGaussianLaw := integral_congr_ae (P.step_ae x)
    _ = _ := P.integral_array x

theorem GaussianEqualMassPartition.step_positive {M : ℕ}
    (P : GaussianEqualMassPartition M) (x : Fin M → ℝ) (hx : ∀ i, 0 ≤ x i) :
    P.step x ∈ populationPositiveCone populationGaussianLaw := by
  change ∀ᵐ z ∂populationGaussianLaw, 0 ≤ P.step x z
  filter_upwards [P.step_ae x] with z hz
  rw [hz]
  exact hx _

theorem GaussianEqualMassPartition.integral_test {M : ℕ}
    (P : GaussianEqualMassPartition M) (x : Fin M → ℝ) (ψ : ℝ → ℝ) :
    (∫ z,ψ (P.step x z) ∂populationGaussianLaw)=(∑ i,ψ (x i))/(M:ℝ) := by
  calc
    _ = ∫ z,ψ (x (P.index z)) ∂populationGaussianLaw := by
      apply integral_congr_ae
      filter_upwards [P.step_ae x] with z hz
      rw [hz]
    _ = _ := P.integral_array (fun i => ψ (x i))

theorem GaussianEqualMassPartition.energy_step {M : ℕ}
    (P : GaussianEqualMassPartition M) (r : Fin M → ℝ) (hr : ∀ i, 0 < r i) :
    populationResourceEnergy populationGaussianLaw (P.step r) ≠ ⊤ ∧
      (populationResourceEnergy populationGaussianLaw (P.step r)).toReal=empiricalResourceEnergy r := by
  have hp : ∀ᵐ z ∂populationGaussianLaw, 0 < P.step r z := by
    filter_upwards [P.step_ae r] with z hz
    rw [hz]
    exact hr _
  have hi : Integrable (fun z => resourceCost (P.step r z)) populationGaussianLaw := by
    apply ((P.step_memLp (fun i => resourceCost (r i))).integrable (by norm_num)).congr
    filter_upwards [P.step_ae r] with z hz
    rw [hz]
  have hn : ∀ᵐ z ∂populationGaussianLaw, 0 ≤ resourceCost (P.step r z) := by
    filter_upwards [hp] with z hz
    exact (by norm_num : (0:ℝ) ≤ 1).trans (resourceCost_ge_one _ hz)
  have he : populationResourceEnergy populationGaussianLaw (P.step r)=
      ENNReal.ofReal (∫ z,resourceCost (P.step r z) ∂populationGaussianLaw) := by
    unfold populationResourceEnergy
    calc
      _ = ∫⁻ z,ENNReal.ofReal (resourceCost (P.step r z)) ∂populationGaussianLaw := by
        apply lintegral_congr_ae
        filter_upwards [hp] with z hz
        rw [extendedResourceCost,if_pos hz]
      _ = _ := (ofReal_integral_eq_lintegral_ofReal hi hn).symm
  refine ⟨by rw [he]; exact ENNReal.ofReal_ne_top,?_⟩
  rw [he,ENNReal.toReal_ofReal (integral_nonneg_of_ae hn),P.integral_test r resourceCost]
  rfl

/-- Equation (8) on the common probability space agrees exactly with
the finite auxiliary objective with its own empirical Gaussian fields. -/
theorem GaussianEqualMassPartition.auxiliary_payoff {M : ℕ}
    (P : GaussianEqualMassPartition M) (r s n g h : Fin M → ℝ)
    (m σ : ℝ) (hr : ∀ i, 0 < r i) :
    populationRealPayoff populationGaussianLaw populationGaussianOne (P.step g) (P.step h)
      m σ (P.step r) (P.step n)+⟪P.step n,P.step s⟫_ℝ =
    empiricalResourceEnergy r+empiricalInner n r+
      (empiricalMean r-m)*empiricalMean n+
      σ*empiricalNorm r*empiricalInner g n+
      σ*empiricalNorm n*empiricalInner h r+empiricalInner n s := by
  unfold populationRealPayoff
  rw [(P.energy_step r hr).2]
  simp only [P.inner_step,P.mean_step,P.norm_step]

/-- The uniform replacement error in equation (24), on the actual L2
space and for any two pairs of Gaussian fields. -/
theorem populationPayoff_noise_error
    (r n g h g' h' : Lp ℝ 2 populationGaussianLaw) (m σ : ℝ)
    (hσ : 0 ≤ σ) :
    |populationRealPayoff populationGaussianLaw populationGaussianOne g' h' m σ r n-
      populationRealPayoff populationGaussianLaw populationGaussianOne g h m σ r n| ≤
        σ*‖r‖*‖n‖*(‖g'-g‖+‖h'-h‖) := by
  have he : populationRealPayoff populationGaussianLaw populationGaussianOne g' h' m σ r n-
      populationRealPayoff populationGaussianLaw populationGaussianOne g h m σ r n=
      σ*‖r‖*⟪g'-g,n⟫_ℝ+σ*‖n‖*⟪h'-h,r⟫_ℝ := by
    unfold populationRealPayoff
    rw [inner_sub_left,inner_sub_left]
    ring
  rw [he]
  calc
    _ ≤ |σ*‖r‖*⟪g'-g,n⟫_ℝ|+|σ*‖n‖*⟪h'-h,r⟫_ℝ| := abs_add_le _ _
    _ = σ*‖r‖*|⟪g'-g,n⟫_ℝ|+σ*‖n‖*|⟪h'-h,r⟫_ℝ| := by
      simp only [abs_mul,abs_of_nonneg hσ,abs_of_nonneg (norm_nonneg r),
        abs_of_nonneg (norm_nonneg n)]
    _ ≤ σ*‖r‖*(‖g'-g‖*‖n‖)+σ*‖n‖*(‖h'-h‖*‖r‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity))
        (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity))
    _ = _ := by ring



/-- Slicing any Gaussian-measurable set by the second coordinate gives
a continuous distribution function, even for an irregular set. -/
noncomputable def gaussianSliceMass (S : Set (ℝ × ℝ)) (a : ℝ) : ℝ :=
  populationGaussianLaw.real (S ∩ Prod.snd ⁻¹' Set.Iic a)

theorem gaussianSliceMass_mono (S : Set (ℝ × ℝ)) : Monotone (gaussianSliceMass S) := by
  intro a b hab
  apply measureReal_mono (h₂ := measure_ne_top _ _)
  intro z hz
  exact ⟨hz.1,le_trans hz.2 hab⟩

theorem gaussianSliceMass_increment (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    (a b : ℝ) (hab : a ≤ b) :
    gaussianSliceMass S b-gaussianSliceMass S a ≤ b-a := by
  let A := S ∩ Prod.snd ⁻¹' Set.Iic a
  let B := S ∩ Prod.snd ⁻¹' Set.Iic b
  have hA : MeasurableSet A := hS.inter (measurable_snd measurableSet_Iic)
  have hAB : A ⊆ B := fun z hz => ⟨hz.1,le_trans hz.2 hab⟩
  have hsub : B \ A ⊆ Prod.snd ⁻¹' Set.Icc a b := by
    intro z hz
    refine ⟨?_,hz.1.2⟩
    by_contra! h
    exact hz.2 ⟨hz.1.1,h.le⟩
  change populationGaussianLaw.real B-populationGaussianLaw.real A ≤ b-a
  rw [← measureReal_sdiff hAB hA]
  calc
    _ ≤ populationGaussianLaw.real (Prod.snd ⁻¹' Set.Icc a b) :=
      measureReal_mono hsub
    _ = _ := populationGaussian_snd_measureReal _ measurableSet_Icc
    _ ≤ _ := standardGaussian_interval_real_le a b hab

theorem gaussianSliceMass_continuous (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    Continuous (gaussianSliceMass S) := by
  apply (show LipschitzWith 1 (gaussianSliceMass S) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simp only [NNReal.coe_one,one_mul,Real.dist_eq]
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (gaussianSliceMass_mono S hab)),
      abs_of_nonpos (sub_nonpos.mpr hab),neg_sub,neg_sub]
    exact gaussianSliceMass_increment S hS a b hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (gaussianSliceMass_mono S hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact gaussianSliceMass_increment S hS b a hba

theorem gaussianSnd_tail (R : ℝ) (hR : 0 < R) :
    populationGaussianLaw.real {z | R ≤ |z.2|} ≤ 1/R^2 := by
  have hMark := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all populationGaussianLaw (fun z : ℝ × ℝ => sq_nonneg z.2))
    populationGaussian_snd_memLp.integrable_sq (R^2)
  rw [populationGaussian_snd_second_moment] at hMark
  have hsub : {z : ℝ × ℝ | R ≤ |z.2|} ⊆ {z : ℝ × ℝ | R^2 ≤ z.2^2} := by
    intro z hz
    change R ≤ |z.2| at hz
    change R^2 ≤ z.2^2
    rw [← sq_abs z.2]
    exact pow_le_pow_left₀ hR.le hz 2
  have hle := measureReal_mono (μ := populationGaussianLaw) hsub
  apply (le_div_iff₀ (sq_pos_of_pos hR)).mpr
  have hh := mul_le_mul_of_nonneg_left hle (sq_nonneg R)
  nlinarith only [hh,hMark]

/-- Arbitrary prescribed mass can be cut out of any measurable subset
of the actual two-dimensional Gaussian law. No abstract nonatomic
splitting or transport hypothesis is needed. -/
theorem populationGaussian_exists_subset_mass
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    (c : ℝ) (hc : 0 ≤ c) (hcm : c ≤ populationGaussianLaw.real S) :
    ∃ T ⊆ S, MeasurableSet T ∧ populationGaussianLaw.real T=c := by
  by_cases hc0 : c=0
  · exact ⟨∅,Set.empty_subset _,MeasurableSet.empty,by simp [hc0]⟩
  by_cases hcS : c=populationGaussianLaw.real S
  · exact ⟨S,Set.Subset.rfl,hS,hcS.symm⟩
  let d := min c (populationGaussianLaw.real S-c)
  have hd : 0 < d := lt_min (lt_of_le_of_ne hc (Ne.symm hc0))
    (sub_pos.mpr (lt_of_le_of_ne hcm hcS))
  let R := Real.sqrt (2/d)
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hR2 : R^2=2/d := Real.sq_sqrt (by positivity)
  have htail := gaussianSnd_tail R hR
  have hrecip : 1/R^2=d/2 := by rw [hR2]; field_simp [hd.ne']
  rw [hrecip] at htail
  have hd1 : d ≤ c := min_le_left _ _
  have hd2 : d ≤ populationGaussianLaw.real S-c := min_le_right _ _
  have hlow : gaussianSliceMass S (-R) ≤ c := by
    have hsub : S ∩ Prod.snd ⁻¹' Set.Iic (-R) ⊆ {z | R ≤ |z.2|} := by
      intro z hz
      have hz' : z.2 ≤ -R := hz.2
      change R ≤ |z.2|
      rw [abs_of_nonpos (by linarith : z.2 ≤ 0)]
      linarith
    have hh := measureReal_mono (μ := populationGaussianLaw) hsub
    change gaussianSliceMass S (-R) ≤ _ at hh
    linarith only [hh,htail,hd1,hd]
  have hhigh : c ≤ gaussianSliceMass S R := by
    let U := S ∩ Prod.snd ⁻¹' Set.Iic R
    have hU : MeasurableSet U := hS.inter (measurable_snd measurableSet_Iic)
    have hsub : S \ U ⊆ {z | R ≤ |z.2|} := by
      intro z hz
      have hz' : R < z.2 := by
        by_contra! h
        exact hz.2 ⟨hz.1,h⟩
      change R ≤ |z.2|
      exact hz'.le.trans (le_abs_self _)
    have hh := measureReal_mono (μ := populationGaussianLaw) hsub
    rw [measureReal_sdiff (show U ⊆ S from Set.inter_subset_left) hU] at hh
    change populationGaussianLaw.real S-gaussianSliceMass S R ≤ _ at hh
    linarith only [hh,htail,hd2,hd]
  obtain ⟨a,ha⟩ := intermediate_value_univ₂
    (gaussianSliceMass_continuous S hS) (continuous_const : Continuous (fun _ : ℝ => c))
    hlow hhigh
  exact ⟨S ∩ Prod.snd ⁻¹' Set.Iic a,Set.inter_subset_left,
    hS.inter (measurable_snd measurableSet_Iic),ha⟩

/-- Finite lists of prescribed nonnegative masses can be allocated
disjointly within an arbitrary measurable Gaussian set. -/
theorem populationGaussian_allocate_masses (n : ℕ)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : (∑ i,w i) ≤ populationGaussianLaw.real S) :
    ∃ E : Fin n → Set (ℝ × ℝ),
      (∀ i, E i ⊆ S) ∧ (∀ i, MeasurableSet (E i)) ∧
      (∀ i, populationGaussianLaw.real (E i)=w i) ∧
      Pairwise (fun i j => Disjoint (E i) (E j)) := by
  induction n generalizing S with
  | zero =>
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    rw [Fin.sum_univ_succ] at ht
    have hrest : 0 ≤ ∑ i : Fin n,w i.succ :=
      Finset.sum_nonneg (fun i _ => hw i.succ)
    obtain ⟨T,hTS,hTm,hT⟩ := populationGaussian_exists_subset_mass S hS
      (w 0) (hw 0) (by linarith)
    have hrem : (∑ i : Fin n,w i.succ) ≤ populationGaussianLaw.real (S \ T) := by
      rw [measureReal_sdiff hTS hTm,hT]
      linarith
    obtain ⟨F,hFS,hFm,hF,hFd⟩ := ih (S \ T) (hS.diff hTm)
      (fun i => w i.succ) (fun i => hw i.succ) hrem
    let E : Fin (n+1) → Set (ℝ × ℝ) := Fin.cases T F
    refine ⟨E,?_,?_,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hTS
      · exact (hFS j).trans Set.sdiff_subset
    · intro i
      exact Fin.cases hTm hFm i
    · intro i
      exact Fin.cases hT hF i
    · intro i
      refine Fin.cases (motive := fun i => ∀ j, i ≠ j → Disjoint (E i) (E j)) ?_ (fun k => ?_) i
      · intro j
        refine Fin.cases (motive := fun j => (0 : Fin (n+1)) ≠ j → Disjoint (E 0) (E j)) ?_ (fun l => ?_) j
        · intro hj
          exact (hj rfl).elim
        · intro _
          apply Set.disjoint_left.mpr
          intro z hz hzf
          exact (hFS l hzf).2 hz
      · intro j
        refine Fin.cases (motive := fun j => k.succ ≠ j → Disjoint (E k.succ) (E j)) ?_ (fun l => ?_) j
        · intro _
          apply Set.disjoint_left.mpr
          intro z hzf hz
          exact (hFS k hzf).2 hz
        · intro hj
          exact hFd (fun h => hj (congrArg Fin.succ h))

/-- L2 control implies convergence of the precise bounded support
tests, with a deterministic Lipschitz error bound. -/
theorem population_integral_abs_le_norm (x : Lp ℝ 2 populationGaussianLaw) :
    (∫ z,|x z| ∂populationGaussianLaw) ≤ ‖x‖ := by
  let μ := populationGaussianLaw
  have hm : MemLp (fun z => |x z|) 2 μ := by
    simpa only [Real.norm_eq_abs] using (Lp.memLp x).norm
  let y := hm.toLp (fun z => |x z|)
  have hAE : y =ᵐ[μ] (fun z => |x z|) := MemLp.coeFn_toLp hm
  have hn : ‖y‖=‖x‖ := by
    have hs : ‖y‖^2=‖x‖^2 := by
      rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
        population_inner_integral_mul,population_inner_integral_mul]
      apply integral_congr_ae
      filter_upwards [hAE] with z hz
      rw [hz]
      nlinarith only [sq_abs (x z)]
    nlinarith only [hs,norm_nonneg y,norm_nonneg x]
  have hi := populationGaussian_mean_le_norm y
  rw [populationGaussian_mean_integral,hn] at hi
  rwa [integral_congr_ae hAE] at hi

theorem populationSoftSupport_integrable (δ : ℝ) (x : Lp ℝ 2 populationGaussianLaw) :
    Integrable (fun z => softSupport δ (x z)) populationGaussianLaw := by
  apply (integrable_const (1:ℝ)).mono'
    ((softSupport_continuous δ).comp_aestronglyMeasurable (Lp.aestronglyMeasurable x))
  exact ae_of_all _ (fun z => by
    rw [Real.norm_of_nonneg (softSupport_nonneg _ _)]
    exact softSupport_le_one _ _)

theorem populationSoftSupport_integral_gap (δ : ℝ) (hδ : 0 < δ)
    (x y : Lp ℝ 2 populationGaussianLaw) :
    |(∫ z,softSupport δ (x z) ∂populationGaussianLaw)-
      (∫ z,softSupport δ (y z) ∂populationGaussianLaw)| ≤ ‖x-y‖/δ := by
  let μ := populationGaussianLaw
  have hi : Integrable (fun z => |(x-y) z|/δ) μ :=
    (((Lp.memLp (x-y)).integrable (by norm_num)).abs).div_const δ
  have hbound := norm_integral_le_of_norm_le hi
    (show ∀ᵐ z ∂μ, ‖softSupport δ (x z)-softSupport δ (y z)‖ ≤ |(x-y) z|/δ from by
      filter_upwards [Lp.coeFn_sub x y] with z hz
      rw [Real.norm_eq_abs,hz]
      exact softSupport_abs_gap δ (x z) (y z) hδ)
  rw [Real.norm_eq_abs,integral_sub (populationSoftSupport_integrable δ x)
    (populationSoftSupport_integrable δ y),integral_div] at hbound
  exact hbound.trans (div_le_div_of_nonneg_right (population_integral_abs_le_norm (x-y)) hδ.le)

/-- Empirical support tests are controlled by L2 distance under any
exact equal-mass realization. -/
theorem GaussianEqualMassPartition.softSupport_gap {M : ℕ}
    (P : GaussianEqualMassPartition M) (v : Fin M → ℝ)
    (x : Lp ℝ 2 populationGaussianLaw) (δ : ℝ) (hδ : 0 < δ) :
    |(∑ i,softSupport δ (v i))/(M:ℝ)-
      (∫ z,softSupport δ (x z) ∂populationGaussianLaw)| ≤ ‖P.step v-x‖/δ := by
  rw [← P.integral_test v (softSupport δ)]
  exact populationSoftSupport_integral_gap δ hδ (P.step v) x



/-- Complete a disjoint family of partial equal-mass cells without
disturbing any matched region. The remaining Gaussian mass is allocated
to the deficits, and the null leftover is assigned to cell zero. -/
theorem GaussianEqualMassPartition.complete_partial {M : ℕ} (hM : 0 < M)
    (E : Fin M → Set (ℝ × ℝ)) (hm : ∀ i, MeasurableSet (E i))
    (hd : Pairwise (fun i j => Disjoint (E i) (E j)))
    (hcap : ∀ i, populationGaussianLaw.real (E i) ≤ 1/(M:ℝ)) :
    ∃ P : GaussianEqualMassPartition M, ∀ i, E i ⊆ P.index ⁻¹' {i} := by
  classical
  let μ := populationGaussianLaw
  let C := ⋃ i, E i
  let w : Fin M → ℝ := fun i => 1/(M:ℝ)-μ.real (E i)
  have hC : MeasurableSet C := MeasurableSet.iUnion hm
  have hsum : μ.real C=∑ i,μ.real (E i) := measureReal_iUnion_fintype hd hm
  have hw : ∀ i, 0 ≤ w i := fun i => sub_nonneg.mpr (hcap i)
  have hM' : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hwSum : (∑ i,w i)=μ.real Cᶜ := by
    unfold w
    rw [Finset.sum_sub_distrib,measureReal_compl hC,hsum]
    have hU : μ.real Set.univ=1 := by simp [μ]
    rw [hU]
    simp [hM']
  obtain ⟨F,hFS,hFm,hF,hFd⟩ :=
    populationGaussian_allocate_masses M Cᶜ hC.compl w hw hwSum.le
  let D : Fin M → Set (ℝ × ℝ) := fun i => E i ∪ F i
  have hDm : ∀ i, MeasurableSet (D i) := fun i => (hm i).union (hFm i)
  have hcross (i j : Fin M) : Disjoint (E i) (F j) := by
    apply Set.disjoint_left.mpr
    intro z he hf
    exact (hFS j hf) (Set.mem_iUnion.mpr ⟨i,he⟩)
  have hDd : Pairwise (fun i j => Disjoint (D i) (D j)) := by
    intro i j hij
    change Disjoint (E i ∪ F i) (E j ∪ F j)
    apply Set.disjoint_left.mpr
    intro z hz hz'
    rcases hz with he|hf <;> rcases hz' with he'|hf'
    · exact (Set.disjoint_left.mp (hd hij)) he he'
    · exact (Set.disjoint_left.mp (hcross i j)) he hf'
    · exact (Set.disjoint_left.mp (hcross j i)) he' hf
    · exact (Set.disjoint_left.mp (hFd hij)) hf hf'
  have hDmass (i : Fin M) : μ.real (D i)=1/(M:ℝ) := by
    change μ.real (E i ∪ F i)=_
    rw [measureReal_union (hcross i i) (hFm i),hF i]
    unfold w
    ring
  let U := ⋃ i,D i
  have hUm : MeasurableSet U := MeasurableSet.iUnion hDm
  have hUmass : μ.real U=1 := by
    rw [show μ.real U=∑ i,μ.real (D i) from measureReal_iUnion_fintype hDd hDm]
    simp [hDmass,hM']
  have hNull : μ.real Uᶜ=0 := by
    rw [measureReal_compl hUm,hUmass]
    simp [μ]
  let i0 : Fin M := ⟨0,hM⟩
  have hex (z : ℝ × ℝ) (hz : z ∈ U) : ∃ i, z ∈ D i :=
    Set.mem_iUnion.mp hz
  let idx : ℝ × ℝ → Fin M := fun z =>
    if hz : z ∈ U then Classical.choose (hex z hz) else i0
  have hidx (z : ℝ × ℝ) (i : Fin M) (hz : z ∈ D i) : idx z=i := by
    have hu : z ∈ U := Set.mem_iUnion.mpr ⟨i,hz⟩
    simp only [idx,dif_pos hu]
    by_contra hne
    exact (Set.disjoint_left.mp (hDd hne)) (Classical.choose_spec (hex z hu)) hz
  have hfiber (i : Fin M) :
      idx ⁻¹' {i}=D i ∪ (if i=i0 then Uᶜ else ∅) := by
    ext z
    change idx z=i ↔ z ∈ D i ∪ (if i=i0 then Uᶜ else ∅)
    by_cases hz : z ∈ U
    · have hchoose := Classical.choose_spec (hex z hz)
      have hind : idx z=Classical.choose (hex z hz) := by simp [idx,hz]
      constructor
      · intro hi
        left
        rwa [← hi,hind]
      · intro hi
        rcases hi with hi|hi
        · exact hidx z i hi
        · by_cases he : i=i0 <;> simp [he,hz] at hi
    · have hi : idx z=i0 := by simp [idx,hz]
      have hn : z ∉ D i := fun h => hz (Set.mem_iUnion.mpr ⟨i,h⟩)
      by_cases he : i=i0
      · simp [hi,he,hz]
      · have hne : i0≠i := Ne.symm he
        simp [hi,he,hne,hn]
  let P : GaussianEqualMassPartition M :=
    { index := idx
      measurable_index := measurable_to_countable' (fun i => by
        rw [hfiber i]
        apply (hDm i).union
        split <;> simp [hUm.compl])
      mass := fun i => by
        rw [hfiber i]
        by_cases hi : i=i0
        · rw [if_pos hi,measureReal_union (show Disjoint (D i) Uᶜ from by
            apply Set.disjoint_left.mpr
            intro z hz hzu
            exact hzu (Set.mem_iUnion.mpr ⟨i,hz⟩)) hUm.compl]
          change μ.real (D i)+μ.real Uᶜ=_
          rw [hDmass,hNull,add_zero]
        · rw [if_neg hi,Set.union_empty]
          exact hDmass i }
  refine ⟨P,?_⟩
  intro i z hz
  change idx z=i
  exact hidx z i (Or.inl hz)

/-- Exact equal-mass partitions always exist at each positive sample
size, independent of the particular empirical sample. -/
theorem gaussianEqualMassPartition_exists {M : ℕ} (hM : 0 < M) :
    Nonempty (GaussianEqualMassPartition M) := by
  obtain ⟨P,_⟩ := GaussianEqualMassPartition.complete_partial hM
    (fun _ => ∅) (fun _ => MeasurableSet.empty)
    (fun _ _ _ => by simp) (fun _ => by simp)
  exact ⟨P⟩


/-- Match prescribed portions of each empirical index inside its
specified Gaussian grid cell, then fill all deficits globally. This
implements the mass-matching step without a transport-map axiom. -/
theorem GaussianEqualMassPartition.match_labels {M : ℕ} {K : Type*}
    [Fintype K] [DecidableEq K] (hM : 0 < M)
    (C : K → Set (ℝ × ℝ)) (hC : ∀ k, MeasurableSet (C k))
    (hCd : Pairwise (fun i j => Disjoint (C i) (C j))) (label : Fin M → K)
    (w : Fin M → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hwcap : ∀ i, w i ≤ 1/(M:ℝ))
    (hwcell : ∀ k, (∑ i,if label i=k then w i else 0) ≤
      populationGaussianLaw.real (C k)) :
    ∃ (P : GaussianEqualMassPartition M) (E : Fin M → Set (ℝ × ℝ)),
      (∀ i, MeasurableSet (E i)) ∧
      (∀ i, E i ⊆ C (label i)) ∧
      (∀ i, E i ⊆ P.index ⁻¹' {i}) ∧
      (∀ i, populationGaussianLaw.real (E i)=w i) := by
  classical
  have hall (k : K) : ∃ F : Fin M → Set (ℝ × ℝ),
      (∀ i, F i ⊆ C k) ∧ (∀ i, MeasurableSet (F i)) ∧
      (∀ i, populationGaussianLaw.real (F i)=(if label i=k then w i else 0)) ∧
      Pairwise (fun i j => Disjoint (F i) (F j)) := by
    apply populationGaussian_allocate_masses M (C k) (hC k)
    · intro i
      split <;> simp [hw]
    · exact hwcell k
  choose F hFS hFm hFmass hFd using hall
  let E : Fin M → Set (ℝ × ℝ) := fun i => F (label i) i
  have hEm (i : Fin M) : MeasurableSet (E i) := hFm _ _
  have hES (i : Fin M) : E i ⊆ C (label i) := hFS _ _
  have hEmass (i : Fin M) : populationGaussianLaw.real (E i)=w i := by
    change populationGaussianLaw.real (F (label i) i)=_
    rw [hFmass]
    simp
  have hEd : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    intro i j hij
    by_cases he : label i=label j
    · change Disjoint (F (label i) i) (F (label j) j)
      rw [← he]
      exact hFd _ hij
    · exact (hCd he).mono (hES i) (hES j)
  obtain ⟨P,hP⟩ := GaussianEqualMassPartition.complete_partial hM E hEm hEd
    (fun i => by rw [hEmass]; exact hwcap i)
  exact ⟨P,E,hEm,hES,hP,hEmass⟩

/-- Counts of empirical grid labels, in real normalization. -/
noncomputable def empiricalLabelCount {M : ℕ} {K : Type*} [DecidableEq K]
    (label : Fin M → K) (k : K) : ℝ :=
  ((Finset.univ.filter (fun i => label i=k)).card : ℝ)

theorem empiricalLabelCount_pos {M : ℕ} {K : Type*} [DecidableEq K]
    (label : Fin M → K) (i : Fin M) :
    0 < empiricalLabelCount label (label i) := by
  unfold empiricalLabelCount
  have h : 0 < (Finset.univ.filter (fun j => label j=label i)).card :=
    Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  exact_mod_cast h

theorem empiricalLabelCount_sum_const {M : ℕ} {K : Type*} [DecidableEq K]
    (label : Fin M → K) (k : K) (b : ℝ) :
    (∑ i,if label i=k then b else 0)=empiricalLabelCount label k*b := by
  classical
  rw [← Finset.sum_filter]
  simp [empiricalLabelCount]

/-- The maximal same-label match: each empirical atom gets an equal
share of the smaller of the Gaussian and empirical cell masses. -/
theorem GaussianEqualMassPartition.maximal_label_match {M : ℕ} {K : Type*}
    [Fintype K] [DecidableEq K] (hM : 0 < M)
    (C : K → Set (ℝ × ℝ)) (hC : ∀ k, MeasurableSet (C k))
    (hCd : Pairwise (fun i j => Disjoint (C i) (C j))) (label : Fin M → K) :
    ∃ (P : GaussianEqualMassPartition M) (E : Fin M → Set (ℝ × ℝ)),
      (∀ i, MeasurableSet (E i)) ∧
      (∀ i, E i ⊆ C (label i)) ∧
      (∀ i, E i ⊆ P.index ⁻¹' {i}) ∧
      (∀ k, (∑ i,if label i=k then populationGaussianLaw.real (E i) else 0)=
        min (populationGaussianLaw.real (C k)) (empiricalLabelCount label k/(M:ℝ))) := by
  classical
  let μ := populationGaussianLaw
  let c := empiricalLabelCount label
  let a : K → ℝ := fun k => min (μ.real (C k)) (c k/(M:ℝ))
  let w : Fin M → ℝ := fun i => a (label i)/c (label i)
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  have hc (i : Fin M) : 0 < c (label i) := empiricalLabelCount_pos label i
  have hc0 (k : K) : 0 ≤ c k := by unfold c empiricalLabelCount; positivity
  have ha0 (k : K) : 0 ≤ a k :=
    le_min measureReal_nonneg (div_nonneg (hc0 k) hM'.le)
  have hw (i : Fin M) : 0 ≤ w i := div_nonneg (ha0 _) (hc i).le
  have hwcap (i : Fin M) : w i ≤ 1/(M:ℝ) := by
    apply (div_le_iff₀ (hc i)).mpr
    have hh : a (label i) ≤ c (label i)/(M:ℝ) := min_le_right _ _
    calc
      _ ≤ _ := hh
      _ = _ := by ring
  have hsum (k : K) : (∑ i,if label i=k then w i else 0)=a k := by
    have he : (∑ i,if label i=k then w i else 0)=
        ∑ i,if label i=k then a k/c k else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : label i=k <;> simp [w,h]
    rw [he,empiricalLabelCount_sum_const]
    change c k*(a k/c k)=a k
    by_cases h : c k=0
    · have ha : a k=0 := by
        unfold a
        rw [h,zero_div,min_eq_right measureReal_nonneg]
      simp [h,ha]
    · field_simp [h]
  obtain ⟨P,E,hEm,hES,hEP,hEmass⟩ :=
    GaussianEqualMassPartition.match_labels hM C hC hCd label w hw hwcap
      (fun k => (hsum k).le.trans (min_le_left _ _))
  refine ⟨P,E,hEm,hES,hEP,?_⟩
  intro k
  simp_rw [hEmass]
  exact hsum k


/-- The unmatched mass for a maximal finite label match is bounded by
the sum of the absolute empirical cell-mass discrepancies. This is a
finite deterministic identity used before any probabilistic limit. -/
theorem gaussianMatched_mass_error {M : ℕ} {K : Type*}
    [Fintype K] [DecidableEq K] (hM : 0 < M)
    (C : K → Set (ℝ × ℝ)) (label : Fin M → K)
    (P : GaussianEqualMassPartition M) (E : Fin M → Set (ℝ × ℝ))
    (hEm : ∀ i, MeasurableSet (E i))
    (hEP : ∀ i, E i ⊆ P.index ⁻¹' {i})
    (hmatch : ∀ k, (∑ i,if label i=k then populationGaussianLaw.real (E i) else 0)=
      min (populationGaussianLaw.real (C k)) (empiricalLabelCount label k/(M:ℝ))) :
    populationGaussianLaw.real (⋃ i,E i)ᶜ ≤
      ∑ k, |populationGaussianLaw.real (C k)-empiricalLabelCount label k/(M:ℝ)| := by
  classical
  let μ := populationGaussianLaw
  have hd : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    have h1 : P.index z=i := hEP i hi
    have h2 : P.index z=j := hEP j hj
    exact hij (h1.symm.trans h2)
  have hsum : μ.real (⋃ i,E i)=∑ i,μ.real (E i) :=
    measureReal_iUnion_fintype hd hEm
  have hmassSum : (∑ k,∑ i,if label i=k then μ.real (E i) else 0)=
      ∑ i,μ.real (E i) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp
  have hcount : (∑ k,empiricalLabelCount label k)=(M:ℝ) := by
    calc
      _ = ∑ k : K,∑ i,if label i=k then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        rw [empiricalLabelCount_sum_const,mul_one]
      _ = _ := by rw [Finset.sum_comm]; simp
  have hM0 : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hcounts : (∑ k,empiricalLabelCount label k/(M:ℝ))=1 := by
    rw [← Finset.sum_div,hcount,div_self hM0]
  have hU : μ.real Set.univ=1 := by simp [μ]
  rw [measureReal_compl (MeasurableSet.iUnion hEm),hU,hsum,← hmassSum]
  have hmatched : (∑ k,∑ i,if label i=k then μ.real (E i) else 0)=
      ∑ k,min (μ.real (C k)) (empiricalLabelCount label k/(M:ℝ)) := by
    apply Finset.sum_congr rfl
    intro k _
    exact hmatch k
  rw [hmatched,← hcounts,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro k _
  rcases le_total (μ.real (C k)) (empiricalLabelCount label k/(M:ℝ)) with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  · rw [min_eq_right h,sub_self]
    exact abs_nonneg _

/-- A pointwise identity for the exact empirical L2 difference. -/
theorem GaussianEqualMassPartition.coordinate_distance_sq {M : ℕ}
    (P : GaussianEqualMassPartition M) (v : Fin M → ℝ)
    (x : Lp ℝ 2 populationGaussianLaw) :
    ‖P.step v-x‖^2 =
      ∫ z,(v (P.index z)-x z)^2 ∂populationGaussianLaw := by
  rw [← real_inner_self_eq_norm_sq,population_inner_integral_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (P.step v) x,P.step_ae v] with z hz hv
  change (P.step v-x) z*(P.step v-x) z=(v (P.index z)-x z)^2
  change (P.step v-x) z=P.step v z-x z at hz
  rw [hz,hv,pow_two]

/-- Deterministic error estimate for a matched empirical coordinate.
On the matched region there is a uniform coordinate error. On its
complement, the estimate uses only the source and target second moments. -/
theorem GaussianEqualMassPartition.coordinate_match_bound {M : ℕ}
    (P : GaussianEqualMassPartition M) (v : Fin M → ℝ)
    (x : Lp ℝ 2 populationGaussianLaw) (S : Set (ℝ × ℝ))
    (hS : MeasurableSet S) (η : ℝ)
    (hnear : ∀ᵐ z ∂populationGaussianLaw,
      z ∈ S → |v (P.index z)-x z|≤η) (hη : 0 ≤ η) :
    ‖P.step v-x‖^2 ≤ η^2+
      2*(∫ z in Sᶜ,(P.step v z)^2 ∂populationGaussianLaw)+
      2*(∫ z in Sᶜ,(x z)^2 ∂populationGaussianLaw) := by
  let μ := populationGaussianLaw
  let y := P.step v
  let q := y-x
  have hq : Integrable (fun z => (q z)^2) μ := (Lp.memLp q).integrable_sq
  have hy : Integrable (fun z => (y z)^2) μ := (Lp.memLp y).integrable_sq
  have hx : Integrable (fun z => (x z)^2) μ := (Lp.memLp x).integrable_sq
  have hnorm : ‖q‖^2=∫ z,(q z)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,population_inner_integral_mul]
    simp_rw [pow_two]
    rfl
  have h1 : (∫ z in S,(q z)^2 ∂μ) ≤ η^2 := by
    have hpt : ∀ᵐ z ∂μ.restrict S, (q z)^2≤η^2 := by
      filter_upwards [ae_restrict_of_ae hnear,ae_restrict_of_ae (Lp.coeFn_sub y x),
        ae_restrict_of_ae (P.step_ae v),ae_restrict_mem hS] with z hn hz hv hs
      change q z=y z-x z at hz
      rw [hz,hv,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hn hs) 2
    have hi := integral_mono_ae hq.restrict (integrable_const (η^2)) hpt
    rw [integral_const,smul_eq_mul,measureReal_restrict_apply_univ] at hi
    have hmass : μ.real S ≤ 1 := by
      have hh := measureReal_mono (μ := μ) (Set.subset_univ S)
      simpa [μ] using hh
    exact hi.trans (by simpa [one_mul] using mul_le_mul_of_nonneg_right hmass (sq_nonneg η))
  have h2 : (∫ z in Sᶜ,(q z)^2 ∂μ) ≤
      2*(∫ z in Sᶜ,(y z)^2 ∂μ)+2*(∫ z in Sᶜ,(x z)^2 ∂μ) := by
    have hpt : ∀ᵐ z ∂μ.restrict Sᶜ, (q z)^2≤2*(y z)^2+2*(x z)^2 := by
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub y x)] with z hz
      change q z=y z-x z at hz
      rw [hz]
      nlinarith only [sq_nonneg (y z+x z)]
    have hi := integral_mono_ae hq.restrict
      ((hy.restrict.const_mul 2).add (hx.restrict.const_mul 2)) hpt
    change (∫ z in Sᶜ,(q z)^2 ∂μ) ≤
      ∫ z in Sᶜ,(2*(y z)^2+2*(x z)^2) ∂μ at hi
    rw [integral_add (hy.restrict.const_mul 2) (hx.restrict.const_mul 2),
      integral_const_mul,integral_const_mul] at hi
    exact hi
  change ‖q‖^2 ≤ _
  rw [hnorm,← integral_add_compl hS hq]
  linarith only [h1,h2]


/-- Near-minimal forward auxiliary values force strong convergence of
both the resource and the explicit slack. The proof uses the previously
verified quantitative localization bounds. -/
theorem GaussianPopulationSolution.forward_localization_sequence {m σ : ℝ}
    (p : GaussianPopulationSolution m σ) (hσ : 0 < σ)
    (KR KN : ℝ) (hKN : 0 < KN) (hnK : ‖p.n‖ ≤ KN)
    (x s : ℕ → Lp ℝ 2 populationGaussianLaw)
    (hxB : ∀ j, ‖x j‖ ≤ KR)
    (hx : ∀ j, populationResourceEnergy populationGaussianLaw (x j) ≠ ⊤)
    (hs : ∀ j, s j ∈ populationPositiveCone populationGaussianLaw)
    (hValue : Tendsto (fun j =>
      (populationResourceEnergy populationGaussianLaw (x j)).toReal+
      KN*max 0 (‖populationSlackCoeff (x j) m σ+s j‖+
        σ*⟪populationGaussianH,x j⟫_ℝ)-
      populationSignedSlackPayoff p.r p.s p.n m σ) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 p.r) ∧ Tendsto s atTop (𝓝 p.s) := by
  let V := populationSignedSlackPayoff p.r p.s p.n m σ
  let U : ℕ → ℝ := fun j =>
    (populationResourceEnergy populationGaussianLaw (x j)).toReal+
      KN*max 0 (‖populationSlackCoeff (x j) m σ+s j‖+
        σ*⟪populationGaussianH,x j⟫_ℝ)
  let D : ℕ → ℝ := fun j => populationSignedSlackPayoff (x j) (s j) p.n m σ-V
  let Δ : ℕ → ℝ := fun j => U j-V
  let a := σ*⟪populationGaussianG,p.n⟫_ℝ/‖p.r‖
  let u := populationGaussianOne+populationResourceGradient p.r p.n σ
  let W := ‖populationResourceGradient p.r p.n σ‖
  let b := -σ*⟪populationGaussianH,p.r⟫_ℝ/‖p.n‖
  have hKR : 0 ≤ KR := (norm_nonneg (x 0)).trans (hxB 0)
  have hD0 (j : ℕ) : 0 ≤ D j :=
    (p.forward_resource_bound hσ (x j) (s j) KR hKR (hxB j) (hx j) (hs j)).1
  have hDle (j : ℕ) : D j ≤ Δ j := by
    have hh := (populationSignedSlackPayoff_ball (x j) (s j) m σ KN hKN.le).1 p.n hnK
    exact sub_le_sub_right hh V
  have hΔ : Tendsto Δ atTop (𝓝 0) := hValue
  have hD : Tendsto D atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hΔ hD0 hDle
  let F : ℝ → ℝ := fun d =>
    (1+‖p.r‖*‖u‖)*Real.sqrt (2*KR*d/(a*‖p.r‖))+
      ‖p.r‖*(Real.sqrt (‖u‖*KR)+1)*Real.sqrt d
  have hFc : Continuous F := by unfold F; fun_prop
  have hF0 : F 0=0 := by simp [F]
  have hFlim : Tendsto (fun j => F (D j)) atTop (𝓝 0) := by
    have hh := hFc.continuousAt.tendsto.comp hD
    simpa [Function.comp_def,hF0] using hh
  have hε : Tendsto (fun j => ‖x j-p.r‖) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hFlim
      (fun _ => norm_nonneg _)
    intro j
    exact (p.forward_resource_bound hσ (x j) (s j) KR hKR (hxB j) (hx j) (hs j)).2
  let H : ℝ × ℝ → ℝ := fun q =>
    let E := σ*q.2+(q.1+W*q.2)/KN
    let δ := q.1+σ*‖p.n‖*q.2
    Real.sqrt (2*(b*‖p.n‖)*E+E^2+2*b*δ)+(2+σ)*q.2
  have hHc : Continuous H := by unfold H; dsimp; fun_prop
  have hH0 : H (0,0)=0 := by simp [H]
  have hHlim : Tendsto (fun j => H (Δ j,‖x j-p.r‖)) atTop (𝓝 0) := by
    have hh := hHc.continuousAt.tendsto.comp (hΔ.prodMk_nhds hε)
    simpa [Function.comp_def,hH0] using hh
  have hsNorm : Tendsto (fun j => ‖s j-p.s‖) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hHlim
      (fun _ => norm_nonneg _)
    intro j
    exact (p.forward_slack_bound hσ (x j) (s j) KN hKN hnK (hx j) (hs j)).2
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε hε'
    filter_upwards [hε.eventually (eventually_lt_nhds hε')] with j hj
    simpa only [dist_eq_norm] using hj
  · apply Metric.tendsto_nhds.mpr
    intro ε hε'
    filter_upwards [hsNorm.eventually (eventually_lt_nhds hε')] with j hj
    simpa only [dist_eq_norm] using hj

/-- Strong L2 convergence suffices for convergence of every fixed
support cutoff; no unsupported continuity of the positive indicator
is used. -/
theorem populationSoftSupport_continuous_integral (δ : ℝ) (hδ : 0 < δ) :
    Continuous (fun x : Lp ℝ 2 populationGaussianLaw =>
      ∫ z,softSupport δ (x z) ∂populationGaussianLaw) := by
  let K : NNReal := ⟨1/δ,by positivity⟩
  apply (show LipschitzWith K (fun x : Lp ℝ 2 populationGaussianLaw =>
    ∫ z,softSupport δ (x z) ∂populationGaussianLaw) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,dist_eq_norm]
  calc
    _ ≤ ‖x-y‖/δ := populationSoftSupport_integral_gap δ hδ x y
    _ = _ := by change _=(1/δ)*‖x-y‖; ring



/-- One common probability space for the entire sequence of Gaussian
sample arrays. It is the actual countable product of the Gaussian pair
law, rather than an assumed empirical convergence oracle. -/
noncomputable def gaussianSampleLaw : Measure (ℕ → ℝ × ℝ) :=
  Measure.infinitePi (fun _ : ℕ => populationGaussianLaw)

noncomputable instance gaussianSampleLaw_probability :
    IsProbabilityMeasure gaussianSampleLaw := by
  unfold gaussianSampleLaw
  infer_instance

theorem gaussianSample_eval_law (i : ℕ) :
    MeasurePreserving (fun z : ℕ → ℝ × ℝ => z i)
      gaussianSampleLaw populationGaussianLaw :=
  measurePreserving_eval_infinitePi (fun _ : ℕ => populationGaussianLaw) i

/-- The strong law for every integrable measurable test of the Gaussian
pair, on the same countable product probability space. This covers
finite grid cell indicators and the required second-moment tails. -/
theorem gaussianSample_strong_law (f : ℝ × ℝ → ℝ)
    (hf : Measurable f) (hi : Integrable f populationGaussianLaw) :
    ∀ᵐ z ∂gaussianSampleLaw,
      Tendsto (fun M : ℕ => (∑ i ∈ Finset.range M,f (z i))/(M:ℝ))
        atTop (𝓝 (∫ x,f x ∂populationGaussianLaw)) := by
  let X : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun i z => f (z i)
  have hI : ProbabilityTheory.iIndepFun X gaussianSampleLaw :=
    ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ => populationGaussianLaw) (X := fun _ => f) (fun _ => hf)
  have hD (i : ℕ) : ProbabilityTheory.IdentDistrib (X i) f
      gaussianSampleLaw populationGaussianLaw := by
    have hm := gaussianSample_eval_law i
    have h0 : ProbabilityTheory.IdentDistrib
        (fun z : ℕ → ℝ × ℝ => z i) (id : ℝ × ℝ → ℝ × ℝ)
        gaussianSampleLaw populationGaussianLaw :=
      ⟨hm.measurable.aemeasurable,measurable_id.aemeasurable,by rw [hm.map_eq,Measure.map_id]⟩
    exact h0.comp hf
  have hint : Integrable (X 0) gaussianSampleLaw := (hD 0).symm.integrable_snd hi
  have hind : Pairwise (fun i j => ProbabilityTheory.IndepFun (X i) (X j) gaussianSampleLaw) :=
    fun _ _ hij => hI.indepFun hij
  have hident (i : ℕ) : ProbabilityTheory.IdentDistrib (X i) (X 0)
      gaussianSampleLaw gaussianSampleLaw := (hD i).trans (hD 0).symm
  have h := ProbabilityTheory.strong_law_ae_real X hint hind hident
  rw [(hD 0).integral_eq] at h
  exact h

/-- Simultaneous strong laws for any countable family of tests. -/
theorem gaussianSample_strong_law_countable {K : Type*} [Countable K]
    (f : K → ℝ × ℝ → ℝ) (hf : ∀ k, Measurable (f k))
    (hi : ∀ k, Integrable (f k) populationGaussianLaw) :
    ∀ᵐ z ∂gaussianSampleLaw, ∀ k,
      Tendsto (fun M : ℕ => (∑ i ∈ Finset.range M,f k (z i))/(M:ℝ))
        atTop (𝓝 (∫ x,f k x ∂populationGaussianLaw)) := by
  exact ae_all_iff.mpr (fun k => gaussianSample_strong_law (f k) (hf k) (hi k))

/-- The first M coordinates have exactly the finite product law. -/
theorem gaussianSample_prefix_law (M : ℕ) :
    gaussianSampleLaw.map (fun z (i : Fin M) => z i.val)=
      Measure.pi (fun _ : Fin M => populationGaussianLaw) := by
  let X : Fin M → (ℕ → ℝ × ℝ) → ℝ × ℝ := fun i z => z i.val
  have hI : ProbabilityTheory.iIndepFun
      (fun i (z : ℕ → ℝ × ℝ) => z i) gaussianSampleLaw :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => populationGaussianLaw)
      (X := fun _ => id) (fun _ => measurable_id)
  have hInd : ProbabilityTheory.iIndepFun X gaussianSampleLaw :=
    hI.precomp (show Function.Injective (fun i : Fin M => i.val) from Fin.val_injective)
  have hMeas (i : Fin M) : AEMeasurable (X i) gaussianSampleLaw :=
    (gaussianSample_eval_law i.val).measurable.aemeasurable
  change gaussianSampleLaw.map (fun z i => X i z)=_
  rw [hInd.map_fun_eq_pi_map hMeas]
  congr 1
  funext i
  exact (gaussianSample_eval_law i.val).map_eq



/-- Approximate every fixed population L2 vector by simple functions.
The squared error is integrated directly, avoiding a transport or
Wasserstein library dependency. -/
noncomputable def populationSimpleApprox
    (x : Lp ℝ 2 populationGaussianLaw) (j : ℕ) : SimpleFunc (ℝ × ℝ) ℝ :=
  SimpleFunc.approxOn (fun z => x z) (Lp.stronglyMeasurable x).measurable
    Set.univ 0 (Set.mem_univ 0) j

theorem populationSimpleApprox_pointwise
    (x : Lp ℝ 2 populationGaussianLaw) (z : ℝ × ℝ) :
    Tendsto (fun j => populationSimpleApprox x j z) atTop (𝓝 (x z)) := by
  unfold populationSimpleApprox
  exact SimpleFunc.tendsto_approxOn _ _ (by simp)

theorem populationSimpleApprox_error_le
    (x : Lp ℝ 2 populationGaussianLaw) (j : ℕ) (z : ℝ × ℝ) :
    |populationSimpleApprox x j z-x z|≤|x z| := by
  have h := SimpleFunc.nnnorm_approxOn_le
    (Lp.stronglyMeasurable x).measurable (Set.mem_univ (0:ℝ)) z j
  change ‖populationSimpleApprox x j z-x z‖₊ ≤ ‖x z-(0:ℝ)‖₊ at h
  have hh : ‖populationSimpleApprox x j z-x z‖ ≤ ‖x z-(0:ℝ)‖ := by exact_mod_cast h
  simpa only [sub_zero,Real.norm_eq_abs] using hh

theorem populationSimpleApprox_error_integrable
    (x : Lp ℝ 2 populationGaussianLaw) (j : ℕ) :
    Integrable (fun z => (populationSimpleApprox x j z-x z)^2) populationGaussianLaw := by
  apply ((Lp.memLp x).integrable_sq).mono'
    (((populationSimpleApprox x j).measurable.sub
      (Lp.stronglyMeasurable x).measurable).pow_const 2).aestronglyMeasurable
  apply ae_of_all
  intro z
  change ‖(populationSimpleApprox x j z-x z)^2‖ ≤ (x z)^2
  rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs (populationSimpleApprox x j z-x z),← sq_abs (x z)]
  exact pow_le_pow_left₀ (abs_nonneg _) (populationSimpleApprox_error_le x j z) 2

theorem populationSimpleApprox_error_tendsto
    (x : Lp ℝ 2 populationGaussianLaw) :
    Tendsto (fun j => ∫ z,(populationSimpleApprox x j z-x z)^2 ∂populationGaussianLaw)
      atTop (𝓝 0) := by
  have h : Tendsto (fun j => ∫ z,(populationSimpleApprox x j z-x z)^2 ∂populationGaussianLaw)
      atTop (𝓝 (∫ _ : ℝ × ℝ, (0:ℝ) ∂populationGaussianLaw)) :=
    tendsto_integral_of_dominated_convergence
    (fun z => (x z)^2)
    (fun j => (populationSimpleApprox_error_integrable x j).aestronglyMeasurable)
    ((Lp.memLp x).integrable_sq)
    (fun j => ae_of_all _ (fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs (populationSimpleApprox x j z-x z),← sq_abs (x z)]
      exact pow_le_pow_left₀ (abs_nonneg _) (populationSimpleApprox_error_le x j z) 2))
    (ae_of_all _ (fun z => by
      have hh := ((populationSimpleApprox_pointwise x z).sub
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => x z) atTop (𝓝 (x z)))).pow 2
      simpa using hh))
  simpa using h

/-- A common finite label records the simple approximations of an
arbitrary finite family of population variables. -/
abbrev PopulationSimpleLabel {K : Type*}
    (φ : K → SimpleFunc (ℝ × ℝ) ℝ) :=
  ∀ k, {v : ℝ // v ∈ (φ k).range}

noncomputable instance populationSimpleLabel_fintype {K : Type*} [Fintype K]
    (φ : K → SimpleFunc (ℝ × ℝ) ℝ) : Fintype (PopulationSimpleLabel φ) := by
  classical
  unfold PopulationSimpleLabel
  infer_instance

noncomputable instance populationSimpleLabel_decidableEq {K : Type*}
    (φ : K → SimpleFunc (ℝ × ℝ) ℝ) : DecidableEq (PopulationSimpleLabel φ) :=
  Classical.decEq _

noncomputable def populationSimpleLabel {K : Type*}
    (φ : K → SimpleFunc (ℝ × ℝ) ℝ) (z : ℝ × ℝ) : PopulationSimpleLabel φ :=
  fun k => ⟨φ k z,(φ k).mem_range_self z⟩

theorem populationSimpleLabel_fiber_measurable {K : Type*} [Fintype K]
    (φ : K → SimpleFunc (ℝ × ℝ) ℝ) (l : PopulationSimpleLabel φ) :
    MeasurableSet {z | populationSimpleLabel φ z=l} := by
  have he : {z | populationSimpleLabel φ z=l} =
      ⋂ k, (φ k) ⁻¹' {(l k).val} := by
    ext z
    simp only [Set.mem_setOf_eq,Set.mem_iInter,Set.mem_preimage,Set.mem_singleton_iff]
    constructor
    · intro h k
      exact congrArg (fun v : PopulationSimpleLabel φ => (v k).val) h
    · intro h
      funext k
      apply Subtype.ext
      exact h k
  rw [he]
  exact MeasurableSet.iInter (fun k => (φ k).measurableSet_fiber (l k).val)

/-- For a given simple-label partition and any individual coordinate,
the same-label part has zero simple-function error. The mismatch
is uniformly bounded by the finite range. -/
theorem GaussianEqualMassPartition.simple_coordinate_error {M : ℕ} {K : Type*}
    [Fintype K] (P : GaussianEqualMassPartition M)
    (φ : K → SimpleFunc (ℝ × ℝ) ℝ) (z : Fin M → ℝ × ℝ)
    (E : Fin M → Set (ℝ × ℝ)) (hE : ∀ i, MeasurableSet (E i))
    (hEP : ∀ i, E i ⊆ P.index ⁻¹' {i})
    (hlabel : ∀ i x, x ∈ E i → populationSimpleLabel φ x=populationSimpleLabel φ (z i))
    (k : K) :
    (∫ x, (φ k (z (P.index x))-φ k x)^2 ∂populationGaussianLaw) ≤
      4*(∑ v ∈ (φ k).range, |v|)^2*populationGaussianLaw.real (⋃ i,E i)ᶜ := by
  classical
  let μ := populationGaussianLaw
  let B := ∑ v ∈ (φ k).range, |v|
  let S := ⋃ i,E i
  let Q : ℝ × ℝ → ℝ := fun x => (φ k (z (P.index x))-φ k x)^2
  have hS : MeasurableSet S := MeasurableSet.iUnion hE
  have hb (x : ℝ × ℝ) : |φ k x|≤B :=
    Finset.single_le_sum (fun v _ => abs_nonneg v) ((φ k).mem_range_self x)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun v _ => abs_nonneg v)
  have hmeas : Measurable Q := by
    unfold Q
    exact (((measurable_of_finite (fun i => φ k (z i))).comp P.measurable_index).sub
      (φ k).measurable).pow_const 2
  have hpt (x : ℝ × ℝ) : Q x≤4*B^2 := by
    have hh := (abs_sub_le (φ k (z (P.index x))) (0:ℝ) (φ k x)).trans
      (by simp only [sub_zero,zero_sub,abs_neg]; linarith only [hb (z (P.index x)),hb x] :
        |φ k (z (P.index x))-0|+|0-φ k x|≤2*B)
    have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at hs
    unfold Q
    nlinarith only [hs]
  have hQ : Integrable Q μ := by
    apply (integrable_const (4*B^2)).mono' hmeas.aestronglyMeasurable
    apply ae_of_all
    intro x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt x
  have hzero : ∀ x ∈ S, Q x=0 := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    have hidx : P.index x=i := hEP i hi
    have hv := congrArg (fun l : PopulationSimpleLabel φ => (l k).val) (hlabel i x hi)
    change φ k x=φ k (z i) at hv
    unfold Q
    rw [hidx,hv,sub_self]
    norm_num
  have hzeroI : (∫ x in S,Q x ∂μ)=0 := by
    rw [setIntegral_congr_fun hS hzero]
    simp
  have hhi : (∫ x in Sᶜ,Q x ∂μ)≤4*B^2*μ.real Sᶜ := by
    have h := integral_mono_ae hQ.restrict (integrable_const (4*B^2))
      (ae_of_all (μ.restrict Sᶜ) hpt)
    rw [integral_const,smul_eq_mul,measureReal_restrict_apply_univ] at h
    linarith only [h]
  change (∫ x,Q x ∂μ)≤4*B^2*μ.real Sᶜ
  rw [← integral_add_compl hS hQ,hzeroI,zero_add]
  exact hhi



/-- Convert simple-label agreement into a quantitative error estimate
for the actual, potentially unbounded population coordinates. -/
theorem GaussianEqualMassPartition.approx_coordinate_error {M : ℕ} {K : Type*}
    [Fintype K] (P : GaussianEqualMassPartition M)
    (x : K → Lp ℝ 2 populationGaussianLaw) (j : ℕ) (z : Fin M → ℝ × ℝ)
    (E : Fin M → Set (ℝ × ℝ)) (hE : ∀ i, MeasurableSet (E i))
    (hEP : ∀ i, E i ⊆ P.index ⁻¹' {i})
    (hlabel : ∀ i w, w ∈ E i →
      populationSimpleLabel (fun k => populationSimpleApprox (x k) j) w =
      populationSimpleLabel (fun k => populationSimpleApprox (x k) j) (z i))
    (k : K) :
    ‖P.step (fun i => x k (z i))-x k‖^2 ≤
      3*((∑ i,(populationSimpleApprox (x k) j (z i)-x k (z i))^2)/(M:ℝ)+
        4*(∑ v ∈ (populationSimpleApprox (x k) j).range, |v|)^2*
          populationGaussianLaw.real (⋃ i,E i)ᶜ+
        ∫ w,(populationSimpleApprox (x k) j w-x k w)^2 ∂populationGaussianLaw) := by
  classical
  let μ := populationGaussianLaw
  let φ := populationSimpleApprox (x k) j
  let a : ℝ × ℝ → ℝ := fun w => φ (z (P.index w))-x k (z (P.index w))
  let b : ℝ × ℝ → ℝ := fun w => φ (z (P.index w))-φ w
  let c : ℝ × ℝ → ℝ := fun w => φ w-x k w
  let Q : ℝ × ℝ → ℝ := fun w => (x k (z (P.index w))-x k w)^2
  have ha : Integrable (fun w => (a w)^2) μ :=
    (P.step_memLp (fun i => φ (z i)-x k (z i))).integrable_sq
  have hφ : MemLp φ 2 μ := by
    apply (memLp_const (∑ v ∈ φ.range,|v|)).of_le φ.aestronglyMeasurable
    apply ae_of_all
    intro w
    rw [Real.norm_eq_abs,Real.norm_of_nonneg (Finset.sum_nonneg (fun v _ => abs_nonneg v))]
    exact Finset.single_le_sum (fun v _ => abs_nonneg v) (φ.mem_range_self w)
  have hb : Integrable (fun w => (b w)^2) μ :=
    ((P.step_memLp (fun i => φ (z i))).sub hφ).integrable_sq
  have hc : Integrable (fun w => (c w)^2) μ :=
    populationSimpleApprox_error_integrable (x k) j
  have hQ : Integrable Q μ :=
    ((P.step_memLp (fun i => x k (z i))).sub (Lp.memLp (x k))).integrable_sq
  have hpt (w : ℝ × ℝ) : Q w≤3*((a w)^2+(b w)^2+(c w)^2) := by
    have he : x k (z (P.index w))-x k w= -a w+b w+c w := by unfold a b c; ring
    unfold Q
    rw [he]
    nlinarith only [sq_nonneg (a w+b w),sq_nonneg (a w+c w),sq_nonneg (b w-c w)]
  have hInt := integral_mono hQ (((ha.add hb).add hc).const_mul 3) hpt
  change (∫ w,Q w ∂μ)≤∫ w,3*((a w)^2+(b w)^2+(c w)^2) ∂μ at hInt
  have hab : Integrable (fun w => (a w)^2+(b w)^2) μ := ha.add hb
  rw [integral_const_mul,integral_add hab hc,integral_add ha hb] at hInt
  have hA : (∫ w,(a w)^2 ∂μ)=
      (∑ i,(φ (z i)-x k (z i))^2)/(M:ℝ) :=
    P.integral_array (fun i => (φ (z i)-x k (z i))^2)
  have hB := P.simple_coordinate_error (fun k => populationSimpleApprox (x k) j)
    z E hE hEP hlabel k
  change (∫ w,(b w)^2 ∂μ)≤4*(∑ v ∈ φ.range,|v|)^2*μ.real (⋃ i,E i)ᶜ at hB
  rw [P.coordinate_distance_sq]
  change (∫ w,Q w ∂μ)≤3*((∑ i,(φ (z i)-x k (z i))^2)/(M:ℝ)+
    4*(∑ v ∈ φ.range,|v|)^2*μ.real (⋃ i,E i)ᶜ+
    ∫ w,(c w)^2 ∂μ)
  linarith only [hInt,hA,hB]

/-- For any finite family of population variables, match their
simple-approximation labels on one common partition, with the error
controlled solely by empirical averages and the finite cell masses. -/
theorem populationJoint_approx_bound {M : ℕ} {K : Type*} [Fintype K]
    (hM : 0 < M) (x : K → Lp ℝ 2 populationGaussianLaw)
    (j : ℕ) (z : Fin M → ℝ × ℝ) :
    let φ := fun k => populationSimpleApprox (x k) j
    let C := fun l : PopulationSimpleLabel φ => {w | populationSimpleLabel φ w=l}
    let label := fun i : Fin M => populationSimpleLabel φ (z i)
    ∃ P : GaussianEqualMassPartition M, ∀ k,
      ‖P.step (fun i => x k (z i))-x k‖^2 ≤
        3*((∑ i,(φ k (z i)-x k (z i))^2)/(M:ℝ)+
          4*(∑ v ∈ (φ k).range,|v|)^2*
            (∑ l,|populationGaussianLaw.real (C l)-empiricalLabelCount label l/(M:ℝ)|)+
          ∫ w,(φ k w-x k w)^2 ∂populationGaussianLaw) := by
  classical
  let φ := fun k => populationSimpleApprox (x k) j
  let C := fun l : PopulationSimpleLabel φ => {w | populationSimpleLabel φ w=l}
  let label := fun i : Fin M => populationSimpleLabel φ (z i)
  have hC (l : PopulationSimpleLabel φ) : MeasurableSet (C l) :=
    populationSimpleLabel_fiber_measurable φ l
  have hCd : Pairwise (fun l l' => Disjoint (C l) (C l')) := by
    intro l l' hne
    apply Set.disjoint_left.mpr
    intro w hl hl'
    exact hne (hl.symm.trans hl')
  obtain ⟨P,E,hE,hEC,hEP,hmatch⟩ :=
    GaussianEqualMassPartition.maximal_label_match hM C hC hCd label
  have hmass := gaussianMatched_mass_error hM C label P E hE hEP hmatch
  have hlabel (i : Fin M) (w : ℝ × ℝ) (hw : w ∈ E i) :
      populationSimpleLabel φ w=populationSimpleLabel φ (z i) := hEC i hw
  refine ⟨P,?_⟩
  intro k
  have h := P.approx_coordinate_error x j z E hE hEP hlabel k
  have hh := mul_le_mul_of_nonneg_left hmass
    (show 0≤4*(∑ v ∈ (φ k).range,|v|)^2 by positivity)
  change ‖P.step (fun i => x k (z i))-x k‖^2 ≤ _
  linarith only [h,hh]


/-- The same strong law, indexed by Fin M instead of a range sum. -/
theorem gaussianSample_strong_law_fin (f : ℝ × ℝ → ℝ)
    (hf : Measurable f) (hi : Integrable f populationGaussianLaw) :
    ∀ᵐ z ∂gaussianSampleLaw,
      Tendsto (fun M : ℕ => (∑ i : Fin M,f (z i.val))/(M:ℝ))
        atTop (𝓝 (∫ w,f w ∂populationGaussianLaw)) := by
  filter_upwards [gaussianSample_strong_law f hf hi] with z hz
  have hsum (M : ℕ) : (∑ i : Fin M,f (z i.val)) = ∑ i ∈ Finset.range M,f (z i) :=
    Fin.sum_univ_eq_sum_range (fun i : ℕ => f (z i)) M
  simpa only [hsum] using hz

/-- Empirical masses of each fixed joint simple-function label converge
to the mass of the corresponding Gaussian cell. -/
theorem gaussianSample_label_strong_law {K : Type*} [Fintype K]
    (φ : K → SimpleFunc (ℝ × ℝ) ℝ) (l : PopulationSimpleLabel φ) :
    ∀ᵐ z ∂gaussianSampleLaw,
      Tendsto (fun M : ℕ =>
        empiricalLabelCount (fun i : Fin M => populationSimpleLabel φ (z i.val)) l/(M:ℝ))
        atTop (𝓝 (populationGaussianLaw.real {w | populationSimpleLabel φ w=l})) := by
  classical
  let C : Set (ℝ × ℝ) := {w | populationSimpleLabel φ w=l}
  let f : ℝ × ℝ → ℝ := C.indicator (fun _ => 1)
  have hC : MeasurableSet C := populationSimpleLabel_fiber_measurable φ l
  have hf : Measurable f := measurable_const.indicator hC
  have hi : Integrable f populationGaussianLaw := (integrable_const (1:ℝ)).indicator hC
  filter_upwards [gaussianSample_strong_law_fin f hf hi] with z hz
  have hsum (M : ℕ) : (∑ i : Fin M,f (z i.val))=
      empiricalLabelCount (fun i : Fin M => populationSimpleLabel φ (z i.val)) l := by
    calc
      _ = ∑ i : Fin M,if populationSimpleLabel φ (z i.val)=l then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : populationSimpleLabel φ (z i.val)=l <;>
          simp [f,C,Set.indicator,h]
      _ = _ := by
        simpa only [mul_one] using empiricalLabelCount_sum_const
          (fun i : Fin M => populationSimpleLabel φ (z i.val)) l (1:ℝ)
  have hint : (∫ w,f w ∂populationGaussianLaw)=populationGaussianLaw.real C := by
    unfold f
    rw [integral_indicator_const 1 hC,smul_eq_mul,mul_one]
  simpa only [hsum,hint,C] using hz

private theorem finite_sum_tendsto_zero {K : Type*} [Fintype K]
    (f : K → ℕ → ℝ) (h : ∀ k, Tendsto (f k) atTop (𝓝 0)) :
    Tendsto (fun M : ℕ => ∑ k,f k M) atTop (𝓝 0) := by
  classical
  have hh (s : Finset K) : Tendsto (fun M : ℕ => ∑ k ∈ s,f k M) atTop (𝓝 0) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
    | @insert a s ha ih =>
      simpa only [Finset.sum_insert ha,add_zero] using (h a).add ih
  exact hh Finset.univ

/-- Almost surely, for every accuracy and all sufficiently large sample
sizes, a single equal-mass partition approximates all members of any
fixed finite family of population L2 variables. No transport or empirical
convergence hypothesis is added: both required laws follow from the
countable Gaussian product. -/
theorem gaussianSample_joint_approximation {K : Type*} [Fintype K]
    (x : K → Lp ℝ 2 populationGaussianLaw) :
    ∀ᵐ z ∂gaussianSampleLaw, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ M : ℕ in atTop, ∃ P : GaussianEqualMassPartition M,
        ∀ k, ‖P.step (fun i => x k (z i.val))-x k‖ < ε := by
  classical
  have hE : ∀ᵐ z ∂gaussianSampleLaw, ∀ j : ℕ, ∀ k : K,
      Tendsto (fun M : ℕ =>
        (∑ i : Fin M,(populationSimpleApprox (x k) j (z i.val)-x k (z i.val))^2)/(M:ℝ))
        atTop (𝓝 (∫ w,(populationSimpleApprox (x k) j w-x k w)^2 ∂populationGaussianLaw)) := by
    apply ae_all_iff.mpr
    intro j
    apply ae_all_iff.mpr
    intro k
    exact gaussianSample_strong_law_fin _
      (((populationSimpleApprox (x k) j).measurable.sub
        (Lp.stronglyMeasurable (x k)).measurable).pow_const 2)
      (populationSimpleApprox_error_integrable (x k) j)
  have hL : ∀ᵐ z ∂gaussianSampleLaw, ∀ j : ℕ,
      ∀ l : PopulationSimpleLabel (fun k => populationSimpleApprox (x k) j),
        Tendsto (fun M : ℕ =>
          empiricalLabelCount (fun i : Fin M =>
            populationSimpleLabel (fun k => populationSimpleApprox (x k) j) (z i.val)) l/(M:ℝ))
          atTop (𝓝 (populationGaussianLaw.real
            {w | populationSimpleLabel (fun k => populationSimpleApprox (x k) j) w=l})) := by
    apply ae_all_iff.mpr
    intro j
    apply ae_all_iff.mpr
    intro l
    exact gaussianSample_label_strong_law (fun k => populationSimpleApprox (x k) j) l
  filter_upwards [hE,hL] with z hzE hzL
  intro ε hε
  have hε2 : 0 < ε^2/12 := by positivity
  have hJ : ∀ᶠ j : ℕ in atTop, ∀ k : K,
      (∫ w,(populationSimpleApprox (x k) j w-x k w)^2 ∂populationGaussianLaw)<ε^2/12 :=
    Filter.eventually_all.mpr (fun k =>
      (populationSimpleApprox_error_tendsto (x k)).eventually (eventually_lt_nhds hε2))
  obtain ⟨j,hj⟩ := hJ.exists
  let φ := fun k => populationSimpleApprox (x k) j
  let C := fun l : PopulationSimpleLabel φ => {w | populationSimpleLabel φ w=l}
  let L := fun (M : ℕ) (i : Fin M) => populationSimpleLabel φ (z i.val)
  let I := fun k => ∫ w,(φ k w-x k w)^2 ∂populationGaussianLaw
  let E := fun (k : K) (M : ℕ) => (∑ i : Fin M,(φ k (z i.val)-x k (z i.val))^2)/(M:ℝ)
  let D := fun M : ℕ => ∑ l,|populationGaussianLaw.real (C l)-empiricalLabelCount (L M) l/(M:ℝ)|
  let B := fun k => 4*(∑ v ∈ (φ k).range,|v|)^2
  have hD : Tendsto D atTop (𝓝 0) := by
    apply finite_sum_tendsto_zero
    intro l
    have hh := (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => populationGaussianLaw.real (C l)) atTop
        (𝓝 (populationGaussianLaw.real (C l)))).sub (hzL j l)
    change Tendsto (fun M : ℕ => populationGaussianLaw.real (C l) -
      empiricalLabelCount (L M) l/(M:ℝ)) atTop
      (𝓝 (populationGaussianLaw.real (C l)-populationGaussianLaw.real (C l))) at hh
    have ha := continuous_abs.continuousAt.tendsto.comp hh
    simpa only [Function.comp_def,sub_self,abs_zero] using ha
  have hlim (k : K) : Tendsto (fun M : ℕ => 3*(E k M+B k*D M+I k)) atTop
      (𝓝 (3*(I k+B k*0+I k))) := by
    have he : Tendsto (E k) atTop (𝓝 (I k)) := hzE j k
    have hb := (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => B k) atTop (𝓝 (B k))).mul hD
    exact (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (3:ℝ)) atTop (𝓝 3)).mul
        ((he.add hb).add (tendsto_const_nhds :
          Tendsto (fun _ : ℕ => I k) atTop (𝓝 (I k))))
  have hlt (k : K) : 3*(I k+B k*0+I k)<ε^2 := by
    have hk : I k<ε^2/12 := hj k
    simp only [mul_zero,add_zero]
    linarith only [hk,hε2]
  have hsmall : ∀ᶠ M : ℕ in atTop, ∀ k,
      3*(E k M+B k*D M+I k)<ε^2 :=
    Filter.eventually_all.mpr (fun k => (hlim k).eventually (eventually_lt_nhds (hlt k)))
  filter_upwards [hsmall,eventually_ge_atTop (1:ℕ)] with M hM hM1
  obtain ⟨P,hP⟩ := populationJoint_approx_bound
    (show 0<M by omega) x j (fun i : Fin M => z i.val)
  refine ⟨P,?_⟩
  intro k
  have hk : ‖P.step (fun i => x k (z i.val))-x k‖^2 ≤
      3*(E k M+B k*D M+I k) := by
    simpa only [E,B,D,I,φ,C,L,mul_assoc] using hP k
  by_contra hn
  have hge := le_of_not_gt hn
  have hsq := pow_le_pow_left₀ hε.le hge 2
  linarith only [hk,hM k,hsq]



/-- Every almost-everywhere property of a Gaussian pair holds at all
coordinates of the countable sample, almost surely. -/
theorem gaussianSample_ae_all (P : ℝ × ℝ → Prop)
    (h : ∀ᵐ w ∂populationGaussianLaw, P w) :
    ∀ᵐ z ∂gaussianSampleLaw, ∀ i : ℕ, P (z i) := by
  apply ae_all_iff.mpr
  intro i
  have hm := gaussianSample_eval_law i
  have h' : ∀ᵐ w ∂gaussianSampleLaw.map (fun z => z i), P w := by
    rw [hm.map_eq]
    exact h
  exact ae_of_ae_map hm.measurable.aemeasurable h'

/-- A fixed finite-energy resource test has an actual empirical energy
limit. Its exponentially small floor is eventually inactive. -/
theorem gaussianSample_resource_energy_floor
    (r : Lp ℝ 2 populationGaussianLaw)
    (hr : populationResourceEnergy populationGaussianLaw r ≠ ⊤) :
    ∀ᵐ z ∂gaussianSampleLaw,
      (∀ i : ℕ, 0 < r (z i)) ∧
      Tendsto (fun M : ℕ => empiricalResourceEnergy (fun i : Fin M => r (z i.val)))
        atTop (𝓝 (populationResourceEnergy populationGaussianLaw r).toReal) ∧
      (∀ᶠ M : ℕ in atTop, ∀ i : Fin M, Real.exp (-(M:ℝ)^2)<r (z i.val)) := by
  have hpos := gaussianSample_ae_all (fun w => 0 < r w)
    (populationResourceEnergy_positive_ae populationGaussianLaw r hr)
  have hI := populationResourceEnergy_integrable populationGaussianLaw r hr
  have hm : Measurable (fun w => resourceCost (r w)) :=
    (Lp.stronglyMeasurable r).measurable.sub
      (Real.measurable_log.comp (Lp.stronglyMeasurable r).measurable)
  have hL := gaussianSample_strong_law_fin (fun w => resourceCost (r w)) hm hI.1
  filter_upwards [hpos,hL] with z hz hZ
  let F := (populationResourceEnergy populationGaussianLaw r).toReal
  have hE : Tendsto (fun M : ℕ => empiricalResourceEnergy (fun i : Fin M => r (z i.val)))
      atTop (𝓝 F) := by
    simpa only [empiricalResourceEnergy,F,hI.2] using hZ
  refine ⟨hz,hE,?_⟩
  obtain ⟨B,hB⟩ := exists_nat_gt (F+1)
  have hbound := hE.eventually (eventually_lt_nhds (show F < F+1 by linarith))
  filter_upwards [hbound,eventually_ge_atTop B,eventually_ge_atTop (1:ℕ)] with M hF hBM hM
  have hMr : 0 < (M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hBM' : (B:ℝ)≤(M:ℝ) := by exact_mod_cast hBM
  have hh : resourceObjective (fun i : Fin M => r (z i.val))/(M:ℝ)<(M:ℝ) := by
    change empiricalResourceEnergy (fun i : Fin M => r (z i.val)) < (M:ℝ)
    linarith only [hF,hB,hBM']
  have hobj : resourceObjective (fun i : Fin M => r (z i.val)) < (M:ℝ)^2 := by
    simpa only [pow_two] using (div_lt_iff₀ hMr).mp hh
  exact resource_floor_inactive (show 0<M by omega) _ (fun i => hz i.val) hobj

/-- The actual Gaussian coordinates, and all nonnegative population
tests, satisfy their pointwise constraints at every sampled pair. -/
theorem gaussianSample_fields_and_positive
    (n s : Lp ℝ 2 populationGaussianLaw)
    (hn : n ∈ populationPositiveCone populationGaussianLaw)
    (hs : s ∈ populationPositiveCone populationGaussianLaw) :
    ∀ᵐ z ∂gaussianSampleLaw, ∀ i : ℕ,
      populationGaussianG (z i)=(z i).1 ∧ populationGaussianH (z i)=(z i).2 ∧
      0 ≤ n (z i) ∧ 0 ≤ s (z i) := by
  apply gaussianSample_ae_all (fun w : ℝ × ℝ =>
    populationGaussianG w=w.1 ∧ populationGaussianH w=w.2 ∧ 0 ≤ n w ∧ 0 ≤ s w)
  filter_upwards [populationGaussianG_ae,populationGaussianH_ae,hn,hs] with w hg hh hn' hs'
  exact ⟨hg,hh,hn',hs'⟩

/-- Multiplying a finite resource test by a positive scalar changes
its empirical energy by an explicit affine-logarithmic expression. -/
theorem empiricalResourceEnergy_scale {M : ℕ} (hM : 0 < M)
    (r : Fin M → ℝ) (hr : ∀ i, 0 < r i) (a : ℝ) (ha : 0 < a) :
    empiricalResourceEnergy (fun i => a*r i)=
      empiricalResourceEnergy r+(a-1)*empiricalMean r-Real.log a := by
  classical
  have hMr : (M:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hM)
  have hpt (i : Fin M) : resourceCost (a*r i)=
      resourceCost (r i)+(a-1)*r i-Real.log a := by
    unfold resourceCost
    rw [Real.log_mul ha.ne' (hr i).ne']
    ring
  unfold empiricalResourceEnergy empiricalMean
  simp only [hpt,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [hMr]
  <;> ring

/-- All real small scalings of a fixed resource test have the correct
empirical energy limit on one almost-sure event. The assertion is not
a countable-intersection claim over an uncountable set of scalings. -/
theorem gaussianSample_scaled_resource_energy
    (r : Lp ℝ 2 populationGaussianLaw)
    (hr : populationResourceEnergy populationGaussianLaw r ≠ ⊤) :
    ∀ᵐ z ∂gaussianSampleLaw, ∀ t : ℝ, |t|<1/2 →
      Tendsto (fun M : ℕ => empiricalResourceEnergy (fun i : Fin M => (1+t)*r (z i.val)))
        atTop (𝓝 (populationResourceEnergy populationGaussianLaw ((1+t) • r)).toReal) := by
  have hR := gaussianSample_resource_energy_floor r hr
  have hmean := gaussianSample_strong_law_fin (fun w => r w)
    (Lp.stronglyMeasurable r).measurable ((Lp.memLp r).integrable (by norm_num))
  filter_upwards [hR,hmean] with z hz hm
  intro t ht
  have ha : 0 < 1+t := by have hh := (abs_lt.mp ht).1; linarith
  have hM : Tendsto (fun M : ℕ => empiricalMean (fun i : Fin M => r (z i.val)))
      atTop (𝓝 ⟪populationGaussianOne,r⟫_ℝ) := by
    rw [populationGaussian_mean_integral]
    exact hm
  have hL := (hz.2.1.add ((tendsto_const_nhds :
    Tendsto (fun _ : ℕ => t) atTop (𝓝 t)).mul hM)).sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => Real.log (1+t)) atTop (𝓝 (Real.log (1+t))))
  rw [(populationResourceEnergy_scale_near r hr t ht).2]
  apply hL.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with M hM'
  rw [empiricalResourceEnergy_scale (show 0<M by omega) _ (fun i => hz.1 i.val) _ ha]
  ring

/-- The equal-mass embedding commutes exactly with scalar multiplication. -/
theorem GaussianEqualMassPartition.step_smul {M : ℕ}
    (P : GaussianEqualMassPartition M) (a : ℝ) (r : Fin M → ℝ) :
    P.step (fun i => a*r i)=a • P.step r := by
  apply Lp.ext
  filter_upwards [P.step_ae (fun i => a*r i),P.step_ae r,Lp.coeFn_smul a (P.step r)] with w h1 h2 h3
  rw [h1,h3]
  change a * r (P.index w) = a * (P.step r) w
  rw [h2]



/-- A nonnegative optimization error can be made to converge to zero
along one chosen sequence if every fixed positive accuracy is feasible
eventually. Approximate minimizers avoid any measurable selection
assumption. The selected sequence is used pointwise, not as a random
variable. -/
private theorem choose_vanishing_errors {α : ℕ → Type*}
    (hne : ∀ j, Nonempty (α j)) (d : ∀ j, α j → ℝ)
    (hd : ∀ j p, 0≤d j p)
    (h : ∀ ε : ℝ, 0<ε → ∀ᶠ j : ℕ in atTop, ∃ p, d j p<ε) :
    ∃ p : ∀ j, α j, Tendsto (fun j => d j (p j)) atTop (𝓝 0) := by
  classical
  let S := fun j => Set.range (d j)
  have hS (j : ℕ) : (S j).Nonempty := by
    obtain ⟨p⟩ := hne j
    exact ⟨d j p,⟨p,rfl⟩⟩
  have hB (j : ℕ) : BddBelow (S j) := by
    refine ⟨0,?_⟩
    rintro _ ⟨p,rfl⟩
    exact hd j p
  have hp (j : ℕ) : ∃ p : α j, d j p<sInf (S j)+1/((j:ℝ)+1) := by
    have hε : 0<1/((j:ℝ)+1) := by positivity
    have hlt : sInf (S j)<sInf (S j)+1/((j:ℝ)+1) := by linarith only [hε]
    obtain ⟨v,hv,hv'⟩ := exists_lt_of_csInf_lt (hS j) hlt
    obtain ⟨p,rfl⟩ := hv
    exact ⟨p,hv'⟩
  choose p hp using hp
  refine ⟨p,?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (2/ε)
  filter_upwards [h (ε/2) (by positivity),eventually_ge_atTop N] with j hj hNj
  obtain ⟨q,hq⟩ := hj
  have hs : sInf (S j)≤d j q := csInf_le (hB j) ⟨q,rfl⟩
  have hNj' : (N:ℝ)≤(j:ℝ) := by exact_mod_cast hNj
  have hjpos : 0<(j:ℝ)+1 := by positivity
  have hε2 : 0<ε/2 := by positivity
  have hdiv : 1/((j:ℝ)+1)<ε/2 := by
    apply (div_lt_iff₀ hjpos).2
    have htmp := (div_lt_iff₀ hε).mp hN
    nlinarith only [htmp,mul_le_mul_of_nonneg_right hNj' hε.le,hε]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hd j (p j))]
  linarith only [hp j,hs,hq,hdiv]

/-- Along almost every sample sequence, choose one sequence of common
partitions whose step embeddings converge strongly for every member
of a fixed finite family. The indexing M=j+1 matches the challenge. -/
theorem gaussianSample_joint_partition_sequence {K : Type*} [Fintype K]
    (x : K → Lp ℝ 2 populationGaussianLaw) :
    ∀ᵐ z ∂gaussianSampleLaw,
      ∃ P : ∀ j : ℕ, GaussianEqualMassPartition (j+1),
        ∀ k, Tendsto (fun j => (P j).step (fun i => x k (z i.val)))
          atTop (𝓝 (x k)) := by
  classical
  filter_upwards [gaussianSample_joint_approximation x] with z hz
  let D := fun (j : ℕ) (P : GaussianEqualMassPartition (j+1)) =>
    ∑ k, ‖P.step (fun i => x k (z i.val))-x k‖
  have hne (j : ℕ) : Nonempty (GaussianEqualMassPartition (j+1)) :=
    gaussianEqualMassPartition_exists (by omega)
  have hd (j : ℕ) (P : GaussianEqualMassPartition (j+1)) : 0≤D j P :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hsmall : ∀ ε : ℝ, 0<ε → ∀ᶠ j : ℕ in atTop,
      ∃ P : GaussianEqualMassPartition (j+1), D j P<ε := by
    intro ε hε
    let c : ℝ := Fintype.card K
    have hc : 0≤c := by unfold c; positivity
    have hcp : 0<c+1 := by linarith only [hc]
    have hε' : 0<ε/(c+1) := div_pos hε hcp
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hz (ε/(c+1)) hε')
    filter_upwards [eventually_ge_atTop N] with j hj
    obtain ⟨P,hP⟩ := hN (j+1) (by omega)
    refine ⟨P,?_⟩
    have hle : D j P ≤ ∑ _ : K, ε/(c+1) :=
      Finset.sum_le_sum (fun k _ => (hP k).le)
    have he : (∑ _ : K, ε/(c+1))=c*(ε/(c+1)) := by
      simp [c,nsmul_eq_mul]
    rw [he] at hle
    have hlt : c*(ε/(c+1))<ε := by
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ hcp).2
      nlinarith only [hε]
    exact hle.trans_lt hlt
  obtain ⟨P,hP⟩ := choose_vanishing_errors hne D hd hsmall
  refine ⟨P,?_⟩
  intro k
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hP.eventually (eventually_lt_nhds hε)] with j hj
  rw [dist_eq_norm]
  have hle : ‖(P j).step (fun i => x k (z i.val))-x k‖≤D j (P j) := by
    unfold D
    exact Finset.single_le_sum
      (fun a _ => norm_nonneg ((P j).step (fun i => x a (z i.val))-x a))
      (Finset.mem_univ k)
  exact hle.trans_lt hj



/-- The normalized finite auxiliary payoff, with independent Gaussian
fields and an explicitly nonnegative slack on the minimizing side. -/
noncomputable def empiricalAuxiliaryPayoff {M : ℕ}
    (r s n g h : Fin M → ℝ) (m σ : ℝ) : ℝ :=
  empiricalResourceEnergy r+empiricalInner n r+
    (empiricalMean r-m)*empiricalMean n+
    σ*empiricalNorm r*empiricalInner g n+
    σ*empiricalNorm n*empiricalInner h r+empiricalInner n s

noncomputable def empiricalSlackCoeff {M : ℕ}
    (r s g : Fin M → ℝ) (m σ : ℝ) : Fin M → ℝ :=
  fun i => r i+s i+(empiricalMean r-m)+σ*empiricalNorm r*g i

theorem empiricalAuxiliaryPayoff_coeff {M : ℕ}
    (r s n g h : Fin M → ℝ) (m σ : ℝ) :
    empiricalAuxiliaryPayoff r s n g h m σ=
      empiricalResourceEnergy r+empiricalInner n (empiricalSlackCoeff r s g m σ)+
        σ*empiricalNorm n*empiricalInner h r := by
  classical
  have he : (∑ i,n i*(r i+s i+(empiricalMean r-m)+σ*empiricalNorm r*g i))=
      (∑ i,n i*r i)+(∑ i,n i*s i)+(empiricalMean r-m)*(∑ i,n i)+
        σ*empiricalNorm r*(∑ i,g i*n i) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold empiricalAuxiliaryPayoff empiricalInner empiricalSlackCoeff
  rw [he]
  unfold empiricalMean
  ring

/-- Exact normalization and the error of replacing the empirical
Gaussian fields by the population fields, uniformly for all arrays. -/
theorem GaussianEqualMassPartition.auxiliary_noise_error {M : ℕ}
    (P : GaussianEqualMassPartition M)
    (r s n g h : Fin M → ℝ) (m σ : ℝ) (hσ : 0 ≤ σ)
    (hr : ∀ i, 0 < r i) :
    |empiricalAuxiliaryPayoff r s n g h m σ-
      populationSignedSlackPayoff (P.step r) (P.step s) (P.step n) m σ| ≤
        σ*empiricalNorm r*empiricalNorm n*
          (‖P.step g-populationGaussianG‖+‖P.step h-populationGaussianH‖) := by
  have he : empiricalAuxiliaryPayoff r s n g h m σ=
      populationRealPayoff populationGaussianLaw populationGaussianOne (P.step g) (P.step h)
        m σ (P.step r) (P.step n)+⟪P.step n,P.step s⟫_ℝ :=
    (P.auxiliary_payoff r s n g h m σ hr).symm
  rw [he,populationSignedSlackPayoff_expand,add_sub_add_right_eq_sub]
  rw [← P.norm_step r,← P.norm_step n]
  exact populationPayoff_noise_error (P.step r) (P.step n)
    populationGaussianG populationGaussianH (P.step g) (P.step h) m σ hσ

/-- The normalized empirical inner product is bounded by the
normalized norms. This uses the already constructed equal-mass embedding. -/
theorem GaussianEqualMassPartition.empirical_cauchy {M : ℕ}
    (P : GaussianEqualMassPartition M) (n c : Fin M → ℝ) :
    |empiricalInner n c|≤empiricalNorm n*empiricalNorm c := by
  rw [← P.inner_step n c,← P.norm_step n,← P.norm_step c]
  exact abs_real_inner_le_norm _ _

theorem GaussianEqualMassPartition.empirical_norm_smul {M : ℕ}
    (P : GaussianEqualMassPartition M) (a : ℝ) (c : Fin M → ℝ) :
    empiricalNorm (fun i => a*c i) = |a| * empiricalNorm c := by
  rw [← P.norm_step (fun i => a*c i),P.step_smul,norm_smul,Real.norm_eq_abs,P.norm_step]

theorem GaussianEqualMassPartition.empirical_inner_smul_self {M : ℕ}
    (P : GaussianEqualMassPartition M) (a : ℝ) (c : Fin M → ℝ) :
    empiricalInner (fun i => a*c i) c=a*(empiricalNorm c)^2 := by
  rw [← P.inner_step (fun i => a*c i) c,P.step_smul,real_inner_smul_left,
    real_inner_self_eq_norm_sq,P.norm_step]

/-- Exact finite-dimensional ball maximization, with an actual
finite vector attaining the upper bound even in the zero-coefficient
case. No convexity assumption on the full auxiliary objective is used. -/
theorem empirical_multiplier_ball_max {M : ℕ} (hM : 0 < M)
    (c : Fin M → ℝ) (a K : ℝ) (hK : 0 ≤ K) :
    (∀ n : Fin M → ℝ, empiricalNorm n≤K →
      empiricalInner n c+a*empiricalNorm n≤K*max 0 (empiricalNorm c+a)) ∧
    (∃ n : Fin M → ℝ, empiricalNorm n≤K ∧
      empiricalInner n c+a*empiricalNorm n=K*max 0 (empiricalNorm c+a)) := by
  obtain ⟨P⟩ := gaussianEqualMassPartition_exists hM
  have hnon (n : Fin M → ℝ) : 0 ≤ empiricalNorm n := by
    unfold empiricalNorm
    exact Real.sqrt_nonneg _
  refine ⟨?_,?_⟩
  · intro n hn
    have hi := (le_abs_self (empiricalInner n c)).trans (P.empirical_cauchy n c)
    calc
      _ ≤ empiricalNorm n*(empiricalNorm c+a) := by linarith only [hi]
      _ ≤ empiricalNorm n*max 0 (empiricalNorm c+a) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (hnon n)
      _ ≤ K*max 0 (empiricalNorm c+a) := mul_le_mul_of_nonneg_right hn (le_max_left _ _)
  by_cases ha : empiricalNorm c+a≤0
  · refine ⟨fun _ => 0,?_,?_⟩
    · simpa [empiricalNorm,empiricalInner] using hK
    · rw [max_eq_left ha]
      simp [empiricalNorm,empiricalInner]
  by_cases hc : empiricalNorm c=0
  · let u : Fin M → ℝ := fun _ => 1
    let n : Fin M → ℝ := fun i => K*u i
    have hMr : (M:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hM)
    have hu : empiricalNorm u=1 := by simp [empiricalNorm,empiricalInner,u,hMr]
    have hn : empiricalNorm n=K := by
      rw [show n = (fun i => K*u i) by rfl, P.empirical_norm_smul K u,hu,abs_of_nonneg hK,mul_one]
    have hi := P.empirical_cauchy n c
    rw [hc,mul_zero] at hi
    have hi0 : empiricalInner n c=0 :=
      abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))
    refine ⟨n,hn.le,?_⟩
    rw [hi0,hn,max_eq_right (le_of_not_ge ha),hc,zero_add,zero_add]
    ring
  · have hc' : 0<empiricalNorm c := lt_of_le_of_ne (hnon c) (Ne.symm hc)
    let n : Fin M → ℝ := fun i => (K/empiricalNorm c)*c i
    have hn : empiricalNorm n=K := by
      rw [show n = (fun i => (K/empiricalNorm c)*c i) by rfl,
        P.empirical_norm_smul (K/empiricalNorm c) c,abs_of_nonneg (div_nonneg hK hc'.le)]
      exact div_mul_cancel₀ _ hc
    have hi : empiricalInner n c=K*empiricalNorm c := by
      rw [P.empirical_inner_smul_self]
      field_simp [hc]
      <;> ring
    refine ⟨n,hn.le,?_⟩
    rw [hi,hn,max_eq_right (le_of_not_ge ha)]
    ring

/-- The finite forward inner maximum has precisely the scalar formula
used for slack localization, with the empirical Gaussian fields. -/
theorem empiricalAuxiliaryPayoff_ball {M : ℕ} (hM : 0 < M)
    (r s g h : Fin M → ℝ) (m σ K : ℝ) (hK : 0 ≤ K) :
    let U := empiricalResourceEnergy r+
      K*max 0 (empiricalNorm (empiricalSlackCoeff r s g m σ)+σ*empiricalInner h r)
    (∀ n : Fin M → ℝ, empiricalNorm n≤K → empiricalAuxiliaryPayoff r s n g h m σ≤U) ∧
      (∃ n : Fin M → ℝ, empiricalNorm n≤K ∧ empiricalAuxiliaryPayoff r s n g h m σ=U) := by
  dsimp only
  have hb := empirical_multiplier_ball_max hM (empiricalSlackCoeff r s g m σ)
    (σ*empiricalInner h r) K hK
  constructor
  · intro n hn
    rw [empiricalAuxiliaryPayoff_coeff]
    have hh := hb.1 n hn
    linarith only [hh]
  · obtain ⟨n,hn,he⟩ := hb.2
    refine ⟨n,hn,?_⟩
    rw [empiricalAuxiliaryPayoff_coeff]
    linarith only [he]



/-- Uniformly bounded empirical energies imply that no resource sample
can touch the exponentially small floor, including for scaled tests. -/
theorem empirical_resource_floor_of_energy_tendsto
    (r : (j : ℕ) → Fin (j+1) → ℝ) (hr : ∀ j i, 0 < r j i)
    (F : ℝ)
    (hE : Tendsto (fun j => empiricalResourceEnergy (r j)) atTop (𝓝 F)) :
    ∀ᶠ j : ℕ in atTop, ∀ i, Real.exp (-((j+1:ℕ):ℝ)^2)<r j i := by
  obtain ⟨B,hB⟩ := exists_nat_gt (F+1)
  have hbound := hE.eventually (eventually_lt_nhds (show F < F+1 by linarith))
  filter_upwards [hbound,eventually_ge_atTop B] with j hF hj
  have hjr : (0:ℝ)<((j+1:ℕ):ℝ) := by exact_mod_cast (show 0<j+1 by omega)
  have hBj : (B:ℝ)≤((j+1:ℕ):ℝ) := by exact_mod_cast (show B≤j+1 by omega)
  have hh : resourceObjective (r j)/((j+1:ℕ):ℝ)<((j+1:ℕ):ℝ) := by
    change empiricalResourceEnergy (r j)<((j+1:ℕ):ℝ)
    linarith only [hF,hB,hBj]
  have hobj : resourceObjective (r j)<((j+1:ℕ):ℝ)^2 := by
    simpa only [pow_two] using (div_lt_iff₀ hjr).mp hh
  exact resource_floor_inactive (show 0<j+1 by omega) (r j) (hr j) hobj

/-- A pointwise family of auxiliary test arrays. All limit and
feasibility properties of these arrays are derived on the actual
Gaussian product space by the next theorem. -/
structure GaussianPopulationSampleApprox {m σ : ℝ}
    (p : GaussianPopulationSolution m σ) (z : ℕ → ℝ × ℝ) where
  partition : (j : ℕ) → GaussianEqualMassPartition (j+1)
  resource_pos : ∀ i : ℕ, 0 < p.r (z i)
  consumer_pos : ∀ i : ℕ, 0 ≤ p.n (z i)
  slack_pos : ∀ i : ℕ, 0 ≤ p.s (z i)
  g_limit : Tendsto (fun j => (partition j).step (fun i => (z i.val).1))
    atTop (𝓝 populationGaussianG)
  h_limit : Tendsto (fun j => (partition j).step (fun i => (z i.val).2))
    atTop (𝓝 populationGaussianH)
  resource_limit : Tendsto (fun j => (partition j).step (fun i => p.r (z i.val)))
    atTop (𝓝 p.r)
  consumer_limit : Tendsto (fun j => (partition j).step (fun i => p.n (z i.val)))
    atTop (𝓝 p.n)
  slack_limit : Tendsto (fun j => (partition j).step (fun i => p.s (z i.val)))
    atTop (𝓝 p.s)
  energy_limit : Tendsto (fun j => empiricalResourceEnergy
    (fun i : Fin (j+1) => p.r (z i.val)))
    atTop (𝓝 (populationResourceEnergy populationGaussianLaw p.r).toReal)
  scaled_energy_limit : ∀ t : ℝ, |t|<1/2 →
    Tendsto (fun j => empiricalResourceEnergy
      (fun i : Fin (j+1) => (1+t)*p.r (z i.val)))
      atTop (𝓝 (populationResourceEnergy populationGaussianLaw ((1+t) • p.r)).toReal)

/-- Almost surely, the two actual Gaussian fields and all three
population optimizer coordinates have one joint approximation.
Empirical resource energies converge for the base test and every
small real scaling on the very same event. -/
theorem GaussianPopulationSolution.sample_approximation {m σ : ℝ}
    (p : GaussianPopulationSolution m σ) :
    ∀ᵐ z ∂gaussianSampleLaw, Nonempty (GaussianPopulationSampleApprox p z) := by
  let x : Fin 5 → Lp ℝ 2 populationGaussianLaw :=
    ![populationGaussianG,populationGaussianH,p.r,p.n,p.s]
  have hP := gaussianSample_joint_partition_sequence x
  have hF := gaussianSample_fields_and_positive p.n p.s p.consumer_pos p.slack_pos
  have hR := gaussianSample_resource_energy_floor p.r p.energy_finite
  have hScale := gaussianSample_scaled_resource_energy p.r p.energy_finite
  have hshift : Tendsto (fun j : ℕ => j+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [eventually_ge_atTop B] with j hj
    omega
  filter_upwards [hP,hF,hR,hScale] with z hzP hzF hzR hzScale
  obtain ⟨P,hP⟩ := hzP
  have hG : Tendsto (fun j => (P j).step (fun i => populationGaussianG (z i.val)))
      atTop (𝓝 populationGaussianG) := hP 0
  have hH : Tendsto (fun j => (P j).step (fun i => populationGaussianH (z i.val)))
      atTop (𝓝 populationGaussianH) := hP 1
  have hg (j : ℕ) : (fun i : Fin (j+1) => populationGaussianG (z i.val))=
      fun i => (z i.val).1 := by
    funext i
    exact (hzF i.val).1
  have hh (j : ℕ) : (fun i : Fin (j+1) => populationGaussianH (z i.val))=
      fun i => (z i.val).2 := by
    funext i
    exact (hzF i.val).2.1
  refine ⟨{
    partition := P
    resource_pos := hzR.1
    consumer_pos := fun i => (hzF i).2.2.1
    slack_pos := fun i => (hzF i).2.2.2
    g_limit := by simpa only [hg] using hG
    h_limit := by simpa only [hh] using hH
    resource_limit := hP 2
    consumer_limit := hP 3
    slack_limit := hP 4
    energy_limit := hzR.2.1.comp hshift
    scaled_energy_limit := fun t ht => (hzScale t ht).comp hshift }⟩

/-- Every fixed small scaling is a feasible resource test eventually
whenever its population norm is strictly inside the radius. -/
theorem GaussianPopulationSampleApprox.scaled_resource_feasible
    {m σ : ℝ} {p : GaussianPopulationSolution m σ} {z : ℕ → ℝ × ℝ}
    (w : GaussianPopulationSampleApprox p z)
    (KR t : ℝ) (ht : |t|<1/2) (hr : ‖(1+t) • p.r‖<KR) :
    ∀ᶠ j : ℕ in atTop,
      (∀ i : Fin (j+1), Real.exp (-((j+1:ℕ):ℝ)^2)<(1+t)*p.r (z i.val)) ∧
      empiricalNorm (fun i : Fin (j+1) => (1+t)*p.r (z i.val))<KR := by
  let r := fun (j : ℕ) (i : Fin (j+1)) => (1+t)*p.r (z i.val)
  have ha : 0<1+t := by have hh := (abs_lt.mp ht).1; linarith
  have hpos (j : ℕ) (i : Fin (j+1)) : 0<r j i :=
    mul_pos ha (w.resource_pos i.val)
  have hfloor := empirical_resource_floor_of_energy_tendsto r hpos _
    (w.scaled_energy_limit t ht)
  have hL : Tendsto (fun j => (w.partition j).step (r j))
      atTop (𝓝 ((1+t) • p.r)) := by
    have he (j : ℕ) : (w.partition j).step (r j)=
        (1+t) • (w.partition j).step (fun i => p.r (z i.val)) :=
      (w.partition j).step_smul _ _
    simpa only [he] using (tendsto_const_nhds.smul w.resource_limit :
      Tendsto (fun j => (1+t) • (w.partition j).step (fun i => p.r (z i.val)))
        atTop (𝓝 ((1+t) • p.r)))
  have hn : Tendsto (fun j => empiricalNorm (r j)) atTop (𝓝 ‖(1+t) • p.r‖) := by
    simpa only [GaussianEqualMassPartition.norm_step] using hL.norm
  filter_upwards [hfloor,hn.eventually (eventually_lt_nhds hr)] with j hj hj'
  exact ⟨hj,hj'⟩



/-- Scalar form of the exact forward inner maximum. -/
noncomputable def empiricalForwardValue {M : ℕ}
    (r s g h : Fin M → ℝ) (m σ K : ℝ) : ℝ :=
  empiricalResourceEnergy r+
    K*max 0 (empiricalNorm (empiricalSlackCoeff r s g m σ)+σ*empiricalInner h r)

/-- Population version of the same forward inner maximum. -/
noncomputable def populationForwardValue
    (r s : Lp ℝ 2 populationGaussianLaw) (m σ K : ℝ) : ℝ :=
  (populationResourceEnergy populationGaussianLaw r).toReal+
    K*max 0 (‖populationSlackCoeff r m σ+s‖+σ*⟪populationGaussianH,r⟫_ℝ)

/-- The empirical coefficient embeds as the corresponding linear
combination of the common step functions. -/
theorem GaussianEqualMassPartition.step_slack_coeff {M : ℕ}
    (P : GaussianEqualMassPartition M) (r s g : Fin M → ℝ) (m σ : ℝ) :
    P.step (empiricalSlackCoeff r s g m σ)=
      P.step r+P.step s+(empiricalMean r-m) • populationGaussianOne+
        (σ*empiricalNorm r) • P.step g := by
  let a := empiricalMean r-m
  let b := σ*empiricalNorm r
  let R := P.step r
  let S := P.step s
  let G := P.step g
  let E := populationGaussianOne
  change P.step (empiricalSlackCoeff r s g m σ)=R+S+a • E+b • G
  apply Lp.ext
  filter_upwards [P.step_ae (empiricalSlackCoeff r s g m σ),P.step_ae r,
    P.step_ae s,P.step_ae g,populationGaussianOne_ae,
    Lp.coeFn_add R S,Lp.coeFn_add (R+S) (a • E),
    Lp.coeFn_add (R+S+a • E) (b • G),Lp.coeFn_smul a E,Lp.coeFn_smul b G]
    with z hC hR hS hG hE h1 h2 h3 h4 h5
  change P.step (empiricalSlackCoeff r s g m σ) z =
    (R+S+a • E+b • G : Lp ℝ 2 populationGaussianLaw) z
  rw [hC,h3]
  change empiricalSlackCoeff r s g m σ (P.index z)=
    (R+S+a • E : Lp ℝ 2 populationGaussianLaw) z+(b • G : Lp ℝ 2 populationGaussianLaw) z
  rw [h2,h5]
  change _=(R+S : Lp ℝ 2 populationGaussianLaw) z+
    (a • E : Lp ℝ 2 populationGaussianLaw) z+b*G z
  rw [h1,h4]
  change _=R z+S z+a*E z+b*G z
  change R z=r (P.index z) at hR
  change S z=s (P.index z) at hS
  change G z=g (P.index z) at hG
  change E z=1 at hE
  rw [hR,hS,hG,hE]
  unfold empiricalSlackCoeff a b
  ring

theorem GaussianEqualMassPartition.slack_coeff_error {M : ℕ}
    (P : GaussianEqualMassPartition M) (r s g : Fin M → ℝ) (m σ : ℝ)
    (hσ : 0≤σ) :
    ‖P.step (empiricalSlackCoeff r s g m σ)-
      (populationSlackCoeff (P.step r) m σ+P.step s)‖=
      σ*empiricalNorm r*‖P.step g-populationGaussianG‖ := by
  have he : P.step (empiricalSlackCoeff r s g m σ)-
      (populationSlackCoeff (P.step r) m σ+P.step s)=
      (σ*empiricalNorm r) • (P.step g-populationGaussianG) := by
    rw [P.step_slack_coeff,populationSlackCoeff,P.mean_step,P.norm_step]
    module
  rw [he,norm_smul,Real.norm_of_nonneg]
  exact mul_nonneg hσ (Real.sqrt_nonneg _)

private theorem abs_positive_part_sub (a b : ℝ) :
    |max 0 a-max 0 b|≤|a-b| := by
  by_cases ha : 0≤a <;> by_cases hb : 0≤b
  · rw [max_eq_right ha,max_eq_right hb]
  · rw [max_eq_right ha,max_eq_left (le_of_not_ge hb)]
    rw [sub_zero,abs_of_nonneg ha,abs_of_nonneg (by linarith : 0≤a-b)]
    linarith
  · rw [max_eq_left (le_of_not_ge ha),max_eq_right hb]
    rw [zero_sub,abs_neg,abs_of_nonneg hb,abs_of_nonpos (by linarith : a-b≤0)]
    linarith
  · rw [max_eq_left (le_of_not_ge ha),max_eq_left (le_of_not_ge hb),sub_self,abs_zero]
    exact abs_nonneg _

/-- Equation (26) differs from its population counterpart only by the
uniform Gaussian field replacement error. In particular this controls
the exact inner maximum, not just the payoff at one test multiplier. -/
theorem GaussianEqualMassPartition.forward_value_error {M : ℕ}
    (P : GaussianEqualMassPartition M) (r s g h : Fin M → ℝ)
    (m σ K : ℝ) (hσ : 0≤σ) (hK : 0≤K) (hr : ∀ i, 0<r i) :
    |empiricalForwardValue r s g h m σ K-
      populationForwardValue (P.step r) (P.step s) m σ K|≤
      σ*empiricalNorm r*K*
        (‖P.step g-populationGaussianG‖+‖P.step h-populationGaussianH‖) := by
  let c := empiricalSlackCoeff r s g m σ
  let d := populationSlackCoeff (P.step r) m σ+P.step s
  let A := empiricalNorm c+σ*empiricalInner h r
  let B := ‖d‖+σ*⟪populationGaussianH,P.step r⟫_ℝ
  have hc : |empiricalNorm c-‖d‖|≤σ*empiricalNorm r*‖P.step g-populationGaussianG‖ := by
    rw [← P.norm_step c,← P.slack_coeff_error r s g m σ hσ]
    exact abs_norm_sub_norm_le _ _
  have hh : |empiricalInner h r-⟪populationGaussianH,P.step r⟫_ℝ|≤
      ‖P.step h-populationGaussianH‖*empiricalNorm r := by
    rw [← P.inner_step h r,← inner_sub_left,← P.norm_step r]
    exact abs_real_inner_le_norm _ _
  have hAB : |A-B|≤σ*empiricalNorm r*
      (‖P.step g-populationGaussianG‖+‖P.step h-populationGaussianH‖) := by
    have he : A-B=(empiricalNorm c-‖d‖)+
        σ*(empiricalInner h r-⟪populationGaussianH,P.step r⟫_ℝ) := by
      unfold A B
      ring
    rw [he]
    calc
      _ ≤ |empiricalNorm c-‖d‖|+
          |σ*(empiricalInner h r-⟪populationGaussianH,P.step r⟫_ℝ)| := abs_add_le _ _
      _ ≤ σ*empiricalNorm r*‖P.step g-populationGaussianG‖+
          σ*(‖P.step h-populationGaussianH‖*empiricalNorm r) := by
        rw [abs_mul,abs_of_nonneg hσ]
        exact add_le_add hc (mul_le_mul_of_nonneg_left hh hσ)
      _ = _ := by ring
  have he : empiricalForwardValue r s g h m σ K-
      populationForwardValue (P.step r) (P.step s) m σ K=
      K*(max 0 A-max 0 B) := by
    unfold empiricalForwardValue populationForwardValue A B c d
    rw [(P.energy_step r hr).2]
    ring
  rw [he,abs_mul,abs_of_nonneg hK]
  calc
    _ ≤ K*|A-B| := mul_le_mul_of_nonneg_left (abs_positive_part_sub A B) hK
    _ ≤ K*(σ*empiricalNorm r*
        (‖P.step g-populationGaussianG‖+‖P.step h-populationGaussianH‖)) :=
      mul_le_mul_of_nonneg_left hAB hK
    _ = _ := by ring

/-- The population forward row is bounded below by the population
saddle value, and attains it at the true resource and slack. -/
theorem GaussianPopulationSolution.forward_value_min {m σ : ℝ}
    (p : GaussianPopulationSolution m σ) (K : ℝ) (hK : 0≤K)
    (hn : ‖p.n‖≤K) :
    (∀ r s : Lp ℝ 2 populationGaussianLaw,
      populationResourceEnergy populationGaussianLaw r≠⊤ →
      s ∈ populationPositiveCone populationGaussianLaw →
      populationSignedSlackPayoff p.r p.s p.n m σ≤populationForwardValue r s m σ K) ∧
    populationForwardValue p.r p.s m σ K=
      populationSignedSlackPayoff p.r p.s p.n m σ := by
  constructor
  · intro r s hr hs
    exact (p.min_resource r s hr hs).trans
      ((populationSignedSlackPayoff_ball r s m σ K hK).1 p.n hn)
  · have hball := populationSignedSlackPayoff_ball p.r p.s m σ K hK
    obtain ⟨n,_,hn'⟩ := hball.2
    change populationSignedSlackPayoff p.r p.s n m σ=
      populationForwardValue p.r p.s m σ K at hn'
    apply le_antisymm
    · rw [← hn']
      exact p.max_signed n
    · exact hball.1 p.n hn



/-- On any fixed common sample approximation, the combined Gaussian
field discrepancy converges to zero. -/
theorem GaussianPopulationSampleApprox.field_error_tendsto
    {m σ : ℝ} {p : GaussianPopulationSolution m σ} {z : ℕ → ℝ × ℝ}
    (w : GaussianPopulationSampleApprox p z) :
    Tendsto (fun j =>
      ‖(w.partition j).step (fun i => (z i.val).1)-populationGaussianG‖+
      ‖(w.partition j).step (fun i => (z i.val).2)-populationGaussianH‖)
      atTop (𝓝 0) := by
  have h := (w.g_limit.sub (tendsto_const_nhds :
    Tendsto (fun _ : ℕ => populationGaussianG) atTop (𝓝 populationGaussianG))).norm.add
    (w.h_limit.sub (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => populationGaussianH) atTop (𝓝 populationGaussianH))).norm
  simpa only [sub_self,norm_zero,add_zero] using h

/-- Uniform approximation of the exact forward row by the population
row, for arbitrary sequences of bounded resources and any slacks. -/
theorem GaussianPopulationSampleApprox.forward_value_close
    {m σ : ℝ} {p : GaussianPopulationSolution m σ} {z : ℕ → ℝ × ℝ}
    (w : GaussianPopulationSampleApprox p z)
    (KR KN : ℝ) (hKR : 0≤KR) (hKN : 0≤KN) (hσ : 0≤σ)
    (r s : (j : ℕ) → Fin (j+1) → ℝ)
    (hr : ∀ j i, 0<r j i)
    (hB : ∀ᶠ j in atTop, empiricalNorm (r j)≤KR) :
    Tendsto (fun j => empiricalForwardValue (r j) (s j)
        (fun i => (z i.val).1) (fun i => (z i.val).2) m σ KN-
      populationForwardValue ((w.partition j).step (r j))
        ((w.partition j).step (s j)) m σ KN) atTop (𝓝 0) := by
  let D := fun j => empiricalForwardValue (r j) (s j)
        (fun i => (z i.val).1) (fun i => (z i.val).2) m σ KN-
      populationForwardValue ((w.partition j).step (r j))
        ((w.partition j).step (s j)) m σ KN
  let E := fun j =>
      ‖(w.partition j).step (fun i => (z i.val).1)-populationGaussianG‖+
      ‖(w.partition j).step (fun i => (z i.val).2)-populationGaussianH‖
  have hE : Tendsto E atTop (𝓝 0) := w.field_error_tendsto
  have hU : Tendsto (fun j => σ*KR*KN*E j) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => σ*KR*KN) atTop (𝓝 (σ*KR*KN))).mul hE
  have hbound : ∀ᶠ j in atTop, |D j|≤σ*KR*KN*E j := by
    filter_upwards [hB] with j hj
    have h := (w.partition j).forward_value_error (r j) (s j)
      (fun i => (z i.val).1) (fun i => (z i.val).2) m σ KN hσ hKN (hr j)
    change |D j|≤σ*empiricalNorm (r j)*KN*E j at h
    have h0 : 0≤E j := add_nonneg (norm_nonneg _) (norm_nonneg _)
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj hσ) hKN) h0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hbound,hU.eventually (eventually_lt_nhds hε)] with j hj hj'
  rw [Real.dist_eq,sub_zero]
  exact hj.trans_lt hj'

/-- Population forward row continuity along a strongly convergent
resource/slack test when its energy is known to converge separately. -/
theorem populationForwardValue_tendsto
    (r s : ℕ → Lp ℝ 2 populationGaussianLaw)
    (R S : Lp ℝ 2 populationGaussianLaw) (m σ KN : ℝ)
    (hr : Tendsto r atTop (𝓝 R)) (hs : Tendsto s atTop (𝓝 S))
    (hF : Tendsto (fun j => (populationResourceEnergy populationGaussianLaw (r j)).toReal)
      atTop (𝓝 (populationResourceEnergy populationGaussianLaw R).toReal)) :
    Tendsto (fun j => populationForwardValue (r j) (s j) m σ KN)
      atTop (𝓝 (populationForwardValue R S m σ KN)) := by
  let Q : Lp ℝ 2 populationGaussianLaw × Lp ℝ 2 populationGaussianLaw → ℝ :=
    fun v => KN*max 0 (‖populationSlackCoeff v.1 m σ+v.2‖+
      σ*⟪populationGaussianH,v.1⟫_ℝ)
  have hQ : Continuous Q := by unfold Q populationSlackCoeff; fun_prop
  have h := hF.add (hQ.continuousAt.tendsto.comp (hr.prodMk_nhds hs))
  exact h

/-- Testing the empirical forward row on the sampled population
optimizer yields its actual limiting saddle value. -/
theorem GaussianPopulationSampleApprox.forward_test_limit
    {m σ : ℝ} {p : GaussianPopulationSolution m σ} {z : ℕ → ℝ × ℝ}
    (w : GaussianPopulationSampleApprox p z) (KR KN : ℝ)
    (hKR : ‖p.r‖<KR) (hKN : ‖p.n‖≤KN) (hσ : 0≤σ) :
    Tendsto (fun j => empiricalForwardValue
      (fun i : Fin (j+1) => p.r (z i.val)) (fun i => p.s (z i.val))
      (fun i => (z i.val).1) (fun i => (z i.val).2) m σ KN)
      atTop (𝓝 (populationSignedSlackPayoff p.r p.s p.n m σ)) := by
  let r := fun (j : ℕ) (i : Fin (j+1)) => p.r (z i.val)
  let s := fun (j : ℕ) (i : Fin (j+1)) => p.s (z i.val)
  have hKR0 : 0≤KR := (norm_nonneg _).trans hKR.le
  have hKN0 : 0≤KN := (norm_nonneg _).trans hKN
  have hpos (j : ℕ) (i : Fin (j+1)) : 0<r j i := w.resource_pos i.val
  have hnorm : Tendsto (fun j => empiricalNorm (r j)) atTop (𝓝 ‖p.r‖) := by
    simpa only [GaussianEqualMassPartition.norm_step] using w.resource_limit.norm
  have hB : ∀ᶠ j in atTop, empiricalNorm (r j)≤KR :=
    (hnorm.eventually (eventually_lt_nhds hKR)).mono (fun _ h => h.le)
  have hclose := w.forward_value_close KR KN hKR0 hKN0 hσ r s hpos hB
  have hF : Tendsto (fun j =>
      (populationResourceEnergy populationGaussianLaw ((w.partition j).step (r j))).toReal)
      atTop (𝓝 (populationResourceEnergy populationGaussianLaw p.r).toReal) := by
    have he (j : ℕ) := ((w.partition j).energy_step (r j) (hpos j)).2
    simpa only [he] using (show Tendsto (fun j => empiricalResourceEnergy (r j))
      atTop (𝓝 (populationResourceEnergy populationGaussianLaw p.r).toReal) from w.energy_limit)
  have hpop : Tendsto (fun j => populationForwardValue
      ((w.partition j).step (r j)) ((w.partition j).step (s j)) m σ KN)
      atTop (𝓝 (populationForwardValue p.r p.s m σ KN)) :=
    populationForwardValue_tendsto _ _ p.r p.s m σ KN
      w.resource_limit w.slack_limit hF
  rw [(p.forward_value_min KN hKN0 hKN).2] at hpop
  have hsum := hclose.add hpop
  simpa only [zero_add,sub_add_cancel] using hsum

/-- Every feasible near-minimizing forward row is strongly localized.
This is the deterministic statement needed before transferring its
norms and bounded-Lipschitz empirical statistics by Gordon comparison. -/
theorem GaussianPopulationSampleApprox.forward_localization
    {m σ : ℝ} {p : GaussianPopulationSolution m σ} {z : ℕ → ℝ × ℝ}
    (w : GaussianPopulationSampleApprox p z)
    (KR KN : ℝ) (hσ : 0<σ) (hKN : 0<KN) (hnK : ‖p.n‖≤KN)
    (r s : (j : ℕ) → Fin (j+1) → ℝ)
    (hr : ∀ j i, 0 < r j i) (hs : ∀ j i, 0 ≤ s j i)
    (hB : ∀ j, empiricalNorm (r j)≤KR)
    (hValue : Tendsto (fun j => empiricalForwardValue (r j) (s j)
      (fun i => (z i.val).1) (fun i => (z i.val).2) m σ KN)
      atTop (𝓝 (populationSignedSlackPayoff p.r p.s p.n m σ))) :
    Tendsto (fun j => (w.partition j).step (r j)) atTop (𝓝 p.r) ∧
      Tendsto (fun j => (w.partition j).step (s j)) atTop (𝓝 p.s) := by
  let R := fun j => (w.partition j).step (r j)
  let S := fun j => (w.partition j).step (s j)
  let V := populationSignedSlackPayoff p.r p.s p.n m σ
  have hKR : 0≤KR := (Real.sqrt_nonneg _).trans (hB 0)
  have hc := w.forward_value_close KR KN hKR hKN.le hσ.le r s hr
    (Filter.Eventually.of_forall hB)
  have hP : Tendsto (fun j => populationForwardValue (R j) (S j) m σ KN-V)
      atTop (𝓝 0) := by
    let A := fun j => empiricalForwardValue (r j) (s j)
      (fun i => (z i.val).1) (fun i => (z i.val).2) m σ KN
    let U := fun j => populationForwardValue (R j) (S j) m σ KN
    have hA : Tendsto A atTop (𝓝 V) := hValue
    have hD : Tendsto (fun j => A j-U j) atTop (𝓝 0) := hc
    have hh := hA.sub hD
    have he (j : ℕ) : A j-(A j-U j)=U j := by ring
    have hU : Tendsto U atTop (𝓝 V) := by
      simpa only [he,sub_zero] using hh
    simpa only [sub_self] using hU.sub (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => V) atTop (𝓝 V))
  apply p.forward_localization_sequence hσ KR KN hKN hnK R S
  · intro j
    change ‖(w.partition j).step (r j)‖≤KR
    rw [GaussianEqualMassPartition.norm_step]
    exact hB j
  · intro j
    exact ((w.partition j).energy_step (r j) (hr j)).1
  · intro j
    exact (w.partition j).step_positive (s j) (hs j)
  · exact hP



/-- Uniform variation of the population payoff when its resource
and slack tests move, with no continuity assumption on energy except
the explicitly displayed scalar energy difference. -/
theorem populationSignedSlackPayoff_test_error
    (x u r s n : Lp ℝ 2 populationGaussianLaw) (m σ : ℝ) (hσ : 0≤σ) :
    |populationSignedSlackPayoff x u n m σ-
      populationSignedSlackPayoff r s n m σ|≤
      |(populationResourceEnergy populationGaussianLaw x).toReal-
        (populationResourceEnergy populationGaussianLaw r).toReal|+
      ‖n‖*((2+2*σ)*‖x-r‖+‖u-s‖) := by
  let c := populationSlackCoeff x m σ
  let d := populationSlackCoeff r m σ
  let H := populationGaussianH
  let E := (populationResourceEnergy populationGaussianLaw x).toReal-
    (populationResourceEnergy populationGaussianLaw r).toReal
  have hC : ‖(c+u)-(d+s)‖≤(2+σ)*‖x-r‖+‖u-s‖ := by
    rw [show (c+u)-(d+s)=(c-d)+(u-s) by abel]
    exact (norm_add_le _ _).trans
      (add_le_add (populationSlackCoeff_lipschitz r x m σ hσ) le_rfl)
  have hI : |⟪n,(c+u)-(d+s)⟫_ℝ|≤‖n‖*((2+σ)*‖x-r‖+‖u-s‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hC (norm_nonneg _))
  have hH : |⟪H,x-r⟫_ℝ|≤‖x-r‖ := by
    simpa only [H,populationGaussianH_norm,one_mul] using
      (abs_real_inner_le_norm H (x-r))
  have he : populationSignedSlackPayoff x u n m σ-
      populationSignedSlackPayoff r s n m σ =
      E+⟪n,(c+u)-(d+s)⟫_ℝ+σ*‖n‖*⟪H,x-r⟫_ℝ := by
    unfold populationSignedSlackPayoff E c d H
    simp only [inner_sub_right]
    ring
  rw [he]
  calc
    _ ≤ |E+⟪n,(c+u)-(d+s)⟫_ℝ|+|σ*‖n‖*⟪H,x-r⟫_ℝ| := abs_add_le _ _
    _ ≤ |E|+|⟪n,(c+u)-(d+s)⟫_ℝ|+|σ*‖n‖*⟪H,x-r⟫_ℝ| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ |E|+‖n‖*((2+σ)*‖x-r‖+‖u-s‖)+σ*‖n‖*‖x-r‖ := by
      rw [abs_mul,abs_mul,abs_of_nonneg hσ,abs_of_nonneg (norm_nonneg n)]
      exact add_le_add (add_le_add le_rfl hI)
        (mul_le_mul_of_nonneg_left hH (mul_nonneg hσ (norm_nonneg _)))
    _ = _ := by ring

/-- Any strongly convergent resource/slack test with convergent
energy gives a uniformly accurate reverse payoff against arbitrary
bounded empirical multipliers. -/
theorem GaussianPopulationSampleApprox.reverse_test_close
    {m σ : ℝ} {p : GaussianPopulationSolution m σ} {z : ℕ → ℝ × ℝ}
    (w : GaussianPopulationSampleApprox p z) (hσ : 0≤σ) (KN : ℝ) (hKN : 0≤KN)
    (r s n : (j : ℕ) → Fin (j+1) → ℝ)
    (R S : Lp ℝ 2 populationGaussianLaw)
    (hr : ∀ j i, 0<r j i)
    (hR : Tendsto (fun j => (w.partition j).step (r j)) atTop (𝓝 R))
    (hS : Tendsto (fun j => (w.partition j).step (s j)) atTop (𝓝 S))
    (hF : Tendsto (fun j => empiricalResourceEnergy (r j)) atTop
      (𝓝 (populationResourceEnergy populationGaussianLaw R).toReal))
    (hB : ∀ j, empiricalNorm (n j)≤KN) :
    Tendsto (fun j => empiricalAuxiliaryPayoff (r j) (s j) (n j)
      (fun i => (z i.val).1) (fun i => (z i.val).2) m σ-
      populationSignedSlackPayoff R S ((w.partition j).step (n j)) m σ) atTop (𝓝 0) := by
  let X := fun j => (w.partition j).step (r j)
  let U := fun j => (w.partition j).step (s j)
  let Y := fun j => (w.partition j).step (n j)
  let E := fun j => ‖(w.partition j).step (fun i => (z i.val).1)-populationGaussianG‖+
    ‖(w.partition j).step (fun i => (z i.val).2)-populationGaussianH‖
  let F := (populationResourceEnergy populationGaussianLaw R).toReal
  let KR := ‖R‖+1
  let B := fun j => σ*KR*KN*E j + |empiricalResourceEnergy (r j)-F|+
    KN*((2+2*σ)*‖X j-R‖+‖U j-S‖)
  have hKR : 0≤KR := by unfold KR; positivity
  have hE : Tendsto E atTop (𝓝 0) := w.field_error_tendsto
  have hX : Tendsto X atTop (𝓝 R) := hR
  have hU : Tendsto U atTop (𝓝 S) := hS
  have h1 : Tendsto (fun j => ‖X j-R‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using (hX.sub (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => R) atTop (𝓝 R))).norm
  have h2 : Tendsto (fun j => ‖U j-S‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using (hU.sub (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => S) atTop (𝓝 S))).norm
  have h3 : Tendsto (fun j => |empiricalResourceEnergy (r j)-F|) atTop (𝓝 0) := by
    have hF' : Tendsto (fun j => empiricalResourceEnergy (r j)) atTop (𝓝 F) := hF
    have hh := (hF'.sub (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => F) atTop (𝓝 F))).norm
    simpa only [Real.norm_eq_abs,sub_self,abs_zero] using hh
  have hBlim : Tendsto B atTop (𝓝 0) := by
    have hh := (((tendsto_const_nhds :
      Tendsto (fun _ : ℕ => σ*KR*KN) atTop (𝓝 (σ*KR*KN))).mul hE).add h3).add
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => KN) atTop (𝓝 KN)).mul
        (((tendsto_const_nhds : Tendsto (fun _ : ℕ => 2+2*σ) atTop (𝓝 (2+2*σ))).mul h1).add h2))
    simpa only [B,mul_zero,zero_add,add_zero] using hh
  have hXR : ∀ᶠ j in atTop, empiricalNorm (r j)≤KR := by
    have hh := hX.norm.eventually (eventually_lt_nhds
      (show ‖R‖<KR by unfold KR; linarith))
    filter_upwards [hh] with j hj
    rw [← (w.partition j).norm_step]
    exact hj.le
  have hErr : ∀ᶠ j in atTop, |empiricalAuxiliaryPayoff (r j) (s j) (n j)
      (fun i => (z i.val).1) (fun i => (z i.val).2) m σ-
      populationSignedSlackPayoff R S (Y j) m σ|≤B j := by
    filter_upwards [hXR] with j hj
    let A := empiricalAuxiliaryPayoff (r j) (s j) (n j)
      (fun i => (z i.val).1) (fun i => (z i.val).2) m σ
    let L := populationSignedSlackPayoff (X j) (U j) (Y j) m σ
    let L' := populationSignedSlackPayoff R S (Y j) m σ
    have hA : |A-L|≤σ*KR*KN*E j := by
      have hh := (w.partition j).auxiliary_noise_error (r j) (s j) (n j)
        (fun i => (z i.val).1) (fun i => (z i.val).2) m σ hσ (hr j)
      change |A-L|≤σ*empiricalNorm (r j)*empiricalNorm (n j)*E j at hh
      exact hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hj hσ) (hB j)
          (Real.sqrt_nonneg _) (mul_nonneg hσ hKR))
        (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    have hY : ‖Y j‖≤KN := by
      change ‖(w.partition j).step (n j)‖≤KN
      rw [(w.partition j).norm_step]
      exact hB j
    have hL := populationSignedSlackPayoff_test_error (X j) (U j) R S (Y j) m σ hσ
    have hEF : (populationResourceEnergy populationGaussianLaw (X j)).toReal=
        empiricalResourceEnergy (r j) :=
      ((w.partition j).energy_step (r j) (hr j)).2
    rw [hEF] at hL
    change |A-L'|≤B j
    rw [show A-L'=(A-L)+(L-L') by ring]
    refine (abs_add_le _ _).trans ?_
    have hp : 0≤(2+2*σ)*‖X j-R‖+‖U j-S‖ := by positivity
    have hmul := mul_le_mul_of_nonneg_right hY hp
    unfold B
    change |L-L'|≤|empiricalResourceEnergy (r j)-F|+
      ‖Y j‖*((2+2*σ)*‖X j-R‖+‖U j-S‖) at hL
    linarith only [hA,hL,hmul]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hErr,hBlim.eventually (eventually_lt_nhds hε)] with j hj hj'
  rw [Real.dist_eq,sub_zero]
  exact hj.trans_lt hj'

/-- The reverse localization test may be any fixed real scaling
in the interior interval, on the same sample approximation. -/
theorem GaussianPopulationSampleApprox.reverse_scaled_test_close
    {m σ : ℝ} {p : GaussianPopulationSolution m σ} {z : ℕ → ℝ × ℝ}
    (w : GaussianPopulationSampleApprox p z) (hσ : 0≤σ) (KN t : ℝ)
    (hKN : 0≤KN) (ht : |t|<1/2)
    (n : (j : ℕ) → Fin (j+1) → ℝ) (hn : ∀ j, empiricalNorm (n j)≤KN) :
    Tendsto (fun j => empiricalAuxiliaryPayoff
      (fun i => (1+t)*p.r (z i.val)) (fun i => p.s (z i.val)) (n j)
      (fun i => (z i.val).1) (fun i => (z i.val).2) m σ-
      populationSignedSlackPayoff ((1+t) • p.r) p.s
        ((w.partition j).step (n j)) m σ) atTop (𝓝 0) := by
  let r := fun (j : ℕ) (i : Fin (j+1)) => (1+t)*p.r (z i.val)
  let s := fun (j : ℕ) (i : Fin (j+1)) => p.s (z i.val)
  have ha : 0<1+t := by have hh := (abs_lt.mp ht).1; linarith
  have hpos (j : ℕ) (i : Fin (j+1)) : 0<r j i := mul_pos ha (w.resource_pos i.val)
  have hR : Tendsto (fun j => (w.partition j).step (r j))
      atTop (𝓝 ((1+t) • p.r)) := by
    have he (j : ℕ) : (w.partition j).step (r j)=
        (1+t) • (w.partition j).step (fun i => p.r (z i.val)) :=
      (w.partition j).step_smul _ _
    simpa only [he] using (tendsto_const_nhds.smul w.resource_limit :
      Tendsto (fun j => (1+t) • (w.partition j).step (fun i => p.r (z i.val)))
        atTop (𝓝 ((1+t) • p.r)))
  exact w.reverse_test_close hσ KN hKN r s n ((1+t) • p.r) p.s hpos hR
    w.slack_limit (w.scaled_energy_limit t ht) hn



/-- For every positive tolerance, all feasible forward rows are
eventually bounded below by the population saddle value minus that
tolerance, simultaneously over the entire finite domain. -/
theorem GaussianPopulationSampleApprox.forward_uniform_lower
    {m σ : ℝ} {p : GaussianPopulationSolution m σ} {z : ℕ → ℝ × ℝ}
    (w : GaussianPopulationSampleApprox p z) (hσ : 0≤σ)
    (KR KN : ℝ) (hKR : 0≤KR) (hKN : ‖p.n‖≤KN) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ j : ℕ in atTop, ∀ r s : Fin (j+1) → ℝ,
      (∀ i, 0 < r i) → (∀ i, 0 ≤ s i) → empiricalNorm r≤KR →
      populationSignedSlackPayoff p.r p.s p.n m σ-ε≤
        empiricalForwardValue r s (fun i => (z i.val).1) (fun i => (z i.val).2) m σ KN := by
  have hKN0 : 0≤KN := (norm_nonneg _).trans hKN
  let E := fun j =>
    ‖(w.partition j).step (fun i => (z i.val).1)-populationGaussianG‖+
    ‖(w.partition j).step (fun i => (z i.val).2)-populationGaussianH‖
  have hE : Tendsto E atTop (𝓝 0) := w.field_error_tendsto
  have hU : Tendsto (fun j => σ*KR*KN*E j) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => σ*KR*KN) atTop (𝓝 (σ*KR*KN))).mul hE
  filter_upwards [hU.eventually (eventually_lt_nhds hε)] with j hj
  intro r s hr hs hB
  have hp := (p.forward_value_min KN hKN0 hKN).1
    ((w.partition j).step r) ((w.partition j).step s)
    ((w.partition j).energy_step r hr).1 ((w.partition j).step_positive s hs)
  have he := (w.partition j).forward_value_error r s
    (fun i => (z i.val).1) (fun i => (z i.val).2) m σ KN hσ hKN0 hr
  change |empiricalForwardValue r s (fun i => (z i.val).1)
    (fun i => (z i.val).2) m σ KN-
      populationForwardValue ((w.partition j).step r) ((w.partition j).step s) m σ KN|
      ≤σ*empiricalNorm r*KN*E j at he
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hσ) hKN0)
    (show 0≤E j from add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hbound := (abs_le.mp (he.trans hh)).1
  linarith only [hp,hbound,hj]

/-- The actual sampled slack is eventually strictly within any
strictly larger radius. -/
theorem GaussianPopulationSampleApprox.slack_feasible
    {m σ : ℝ} {p : GaussianPopulationSolution m σ} {z : ℕ → ℝ × ℝ}
    (w : GaussianPopulationSampleApprox p z) (KS : ℝ) (hKS : ‖p.s‖<KS) :
    ∀ᶠ j : ℕ in atTop,
      empiricalNorm (fun i : Fin (j+1) => p.s (z i.val))<KS := by
  have h : Tendsto (fun j => empiricalNorm (fun i : Fin (j+1) => p.s (z i.val)))
      atTop (𝓝 ‖p.s‖) := by
    simpa only [GaussianEqualMassPartition.norm_step] using w.slack_limit.norm
  exact h.eventually (eventually_lt_nhds hKS)

/-- Any near-optimal reverse row must pass every fixed interior
resource scaling test. These tests force the multiplier's scale
as well as its direction to converge. -/
theorem GaussianPopulationSampleApprox.reverse_localization
    {m σ : ℝ} {p : GaussianPopulationSolution m σ} {z : ℕ → ℝ × ℝ}
    (w : GaussianPopulationSampleApprox p z) (hm : 0 < m) (hσ : 0 < σ)
    (KR KS KN : ℝ) (hKR : ‖p.r‖ < KR) (hKS : ‖p.s‖ < KS) (hKN : 0 ≤ KN)
    (n : (j : ℕ) → Fin (j+1) → ℝ) (hn : ∀ j, empiricalNorm (n j) ≤ KN)
    (W : ℕ → ℝ)
    (hW : Tendsto W atTop (𝓝 (-populationSignedSlackPayoff p.r p.s p.n m σ)))
    (hrow : ∀ j (r s : Fin (j+1) → ℝ),
      (∀ i, Real.exp (-((j+1:ℕ):ℝ)^2) ≤ r i) →
      (∀ i, 0 ≤ s i) → empiricalNorm r ≤ KR → empiricalNorm s ≤ KS →
      -empiricalAuxiliaryPayoff r s (n j) (fun i => (z i.val).1)
        (fun i => (z i.val).2) m σ ≤ W j) :
    Tendsto (fun j => (w.partition j).step (n j)) atTop (𝓝 p.n) := by
  let Y := fun j => (w.partition j).step (n j)
  let V := populationSignedSlackPayoff p.r p.s p.n m σ
  have hY (j : ℕ) : ‖Y j‖ ≤ KN := by
    change ‖(w.partition j).step (n j)‖ ≤ KN
    rw [(w.partition j).norm_step]
    exact hn j
  have hTest : ∀ t : ℝ, |t| < 1/2 → ‖(1+t) • p.r‖ < KR →
      ∀ ε > 0, ∀ᶠ j in atTop,
        V-ε ≤ populationSignedSlackPayoff ((1+t) • p.r) p.s (Y j) m σ := by
    intro t ht htR ε hε
    let A := fun j => empiricalAuxiliaryPayoff
      (fun i : Fin (j+1) => (1+t)*p.r (z i.val)) (fun i => p.s (z i.val)) (n j)
      (fun i => (z i.val).1) (fun i => (z i.val).2) m σ
    let L := fun j => populationSignedSlackPayoff ((1+t) • p.r) p.s (Y j) m σ
    have hErr : Tendsto (fun j => A j-L j) atTop (𝓝 0) :=
      w.reverse_scaled_test_close hσ.le KN t hKN ht n hn
    have hW' : Tendsto W atTop (𝓝 (-V)) := hW
    have hL : Tendsto (fun j => -W j-(A j-L j)) atTop (𝓝 V) := by
      simpa only [neg_neg,sub_zero] using hW'.neg.sub hErr
    have hlt : V-ε < V := by linarith
    filter_upwards [w.scaled_resource_feasible KR t ht htR,w.slack_feasible KS hKS,
      hL.eventually (eventually_gt_nhds hlt)] with j hj hs hj'
    have hA : -A j ≤ W j :=
      hrow j _ _ (fun i => (hj.1 i).le) (fun i => w.slack_pos i.val) hj.2.le hs.le
    change V-ε ≤ L j
    linarith only [hA,hj']
  have hBase : Tendsto (fun j => V-populationSignedSlackPayoff p.r p.s (Y j) m σ)
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hT := hTest 0 (by norm_num) (by simpa using hKR) (ε/2) (by positivity)
    filter_upwards [hT] with j hj
    have hh : V-ε/2 ≤ populationSignedSlackPayoff p.r p.s (Y j) m σ := by
      simpa only [add_zero,one_smul] using hj
    have h0 : 0 ≤ V-populationSignedSlackPayoff p.r p.s (Y j) m σ :=
      sub_nonneg.mpr (p.max_signed (Y j))
    rw [Real.dist_eq,sub_zero,abs_of_nonneg h0]
    linarith only [hh,hε]
  exact p.reverse_localization_sequence hm hσ KR KN hKR Y hY hBase hTest


/-- A nonzero one-variable polynomial has only finitely many roots, and
the scalar Gaussian law assigns zero mass to every finite set. -/
theorem standardGaussian_polynomial_ne_zero (p : Polynomial ℝ) (hp : p ≠ 0) :
    ∀ᵐ x ∂gaussianReal 0 1, p.eval x ≠ 0 := by
  classical
  letI : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (by norm_num : (1 : NNReal) ≠ 0)
  have h := p.roots.toFinset.finite_toSet.countable.ae_notMem (gaussianReal 0 1)
  filter_upwards [h] with x hx
  intro hx0
  apply hx
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hx0)

/-- A nonzero multivariate polynomial cannot vanish with positive
probability under independent Gaussian coordinates. The induction uses
a nonzero coefficient in the last polynomial representation and Fubini. -/
theorem standardGaussianPi_mvPolynomial_ne_zero (d : ℕ)
    (p : MvPolynomial (Fin d) ℝ) (hp : p ≠ 0) :
    ∀ᵐ z ∂standardGaussianPi d, MvPolynomial.eval z p ≠ 0 := by
  induction d with
  | zero =>
    filter_upwards [] with z
    have hi : Function.Injective (MvPolynomial.aeval z : MvPolynomial (Fin 0) ℝ →ₐ[ℝ] ℝ) :=
      MvPolynomial.aeval_injective_iff_of_isEmpty.mpr (by
        simpa using (Function.injective_id : Function.Injective (id : ℝ → ℝ)))
    intro hz
    apply hp
    apply hi
    change MvPolynomial.eval z p = MvPolynomial.eval z 0
    simpa using hz
  | succ d ih =>
    classical
    let q := MvPolynomial.finSuccEquiv ℝ d p
    have hq : q ≠ 0 := by
      intro h
      apply hp
      apply (MvPolynomial.finSuccEquiv ℝ d).injective
      simpa [q] using h
    obtain ⟨k, hk⟩ := (Polynomial.support_nonempty.mpr hq).exists_mem
    have hc : q.coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk
    let γ : Measure ℝ := gaussianReal 0 1
    let ν : Measure (Fin d → ℝ) := standardGaussianPi d
    letI : IsProbabilityMeasure ν := by
      dsimp [ν, standardGaussianPi]
      infer_instance
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) (0 : Fin (d+1))
    have hm : MeasurePreserving e (standardGaussianPi (d+1)) (γ.prod ν) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (d+1) => γ) (0 : Fin (d+1))
    have he (t : ℝ) (y : Fin d → ℝ) : e.symm (t,y) = (Fin.cons t y : Fin (d+1) → ℝ) := by
      change (0 : Fin (d+1)).insertNth t y = (Fin.cons t y : Fin (d+1) → ℝ)
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [Fin.insertNth_apply_same]
      · simpa using (Fin.insertNth_apply_succAbove (0 : Fin (d+1)) t y j)
    have hs : ∀ᵐ y ∂ν, ∀ᵐ t ∂γ, MvPolynomial.eval (e.symm (t,y)) p ≠ 0 := by
      filter_upwards [ih (q.coeff k) hc] with y hy
      have hmap : q.map (MvPolynomial.eval y) ≠ 0 := by
        intro h
        have hh := congrArg (fun r : Polynomial ℝ => r.coeff k) h
        rw [MvPolynomial.coeff_eval_eq_eval_coeff] at hh
        exact hy (by simpa using hh)
      filter_upwards [standardGaussian_polynomial_ne_zero _ hmap] with t ht
      rw [he, MvPolynomial.eval_eq_eval_mv_eval']
      exact ht
    have hmeas : MeasurableSet {a : ℝ × (Fin d → ℝ) |
        MvPolynomial.eval (e.symm a) p ≠ 0} :=
      ((MvPolynomial.continuous_eval p).measurable.comp e.symm.measurable)
        (measurableSet_singleton (0 : ℝ)).compl
    have hprod : ∀ᵐ a ∂γ.prod ν, MvPolynomial.eval (e.symm a) p ≠ 0 :=
      (Measure.ae_prod_iff_ae_ae hmeas).mpr ((Measure.ae_ae_comm hmeas).mpr hs)
    have hmap : ∀ᵐ a ∂Measure.map e (standardGaussianPi (d+1)),
        MvPolynomial.eval (e.symm a) p ≠ 0 := by
      rw [hm.map_eq]
      exact hprod
    filter_upwards [ae_of_ae_map e.measurable.aemeasurable hmap] with z hz
    simpa only [e.symm_apply_apply] using hz

/-- The polynomial zero-set result is invariant under relabeling a finite
collection of Gaussian coordinates. -/
theorem gaussianProduct_mvPolynomial_ne_zero {K : Type*} [Fintype K]
    (p : MvPolynomial K ℝ) (hp : p ≠ 0) :
    ∀ᵐ z ∂gaussianProduct K, MvPolynomial.eval z p ≠ 0 := by
  classical
  let d := Fintype.card K
  let e : K ≃ Fin d := Fintype.equivFin K
  let q := MvPolynomial.renameEquiv ℝ e p
  have hq : q ≠ 0 := by
    intro h
    apply hp
    apply (MvPolynomial.renameEquiv ℝ e).injective
    simpa only [q, map_zero] using h
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) e
  have hm : MeasurePreserving E (gaussianProduct K) (standardGaussianPi d) :=
    measurePreserving_piCongrLeft (fun _ : Fin d => gaussianReal 0 1) e
  have h : ∀ᵐ z ∂Measure.map E (gaussianProduct K), MvPolynomial.eval z q ≠ 0 := by
    rw [hm.map_eq]
    exact standardGaussianPi_mvPolynomial_ne_zero d q hq
  filter_upwards [ae_of_ae_map E.measurable.aemeasurable h] with z hz
  change MvPolynomial.eval (E z) (MvPolynomial.rename e p) ≠ 0 at hz
  rw [MvPolynomial.eval_rename] at hz
  have he : E z ∘ e = z := by
    funext i
    change E z (e i) = z i
    simp only [E, MeasurableEquiv.piCongrLeft_apply_apply, e.symm_apply_apply]
  rwa [he] at hz

/-- Every square matrix with independent nondegenerate Gaussian
perturbations is nonsingular almost surely, even with an arbitrary
deterministic mean matrix. -/
theorem affine_gaussian_matrix_det_ne_zero (M : ℕ)
    (A : Matrix (Fin M) (Fin M) ℝ) (a : ℝ) (ha : a ≠ 0) :
    ∀ᵐ z ∂gaussianProduct (Fin M × Fin M),
      Matrix.det (fun i j => A i j + a*z (i,j) : Matrix (Fin M) (Fin M) ℝ) ≠ 0 := by
  classical
  let B : Matrix (Fin M) (Fin M) (MvPolynomial (Fin M × Fin M) ℝ) :=
    fun i j => MvPolynomial.C (A i j) + MvPolynomial.C a * MvPolynomial.X (i,j)
  let p := B.det
  have he (z : (Fin M × Fin M) → ℝ) :
      MvPolynomial.eval z p =
        Matrix.det (fun i j => A i j + a*z (i,j) : Matrix (Fin M) (Fin M) ℝ) := by
    change (MvPolynomial.eval z) B.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    change (MvPolynomial.eval z) (B i j) = _
    simp [B]
  let I : Matrix (Fin M) (Fin M) ℝ := 1
  let z₀ : (Fin M × Fin M) → ℝ := fun ij =>
    (I ij.1 ij.2 - A ij.1 ij.2)/a
  have hz : (fun i j => A i j + a*z₀ (i,j) : Matrix (Fin M) (Fin M) ℝ) = I := by
    ext i j
    change A i j + a*((I i j - A i j)/a) = I i j
    field_simp [ha]
    <;> ring
  have hp : p ≠ 0 := by
    intro h
    have hh := he z₀
    rw [h, hz, map_zero] at hh
    have hI : I.det = 1 := Matrix.det_one
    exact zero_ne_one (hh.trans hI)
  filter_upwards [gaussianProduct_mvPolynomial_ne_zero p hp] with z hz
  rwa [he] at hz


/-- The normalized Euclidean radius is equivalent to a sum-of-squares
constraint, with the correct dimension factor. -/
theorem empiricalNorm_le_iff {M : ℕ} (hM : 0 < M) (x : Fin M → ℝ)
    (K : ℝ) (hK : 0 ≤ K) :
    empiricalNorm x ≤ K ↔ coordinateNormSq x ≤ (M:ℝ)*K^2 := by
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  have h0 : 0 ≤ coordinateNormSq x := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  have he : empiricalNorm x = Real.sqrt (coordinateNormSq x/(M:ℝ)) := by
    simp only [empiricalNorm,empiricalInner,coordinateNormSq,pow_two]
  rw [he]
  constructor
  · intro hx
    have hsq := Real.sq_sqrt (div_nonneg h0 hMr.le)
    have hn := mul_nonneg (sub_nonneg.mpr hx)
      (add_nonneg hK (Real.sqrt_nonneg (coordinateNormSq x/(M:ℝ))))
    have hle : coordinateNormSq x/(M:ℝ) ≤ K^2 := by nlinarith only [hsq,hn]
    exact (div_le_iff₀ hMr).mp hle |>.trans_eq (mul_comm _ _)
  · intro hx
    have hle : coordinateNormSq x/(M:ℝ) ≤ K^2 :=
      (div_le_iff₀ hMr).mpr (by simpa only [mul_comm] using hx)
    simpa only [Real.sqrt_sq hK] using Real.sqrt_le_sqrt hle

theorem empiricalNorm_lt_iff {M : ℕ} (hM : 0 < M) (x : Fin M → ℝ)
    (K : ℝ) (hK : 0 < K) :
    empiricalNorm x < K ↔ coordinateNormSq x < (M:ℝ)*K^2 := by
  have hMr : (0:ℝ)<M := by exact_mod_cast hM
  have h0 : 0 ≤ coordinateNormSq x := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  have he : empiricalNorm x = Real.sqrt (coordinateNormSq x/(M:ℝ)) := by
    simp only [empiricalNorm,empiricalInner,coordinateNormSq,pow_two]
  rw [he]
  have hs := Real.sq_sqrt (div_nonneg h0 hMr.le)
  have hp : 0 < K+Real.sqrt (coordinateNormSq x/(M:ℝ)) :=
    add_pos_of_pos_of_nonneg hK (Real.sqrt_nonneg _)
  constructor
  · intro hx
    have hh := mul_pos (sub_pos.mpr hx) hp
    have hle : coordinateNormSq x/(M:ℝ) < K^2 := by nlinarith only [hs,hh]
    simpa only [mul_comm] using (div_lt_iff₀ hMr).mp hle
  · intro hx
    have hh : coordinateNormSq x/(M:ℝ) < K^2 :=
      (div_lt_iff₀ hMr).mpr (by simpa only [mul_comm] using hx)
    by_contra! h
    have h' := mul_nonneg (sub_nonneg.mpr h) hp.le
    nlinarith only [hh,hs,h']

theorem empiricalNorm_continuous (M : ℕ) :
    Continuous (empiricalNorm : (Fin M → ℝ) → ℝ) := by
  unfold empiricalNorm empiricalInner
  fun_prop

def empiricalBall (M : ℕ) (K : ℝ) : Set (Fin M → ℝ) :=
  {x | empiricalNorm x ≤ K}

theorem empiricalBall_closed (M : ℕ) (K : ℝ) :
    IsClosed (empiricalBall M K) :=
  isClosed_le (empiricalNorm_continuous M) continuous_const

theorem empiricalBall_compact (M : ℕ) (hM : 0<M) (K : ℝ) (hK : 0≤K) :
    IsCompact (empiricalBall M K) := by
  classical
  let B : ℝ := (M:ℝ)*K^2+1
  have hB : 0≤B := by unfold B; positivity
  have hsub : empiricalBall M K ⊆ Set.Icc (fun _ => -B) (fun _ => B) := by
    intro x hx
    have hsq := (empiricalNorm_le_iff hM x K hK).mp hx
    have hpt (i : Fin M) : |x i|≤B := by
      have hi : (x i)^2 ≤ coordinateNormSq x := by
        exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      have hh := sq_nonneg (|x i|-1/2)
      have he : |x i|^2=(x i)^2 := sq_abs _
      unfold B
      nlinarith only [hi,hsq,hh,he]
    exact ⟨fun i => (abs_le.mp (hpt i)).1,fun i => (abs_le.mp (hpt i)).2⟩
  exact isCompact_Icc.of_isClosed_subset (empiricalBall_closed M K) hsub

theorem empiricalBall_convex (M : ℕ) (hM : 0<M) (K : ℝ) (hK : 0≤K) :
    Convex ℝ (empiricalBall M K) := by
  intro x hx y hy a b ha hb hab
  change empiricalNorm x≤K at hx
  change empiricalNorm y≤K at hy
  change empiricalNorm (a • x+b • y)≤K
  apply (empiricalNorm_le_iff hM _ K hK).mpr
  have hx' := (empiricalNorm_le_iff hM x K hK).mp hx
  have hy' := (empiricalNorm_le_iff hM y K hK).mp hy
  have hpt (i : Fin M) : (a*x i+b*y i)^2≤a*(x i)^2+b*(y i)^2 := by
    have hh := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x i-y i))
    nlinarith only [hh, congrArg (fun t : ℝ => t*(a*(x i)^2+b*(y i)^2)) hab]
  have hh : coordinateNormSq (a • x+b • y) ≤
      a*coordinateNormSq x+b*coordinateNormSq y := by
    unfold coordinateNormSq
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => hpt i)
  calc
    _ ≤ a*coordinateNormSq x+b*coordinateNormSq y := hh
    _ ≤ a*((M:ℝ)*K^2)+b*((M:ℝ)*K^2) :=
      add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
    _ = _ := by rw [← add_mul,hab,one_mul]

def empiricalResourceSet (M : ℕ) (KR : ℝ) : Set (Fin M → ℝ) :=
  empiricalBall M KR ∩ {r | ∀ i, Real.exp (-(M:ℝ)^2) ≤ r i}

def empiricalSlackSet (M : ℕ) (KS : ℝ) : Set (Fin M → ℝ) :=
  empiricalBall M KS ∩ {s | ∀ i, 0 ≤ s i}

theorem empiricalResourceSet_closed (M : ℕ) (KR : ℝ) :
    IsClosed (empiricalResourceSet M KR) := by
  apply (empiricalBall_closed M KR).inter
  rw [show {r : Fin M → ℝ | ∀ i, Real.exp (-(M:ℝ)^2) ≤ r i} =
    ⋂ i : Fin M, {r : Fin M → ℝ | Real.exp (-(M:ℝ)^2) ≤ r i} by ext r; simp]
  exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))

theorem empiricalSlackSet_closed (M : ℕ) (KS : ℝ) :
    IsClosed (empiricalSlackSet M KS) := by
  apply (empiricalBall_closed M KS).inter
  rw [show {s : Fin M → ℝ | ∀ i, 0 ≤ s i} =
    ⋂ i : Fin M, {s : Fin M → ℝ | 0 ≤ s i} by ext s; simp]
  exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))

theorem empiricalResourceSet_compact (M : ℕ) (hM : 0<M) (KR : ℝ) (hKR : 0≤KR) :
    IsCompact (empiricalResourceSet M KR) :=
  (empiricalBall_compact M hM KR hKR).of_isClosed_subset
    (empiricalResourceSet_closed M KR) Set.inter_subset_left

theorem empiricalSlackSet_compact (M : ℕ) (hM : 0<M) (KS : ℝ) (hKS : 0≤KS) :
    IsCompact (empiricalSlackSet M KS) :=
  (empiricalBall_compact M hM KS hKS).of_isClosed_subset
    (empiricalSlackSet_closed M KS) Set.inter_subset_left

theorem empiricalResourceSet_convex (M : ℕ) (hM : 0<M) (KR : ℝ) (hKR : 0≤KR) :
    Convex ℝ (empiricalResourceSet M KR) := by
  apply (empiricalBall_convex M hM KR hKR).inter
  intro x hx y hy a b ha hb hab
  intro i
  change Real.exp (-(M:ℝ)^2) ≤ a*x i+b*y i
  calc
    _ = (a+b)*Real.exp (-(M:ℝ)^2) := by rw [hab,one_mul]
    _ = a*Real.exp (-(M:ℝ)^2)+b*Real.exp (-(M:ℝ)^2) := add_mul _ _ _
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
      (mul_le_mul_of_nonneg_left (hy i) hb)

theorem empiricalSlackSet_convex (M : ℕ) (hM : 0<M) (KS : ℝ) (hKS : 0≤KS) :
    Convex ℝ (empiricalSlackSet M KS) := by
  apply (empiricalBall_convex M hM KS hKS).inter
  intro x hx y hy a b ha hb hab
  intro i
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

theorem empiricalBall_nonempty (M : ℕ) (K : ℝ) (hK : 0≤K) :
    (empiricalBall M K).Nonempty := by
  refine ⟨0,?_⟩
  simpa [empiricalBall,empiricalNorm,empiricalInner] using hK

theorem empiricalSlackSet_nonempty (M : ℕ) (KS : ℝ) (hKS : 0≤KS) :
    (empiricalSlackSet M KS).Nonempty := by
  refine ⟨0,?_⟩
  simp [empiricalSlackSet,empiricalBall,empiricalNorm,empiricalInner,hKS]

theorem empiricalResourceSet_nonempty (M : ℕ) (hM : 0<M) (KR : ℝ) (hKR : 1≤KR) :
    (empiricalResourceSet M KR).Nonempty := by
  refine ⟨fun _ => 1,?_⟩
  have hMr : (M:ℝ)≠0 := by exact_mod_cast hM.ne'
  constructor
  · change empiricalNorm (fun _ : Fin M => 1) ≤ KR
    simpa [empiricalNorm,empiricalInner,hMr] using hKR
  · intro i
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

def empiricalPrimalSet (M : ℕ) (KR KS : ℝ) : Set ((Fin M → ℝ) × (Fin M → ℝ)) :=
  empiricalResourceSet M KR ×ˢ empiricalSlackSet M KS

theorem empiricalPrimalSet_compact (M : ℕ) (hM : 0<M) (KR KS : ℝ)
    (hKR : 0≤KR) (hKS : 0≤KS) : IsCompact (empiricalPrimalSet M KR KS) :=
  (empiricalResourceSet_compact M hM KR hKR).prod (empiricalSlackSet_compact M hM KS hKS)

theorem empiricalPrimalSet_convex (M : ℕ) (hM : 0<M) (KR KS : ℝ)
    (hKR : 0≤KR) (hKS : 0≤KS) : Convex ℝ (empiricalPrimalSet M KR KS) :=
  (empiricalResourceSet_convex M hM KR hKR).prod (empiricalSlackSet_convex M hM KS hKS)

theorem empiricalPrimalSet_nonempty (M : ℕ) (hM : 0<M) (KR KS : ℝ)
    (hKR : 1≤KR) (hKS : 0≤KS) : (empiricalPrimalSet M KR KS).Nonempty :=
  (empiricalResourceSet_nonempty M hM KR hKR).prod (empiricalSlackSet_nonempty M KS hKS)



/-- Continuous extension of the resource cost on the finite feasible
domain. The floor is strictly positive even at M=0. -/
noncomputable def flooredResourceEnergy {M : ℕ} (r : Fin M → ℝ) : ℝ :=
  empiricalResourceEnergy (fun i => max (Real.exp (-(M:ℝ)^2)) (r i))

@[fun_prop] theorem flooredResourceEnergy_continuous (M : ℕ) :
    Continuous (flooredResourceEnergy : (Fin M → ℝ) → ℝ) := by
  unfold flooredResourceEnergy empiricalResourceEnergy
  apply Continuous.div_const
  apply continuous_finset_sum
  intro i _
  unfold resourceCost
  have hc : Continuous (fun r : Fin M → ℝ => max (Real.exp (-(M:ℝ)^2)) (r i)) :=
    continuous_const.max (continuous_apply i)
  exact hc.sub (hc.log (fun r => (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)).ne'))

theorem flooredResourceEnergy_eq {M : ℕ} (KR : ℝ) (r : Fin M → ℝ)
    (hr : r ∈ empiricalResourceSet M KR) :
    flooredResourceEnergy r = empiricalResourceEnergy r := by
  unfold flooredResourceEnergy
  congr 1
  funext i
  exact max_eq_right (hr.2 i)

/-- Continuous normalized primary Lagrangian, equal to the original
on the compact domains, with no positivity imposed on its multiplier. -/
noncomputable def finitePrimaryPayoff {M : ℕ} (C : Fin M → Fin M → ℝ)
    (r s n : Fin M → ℝ) (m : ℝ) : ℝ :=
  flooredResourceEnergy r+(∑ i,n i*((∑ j,C i j*r j)+s i-m))/(M:ℝ)

theorem finitePrimaryPayoff_continuous (M : ℕ) (m : ℝ) :
    Continuous (fun x : (Fin M → Fin M → ℝ) ×
      (((Fin M → ℝ) × (Fin M → ℝ)) × (Fin M → ℝ)) =>
        finitePrimaryPayoff x.1 x.2.1.1 x.2.1.2 x.2.2 m) := by
  unfold finitePrimaryPayoff
  fun_prop

theorem finitePrimaryPayoff_eq {M : ℕ} (KR : ℝ)
    (C : Fin M → Fin M → ℝ) (r s n : Fin M → ℝ) (m : ℝ)
    (hr : r ∈ empiricalResourceSet M KR) :
    finitePrimaryPayoff C r s n m = slackLagrangian C m r s n/(M:ℝ) := by
  rw [finitePrimaryPayoff,flooredResourceEnergy_eq KR r hr]
  unfold empiricalResourceEnergy slackLagrangian resourceObjective
  ring

theorem resourceCost_convex_positive (x y a b : ℝ)
    (hx : 0<x) (hy : 0<y) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    resourceCost (a*x+b*y) ≤ a*resourceCost x+b*resourceCost y := by
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2
    (show x ∈ Set.Ioi (0:ℝ) from hx) (show y ∈ Set.Ioi (0:ℝ) from hy) ha hb hab
  simp only [smul_eq_mul] at hlog
  unfold resourceCost
  linarith only [hlog]

theorem finitePrimaryPayoff_convex (M : ℕ) (hM : 0<M) (KR KS : ℝ)
    (hKR : 0≤KR) (hKS : 0≤KS) (C : Fin M → Fin M → ℝ)
    (n : Fin M → ℝ) (m : ℝ) :
    ConvexOn ℝ (empiricalPrimalSet M KR KS)
      (fun x => finitePrimaryPayoff C x.1 x.2 n m) := by
  have hv := empiricalPrimalSet_convex M hM KR KS hKR hKS
  refine ⟨hv,?_⟩
  intro x hx y hy a b ha hb hab
  have hab' := hv hx hy ha hb hab
  have hMr : (0:ℝ)<M := by exact_mod_cast hM
  change finitePrimaryPayoff C (a • x+b • y).1 (a • x+b • y).2 n m ≤
    a*finitePrimaryPayoff C x.1 x.2 n m+b*finitePrimaryPayoff C y.1 y.2 n m
  rw [finitePrimaryPayoff_eq KR _ _ _ _ _ hab'.1,
    finitePrimaryPayoff_eq KR _ _ _ _ _ hx.1,finitePrimaryPayoff_eq KR _ _ _ _ _ hy.1]
  change slackLagrangian C m (a • x.1+b • y.1) (a • x.2+b • y.2) n/(M:ℝ) ≤
    a*(slackLagrangian C m x.1 x.2 n/(M:ℝ))+b*(slackLagrangian C m y.1 y.2 n/(M:ℝ))
  have hp (i : Fin M) : 0<x.1 i := (Real.exp_pos _).trans_le (hx.1.2 i)
  have hq (i : Fin M) : 0<y.1 i := (Real.exp_pos _).trans_le (hy.1.2 i)
  have hres : resourceObjective (a • x.1+b • y.1)≤
      a*resourceObjective x.1+b*resourceObjective y.1 := by
    unfold resourceObjective
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => resourceCost_convex_positive _ _ a b (hp i) (hq i) ha hb hab)
  have hlin : (∑ i,n i*((∑ j,C i j*(a*x.1 j+b*y.1 j))+(a*x.2 i+b*y.2 i)-m)) =
      a*(∑ i,n i*((∑ j,C i j*x.1 j)+x.2 i-m))+
      b*(∑ i,n i*((∑ j,C i j*y.1 j)+y.2 i-m)) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have he : (∑ j,C i j*(a*x.1 j+b*y.1 j)) =
        a*(∑ j,C i j*x.1 j)+b*(∑ j,C i j*y.1 j) := by
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he]
    have hh := congrArg (fun t : ℝ => t*n i*m) hab
    nlinarith only [hh]
  unfold slackLagrangian
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [hlin]
  have hle := add_le_add hres (le_rfl :
    a*(∑ i,n i*((∑ j,C i j*x.1 j)+x.2 i-m))+
    b*(∑ i,n i*((∑ j,C i j*y.1 j)+y.2 i-m)) ≤ _)
  calc
    _ ≤ (a*resourceObjective x.1+b*resourceObjective y.1+
      (a*(∑ i,n i*((∑ j,C i j*x.1 j)+x.2 i-m))+
      b*(∑ i,n i*((∑ j,C i j*y.1 j)+y.2 i-m))))/(M:ℝ) :=
        div_le_div_of_nonneg_right hle hMr.le
    _ = _ := by ring

theorem finitePrimaryPayoff_concave (M : ℕ) (hM : 0<M) (KN : ℝ)
    (hKN : 0≤KN) (C : Fin M → Fin M → ℝ) (r s : Fin M → ℝ) (m : ℝ) :
    ConcaveOn ℝ (empiricalBall M KN)
      (fun n => finitePrimaryPayoff C r s n m) := by
  refine ⟨empiricalBall_convex M hM KN hKN,?_⟩
  intro x hx y hy a b ha hb hab
  have he : (∑ i,(a*x i+b*y i)*((∑ j,C i j*r j)+s i-m)) =
      a*(∑ i,x i*((∑ j,C i j*r j)+s i-m))+
      b*(∑ i,y i*((∑ j,C i j*r j)+s i-m)) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold finitePrimaryPayoff
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [he]
  calc
    _ = (a+b)*flooredResourceEnergy r+
      (a*(∑ i,x i*((∑ j,C i j*r j)+s i-m))+
       b*(∑ i,y i*((∑ j,C i j*r j)+s i-m)))/(M:ℝ) := by ring
    _ = _ := by rw [hab,one_mul]
    _ ≤ _ := le_rfl

/-- The primary finite compact saddle exists for every real preference
matrix. Sion is applied to the original convex-concave objective, not
to the generally nonconvex auxiliary Gaussian objective. -/
theorem finitePrimary_saddle_exists (M : ℕ) (hM : 0<M)
    (KR KS KN : ℝ) (hKR : 1≤KR) (hKS : 0≤KS) (hKN : 0≤KN)
    (C : Fin M → Fin M → ℝ) (m : ℝ) :
    ∃ x ∈ empiricalPrimalSet M KR KS, ∃ n ∈ empiricalBall M KN,
      (∀ y ∈ empiricalBall M KN,
        finitePrimaryPayoff C x.1 x.2 y m ≤ finitePrimaryPayoff C x.1 x.2 n m) ∧
      (∀ y ∈ empiricalPrimalSet M KR KS,
        finitePrimaryPayoff C x.1 x.2 n m ≤ finitePrimaryPayoff C y.1 y.2 n m) := by
  let X := empiricalPrimalSet M KR KS
  let Y := empiricalBall M KN
  let F := fun x : (Fin M → ℝ) × (Fin M → ℝ) => fun n : Fin M → ℝ =>
    finitePrimaryPayoff C x.1 x.2 n m
  let f := fun x n => (F x n : EReal)
  have hKR0 : 0≤KR := (by norm_num : (0:ℝ)≤1).trans hKR
  have hX := empiricalPrimalSet_convex M hM KR KS hKR0 hKS
  have hY := empiricalBall_convex M hM KN hKN
  have hc : Continuous (fun xy : ((Fin M → ℝ) × (Fin M → ℝ)) × (Fin M → ℝ) => F xy.1 xy.2) :=
    (finitePrimaryPayoff_continuous M m).comp (continuous_const.prodMk continuous_id)
  have hl : ∀ n ∈ Y, LowerSemicontinuousOn (fun x => f x n) X := by
    intro n hn
    have hh : Continuous (fun x => f x n) :=
      continuous_coe_real_ereal.comp (hc.comp (continuous_id.prodMk (continuous_const (y:=n))))
    exact hh.lowerSemicontinuous.lowerSemicontinuousOn X
  have hu : ∀ x ∈ X, UpperSemicontinuousOn (fun n => f x n) Y := by
    intro x hx
    have hh : Continuous (fun n => f x n) :=
      continuous_coe_real_ereal.comp (hc.comp ((continuous_const (y:=x)).prodMk continuous_id))
    exact hh.upperSemicontinuous.upperSemicontinuousOn Y
  have hv : ∀ n ∈ Y, QuasiconvexOn ℝ X (fun x => f x n) := by
    intro n hn
    have hh := (finitePrimaryPayoff_convex M hM KR KS hKR0 hKS C n m).quasiconvexOn
    refine quasiconvexOn_iff_le_max.mpr ⟨hX,?_⟩
    intro x hx y hy a b ha hb hab
    have h := (quasiconvexOn_iff_le_max.mp hh).2 hx hy ha hb hab
    change ((F (a • x+b • y) n:ℝ):EReal) ≤ max (F x n:EReal) (F y n:EReal)
    rcases le_total (F x n) (F y n) with hxy|hyx
    · rw [max_eq_right hxy] at h
      exact (EReal.coe_le_coe_iff.mpr h).trans (le_max_right _ _)
    · rw [max_eq_left hyx] at h
      exact (EReal.coe_le_coe_iff.mpr h).trans (le_max_left _ _)
  have hw : ∀ x ∈ X, QuasiconcaveOn ℝ Y (fun n => f x n) := by
    intro x hx
    have hh := (finitePrimaryPayoff_concave M hM KN hKN C x.1 x.2 m).quasiconcaveOn
    refine quasiconcaveOn_iff_min_le.mpr ⟨hY,?_⟩
    intro y hy z hz a b ha hb hab
    have h := (quasiconcaveOn_iff_min_le.mp hh).2 hy hz ha hb hab
    change min (F x y:EReal) (F x z:EReal) ≤ ((F x (a • y+b • z):ℝ):EReal)
    rcases le_total (F x y) (F x z) with hyz|hzy
    · rw [min_eq_left hyz] at h
      exact (min_le_left _ _).trans (EReal.coe_le_coe_iff.mpr h)
    · rw [min_eq_right hzy] at h
      exact (min_le_right _ _).trans (EReal.coe_le_coe_iff.mpr h)
  obtain ⟨x,hx,n,hn,hs⟩ := Sion.exists_saddlePointOn'
    (f := f) (empiricalPrimalSet_nonempty M hM KR KS hKR hKS) hX
    (empiricalPrimalSet_compact M hM KR KS hKR0 hKS) hl hv hY
    (empiricalBall_nonempty M KN hKN) (empiricalBall_compact M hM KN hKN) hu hw
  refine ⟨x,hx,n,hn,?_,?_⟩
  · intro y hy
    exact EReal.coe_le_coe_iff.mp (hs x hx y hy)
  · intro y hy
    exact EReal.coe_le_coe_iff.mp (hs y hy n hn)



/-- Strong population localization yields a deterministic positive
forward gap outside any fixed neighborhood, uniform over all finite
embeddings. This avoids choosing a random limiting gap. -/
theorem GaussianPopulationSolution.forward_deterministic_gap
    {m σ : ℝ} (p : GaussianPopulationSolution m σ) (hσ : 0 < σ)
    (KR KN : ℝ) (hKN : 0 < KN) (hnK : ‖p.n‖ ≤ KN)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ d > 0, ∀ x s : Lp ℝ 2 populationGaussianLaw,
      ‖x‖ ≤ KR → populationResourceEnergy populationGaussianLaw x ≠ ⊤ →
      s ∈ populationPositiveCone populationGaussianLaw →
      (ε ≤ ‖x-p.r‖ ∨ ε ≤ ‖s-p.s‖) →
      populationSignedSlackPayoff p.r p.s p.n m σ+d ≤ populationForwardValue x s m σ KN := by
  classical
  by_contra! h
  let V := populationSignedSlackPayoff p.r p.s p.n m σ
  let d := fun j : ℕ => 1/((j:ℝ)+1)
  have hd (j : ℕ) : 0 < d j := by unfold d; positivity
  choose x s hB hF hS hbad hval using fun j => h (d j) (hd j)
  have hD : Tendsto d atTop (𝓝 0) := by
    unfold d
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hU : Tendsto (fun j => populationForwardValue (x j) (s j) m σ KN-V)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hD
    · intro j
      exact sub_nonneg.mpr ((p.forward_value_min KN hKN.le hnK).1 (x j) (s j) (hF j) (hS j))
    · intro j
      have hh := hval j
      change populationForwardValue (x j) (s j) m σ KN < V+d j at hh
      linarith only [hh]
  obtain ⟨hx,hs⟩ := p.forward_localization_sequence hσ KR KN hKN hnK x s hB hF hS hU
  have h1 := (Metric.tendsto_nhds.mp hx) ε hε
  have h2 := (Metric.tendsto_nhds.mp hs) ε hε
  obtain ⟨j,hj,hj'⟩ := (h1.and h2).exists
  rw [dist_eq_norm] at hj hj'
  exact (hbad j).elim (fun h => (not_lt_of_ge h) hj) (fun h => (not_lt_of_ge h) hj')

/-- Transfer the deterministic gap to empirical forward rows; only
the two Gaussian field errors are used for this uniform transfer. -/
theorem GaussianPopulationSampleApprox.forward_gap
    {m σ : ℝ} {p : GaussianPopulationSolution m σ} {z : ℕ → ℝ × ℝ}
    (w : GaussianPopulationSampleApprox p z) (hσ : 0 < σ)
    (KR KN : ℝ) (hKR : 0 ≤ KR) (hKN : 0 < KN) (hnK : ‖p.n‖ ≤ KN)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ d > 0, ∀ᶠ j : ℕ in atTop, ∀ r s : Fin (j+1) → ℝ,
      (∀ i, 0 < r i) → (∀ i, 0 ≤ s i) → empiricalNorm r ≤ KR →
      (ε ≤ ‖(w.partition j).step r-p.r‖ ∨ ε ≤ ‖(w.partition j).step s-p.s‖) →
      populationSignedSlackPayoff p.r p.s p.n m σ+d ≤
        empiricalForwardValue r s (fun i => (z i.val).1) (fun i => (z i.val).2) m σ KN := by
  obtain ⟨d,hd,hgap⟩ := p.forward_deterministic_gap hσ KR KN hKN hnK ε hε
  refine ⟨d/2,by positivity,?_⟩
  let E := fun j =>
    ‖(w.partition j).step (fun i => (z i.val).1)-populationGaussianG‖+
    ‖(w.partition j).step (fun i => (z i.val).2)-populationGaussianH‖
  have hE : Tendsto E atTop (𝓝 0) := w.field_error_tendsto
  have hU : Tendsto (fun j => σ*KR*KN*E j) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => σ*KR*KN) atTop (𝓝 (σ*KR*KN))).mul hE
  filter_upwards [hU.eventually (eventually_lt_nhds (show 0<d/2 by positivity))] with j hj
  intro r s hr hs hB hb
  have hp := hgap ((w.partition j).step r) ((w.partition j).step s)
    (by rw [(w.partition j).norm_step]; exact hB)
    ((w.partition j).energy_step r hr).1 ((w.partition j).step_positive s hs) hb
  have he := (w.partition j).forward_value_error r s
    (fun i => (z i.val).1) (fun i => (z i.val).2) m σ KN hσ.le hKN.le hr
  change |empiricalForwardValue r s (fun i => (z i.val).1)
    (fun i => (z i.val).2) m σ KN-
      populationForwardValue ((w.partition j).step r) ((w.partition j).step s) m σ KN|
      ≤σ*empiricalNorm r*KN*E j at he
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hσ.le) hKN.le)
    (show 0≤E j from add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hbound := (abs_le.mp (he.trans hh)).1
  linarith only [hp,hbound,hj]

/-- Uniformity of a fixed reverse scaled test, deduced from the
already established convergence against every bounded sequence.
The witness sequence is zero whenever no counterexample exists. -/
theorem GaussianPopulationSampleApprox.reverse_scaled_test_uniform
    {m σ : ℝ} {p : GaussianPopulationSolution m σ} {z : ℕ → ℝ × ℝ}
    (w : GaussianPopulationSampleApprox p z) (hσ : 0 ≤ σ)
    (KN t : ℝ) (hKN : 0 ≤ KN) (ht : |t| < 1/2) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ n : Fin (j+1) → ℝ, empiricalNorm n ≤ KN →
      |empiricalAuxiliaryPayoff (fun i => (1+t)*p.r (z i.val))
        (fun i => p.s (z i.val)) n (fun i => (z i.val).1)
        (fun i => (z i.val).2) m σ-
      populationSignedSlackPayoff ((1+t) • p.r) p.s ((w.partition j).step n) m σ| < ε := by
  classical
  let D := fun (j : ℕ) (n : Fin (j+1) → ℝ) =>
    empiricalAuxiliaryPayoff (fun i => (1+t)*p.r (z i.val))
      (fun i => p.s (z i.val)) n (fun i => (z i.val).1)
      (fun i => (z i.val).2) m σ-
    populationSignedSlackPayoff ((1+t) • p.r) p.s ((w.partition j).step n) m σ
  have hchoose (j : ℕ) : ∃ n : Fin (j+1) → ℝ, empiricalNorm n ≤ KN ∧
      ((∃ v : Fin (j+1) → ℝ, empiricalNorm v ≤ KN ∧ ε ≤ |D j v|) → ε ≤ |D j n|) := by
    by_cases h : ∃ v : Fin (j+1) → ℝ, empiricalNorm v ≤ KN ∧ ε ≤ |D j v|
    · obtain ⟨v,hv,hv'⟩ := h
      exact ⟨v,hv,fun _ => hv'⟩
    · refine ⟨0,?_,fun hh => (h hh).elim⟩
      simpa [empiricalNorm,empiricalInner] using hKN
  choose n hn hbad using hchoose
  have hlim : Tendsto (fun j => D j (n j)) atTop (𝓝 0) :=
    w.reverse_scaled_test_close hσ KN t hKN ht n hn
  have hnear := (Metric.tendsto_nhds.mp hlim) ε hε
  filter_upwards [hnear] with j hj
  intro v hv
  change |D j v| < ε
  by_contra! h
  have hh := hbad j ⟨v,hv,h⟩
  rw [Real.dist_eq,sub_zero] at hj
  exact (not_lt_of_ge hh) hj

/-- Every feasible reverse row has an eventual lower bound by the
negative population saddle value, uniformly over the entire ball. -/
theorem GaussianPopulationSampleApprox.reverse_uniform_lower
    {m σ : ℝ} {p : GaussianPopulationSolution m σ} {z : ℕ → ℝ × ℝ}
    (w : GaussianPopulationSampleApprox p z) (hσ : 0 ≤ σ)
    (KN : ℝ) (hKN : 0 ≤ KN) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ n : Fin (j+1) → ℝ, empiricalNorm n ≤ KN →
      -populationSignedSlackPayoff p.r p.s p.n m σ-ε ≤
      -empiricalAuxiliaryPayoff (fun i => p.r (z i.val))
        (fun i => p.s (z i.val)) n (fun i => (z i.val).1)
        (fun i => (z i.val).2) m σ := by
  have h := w.reverse_scaled_test_uniform hσ KN 0 hKN (by norm_num) ε hε
  filter_upwards [h] with j hj
  intro n hn
  have hh := hj n hn
  simp only [zero_add,add_zero,one_mul,one_smul] at hh
  have hmax := p.max_signed ((w.partition j).step n)
  linarith only [(abs_lt.mp hh).2,hmax]



/-- The exact finite auxiliary law obtained from the common infinite
sequence of Gaussian pairs. The two coordinate arrays are independent
and have the same product law used by Gordon's comparison. -/
noncomputable def gaussianPairPrefix (M : ℕ) (z : ℕ → ℝ × ℝ) :
    (Fin M ⊕ Fin M) → ℝ :=
  Sum.elim (fun i : Fin M => (z i.val).1) (fun i : Fin M => (z i.val).2)

theorem gaussianPairPrefix_law (M : ℕ) :
    MeasurePreserving (gaussianPairPrefix M) gaussianSampleLaw
      (gaussianProduct (Fin M ⊕ Fin M)) := by
  let γ := gaussianReal 0 1
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin M)
  let E := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin M ⊕ Fin M => ℝ)
  have h1 : MeasurePreserving (fun z : ℕ → ℝ × ℝ => fun i : Fin M => z i.val)
      gaussianSampleLaw (Measure.pi (fun _ : Fin M => populationGaussianLaw)) := by
    refine ⟨?_,gaussianSample_prefix_law M⟩
    exact measurable_pi_lambda (fun i : Fin M => (gaussianSample_eval_law i.val).measurable)
  have h2 : MeasurePreserving e (Measure.pi (fun _ : Fin M => populationGaussianLaw))
      ((gaussianProduct (Fin M)).prod (gaussianProduct (Fin M))) :=
    measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin M)
      (fun _ => γ) (fun _ => γ)
  have h3 : MeasurePreserving E.symm
      ((gaussianProduct (Fin M)).prod (gaussianProduct (Fin M)))
      (gaussianProduct (Fin M ⊕ Fin M)) :=
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin M ⊕ Fin M => γ)).symm
  have h := h3.comp (h2.comp h1)
  convert h using 1
  funext z i
  cases i <;> rfl

/-- Deterministic identity-specialist mean matrix and the exact
independent Gaussian perturbation of the original task. -/
noncomputable def finiteMeanPreference (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  fun i j => (if i=j then 1 else 0)+1/(M:ℝ)

noncomputable def finitePreference {M : ℕ} (σ : ℝ)
    (Z : Fin M × Fin M → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  fun i j => finiteMeanPreference M i j+σ/Real.sqrt M*Z (i,j)

theorem finitePreference_full_rank {M : ℕ} (hM : 0 < M) (σ : ℝ) (hσ : 0 < σ) :
    ∀ᵐ Z ∂gaussianProduct (Fin M × Fin M), (finitePreference σ Z).det ≠ 0 := by
  have hMr : (0:ℝ)<M := by exact_mod_cast hM
  exact affine_gaussian_matrix_det_ne_zero M (finiteMeanPreference M)
    (σ/Real.sqrt M) (div_ne_zero hσ.ne' (Real.sqrt_pos.2 hMr).ne')

theorem finitePrimaryPayoff_affine {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    (a : ℝ) (Z : Fin M × Fin M → ℝ) (r s n : Fin M → ℝ) (m : ℝ) :
    finitePrimaryPayoff (fun i j => A i j+a*Z (i,j)) r s n m =
      (a/(M:ℝ))*(∑ i,∑ j,n i*Z (i,j)*r j)+finitePrimaryPayoff A r s n m := by
  have he (i : Fin M) :
      (∑ j,(A i j+a*Z (i,j))*r j) = (∑ j,A i j*r j)+a*(∑ j,Z (i,j)*r j) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hh : (∑ i,n i*((∑ j,(A i j+a*Z (i,j))*r j)+s i-m)) =
      a*(∑ i,∑ j,n i*Z (i,j)*r j)+(∑ i,n i*((∑ j,A i j*r j)+s i-m)) := by
    calc
      _ = ∑ i, (a*(∑ j,n i*Z (i,j)*r j)+n i*((∑ j,A i j*r j)+s i-m)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [he i]
        have hi : (∑ j,n i*Z (i,j)*r j)=n i*(∑ j,Z (i,j)*r j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        rw [hi]
        ring
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum]
  unfold finitePrimaryPayoff
  rw [hh]
  ring




/-- Two fixed, feasible rescalings suffice to separate every distant point
of the population multiplier ray. This is independent of the sampled fields. -/
theorem GaussianPopulationSolution.reverse_two_ray_tests {m σ : ℝ}
    (p : GaussianPopulationSolution m σ) (hm : 0 < m)
    (KR : ℝ) (hKR : ‖p.r‖ < KR) (ε : ℝ) (hε : 0 < ε) :
    ∃ tl tr : ℝ, |tl| < 1/2 ∧ |tr| < 1/2 ∧
      ‖(1+tl) • p.r‖ < KR ∧ ‖(1+tr) • p.r‖ < KR ∧
      ∀ k : ℝ, 0 ≤ k → ε ≤ ‖k • p.n-p.n‖ →
        populationSignedSlackPayoff ((1+tl) • p.r) p.s (k • p.n) m σ <
          populationSignedSlackPayoff p.r p.s p.n m σ ∨
        populationSignedSlackPayoff ((1+tr) • p.r) p.s (k • p.n) m σ <
          populationSignedSlackPayoff p.r p.s p.n m σ := by
  let u := ⟪populationGaussianOne,p.r⟫_ℝ
  let V := populationSignedSlackPayoff p.r p.s p.n m σ
  let c := min (1/2 : ℝ) (ε/(2*‖p.n‖))
  have hp : 0 < ‖p.n‖ := norm_pos_iff.mpr p.consumer_nonzero
  have hu : 0 < 1-u := sub_pos.mpr (p.resource_mean_lt_one hm)
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hc' : c ≤ 1/2 := min_le_left _ _
  have hcE : c*‖p.n‖ < ε := by
    have h := mul_le_mul_of_nonneg_right
      (min_le_right (1/2 : ℝ) (ε/(2*‖p.n‖))) hp.le
    have he : ε/(2*‖p.n‖)*‖p.n‖=ε/2 := by
      field_simp [hp.ne']
    rw [he] at h
    change c*‖p.n‖ ≤ ε/2 at h
    linarith
  have hl0 : 0 ≤ 1-c := by linarith
  have hr0 : 0 ≤ 1+c := by linarith
  obtain ⟨tl,htl,htlR,_,hL⟩ := p.reverse_ray_strict_test hm KR (1-c) hKR hl0 (by linarith)
  obtain ⟨tr,htr,htrR,_,hR⟩ := p.reverse_ray_strict_test hm KR (1+c) hKR hr0 (by linarith)
  rw [p.reverse_ray_test_formula (1-c) tl hl0 htl] at hL
  rw [p.reverse_ray_test_formula (1+c) tr hr0 htr] at hR
  change V+tl*(u+(1-c)*(1-u))-Real.log (1+tl) < V at hL
  change V+tr*(u+(1+c)*(1-u))-Real.log (1+tr) < V at hR
  have htlp : 0 < 1+tl := by have h := (abs_lt.mp htl).1; linarith
  have htrp : 0 < 1+tr := by have h := (abs_lt.mp htr).1; linarith
  have hlogL := Real.log_le_sub_one_of_pos htlp
  have hlogR := Real.log_le_sub_one_of_pos htrp
  have htl_sign : 0 < tl := by
    have h : 0 < tl*(c*(1-u)) := by nlinarith only [hL,hlogL]
    by_contra! hn
    have hh := mul_nonpos_of_nonpos_of_nonneg hn (mul_nonneg hc.le hu.le)
    linarith only [h,hh]
  have htr_sign : tr < 0 := by
    have h : tr*(c*(1-u)) < 0 := by nlinarith only [hR,hlogR]
    by_contra! hn
    have hh := mul_nonneg hn (mul_nonneg hc.le hu.le)
    linarith only [h,hh]
  refine ⟨tl,tr,htl,htr,htlR,htrR,?_⟩
  intro k hk hfar
  have he : ‖k • p.n-p.n‖ = |k-1| * ‖p.n‖ := by
    rw [show k • p.n-p.n=(k-1) • p.n by rw [sub_smul,one_smul],
      norm_smul,Real.norm_eq_abs]
  have hside : k ≤ 1-c ∨ 1+c ≤ k := by
    by_contra! h
    have hsmall : |k-1|<c := abs_lt.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
    have hh := mul_lt_mul_of_pos_right hsmall hp
    rw [he] at hfar
    linarith only [hh,hcE,hfar]
  rcases hside with hkL|hkR
  · left
    rw [p.reverse_ray_test_formula k tl hk htl]
    change V+tl*(u+k*(1-u))-Real.log (1+tl)<V
    have hmono := mul_nonneg (mul_nonneg htl_sign.le hu.le) (sub_nonneg.mpr hkL)
    nlinarith only [hmono,hL]
  · right
    rw [p.reverse_ray_test_formula k tr hk htr]
    change V+tr*(u+k*(1-u))-Real.log (1+tr)<V
    have hmono := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg htr_sign.le hu.le) (sub_nonneg.mpr hkR)
    nlinarith only [hmono,hR]

/-- The base test and two deterministic scaled tests give a positive uniform
gap on the bounded multiplier domain outside a fixed norm neighborhood.
No sample-dependent threshold is introduced. -/
theorem GaussianPopulationSolution.reverse_deterministic_three_test_gap
    {m σ : ℝ} (p : GaussianPopulationSolution m σ) (hm : 0 < m) (hσ : 0 < σ)
    (KR KN : ℝ) (hKR : ‖p.r‖ < KR) (ε : ℝ) (hε : 0 < ε) :
    ∃ tl tr : ℝ, |tl| < 1/2 ∧ |tr| < 1/2 ∧
      ‖(1+tl) • p.r‖ < KR ∧ ‖(1+tr) • p.r‖ < KR ∧
      ∃ d > 0, ∀ y : Lp ℝ 2 populationGaussianLaw,
        ‖y‖ ≤ KN → ε ≤ ‖y-p.n‖ →
        (populationSignedSlackPayoff p.r p.s y m σ <
          populationSignedSlackPayoff p.r p.s p.n m σ-d) ∨
        (populationSignedSlackPayoff ((1+tl) • p.r) p.s y m σ <
          populationSignedSlackPayoff p.r p.s p.n m σ-d) ∨
        (populationSignedSlackPayoff ((1+tr) • p.r) p.s y m σ <
          populationSignedSlackPayoff p.r p.s p.n m σ-d) := by
  obtain ⟨tl,tr,htl,htr,htlR,htrR,hRay⟩ := p.reverse_two_ray_tests hm KR hKR ε hε
  refine ⟨tl,tr,htl,htr,htlR,htrR,?_⟩
  by_contra! h
  let V := populationSignedSlackPayoff p.r p.s p.n m σ
  let d := fun j : ℕ => 1/((j:ℝ)+1)
  have hd (j : ℕ) : 0 < d j := by unfold d; positivity
  choose y hy hfar hB hL hR using fun j => h (d j) (hd j)
  have hD : Tendsto d atTop (𝓝 0) := by
    unfold d
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hBase : Tendsto (fun j => V-populationSignedSlackPayoff p.r p.s (y j) m σ)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hD
    · intro j
      exact sub_nonneg.mpr (p.max_signed (y j))
    · intro j
      have hh := hB j
      change V-d j ≤ populationSignedSlackPayoff p.r p.s (y j) m σ at hh
      linarith only [hh]
  let k : ℕ → ℝ := fun j => ‖y j‖/‖p.n‖
  let e : ℕ → Lp ℝ 2 populationGaussianLaw := fun j => y j-k j • p.n
  let b := -σ*⟪populationGaussianH,p.r⟫_ℝ
  have hp : 0 < ‖p.n‖ := norm_pos_iff.mpr p.consumer_nonzero
  have hb : 0 < b := mul_pos_of_neg_of_neg (neg_neg_of_pos hσ) p.H_neg
  have hUpper : Tendsto (fun j => Real.sqrt
      (2*KN*(V-populationSignedSlackPayoff p.r p.s (y j) m σ)/b)) atTop (𝓝 0) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp
      (((tendsto_const_nhds.mul hBase).div_const b) :
        Tendsto (fun j => (2*KN)*(V-populationSignedSlackPayoff p.r p.s (y j) m σ)/b)
          atTop (𝓝 ((2*KN)*0/b)))
    simpa only [mul_zero,zero_div,Real.sqrt_zero,Function.comp_def] using hh
  have hNorm : Tendsto (fun j => ‖e j‖) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hUpper (fun _ => norm_nonneg _)
    intro j
    have hh := p.reverse_ray_distance_bound hσ (y j) KN (hy j)
    change ‖e j‖^2 ≤ 2*KN*(V-populationSignedSlackPayoff p.r p.s (y j) m σ)/b at hh
    change ‖e j‖ ≤ Real.sqrt (2*KN*(V-populationSignedSlackPayoff p.r p.s (y j) m σ)/b)
    rw [← Real.sqrt_sq (norm_nonneg (e j))]
    exact Real.sqrt_le_sqrt hh
  have hErr : Tendsto e atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [hNorm.eventually (eventually_lt_nhds hδ)] with j hj
    simpa [dist_eq_norm] using hj
  have hk : ∀ j, k j ∈ Set.Icc 0 (KN/‖p.n‖) := by
    intro j
    exact ⟨div_nonneg (norm_nonneg _) hp.le,div_le_div_of_nonneg_right (hy j) hp.le⟩
  obtain ⟨a,ha,χ,hχ,hlim⟩ := isCompact_Icc.tendsto_subseq hk
  have hScale : Tendsto (fun j => k (χ j) • p.n) atTop (𝓝 (a • p.n)) :=
    hlim.smul tendsto_const_nhds
  have hNear : Tendsto (fun j => y (χ j)) atTop (𝓝 (a • p.n)) := by
    have hh := (hErr.comp hχ.tendsto_atTop).add hScale
    simpa [Function.comp_def,e,sub_add_cancel] using hh
  have hfar' : ε ≤ ‖a • p.n-p.n‖ := by
    have hh := (hNear.sub (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => p.n) atTop (𝓝 p.n))).norm
    exact ge_of_tendsto hh (Eventually.of_forall (fun j => hfar (χ j)))
  have hTest (t : ℝ)
      (htest : ∀ j, V-d j ≤ populationSignedSlackPayoff ((1+t) • p.r) p.s (y j) m σ) :
      V ≤ populationSignedSlackPayoff ((1+t) • p.r) p.s (a • p.n) m σ := by
    have hPay : Tendsto (fun j => populationSignedSlackPayoff ((1+t) • p.r) p.s
        (y (χ j)) m σ) atTop (𝓝 (populationSignedSlackPayoff ((1+t) • p.r) p.s (a • p.n) m σ)) :=
      (populationSignedSlackPayoff_continuous_multiplier ((1+t) • p.r) p.s m σ).continuousAt.tendsto.comp hNear
    have hD' : Tendsto (fun j => d (χ j)) atTop (𝓝 0) := hD.comp hχ.tendsto_atTop
    have hLim := (hPay.add hD').sub (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => V) atTop (𝓝 V))
    have hle := ge_of_tendsto hLim (Eventually.of_forall (fun j => by
      have hh := htest (χ j)
      change 0 ≤ populationSignedSlackPayoff ((1+t) • p.r) p.s (y (χ j)) m σ+d (χ j)-V
      linarith only [hh]))
    linarith only [hle]
  exact (hRay a ha.1 hfar').elim
    (fun h => (not_lt_of_ge (hTest tl hL)) h)
    (fun h => (not_lt_of_ge (hTest tr hR)) h)

/-- Transfer the deterministic three-test gap to feasible empirical reverse
rows. The positive gap is fixed before the sample approximation is chosen. -/
theorem GaussianPopulationSolution.reverse_empirical_gap
    {m σ : ℝ} (p : GaussianPopulationSolution m σ) (hm : 0 < m) (hσ : 0 < σ)
    (KR KS KN : ℝ) (hKR : ‖p.r‖ < KR) (hKS : ‖p.s‖ < KS) (hKN : 0 ≤ KN)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ d > 0, ∀ {z : ℕ → ℝ × ℝ} (w : GaussianPopulationSampleApprox p z),
      ∀ᶠ j : ℕ in atTop, ∀ n : Fin (j+1) → ℝ, empiricalNorm n ≤ KN →
        ε ≤ ‖(w.partition j).step n-p.n‖ →
        ∃ r s : Fin (j+1) → ℝ, r ∈ empiricalResourceSet (j+1) KR ∧
          s ∈ empiricalSlackSet (j+1) KS ∧
          -populationSignedSlackPayoff p.r p.s p.n m σ+d ≤
            -empiricalAuxiliaryPayoff r s n (fun i => (z i.val).1)
              (fun i => (z i.val).2) m σ := by
  obtain ⟨tl,tr,htl,htr,htlR,htrR,d,hd,hgap⟩ :=
    p.reverse_deterministic_three_test_gap hm hσ KR KN hKR ε hε
  refine ⟨d/2,by positivity,?_⟩
  intro z w
  let V := populationSignedSlackPayoff p.r p.s p.n m σ
  have hTest (t : ℝ) (ht : |t| < 1/2) (htR : ‖(1+t) • p.r‖ < KR) :
      ∀ᶠ j : ℕ in atTop, ∀ n : Fin (j+1) → ℝ, empiricalNorm n ≤ KN →
        populationSignedSlackPayoff ((1+t) • p.r) p.s ((w.partition j).step n) m σ < V-d →
        ∃ r s : Fin (j+1) → ℝ, r ∈ empiricalResourceSet (j+1) KR ∧
          s ∈ empiricalSlackSet (j+1) KS ∧
          -V+d/2 ≤ -empiricalAuxiliaryPayoff r s n
            (fun i => (z i.val).1) (fun i => (z i.val).2) m σ := by
    filter_upwards [w.scaled_resource_feasible KR t ht htR,w.slack_feasible KS hKS,
      w.reverse_scaled_test_uniform hσ.le KN t hKN ht (d/2) (by positivity)] with j hj hs he
    intro n hn hpop
    refine ⟨(fun i => (1+t)*p.r (z i.val)),(fun i => p.s (z i.val)),
      ⟨hj.2.le,fun i => (hj.1 i).le⟩,⟨hs.le,fun i => w.slack_pos i.val⟩,?_⟩
    have hh := (abs_lt.mp (he n hn)).2
    linarith only [hh,hpop]
  filter_upwards [hTest 0 (by norm_num) (by simpa using hKR),
    hTest tl htl htlR,hTest tr htr htrR] with j h0 h1 h2
  intro n hn hfar
  have hN : ‖(w.partition j).step n‖ ≤ KN := by rw [(w.partition j).norm_step]; exact hn
  rcases hgap ((w.partition j).step n) hN hfar with h|h|h
  · apply h0 n hn
    simpa only [add_zero,one_smul,V] using h
  · exact h1 n hn h
  · exact h2 n hn h

/-- An interior normalized primary saddle satisfies the untruncated official
equilibrium equations. The norm normalizations are accounted for exactly. -/
theorem finitePrimary_interior_equilibrium {M : ℕ} (hM : 0 < M)
    (C : Fin M → Fin M → ℝ) (KR KS KN : ℝ)
    (hKR : 0 < KR) (hKS : 0 < KS) (hKN : 0 < KN)
    (r s n : Fin M → ℝ)
    (hr : ∀ i, Real.exp (-(M:ℝ)^2) < r i) (hs : ∀ i, 0 ≤ s i)
    (hrB : empiricalNorm r < KR) (hsB : empiricalNorm s < KS)
    (hnB : empiricalNorm n < KN)
    (hmax : ∀ y ∈ empiricalBall M KN,
      finitePrimaryPayoff C r s y (1/10) ≤ finitePrimaryPayoff C r s n (1/10))
    (hmin : ∀ y ∈ empiricalPrimalSet M KR KS,
      finitePrimaryPayoff C r s n (1/10) ≤ finitePrimaryPayoff C y.1 y.2 n (1/10)) :
    Equilibrium C n r ∧ s = invasionSlack C (1/10) r := by
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  have hrset : r ∈ empiricalResourceSet M KR := ⟨hrB.le,fun i => (hr i).le⟩
  apply interior_compact_slack_saddle_equilibrium C (Real.exp (-(M:ℝ)^2))
    ((M:ℝ)*KR^2) ((M:ℝ)*KS^2) ((M:ℝ)*KN^2) (Real.exp_pos _) r s n hr hs
    ((empiricalNorm_lt_iff hM r KR hKR).mp hrB)
    ((empiricalNorm_lt_iff hM s KS hKS).mp hsB)
    ((empiricalNorm_lt_iff hM n KN hKN).mp hnB)
  · intro y hy
    have hy' : y ∈ empiricalBall M KN := (empiricalNorm_le_iff hM y KN hKN.le).mpr hy
    have h := hmax y hy'
    rw [finitePrimaryPayoff_eq KR C r s y _ hrset,
      finitePrimaryPayoff_eq KR C r s n _ hrset] at h
    exact (div_le_div_iff_of_pos_right hMr).mp h
  · intro r' s' hr' hs' hrB' hsB'
    have hR : r' ∈ empiricalResourceSet M KR :=
      ⟨(empiricalNorm_le_iff hM r' KR hKR.le).mpr hrB',hr'⟩
    have hS : s' ∈ empiricalSlackSet M KS :=
      ⟨(empiricalNorm_le_iff hM s' KS hKS.le).mpr hsB',hs'⟩
    have h := hmin (r',s') (show (r',s') ∈ empiricalPrimalSet M KR KS from ⟨hR,hS⟩)
    change finitePrimaryPayoff C r s n (1/10) ≤ finitePrimaryPayoff C r' s' n (1/10) at h
    rw [finitePrimaryPayoff_eq KR C r s n _ hrset,
      finitePrimaryPayoff_eq KR C r' s' n _ hR] at h
    exact (div_le_div_iff_of_pos_right hMr).mp h


/-- A compact min-max lower-tail event is exactly the existence of a
row whose entries lie below the threshold. These formulations will also
allow the empty restricted domain to be handled separately. -/
theorem compactMinmaxValue_lt_iff_row {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    [Nonempty X] [Nonempty Y] (P : X → Y → ℝ)
    (hP : Continuous (fun xy : X × Y => P xy.1 xy.2)) (c : ℝ) :
    compactMinmaxValue P < c ↔ ∃ x, ∀ y, P x y < c := by
  obtain ⟨r,V,_,hrow,hmax,hmin,hatt⟩ := compactMinmax_attainment P hP
  rw [compactMinmaxValue_eq_of_attainment P r V hrow hmax hmin hatt]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := hatt
    exact ⟨x,fun y => (hrow x y).trans_lt (by linarith only [hx,h])⟩
  · rintro ⟨x,hx⟩
    obtain ⟨y,hy⟩ := hmax x
    exact (hmin x).trans_lt (by linarith only [hy,hx y])

/-- Non-strict version of the compact row-event characterization. -/
theorem compactMinmaxValue_le_iff_row {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    [Nonempty X] [Nonempty Y] (P : X → Y → ℝ)
    (hP : Continuous (fun xy : X × Y => P xy.1 xy.2)) (c : ℝ) :
    compactMinmaxValue P ≤ c ↔ ∃ x, ∀ y, P x y ≤ c := by
  obtain ⟨r,V,_,hrow,hmax,hmin,hatt⟩ := compactMinmax_attainment P hP
  rw [compactMinmaxValue_eq_of_attainment P r V hrow hmax hmin hatt]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := hatt
    exact ⟨x,fun y => (hrow x y).trans (by linarith only [hx,h])⟩
  · rintro ⟨x,hx⟩
    obtain ⟨y,hy⟩ := hmax x
    exact (hmin x).trans (by linarith only [hy,hx y])

/-- At a genuine saddle the two opposite compact min-max values are
exact negatives, with no auxiliary convexity hypothesis. -/
theorem compactMinmaxValue_eq_saddle {X Y : Type*}
    (P : X → Y → ℝ) (x : X) (y : Y)
    (hmax : ∀ v, P x v ≤ P x y)
    (hmin : ∀ u, P x y ≤ P u y)
    (hrow : ∀ u, ∃ v, ∀ w, P u w ≤ P u v) :
    compactMinmaxValue P = P x y := by
  classical
  choose v hv using hrow
  let r : X → ℝ := fun u => P u (v u)
  apply compactMinmaxValue_eq_of_attainment P r (P x y)
  · exact hv
  · intro u
    exact ⟨v u,rfl⟩
  · intro u
    exact (hmin u).trans (hv u y)
  · exact ⟨x,le_antisymm (hmax (v x)) (hv x y)⟩

/-- Quantitative stability under uniformly bounded changes of the payoff. -/
theorem compactMinmaxValue_abs_le {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    [Nonempty X] [Nonempty Y] (P Q : X → Y → ℝ)
    (hP : Continuous (fun xy : X × Y => P xy.1 xy.2))
    (hQ : Continuous (fun xy : X × Y => Q xy.1 xy.2))
    (e : ℝ) (he : ∀ x y, |P x y-Q x y| ≤ e) :
    |compactMinmaxValue P-compactMinmaxValue Q| ≤ e := by
  obtain ⟨r,V,_,hr,hm,hl,ha⟩ := compactMinmax_attainment P hP
  obtain ⟨s,W,_,hs,hm',hl',ha'⟩ := compactMinmax_attainment Q hQ
  rw [compactMinmaxValue_eq_of_attainment P r V hr hm hl ha,
    compactMinmaxValue_eq_of_attainment Q s W hs hm' hl' ha']
  obtain ⟨x,hx⟩ := ha
  obtain ⟨x',hx'⟩ := ha'
  obtain ⟨y,hy⟩ := hm' x
  obtain ⟨y',hy'⟩ := hm x'
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp (he x y)).1,hr x y,hl' x,hx,hy],
    by linarith only [(abs_le.mp (he x' y')).2,hs x' y',hl x',hx',hy']⟩

/-- Affine random payoffs have continuous compact min-max values.
The compactness is in the two optimization variables, not the random
array. In particular all finite-dimensional lower-tail events are Borel. -/
theorem affineCompactMinmax_continuous {X Y K : Type*}
    [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    [Nonempty X] [Nonempty Y] [Fintype K]
    (A : X → Y → K → ℝ) (S : X → Y → ℝ)
    (hA : ∀ i, Continuous (fun xy : X × Y => A xy.1 xy.2 i))
    (hS : Continuous (fun xy : X × Y => S xy.1 xy.2)) :
    Continuous (fun z : K → ℝ => compactMinmaxValue
      (fun x y => (∑ i, A x y i*z i)+S x y)) := by
  classical
  let P (z : K → ℝ) (x : X) (y : Y) := (∑ i,A x y i*z i)+S x y
  have hp (z : K → ℝ) : Continuous (fun xy : X × Y => P z xy.1 xy.2) := by
    unfold P
    exact (continuous_finset_sum _ (fun i _ => (hA i).mul continuous_const)).add hS
  have hbound (i : K) : ∃ B : ℝ, ∀ x y, |A x y i| ≤ B := by
    obtain ⟨u,_,hu⟩ := (isCompact_univ : IsCompact (Set.univ : Set (X × Y))).exists_isMaxOn
      Set.univ_nonempty ((hA i).abs.continuousOn)
    exact ⟨|A u.1 u.2 i|,fun x y => isMaxOn_iff.mp hu (x,y) (Set.mem_univ _)⟩
  choose B hB using hbound
  apply continuous_iff_continuousAt.mpr
  intro z
  let E (w : K → ℝ) : ℝ := ∑ i,B i * |w i-z i|
  have hE : Continuous E := by unfold E; fun_prop
  have hEz : E z = 0 := by simp [E]
  have hD (w : K → ℝ) (x : X) (y : Y) : |P w x y-P z x y| ≤ E w := by
    have hEq : P w x y-P z x y = ∑ i,A x y i*(w i-z i) := by
      unfold P
      simp only [mul_sub,Finset.sum_sub_distrib]
      ring
    rw [hEq]
    calc
      _ ≤ ∑ i,|A x y i*(w i-z i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ E w := by
        unfold E
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hB i x y) (abs_nonneg _)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : Tendsto E (𝓝 z) (𝓝 0) := by
    rw [← hEz]
    exact hE.continuousAt
  filter_upwards [ht.eventually (eventually_lt_nhds hε)] with w hw
  rw [Real.dist_eq]
  exact (compactMinmaxValue_abs_le (P w) (P z) (hp w) (hp z) (E w) (hD w)).trans_lt hw

/-- A sequence of measurable events which eventually fails almost surely
has probabilities converging to zero. -/
theorem measure_tendsto_zero_of_ae_eventually_not
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (S : ℕ → Set Ω) (hS : ∀ j, MeasurableSet (S j))
    (h : ∀ᵐ z ∂μ, ∀ᶠ j : ℕ in atTop, z ∉ S j) :
    Tendsto (fun j => μ (S j)) atTop (𝓝 0) := by
  classical
  let f : ℕ → Ω → ℝ := fun j => (S j).indicator (fun _ => 1)
  have hm (j : ℕ) : AEStronglyMeasurable (f j) μ :=
    (measurable_const.indicator (hS j)).aestronglyMeasurable
  have hlim : ∀ᵐ z ∂μ, Tendsto (fun j => f j z) atTop (𝓝 0) := by
    filter_upwards [h] with z hz
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hz] with j hj
    simpa [f,hj] using hε
  have ht : TendstoInMeasure μ f atTop (fun _ => (0 : ℝ)) :=
    tendstoInMeasure_of_tendsto_ae hm hlim
  have htail := (tendstoInMeasure_iff_dist.mp ht) 1 (by norm_num)
  have he (j : ℕ) : {z | (1 : ℝ) ≤ dist (f j z) 0}=S j := by
    ext z
    by_cases hz : z ∈ S j <;> simp [f,hz,Real.dist_eq]
  simpa only [he] using htail

/-- Pullback through the exact finite Gaussian prefix law, followed
by almost sure eventual exclusion, proves a finite-array probability
limit without requiring a common primary matrix probability space. -/
theorem gaussianPrefix_event_tendsto_zero
    (S : (j : ℕ) → Set ((Fin (j+1) ⊕ Fin (j+1)) → ℝ))
    (hS : ∀ j, MeasurableSet (S j))
    (h : ∀ᵐ z ∂gaussianSampleLaw, ∀ᶠ j : ℕ in atTop,
      gaussianPairPrefix (j+1) z ∉ S j) :
    Tendsto (fun j => gaussianProduct (Fin (j+1) ⊕ Fin (j+1)) (S j))
      atTop (𝓝 0) := by
  let T : ℕ → Set (ℕ → ℝ × ℝ) := fun j => gaussianPairPrefix (j+1) ⁻¹' S j
  have hT (j : ℕ) : MeasurableSet (T j) :=
    (gaussianPairPrefix_law (j+1)).measurable (hS j)
  have he (j : ℕ) : gaussianSampleLaw (T j)=
      gaussianProduct (Fin (j+1) ⊕ Fin (j+1)) (S j) := by
    have hm := gaussianPairPrefix_law (j+1)
    rw [← hm.map_eq,Measure.map_apply hm.measurable (hS j)]
  have h' : ∀ᵐ z ∂gaussianSampleLaw, ∀ᶠ j : ℕ in atTop, z ∉ T j := h
  letI : IsProbabilityMeasure gaussianSampleLaw := by unfold gaussianSampleLaw; infer_instance
  simpa only [he] using measure_tendsto_zero_of_ae_eventually_not gaussianSampleLaw T hT h'

/-- A saddle with bounded value cannot touch the artificial positive
resource floor for sufficiently large system size. -/
theorem finitePrimary_floor_inactive_of_value {M : ℕ} (hM : 0 < M)
    (C : Fin M → Fin M → ℝ) (KR KS KN : ℝ) (hKN : 0 ≤ KN)
    (r s n : Fin M → ℝ) (m : ℝ)
    (hr : r ∈ empiricalResourceSet M KR)
    (hmax : ∀ y ∈ empiricalBall M KN,
      finitePrimaryPayoff C r s y m ≤ finitePrimaryPayoff C r s n m)
    (hv : finitePrimaryPayoff C r s n m < (M:ℝ)) :
    ∀ i, Real.exp (-(M:ℝ)^2)<r i := by
  have hMr : (0:ℝ)<M := by exact_mod_cast hM
  have h0 : (0 : Fin M → ℝ) ∈ empiricalBall M KN := by
    change empiricalNorm (0 : Fin M → ℝ) ≤ KN
    simpa [empiricalNorm,empiricalInner] using hKN
  have h := hmax 0 h0
  have he : finitePrimaryPayoff C r s 0 m=empiricalResourceEnergy r := by
    unfold finitePrimaryPayoff
    rw [flooredResourceEnergy_eq KR r hr]
    simp
  rw [he] at h
  have hF : empiricalResourceEnergy r < (M:ℝ) := h.trans_lt hv
  change resourceObjective r/(M:ℝ) < (M:ℝ) at hF
  have hobj : resourceObjective r < (M:ℝ)^2 := by
    simpa only [pow_two] using (div_lt_iff₀ hMr).mp hF
  exact resource_floor_inactive hM r (fun i => (Real.exp_pos _).trans_le (hr.2 i)) hobj

/-- Deterministic closure of the discontinuous support count using
both continuous lower cutoffs and the exact finite complementarity. -/
theorem packing_close_of_two_cutoffs {M : ℕ} (hM : 0 < M)
    (n s : Fin M → ℝ) (δ ρ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε)
    (hcomp : ∀ i, n i*s i=0)
    (hn : ρ-ε < (∑ i,softSupport δ (n i))/(M:ℝ))
    (hs : 1-ρ-ε < (∑ i,softSupport δ (s i))/(M:ℝ)) :
    |packingFraction n-ρ| < ε := by
  obtain ⟨hlo,hhi⟩ := normalized_support_sandwich hM n s δ hδ hcomp
  exact abs_lt.mpr ⟨by linarith only [hlo,hn],by linarith only [hhi,hs]⟩


/-- The Euclidean norm is sqrt(M) times the normalized empirical norm. -/
theorem euclidean_norm_eq_empirical {M : ℕ} (hM : 0 < M)
    (x : Fin M → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin M))‖ =
      Real.sqrt M * empiricalNorm x := by
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  have h0 : 0 ≤ coordinateNormSq x := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  have hnorm : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin M))‖ =
      Real.sqrt (coordinateNormSq x) := by
    rw [PiLp.norm_eq_of_L2]
    simp only [coordinateNormSq, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
  have hemp : empiricalNorm x = Real.sqrt (coordinateNormSq x/(M:ℝ)) := by
    simp only [empiricalNorm,empiricalInner,coordinateNormSq,pow_two]
  rw [hnorm,hemp,← Real.sqrt_mul hMr.le]
  congr 1
  field_simp [hMr.ne']

/-- The exact normalized finite matrix perturbation. -/
noncomputable def normalizedMatrixNoise {M : ℕ} (σ : ℝ)
    (Z : Fin M × Fin M → ℝ) (r n : Fin M → ℝ) : ℝ :=
  (σ/Real.sqrt M/(M:ℝ))*(∑ i,∑ j,n i*Z (i,j)*r j)

/-- The corresponding two-field Gordon auxiliary perturbation. -/
noncomputable def normalizedFieldNoise {M : ℕ} (σ : ℝ)
    (z : Fin M ⊕ Fin M → ℝ) (r n : Fin M → ℝ) : ℝ :=
  σ*empiricalNorm r*empiricalInner (fun i => z (.inl i)) n+
  σ*empiricalNorm n*empiricalInner (fun i => z (.inr i)) r

/-- Gordon's lower-tail comparison with precisely the normalization of
the PC-830 preference matrix. It applies to arbitrary compact domains,
including the deterministic restricted outer domains. -/
theorem normalizedGordon_forward {X Y : Type*} {M : ℕ}
    [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    [Nonempty X] [Nonempty Y] (hM : 0 < M) (σ : ℝ) (hσ : 0 ≤ σ)
    (r : X → Fin M → ℝ) (n : Y → Fin M → ℝ)
    (hr : Continuous r) (hn : Continuous n)
    (S : X → Y → ℝ) (hS : Continuous (fun xy : X × Y => S xy.1 xy.2))
    (c : ℝ) :
    gaussianProduct (Fin M × Fin M)
      {Z | compactMinmaxValue (fun x y => normalizedMatrixNoise σ Z (r x) (n y)+S x y) < c} ≤
    2 * gaussianProduct (Fin M ⊕ Fin M)
      {z | compactMinmaxValue (fun x y => normalizedFieldNoise σ z (r x) (n y)+S x y) ≤ c} := by
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  have hsq : 0 < Real.sqrt (M:ℝ) := Real.sqrt_pos.2 hMr
  let a := σ/Real.sqrt M/(M:ℝ)
  have ha : 0 ≤ a := by unfold a; positivity
  let R : X → EuclideanSpace ℝ (Fin M) := fun x => a • WithLp.toLp 2 (r x)
  let N : Y → EuclideanSpace ℝ (Fin M) := fun y => WithLp.toLp 2 (n y)
  have hR : Continuous R := by
    unfold R
    exact (continuous_const : Continuous (fun _ : X => a)).smul ((PiLp.continuous_toLp 2 _).comp hr)
  have hN : Continuous N := (PiLp.continuous_toLp 2 _).comp hn
  have hRc (x : X) (j : Fin M) : R x j=a*r x j := rfl
  have hNc (y : Y) (i : Fin M) : N y i=n y i := rfl
  have hRn (x : X) : ‖R x‖=a*(Real.sqrt M*empiricalNorm (r x)) := by
    unfold R
    rw [norm_smul,Real.norm_of_nonneg ha,euclidean_norm_eq_empirical hM]
  have hNn (y : Y) : ‖N y‖=Real.sqrt M*empiricalNorm (n y) :=
    euclidean_norm_eq_empirical hM (n y)
  have hP (Z : Fin M × Fin M → ℝ) (x : X) (y : Y) :
      (∑ i,∑ j,N y i*Z (i,j)*R x j)+S x y =
      normalizedMatrixNoise σ Z (r x) (n y)+S x y := by
    unfold normalizedMatrixNoise
    simp only [hRc,hNc]
    change (∑ i,∑ j,n y i*Z (i,j)*(a*r x j))+S x y =
      a*(∑ i,∑ j,n y i*Z (i,j)*r x j)+S x y
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hQ (z : Fin M ⊕ Fin M → ℝ) (x : X) (y : Y) :
      ‖R x‖*(∑ i,z (.inl i)*N y i)+‖N y‖*(∑ j,z (.inr j)*R x j)+S x y =
      normalizedFieldNoise σ z (r x) (n y)+S x y := by
    rw [hRn,hNn]
    simp only [hRc,hNc]
    have hsum : (∑ j,z (.inr j)*(a*r x j))=a*(∑ j,z (.inr j)*r x j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsum]
    unfold normalizedFieldNoise empiricalInner a
    field_simp [hMr.ne',hsq.ne']
    <;> ring
  have h := gordonMatrixLowerTailComparison R N hR hN S hS c
  simpa only [hP,hQ] using h

/-- Independent standard normal coordinates are invariant under
simultaneous negation. -/
theorem gaussianProduct_neg_law (K : Type*) [Fintype K] :
    MeasurePreserving (fun z : K → ℝ => fun i => -z i)
      (gaussianProduct K) (gaussianProduct K) := by
  unfold gaussianProduct
  apply measurePreserving_pi (fun _ : K => gaussianReal 0 1)
    (fun _ : K => gaussianReal 0 1)
  intro i
  refine ⟨by fun_prop,?_⟩
  simpa only [neg_zero] using (gaussianReal_map_neg (μ := 0) (v := 1))

/-- The law of an independent standard Gaussian array is preserved
under coordinate permutation and negation, for arbitrary events.
This is an actual measurable equivalence, so no measurability of the
event needs to be assumed in this equality. -/
theorem gaussianProduct_neg_reindex_event {K L : Type*}
    [Fintype K] [Fintype L] (e : K ≃ L) (A : Set (K → ℝ)) :
    gaussianProduct L {z | (fun i => -z (e i)) ∈ A} = gaussianProduct K A := by
  let E : (L → ℝ) ≃ᵐ (K → ℝ) :=
    { toFun := fun z i => -z (e i)
      invFun := fun z i => -z (e.symm i)
      left_inv := by intro z; funext i; simp
      right_inv := by intro z; funext i; simp
      measurable_toFun := by
        change Measurable (fun z : L → ℝ => fun i : K => -z (e i))
        exact measurable_pi_iff.mpr (fun i => (measurable_pi_apply (e i)).neg)
      measurable_invFun := by
        change Measurable (fun z : K → ℝ => fun i : L => -z (e.symm i))
        exact measurable_pi_iff.mpr (fun i => (measurable_pi_apply (e.symm i)).neg) }
  have hp : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : K => ℝ) e.symm)
      (gaussianProduct L) (gaussianProduct K) :=
    measurePreserving_piCongrLeft (fun _ : K => gaussianReal 0 1) e.symm
  have h := (gaussianProduct_neg_law K).comp hp
  have hE : (E : (L → ℝ) → (K → ℝ)) =
      (fun z : K → ℝ => fun i => -z i) ∘
        (MeasurableEquiv.piCongrLeft (fun _ : K => ℝ) e.symm) := by
    funext z i
    have hh := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : K => ℝ) e.symm z (e i)
    have he : (MeasurableEquiv.piCongrLeft (fun _ : K => ℝ) e.symm) z i = z (e i) := by
      simpa only [Equiv.symm_apply_apply] using hh
    change -z (e i) = -(MeasurableEquiv.piCongrLeft (fun _ : K => ℝ) e.symm) z i
    rw [he]
  have hm : MeasurePreserving E (gaussianProduct L) (gaussianProduct K) := by
    rw [hE]
    exact h
  calc
    _ = gaussianProduct L (E ⁻¹' A) := rfl
    _ = (gaussianProduct L).map E A := (E.map_apply A).symm
    _ = gaussianProduct K A := by rw [hm.map_eq]

/-- The reversed comparison is obtained by transposing and negating
the Gaussian matrix, and exchanging and negating the two Gaussian
fields. The exact joint laws are invariant under these operations. -/
theorem normalizedGordon_reverse {X Y : Type*} {M : ℕ}
    [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    [Nonempty X] [Nonempty Y] (hM : 0 < M) (σ : ℝ) (hσ : 0 ≤ σ)
    (r : X → Fin M → ℝ) (n : Y → Fin M → ℝ)
    (hr : Continuous r) (hn : Continuous n)
    (S : X → Y → ℝ) (hS : Continuous (fun xy : X × Y => S xy.1 xy.2))
    (c : ℝ) :
    gaussianProduct (Fin M × Fin M)
      {Z | compactMinmaxValue (fun y x => -(normalizedMatrixNoise σ Z (r x) (n y)+S x y)) < c} ≤
    2 * gaussianProduct (Fin M ⊕ Fin M)
      {z | compactMinmaxValue (fun y x => -(normalizedFieldNoise σ z (r x) (n y)+S x y)) ≤ c} := by
  let P : Set (Fin M × Fin M → ℝ) := {Z |
    compactMinmaxValue (fun y x => normalizedMatrixNoise σ Z (n y) (r x)-S x y) < c}
  let Q : Set (Fin M ⊕ Fin M → ℝ) := {z |
    compactMinmaxValue (fun y x => normalizedFieldNoise σ z (n y) (r x)-S x y) ≤ c}
  have hc : Continuous (fun yx : Y × X => -S yx.2 yx.1) :=
    (hS.comp (continuous_snd.prodMk continuous_fst)).neg
  have h := normalizedGordon_forward hM σ hσ n r hn hr (fun y x => -S x y) hc c
  have h' : gaussianProduct (Fin M × Fin M) P ≤ 2*gaussianProduct (Fin M ⊕ Fin M) Q := by
    simpa only [P,Q,sub_eq_add_neg] using h
  have hP := gaussianProduct_neg_reindex_event
    (Equiv.prodComm (Fin M) (Fin M)) P
  have hQ := gaussianProduct_neg_reindex_event
    (Equiv.sumComm (Fin M) (Fin M)) Q
  rw [← hP,← hQ] at h'
  have hPe (Z : Fin M × Fin M → ℝ) (x : X) (y : Y) :
      normalizedMatrixNoise σ (fun i => -Z (Equiv.prodComm _ _ i)) (n y) (r x)-S x y =
      -(normalizedMatrixNoise σ Z (r x) (n y)+S x y) := by
    unfold normalizedMatrixNoise
    have he : (∑ i,∑ j,r x i * (-Z (j,i)) * n y j)=
        -(∑ i,∑ j,n y i*Z (i,j)*r x j) := by
      rw [Finset.sum_comm,← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    change (σ/Real.sqrt M/(M:ℝ))*(∑ i,∑ j,r x i*(-Z (j,i))*n y j)-S x y = _
    rw [he]
    ring
  have hQe (z : Fin M ⊕ Fin M → ℝ) (x : X) (y : Y) :
      normalizedFieldNoise σ (fun i => -z (Equiv.sumComm _ _ i)) (n y) (r x)-S x y =
      -(normalizedFieldNoise σ z (r x) (n y)+S x y) := by
    unfold normalizedFieldNoise empiricalInner
    change σ*empiricalNorm (n y)*((∑ i,(-z (.inr i))*r x i)/(M:ℝ))+
      σ*empiricalNorm (r x)*((∑ i,(-z (.inl i))*n y i)/(M:ℝ))-S x y = _
    simp only [neg_mul,Finset.sum_neg_distrib,neg_div]
    ring
  simpa only [P,Q,Set.mem_setOf_eq,hPe,hQe] using h'

/-- The deterministic mean preference is exactly the identity plus the
normalized all-ones matrix, giving the required empirical shift. -/
theorem finitePrimaryPayoff_mean_eq {M : ℕ}
    (r s n : Fin M → ℝ) (m : ℝ) :
    finitePrimaryPayoff (finiteMeanPreference M) r s n m =
      flooredResourceEnergy r+empiricalInner n r+
        (empiricalMean r-m)*empiricalMean n+empiricalInner n s := by
  classical
  have hrow (i : Fin M) : (∑ j,finiteMeanPreference M i j*r j)=
      r i+empiricalMean r := by
    unfold finiteMeanPreference empiricalMean
    have hd : (∑ j : Fin M, if i=j then r j else 0) = r i := by simp
    simp only [add_mul,Finset.sum_add_distrib,ite_mul,one_mul,zero_mul,hd]
    rw [← Finset.mul_sum]
    ring
  have he : (∑ i,n i*(r i+empiricalMean r+s i-m))=
      (∑ i,n i*r i)+(empiricalMean r-m)*(∑ i,n i)+(∑ i,n i*s i) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold finitePrimaryPayoff
  simp only [hrow]
  rw [he]
  unfold empiricalInner empiricalMean
  ring

theorem finitePrimaryPayoff_noise_eq {M : ℕ} (σ : ℝ)
    (Z : Fin M × Fin M → ℝ) (r s n : Fin M → ℝ) (m : ℝ) :
    finitePrimaryPayoff (finitePreference σ Z) r s n m =
      normalizedMatrixNoise σ Z r n+finitePrimaryPayoff (finiteMeanPreference M) r s n m := by
  exact finitePrimaryPayoff_affine (finiteMeanPreference M) (σ/Real.sqrt M) Z r s n m

theorem empiricalAuxiliaryPayoff_noise_eq {M : ℕ} (KR σ : ℝ)
    (z : Fin M ⊕ Fin M → ℝ) (r s n : Fin M → ℝ) (m : ℝ)
    (hr : r ∈ empiricalResourceSet M KR) :
    empiricalAuxiliaryPayoff r s n (fun i => z (.inl i)) (fun i => z (.inr i)) m σ =
      normalizedFieldNoise σ z r n+finitePrimaryPayoff (finiteMeanPreference M) r s n m := by
  rw [finitePrimaryPayoff_mean_eq,flooredResourceEnergy_eq KR r hr]
  unfold normalizedFieldNoise empiricalAuxiliaryPayoff
  ring


/-- Row events make the empty restricted outer domain explicit:
when no admissible row exists, the corresponding bad event is empty. -/
def strictRowEvent {Ω X Y : Type*} (D : Set X) (E : Set Y)
    (P : Ω → X → Y → ℝ) (c : ℝ) : Set Ω :=
  {z | ∃ x ∈ D, ∀ y ∈ E, P z x y < c}

def closedRowEvent {Ω X Y : Type*} (D : Set X) (E : Set Y)
    (P : Ω → X → Y → ℝ) (c : ℝ) : Set Ω :=
  {z | ∃ x ∈ D, ∀ y ∈ E, P z x y ≤ c}

theorem strictRowEvent_eq_minmax {Ω X Y : Type*}
    [MetricSpace X] [MetricSpace Y] (D : Set X) (E : Set Y)
    [CompactSpace D] [CompactSpace E] [Nonempty D] [Nonempty E]
    (P : Ω → X → Y → ℝ) (c : ℝ)
    (hp : ∀ z, Continuous (fun xy : D × E => P z xy.1.val xy.2.val)) :
    strictRowEvent D E P c =
      {z | compactMinmaxValue (fun (x : D) (y : E) => P z x.val y.val) < c} := by
  ext z
  change (∃ x ∈ D, ∀ y ∈ E, P z x y < c) ↔ _
  rw [Set.mem_setOf_eq,compactMinmaxValue_lt_iff_row _ (hp z)]
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨⟨x,hx⟩,fun y => h y.val y.property⟩
  · rintro ⟨x,h⟩
    exact ⟨x.val,x.property,fun y hy => h ⟨y,hy⟩⟩

theorem closedRowEvent_eq_minmax {Ω X Y : Type*}
    [MetricSpace X] [MetricSpace Y] (D : Set X) (E : Set Y)
    [CompactSpace D] [CompactSpace E] [Nonempty D] [Nonempty E]
    (P : Ω → X → Y → ℝ) (c : ℝ)
    (hp : ∀ z, Continuous (fun xy : D × E => P z xy.1.val xy.2.val)) :
    closedRowEvent D E P c =
      {z | compactMinmaxValue (fun (x : D) (y : E) => P z x.val y.val) ≤ c} := by
  ext z
  change (∃ x ∈ D, ∀ y ∈ E, P z x y ≤ c) ↔ _
  rw [Set.mem_setOf_eq,compactMinmaxValue_le_iff_row _ (hp z)]
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨⟨x,hx⟩,fun y => h y.val y.property⟩
  · rintro ⟨x,h⟩
    exact ⟨x.val,x.property,fun y hy => h ⟨y,hy⟩⟩

/-- In the affine finite-dimensional case the closed row event is
measurable, even if the deterministic restricted domain is empty. -/
theorem closedRowEvent_measurable_affine {X Y K : Type*}
    [MetricSpace X] [MetricSpace Y] [Fintype K] (D : Set X) (E : Set Y)
    (hD : IsCompact D) (hE : IsCompact E) (hEn : E.Nonempty)
    (A : X → Y → K → ℝ) (S : X → Y → ℝ)
    (hA : ∀ i, Continuous (fun xy : X × Y => A xy.1 xy.2 i))
    (hS : Continuous (fun xy : X × Y => S xy.1 xy.2)) (c : ℝ) :
    MeasurableSet (closedRowEvent D E (fun (z : K → ℝ) x y => (∑ i,A x y i*z i)+S x y) c) := by
  classical
  by_cases hDn : D.Nonempty
  · letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
    letI : CompactSpace E := isCompact_iff_compactSpace.mp hE
    letI : Nonempty D := by obtain ⟨x,hx⟩ := hDn; exact ⟨⟨x,hx⟩⟩
    letI : Nonempty E := by obtain ⟨y,hy⟩ := hEn; exact ⟨⟨y,hy⟩⟩
    let F : D × E → X × Y := fun xy => (xy.1.val,xy.2.val)
    have hF : Continuous F :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)
    have hAc (i : K) : Continuous (fun xy : D × E => A xy.1.val xy.2.val i) :=
      (hA i).comp hF
    have hSc : Continuous (fun xy : D × E => S xy.1.val xy.2.val) := hS.comp hF
    have hp (z : K → ℝ) : Continuous (fun xy : D × E =>
        (∑ i,A xy.1.val xy.2.val i*z i)+S xy.1.val xy.2.val) :=
      (continuous_finset_sum _ (fun i _ => (hAc i).mul continuous_const)).add hSc
    rw [closedRowEvent_eq_minmax D E _ c hp]
    have hc := affineCompactMinmax_continuous
      (fun (x : D) (y : E) i => A x.val y.val i)
      (fun x y => S x.val y.val) hAc hSc
    exact (isClosed_le hc continuous_const).measurableSet
  · have he : D = ∅ := Set.not_nonempty_iff_eq_empty.mp hDn
    simp [closedRowEvent,he]

theorem normalizedMatrixNoise_continuous {M : ℕ} (σ : ℝ)
    (Z : Fin M × Fin M → ℝ) :
    Continuous (fun x : (Fin M → ℝ) × (Fin M → ℝ) =>
      normalizedMatrixNoise σ Z x.1 x.2) := by
  unfold normalizedMatrixNoise
  fun_prop

theorem normalizedFieldNoise_continuous {M : ℕ} (σ : ℝ)
    (z : Fin M ⊕ Fin M → ℝ) :
    Continuous (fun x : (Fin M → ℝ) × (Fin M → ℝ) =>
      normalizedFieldNoise σ z x.1 x.2) := by
  unfold normalizedFieldNoise empiricalNorm empiricalInner
  fun_prop

/-- Restricted forward comparison in row-event form. -/
theorem normalizedGordon_forward_rows {X Y : Type*} {M : ℕ}
    [MetricSpace X] [MetricSpace Y] (hM : 0 < M) (σ : ℝ) (hσ : 0 ≤ σ)
    (D : Set X) (E : Set Y) (hD : IsCompact D) (hE : IsCompact E) (hEn : E.Nonempty)
    (r : X → Fin M → ℝ) (n : Y → Fin M → ℝ) (hr : Continuous r) (hn : Continuous n)
    (S : X → Y → ℝ) (hS : Continuous (fun xy : X × Y => S xy.1 xy.2)) (c : ℝ) :
    gaussianProduct (Fin M × Fin M)
      (strictRowEvent D E (fun Z x y => normalizedMatrixNoise σ Z (r x) (n y)+S x y) c) ≤
      2 * gaussianProduct (Fin M ⊕ Fin M)
        (closedRowEvent D E (fun z x y => normalizedFieldNoise σ z (r x) (n y)+S x y) c) := by
  classical
  by_cases hDn : D.Nonempty
  · letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
    letI : CompactSpace E := isCompact_iff_compactSpace.mp hE
    letI : Nonempty D := by obtain ⟨x,hx⟩ := hDn; exact ⟨⟨x,hx⟩⟩
    letI : Nonempty E := by obtain ⟨y,hy⟩ := hEn; exact ⟨⟨y,hy⟩⟩
    let R : D → Fin M → ℝ := fun x => r x.val
    let N : E → Fin M → ℝ := fun y => n y.val
    have hR : Continuous R := hr.comp continuous_subtype_val
    have hN : Continuous N := hn.comp continuous_subtype_val
    have hSc : Continuous (fun xy : D × E => S xy.1.val xy.2.val) :=
      hS.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
    have hRN : Continuous (fun xy : D × E => (R xy.1,N xy.2)) :=
      (hR.comp continuous_fst).prodMk (hN.comp continuous_snd)
    have hp (Z : Fin M × Fin M → ℝ) : Continuous (fun xy : D × E =>
        normalizedMatrixNoise σ Z (r xy.1.val) (n xy.2.val)+S xy.1.val xy.2.val) :=
      ((normalizedMatrixNoise_continuous σ Z).comp hRN).add hSc
    have hq (z : Fin M ⊕ Fin M → ℝ) : Continuous (fun xy : D × E =>
        normalizedFieldNoise σ z (r xy.1.val) (n xy.2.val)+S xy.1.val xy.2.val) :=
      ((normalizedFieldNoise_continuous σ z).comp hRN).add hSc
    rw [strictRowEvent_eq_minmax D E _ c hp,closedRowEvent_eq_minmax D E _ c hq]
    exact normalizedGordon_forward hM σ hσ R N hR hN
      (fun x y => S x.val y.val) hSc c
  · have he : D = ∅ := Set.not_nonempty_iff_eq_empty.mp hDn
    simp [strictRowEvent,he]

/-- Restricted reverse comparison in row-event form. Its outer
domain is the multiplier domain, which may itself be empty. -/
theorem normalizedGordon_reverse_rows {X Y : Type*} {M : ℕ}
    [MetricSpace X] [MetricSpace Y] (hM : 0 < M) (σ : ℝ) (hσ : 0 ≤ σ)
    (D : Set X) (E : Set Y) (hD : IsCompact D) (hDn : D.Nonempty) (hE : IsCompact E)
    (r : X → Fin M → ℝ) (n : Y → Fin M → ℝ) (hr : Continuous r) (hn : Continuous n)
    (S : X → Y → ℝ) (hS : Continuous (fun xy : X × Y => S xy.1 xy.2)) (c : ℝ) :
    gaussianProduct (Fin M × Fin M)
      (strictRowEvent E D (fun Z y x => -(normalizedMatrixNoise σ Z (r x) (n y)+S x y)) c) ≤
      2 * gaussianProduct (Fin M ⊕ Fin M)
        (closedRowEvent E D (fun z y x => -(normalizedFieldNoise σ z (r x) (n y)+S x y)) c) := by
  classical
  by_cases hEn : E.Nonempty
  · letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
    letI : CompactSpace E := isCompact_iff_compactSpace.mp hE
    letI : Nonempty D := by obtain ⟨x,hx⟩ := hDn; exact ⟨⟨x,hx⟩⟩
    letI : Nonempty E := by obtain ⟨y,hy⟩ := hEn; exact ⟨⟨y,hy⟩⟩
    let R : D → Fin M → ℝ := fun x => r x.val
    let N : E → Fin M → ℝ := fun y => n y.val
    have hR : Continuous R := hr.comp continuous_subtype_val
    have hN : Continuous N := hn.comp continuous_subtype_val
    have hSc : Continuous (fun xy : D × E => S xy.1.val xy.2.val) :=
      hS.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
    have hSr : Continuous (fun yx : E × D => S yx.2.val yx.1.val) :=
      hSc.comp (continuous_snd.prodMk continuous_fst)
    have hRN : Continuous (fun yx : E × D => (R yx.2,N yx.1)) :=
      (hR.comp continuous_snd).prodMk (hN.comp continuous_fst)
    have hp (Z : Fin M × Fin M → ℝ) : Continuous (fun yx : E × D =>
        -(normalizedMatrixNoise σ Z (r yx.2.val) (n yx.1.val)+S yx.2.val yx.1.val)) :=
      (((normalizedMatrixNoise_continuous σ Z).comp hRN).add hSr).neg
    have hq (z : Fin M ⊕ Fin M → ℝ) : Continuous (fun yx : E × D =>
        -(normalizedFieldNoise σ z (r yx.2.val) (n yx.1.val)+S yx.2.val yx.1.val)) :=
      (((normalizedFieldNoise_continuous σ z).comp hRN).add hSr).neg
    rw [strictRowEvent_eq_minmax E D _ c hp,closedRowEvent_eq_minmax E D _ c hq]
    exact normalizedGordon_reverse hM σ hσ R N hR hN
      (fun x y => S x.val y.val) hSc c
  · have he : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hEn
    simp [strictRowEvent,he]

/-- The normalized field payoff is affine in the two Gaussian arrays,
with explicitly continuous coefficients. -/
noncomputable def normalizedFieldCoeff {M : ℕ} (σ : ℝ)
    (r n : Fin M → ℝ) : Fin M ⊕ Fin M → ℝ :=
  Sum.elim (fun i => σ*empiricalNorm r*n i/(M:ℝ))
    (fun i => σ*empiricalNorm n*r i/(M:ℝ))

theorem normalizedFieldNoise_eq_sum {M : ℕ} (σ : ℝ)
    (z : Fin M ⊕ Fin M → ℝ) (r n : Fin M → ℝ) :
    normalizedFieldNoise σ z r n = ∑ k,normalizedFieldCoeff σ r n k*z k := by
  unfold normalizedFieldNoise empiricalInner
  rw [Fintype.sum_sum_type]
  simp only [normalizedFieldCoeff,Sum.elim_inl,Sum.elim_inr]
  rw [show σ*empiricalNorm r*((∑ i,z (.inl i)*n i)/(M:ℝ)) =
      ∑ i,σ*empiricalNorm r*n i/(M:ℝ)*z (.inl i) by
        rw [show σ*empiricalNorm r*((∑ i,z (.inl i)*n i)/(M:ℝ)) =
          (σ*empiricalNorm r/(M:ℝ))*(∑ i,z (.inl i)*n i) by ring,Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring,
    show σ*empiricalNorm n*((∑ i,z (.inr i)*r i)/(M:ℝ)) =
      ∑ i,σ*empiricalNorm n*r i/(M:ℝ)*z (.inr i) by
        rw [show σ*empiricalNorm n*((∑ i,z (.inr i)*r i)/(M:ℝ)) =
          (σ*empiricalNorm n/(M:ℝ))*(∑ i,z (.inr i)*r i) by ring,Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring]

theorem normalizedFieldCoeff_continuous {M : ℕ} (σ : ℝ)
    (i : Fin M ⊕ Fin M) :
    Continuous (fun x : (Fin M → ℝ) × (Fin M → ℝ) =>
      normalizedFieldCoeff σ x.1 x.2 i) := by
  cases i <;> unfold normalizedFieldCoeff empiricalNorm empiricalInner <;> dsimp <;> fun_prop

theorem normalizedField_forward_event_measurable {X Y : Type*} {M : ℕ}
    [MetricSpace X] [MetricSpace Y] (σ : ℝ)
    (D : Set X) (E : Set Y) (hD : IsCompact D) (hE : IsCompact E) (hEn : E.Nonempty)
    (r : X → Fin M → ℝ) (n : Y → Fin M → ℝ) (hr : Continuous r) (hn : Continuous n)
    (S : X → Y → ℝ) (hS : Continuous (fun xy : X × Y => S xy.1 xy.2)) (c : ℝ) :
    MeasurableSet (closedRowEvent D E (fun z x y => normalizedFieldNoise σ z (r x) (n y)+S x y) c) := by
  simp_rw [normalizedFieldNoise_eq_sum]
  apply closedRowEvent_measurable_affine D E hD hE hEn _ S _ hS c
  intro i
  exact (normalizedFieldCoeff_continuous σ i).comp
    ((hr.comp continuous_fst).prodMk (hn.comp continuous_snd))

theorem normalizedField_reverse_event_measurable {X Y : Type*} {M : ℕ}
    [MetricSpace X] [MetricSpace Y] (σ : ℝ)
    (D : Set X) (E : Set Y) (hD : IsCompact D) (hDn : D.Nonempty) (hE : IsCompact E)
    (r : X → Fin M → ℝ) (n : Y → Fin M → ℝ) (hr : Continuous r) (hn : Continuous n)
    (S : X → Y → ℝ) (hS : Continuous (fun xy : X × Y => S xy.1 xy.2)) (c : ℝ) :
    MeasurableSet (closedRowEvent E D (fun z y x => -(normalizedFieldNoise σ z (r x) (n y)+S x y)) c) := by
  have he (z : Fin M ⊕ Fin M → ℝ) (y : Y) (x : X) :
      -(normalizedFieldNoise σ z (r x) (n y)+S x y) =
        (∑ i,(-normalizedFieldCoeff σ (r x) (n y) i)*z i)+(-S x y) := by
    rw [normalizedFieldNoise_eq_sum]
    simp only [neg_mul,Finset.sum_neg_distrib,neg_add_rev]
    ring
  simp_rw [he]
  apply closedRowEvent_measurable_affine E D hE hD hDn _ (fun y x => -S x y) _ _ c
  · intro i
    exact ((normalizedFieldCoeff_continuous σ i).comp
      ((hr.comp continuous_snd).prodMk (hn.comp continuous_fst))).neg
  · exact (hS.comp (continuous_snd.prodMk continuous_fst)).neg


/-- The forward empirical gap is chosen before the Gaussian sample.
The quantifier order is essential for a deterministic probability threshold. -/
theorem GaussianPopulationSolution.forward_empirical_gap
    {m σ : ℝ} (p : GaussianPopulationSolution m σ) (hσ : 0 < σ)
    (KR KN : ℝ) (hKR : 0 ≤ KR) (hKN : 0 < KN) (hnK : ‖p.n‖ ≤ KN)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ d > 0, ∀ {z : ℕ → ℝ × ℝ} (w : GaussianPopulationSampleApprox p z),
    ∀ᶠ j : ℕ in atTop, ∀ r s : Fin (j+1) → ℝ,
      (∀ i, 0 < r i) → (∀ i, 0 ≤ s i) → empiricalNorm r ≤ KR →
      (ε ≤ ‖(w.partition j).step r-p.r‖ ∨ ε ≤ ‖(w.partition j).step s-p.s‖) →
      populationSignedSlackPayoff p.r p.s p.n m σ+d ≤
        empiricalForwardValue r s (fun i => (z i.val).1) (fun i => (z i.val).2) m σ KN := by
  obtain ⟨d,hd,hgap⟩ := p.forward_deterministic_gap hσ KR KN hKN hnK ε hε
  refine ⟨d/2,by positivity,?_⟩
  intro z w
  let E := fun j =>
    ‖(w.partition j).step (fun i => (z i.val).1)-populationGaussianG‖+
    ‖(w.partition j).step (fun i => (z i.val).2)-populationGaussianH‖
  have hE : Tendsto E atTop (𝓝 0) := w.field_error_tendsto
  have hU : Tendsto (fun j => σ*KR*KN*E j) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => σ*KR*KN) atTop (𝓝 (σ*KR*KN))).mul hE
  filter_upwards [hU.eventually (eventually_lt_nhds (show 0<d/2 by positivity))] with j hj
  intro r s hr hs hB hb
  have hp := hgap ((w.partition j).step r) ((w.partition j).step s)
    (by rw [(w.partition j).norm_step]; exact hB)
    ((w.partition j).energy_step r hr).1 ((w.partition j).step_positive s hs) hb
  have he := (w.partition j).forward_value_error r s
    (fun i => (z i.val).1) (fun i => (z i.val).2) m σ KN hσ.le hKN.le hr
  change |empiricalForwardValue r s (fun i => (z i.val).1)
    (fun i => (z i.val).2) m σ KN-
      populationForwardValue ((w.partition j).step r) ((w.partition j).step s) m σ KN|
      ≤σ*empiricalNorm r*KN*E j at he
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hσ.le) hKN.le)
    (show 0≤E j from add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hbound := (abs_le.mp (he.trans hh)).1
  linarith only [hp,hbound,hj]

/-- The auxiliary payoff extended continuously off the positive resource
domain. On every feasible resource array it is the original payoff. -/
noncomputable def finiteAuxiliaryExtendedPayoff {M : ℕ} (σ : ℝ)
    (z : Fin M ⊕ Fin M → ℝ) (r s n : Fin M → ℝ) (m : ℝ) : ℝ :=
  normalizedFieldNoise σ z r n+finitePrimaryPayoff (finiteMeanPreference M) r s n m

theorem finiteAuxiliaryExtendedPayoff_prefix {M : ℕ} (KR σ : ℝ)
    (z : ℕ → ℝ × ℝ) (r s n : Fin M → ℝ) (m : ℝ)
    (hr : r ∈ empiricalResourceSet M KR) :
    finiteAuxiliaryExtendedPayoff σ (gaussianPairPrefix M z) r s n m =
      empiricalAuxiliaryPayoff r s n (fun i => (z i.val).1) (fun i => (z i.val).2) m σ :=
  (empiricalAuxiliaryPayoff_noise_eq KR σ (gaussianPairPrefix M z) r s n m hr).symm

theorem finiteMeanShift_continuous (M : ℕ) (m : ℝ) :
    Continuous (fun xy : ((Fin M → ℝ) × (Fin M → ℝ)) × (Fin M → ℝ) =>
      finitePrimaryPayoff (finiteMeanPreference M) xy.1.1 xy.1.2 xy.2 m) :=
  (finitePrimaryPayoff_continuous M m).comp (continuous_const.prodMk continuous_id)

def finitePrimaryForwardEvent (M : ℕ)
    (D : Set ((Fin M → ℝ) × (Fin M → ℝ))) (KN σ m c : ℝ) :
    Set (Fin M × Fin M → ℝ) :=
  strictRowEvent D (empiricalBall M KN)
    (fun Z x n => finitePrimaryPayoff (finitePreference σ Z) x.1 x.2 n m) c

def finitePrimaryReverseEvent (M : ℕ)
    (D : Set (Fin M → ℝ)) (KR KS σ m c : ℝ) :
    Set (Fin M × Fin M → ℝ) :=
  strictRowEvent D (empiricalPrimalSet M KR KS)
    (fun Z n x => -finitePrimaryPayoff (finitePreference σ Z) x.1 x.2 n m) c

/-- Almost sure eventual auxiliary row witnesses imply that the
corresponding restricted primary forward lower-tail probability vanishes. -/
theorem finiteForwardEvent_tendsto_zero
    (D : (j : ℕ) → Set ((Fin (j+1) → ℝ) × (Fin (j+1) → ℝ)))
    (hD : ∀ j, IsCompact (D j)) (KN σ m c : ℝ)
    (hKN : 0 ≤ KN) (hσ : 0 ≤ σ)
    (hgood : ∀ᵐ z ∂gaussianSampleLaw, ∀ᶠ j : ℕ in atTop,
      ∀ x ∈ D j, ∃ n ∈ empiricalBall (j+1) KN,
        c < finiteAuxiliaryExtendedPayoff σ (gaussianPairPrefix (j+1) z) x.1 x.2 n m) :
    Tendsto (fun j => gaussianProduct (Fin (j+1) × Fin (j+1))
      (finitePrimaryForwardEvent (j+1) (D j) KN σ m c)) atTop (𝓝 0) := by
  let A : (j : ℕ) → Set (Fin (j+1) ⊕ Fin (j+1) → ℝ) := fun j =>
    closedRowEvent (D j) (empiricalBall (j+1) KN)
      (fun z x n => finiteAuxiliaryExtendedPayoff σ z x.1 x.2 n m) c
  have hA (j : ℕ) : MeasurableSet (A j) := by
    have hj : 0 < j+1 := by omega
    unfold A finiteAuxiliaryExtendedPayoff
    exact normalizedField_forward_event_measurable σ (D j) (empiricalBall (j+1) KN)
      (hD j) (empiricalBall_compact (j+1) hj KN hKN)
      (empiricalBall_nonempty (j+1) KN hKN)
      Prod.fst id continuous_fst continuous_id
      (fun x n => finitePrimaryPayoff (finiteMeanPreference (j+1)) x.1 x.2 n m)
      (finiteMeanShift_continuous (j+1) m) c
  have ha : Tendsto (fun j => gaussianProduct (Fin (j+1) ⊕ Fin (j+1)) (A j))
      atTop (𝓝 0) := by
    apply gaussianPrefix_event_tendsto_zero A hA
    filter_upwards [hgood] with z hz
    filter_upwards [hz] with j hj
    intro h
    obtain ⟨x,hx,hrow⟩ := h
    obtain ⟨n,hn,hlt⟩ := hj x hx
    exact (not_lt_of_ge (hrow n hn)) hlt
  have hcmp (j : ℕ) :
      gaussianProduct (Fin (j+1) × Fin (j+1))
        (finitePrimaryForwardEvent (j+1) (D j) KN σ m c) ≤
      2*gaussianProduct (Fin (j+1) ⊕ Fin (j+1)) (A j) := by
    have hj : 0 < j+1 := by omega
    have h := normalizedGordon_forward_rows hj σ hσ (D j) (empiricalBall (j+1) KN)
      (hD j) (empiricalBall_compact (j+1) hj KN hKN)
      (empiricalBall_nonempty (j+1) KN hKN) Prod.fst id continuous_fst continuous_id
      (fun x n => finitePrimaryPayoff (finiteMeanPreference (j+1)) x.1 x.2 n m)
      (finiteMeanShift_continuous (j+1) m) c
    simpa only [finitePrimaryForwardEvent,finitePrimaryPayoff_noise_eq,A,
      finiteAuxiliaryExtendedPayoff,id_eq] using h
  have hlim : Tendsto (fun j => 2*gaussianProduct (Fin (j+1) ⊕ Fin (j+1)) (A j))
      atTop (𝓝 0) := by simpa only [two_mul,add_zero] using ha.add ha
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) hcmp

/-- The same probability transfer for the reversed optimization. -/
theorem finiteReverseEvent_tendsto_zero
    (D : (j : ℕ) → Set (Fin (j+1) → ℝ)) (hD : ∀ j, IsCompact (D j))
    (KR KS σ m c : ℝ) (hKR : 1 ≤ KR) (hKS : 0 ≤ KS) (hσ : 0 ≤ σ)
    (hgood : ∀ᵐ z ∂gaussianSampleLaw, ∀ᶠ j : ℕ in atTop,
      ∀ n ∈ D j, ∃ x ∈ empiricalPrimalSet (j+1) KR KS,
        c < -finiteAuxiliaryExtendedPayoff σ (gaussianPairPrefix (j+1) z) x.1 x.2 n m) :
    Tendsto (fun j => gaussianProduct (Fin (j+1) × Fin (j+1))
      (finitePrimaryReverseEvent (j+1) (D j) KR KS σ m c)) atTop (𝓝 0) := by
  let A : (j : ℕ) → Set (Fin (j+1) ⊕ Fin (j+1) → ℝ) := fun j =>
    closedRowEvent (D j) (empiricalPrimalSet (j+1) KR KS)
      (fun z n x => -finiteAuxiliaryExtendedPayoff σ z x.1 x.2 n m) c
  have hKR0 : 0 ≤ KR := by linarith
  have hA (j : ℕ) : MeasurableSet (A j) := by
    have hj : 0 < j+1 := by omega
    unfold A finiteAuxiliaryExtendedPayoff
    exact normalizedField_reverse_event_measurable σ (empiricalPrimalSet (j+1) KR KS)
      (D j) (empiricalPrimalSet_compact (j+1) hj KR KS hKR0 hKS)
      (empiricalPrimalSet_nonempty (j+1) hj KR KS hKR hKS) (hD j)
      Prod.fst id continuous_fst continuous_id
      (fun x n => finitePrimaryPayoff (finiteMeanPreference (j+1)) x.1 x.2 n m)
      (finiteMeanShift_continuous (j+1) m) c
  have ha : Tendsto (fun j => gaussianProduct (Fin (j+1) ⊕ Fin (j+1)) (A j))
      atTop (𝓝 0) := by
    apply gaussianPrefix_event_tendsto_zero A hA
    filter_upwards [hgood] with z hz
    filter_upwards [hz] with j hj
    intro h
    obtain ⟨n,hn,hrow⟩ := h
    obtain ⟨x,hx,hlt⟩ := hj n hn
    exact (not_lt_of_ge (hrow x hx)) hlt
  have hcmp (j : ℕ) :
      gaussianProduct (Fin (j+1) × Fin (j+1))
        (finitePrimaryReverseEvent (j+1) (D j) KR KS σ m c) ≤
      2*gaussianProduct (Fin (j+1) ⊕ Fin (j+1)) (A j) := by
    have hj : 0 < j+1 := by omega
    have h := normalizedGordon_reverse_rows hj σ hσ
      (empiricalPrimalSet (j+1) KR KS) (D j)
      (empiricalPrimalSet_compact (j+1) hj KR KS hKR0 hKS)
      (empiricalPrimalSet_nonempty (j+1) hj KR KS hKR hKS) (hD j)
      Prod.fst id continuous_fst continuous_id
      (fun x n => finitePrimaryPayoff (finiteMeanPreference (j+1)) x.1 x.2 n m)
      (finiteMeanShift_continuous (j+1) m) c
    simpa only [finitePrimaryReverseEvent,finitePrimaryPayoff_noise_eq,A,
      finiteAuxiliaryExtendedPayoff,id_eq] using h
  have hlim : Tendsto (fun j => 2*gaussianProduct (Fin (j+1) ⊕ Fin (j+1)) (A j))
      atTop (𝓝 0) := by simpa only [two_mul,add_zero] using ha.add ha
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) hcmp

/-- Full primary forward lower-tail convergence, with fixed population
saddle value. -/
theorem GaussianPopulationSolution.forward_global_lower_tail
    {m σ : ℝ} (p : GaussianPopulationSolution m σ) (hσ : 0 < σ)
    (KR KS KN : ℝ) (hKR : 0 ≤ KR) (hKS : 0 ≤ KS) (hKN : ‖p.n‖ ≤ KN)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun j => gaussianProduct (Fin (j+1) × Fin (j+1))
      (finitePrimaryForwardEvent (j+1) (empiricalPrimalSet (j+1) KR KS)
        KN σ m (populationSignedSlackPayoff p.r p.s p.n m σ-ε))) atTop (𝓝 0) := by
  have hKN0 : 0 ≤ KN := (norm_nonneg _).trans hKN
  apply finiteForwardEvent_tendsto_zero (fun j => empiricalPrimalSet (j+1) KR KS)
    (fun j => empiricalPrimalSet_compact (j+1) (by omega) KR KS hKR hKS)
    KN σ m _ hKN0 hσ.le
  filter_upwards [p.sample_approximation] with z hz
  obtain ⟨w⟩ := hz
  filter_upwards [w.forward_uniform_lower hσ.le KR KN hKR hKN (ε/2) (by positivity)] with j hj
  intro x hx
  have hr : x.1 ∈ empiricalResourceSet (j+1) KR := hx.1
  have hs : x.2 ∈ empiricalSlackSet (j+1) KS := hx.2
  have h := hj x.1 x.2 (fun i => (Real.exp_pos _).trans_le (hr.2 i)) hs.2 hr.1
  obtain ⟨n,hn,he⟩ := (empiricalAuxiliaryPayoff_ball (show 0<j+1 by omega)
    x.1 x.2 (fun i => (z i.val).1) (fun i => (z i.val).2) m σ KN hKN0).2
  refine ⟨n,hn,?_⟩
  rw [finiteAuxiliaryExtendedPayoff_prefix KR σ z x.1 x.2 n m hr]
  change empiricalAuxiliaryPayoff x.1 x.2 n (fun i => (z i.val).1)
    (fun i => (z i.val).2) m σ =
      empiricalForwardValue x.1 x.2 (fun i => (z i.val).1)
        (fun i => (z i.val).2) m σ KN at he
  linarith only [h,he,hε]

/-- Full primary reverse lower-tail convergence, using the population
base resource and slack test on the same Gaussian sample. -/
theorem GaussianPopulationSolution.reverse_global_lower_tail
    {m σ : ℝ} (p : GaussianPopulationSolution m σ) (hσ : 0 < σ)
    (KR KS KN : ℝ) (hKR1 : 1 ≤ KR) (hKR : ‖p.r‖ < KR)
    (hKS : ‖p.s‖ < KS) (hKN : 0 ≤ KN) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun j => gaussianProduct (Fin (j+1) × Fin (j+1))
      (finitePrimaryReverseEvent (j+1) (empiricalBall (j+1) KN) KR KS σ m
        (-populationSignedSlackPayoff p.r p.s p.n m σ-ε))) atTop (𝓝 0) := by
  have hKS0 : 0 ≤ KS := (norm_nonneg _).trans hKS.le
  apply finiteReverseEvent_tendsto_zero (fun j => empiricalBall (j+1) KN)
    (fun j => empiricalBall_compact (j+1) (by omega) KN hKN)
    KR KS σ m _ hKR1 hKS0 hσ.le
  filter_upwards [p.sample_approximation] with z hz
  obtain ⟨w⟩ := hz
  filter_upwards [w.reverse_uniform_lower hσ.le KN hKN (ε/2) (by positivity),
    w.scaled_resource_feasible KR 0 (by norm_num) (by simpa using hKR),
    w.slack_feasible KS hKS] with j hj hr hs
  intro n hn
  have hr' : (fun i : Fin (j+1) => p.r (z i.val)) ∈ empiricalResourceSet (j+1) KR := by
    refine ⟨?_,?_⟩
    · simpa [empiricalBall] using hr.2.le
    · intro i
      simpa using (hr.1 i).le
  have hs' : (fun i : Fin (j+1) => p.s (z i.val)) ∈ empiricalSlackSet (j+1) KS :=
    ⟨hs.le,fun i => w.slack_pos i.val⟩
  refine ⟨((fun i => p.r (z i.val)),(fun i => p.s (z i.val))),⟨hr',hs'⟩,?_⟩
  rw [finiteAuxiliaryExtendedPayoff_prefix KR σ z _ _ n m hr']
  have hh := hj n hn
  linarith only [hh,hε]


/-- Continuous finite support cutoff averages. The strict support
count itself is deliberately not used to define compact restrictions. -/
noncomputable def finiteCutoffAverage {M : ℕ} (δ : ℝ) (v : Fin M → ℝ) : ℝ :=
  (∑ i,softSupport δ (v i))/(M:ℝ)

theorem finiteCutoffAverage_continuous (M : ℕ) (δ : ℝ) :
    Continuous (finiteCutoffAverage δ : (Fin M → ℝ) → ℝ) := by
  unfold finiteCutoffAverage
  exact (continuous_finset_sum _ (fun i _ =>
    (softSupport_continuous δ).comp (continuous_apply i))).div_const _

def forwardBadDomain (M : ℕ) (KR KS δ L η : ℝ) :
    Set ((Fin M → ℝ) × (Fin M → ℝ)) :=
  empiricalPrimalSet M KR KS ∩ {x |
    KR ≤ empiricalNorm x.1 ∨ KS ≤ empiricalNorm x.2 ∨
      finiteCutoffAverage δ x.2 ≤ L-η}

def reverseBadDomain (M : ℕ) (KN δ L η : ℝ) : Set (Fin M → ℝ) :=
  empiricalBall M KN ∩ {n | KN ≤ empiricalNorm n ∨ finiteCutoffAverage δ n ≤ L-η}

theorem forwardBadDomain_compact (M : ℕ) (hM : 0 < M)
    (KR KS δ L η : ℝ) (hKR : 0 ≤ KR) (hKS : 0 ≤ KS) :
    IsCompact (forwardBadDomain M KR KS δ L η) := by
  unfold forwardBadDomain
  apply (empiricalPrimalSet_compact M hM KR KS hKR hKS).inter_right
  exact (isClosed_le continuous_const ((empiricalNorm_continuous M).comp continuous_fst)).union
    ((isClosed_le continuous_const ((empiricalNorm_continuous M).comp continuous_snd)).union
      (isClosed_le ((finiteCutoffAverage_continuous M δ).comp continuous_snd) continuous_const))

theorem reverseBadDomain_compact (M : ℕ) (hM : 0 < M)
    (KN δ L η : ℝ) (hKN : 0 ≤ KN) :
    IsCompact (reverseBadDomain M KN δ L η) := by
  unfold reverseBadDomain
  apply (empiricalBall_compact M hM KN hKN).inter_right
  exact (isClosed_le continuous_const (empiricalNorm_continuous M)).union
    (isClosed_le (finiteCutoffAverage_continuous M δ) continuous_const)

theorem GaussianEqualMassPartition.norm_distance_of_boundary {M : ℕ}
    (P : GaussianEqualMassPartition M) (v : Fin M → ℝ)
    (x : Lp ℝ 2 populationGaussianLaw) (K : ℝ) (hK : K ≤ empiricalNorm v) :
    K-‖x‖ ≤ ‖P.step v-x‖ := by
  have h := abs_norm_sub_norm_le (P.step v) x
  rw [P.norm_step] at h
  exact (sub_le_sub_right hK _).trans ((le_abs_self _).trans h)

theorem GaussianEqualMassPartition.cutoff_distance_of_bad {M : ℕ}
    (P : GaussianEqualMassPartition M) (v : Fin M → ℝ)
    (x : Lp ℝ 2 populationGaussianLaw) (δ η : ℝ) (hδ : 0 < δ)
    (hbad : finiteCutoffAverage δ v ≤
      (∫ z,softSupport δ (x z) ∂populationGaussianLaw)-η) :
    δ*η ≤ ‖P.step v-x‖ := by
  have h := P.softSupport_gap v x δ hδ
  change |finiteCutoffAverage δ v-(∫ z,softSupport δ (x z) ∂populationGaussianLaw)| ≤
    ‖P.step v-x‖/δ at h
  have hh : η ≤ ‖P.step v-x‖/δ := by linarith only [(abs_le.mp h).1,hbad]
  simpa only [mul_comm] using (le_div_iff₀ hδ).mp hh

/-- Any boundary or low-slack-cutoff forward row has a positive
deterministic restricted primary gap with probability tending to one. -/
theorem GaussianPopulationSolution.forward_bad_tail
    {m σ : ℝ} (p : GaussianPopulationSolution m σ) (hσ : 0 < σ)
    (KR KS KN : ℝ) (hKR : ‖p.r‖ < KR) (hKS : ‖p.s‖ < KS)
    (hKN : ‖p.n‖ < KN) (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ d > 0, Tendsto (fun j => gaussianProduct (Fin (j+1) × Fin (j+1))
      (finitePrimaryForwardEvent (j+1)
        (forwardBadDomain (j+1) KR KS δ
          (∫ z,softSupport δ (p.s z) ∂populationGaussianLaw) η)
        KN σ m (populationSignedSlackPayoff p.r p.s p.n m σ+d))) atTop (𝓝 0) := by
  have hKR0 : 0 ≤ KR := (norm_nonneg _).trans hKR.le
  have hKS0 : 0 ≤ KS := (norm_nonneg _).trans hKS.le
  have hKN0 : 0 < KN := (norm_nonneg _).trans_lt hKN
  let e := min (KR-‖p.r‖) (min (KS-‖p.s‖) (δ*η))
  have he : 0 < e := lt_min (sub_pos.mpr hKR) (lt_min (sub_pos.mpr hKS) (mul_pos hδ hη))
  obtain ⟨d,hd,hgap⟩ := p.forward_empirical_gap hσ KR KN hKR0 hKN0 hKN.le e he
  refine ⟨d/2,by positivity,?_⟩
  let L := ∫ z,softSupport δ (p.s z) ∂populationGaussianLaw
  apply finiteForwardEvent_tendsto_zero (fun j => forwardBadDomain (j+1) KR KS δ L η)
    (fun j => forwardBadDomain_compact (j+1) (by omega) KR KS δ L η hKR0 hKS0)
    KN σ m _ hKN0.le hσ.le
  filter_upwards [p.sample_approximation] with z hz
  obtain ⟨w⟩ := hz
  filter_upwards [hgap w] with j hj
  intro x hx
  have hprim : x ∈ empiricalPrimalSet (j+1) KR KS := hx.1
  have hr : x.1 ∈ empiricalResourceSet (j+1) KR := hprim.1
  have hs : x.2 ∈ empiricalSlackSet (j+1) KS := hprim.2
  have hfar : e ≤ ‖(w.partition j).step x.1-p.r‖ ∨ e ≤ ‖(w.partition j).step x.2-p.s‖ := by
    rcases hx.2 with h|h|h
    · exact Or.inl ((min_le_left _ _).trans ((w.partition j).norm_distance_of_boundary _ _ KR h))
    · exact Or.inr (((min_le_right _ _).trans (min_le_left _ _)).trans
        ((w.partition j).norm_distance_of_boundary _ _ KS h))
    · exact Or.inr (((min_le_right _ _).trans (min_le_right _ _)).trans
        ((w.partition j).cutoff_distance_of_bad _ _ δ η hδ h))
  have hg := hj x.1 x.2 (fun i => (Real.exp_pos _).trans_le (hr.2 i)) hs.2 hr.1 hfar
  obtain ⟨n,hn,hnval⟩ := (empiricalAuxiliaryPayoff_ball (show 0<j+1 by omega)
    x.1 x.2 (fun i => (z i.val).1) (fun i => (z i.val).2) m σ KN hKN0.le).2
  refine ⟨n,hn,?_⟩
  rw [finiteAuxiliaryExtendedPayoff_prefix KR σ z x.1 x.2 n m hr]
  change empiricalAuxiliaryPayoff x.1 x.2 n (fun i => (z i.val).1)
    (fun i => (z i.val).2) m σ =
      empiricalForwardValue x.1 x.2 (fun i => (z i.val).1)
        (fun i => (z i.val).2) m σ KN at hnval
  linarith only [hg,hnval,hd]

/-- Any boundary or low-consumer-cutoff reverse row has a positive
deterministic restricted primary gap with probability tending to one. -/
theorem GaussianPopulationSolution.reverse_bad_tail
    {m σ : ℝ} (p : GaussianPopulationSolution m σ) (hm : 0 < m) (hσ : 0 < σ)
    (KR KS KN : ℝ) (hKR1 : 1 ≤ KR) (hKR : ‖p.r‖ < KR)
    (hKS : ‖p.s‖ < KS) (hKN : ‖p.n‖ < KN)
    (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ d > 0, Tendsto (fun j => gaussianProduct (Fin (j+1) × Fin (j+1))
      (finitePrimaryReverseEvent (j+1)
        (reverseBadDomain (j+1) KN δ
          (∫ z,softSupport δ (p.n z) ∂populationGaussianLaw) η)
        KR KS σ m (-populationSignedSlackPayoff p.r p.s p.n m σ+d))) atTop (𝓝 0) := by
  have hKN0 : 0 ≤ KN := (norm_nonneg _).trans hKN.le
  have hKS0 : 0 ≤ KS := (norm_nonneg _).trans hKS.le
  let e := min (KN-‖p.n‖) (δ*η)
  have he : 0 < e := lt_min (sub_pos.mpr hKN) (mul_pos hδ hη)
  obtain ⟨d,hd,hgap⟩ := p.reverse_empirical_gap hm hσ KR KS KN hKR hKS hKN0 e he
  refine ⟨d/2,by positivity,?_⟩
  let L := ∫ z,softSupport δ (p.n z) ∂populationGaussianLaw
  apply finiteReverseEvent_tendsto_zero (fun j => reverseBadDomain (j+1) KN δ L η)
    (fun j => reverseBadDomain_compact (j+1) (by omega) KN δ L η hKN0)
    KR KS σ m _ hKR1 hKS0 hσ.le
  filter_upwards [p.sample_approximation] with z hz
  obtain ⟨w⟩ := hz
  filter_upwards [hgap w] with j hj
  intro n hn
  have hnB : empiricalNorm n ≤ KN := hn.1
  have hfar : e ≤ ‖(w.partition j).step n-p.n‖ := by
    rcases hn.2 with h|h
    · exact (min_le_left _ _).trans ((w.partition j).norm_distance_of_boundary _ _ KN h)
    · exact (min_le_right _ _).trans ((w.partition j).cutoff_distance_of_bad _ _ δ η hδ h)
  obtain ⟨r,s,hr,hs,hv⟩ := hj n hnB hfar
  refine ⟨(r,s),⟨hr,hs⟩,?_⟩
  rw [finiteAuxiliaryExtendedPayoff_prefix KR σ z r s n m hr]
  linarith only [hv,hd]

/-- For a sequence of probability spaces, a success event containing
the complement of an asymptotically null bad event has probability
tending to one. No measurability of the existential success set
is needed for this outer-measure bound. -/
theorem measure_tendsto_one_of_eventual_good
    (Ω : ℕ → Type*) [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    (success bad : ∀ j, Set (Ω j))
    (hgood : ∀ᶠ j : ℕ in atTop, ∀ z, z ∉ bad j → z ∈ success j)
    (hbad : Tendsto (fun j => μ j (bad j)) atTop (𝓝 0)) :
    Tendsto (fun j => μ j (success j)) atTop (𝓝 1) := by
  have hle (j : ℕ) : μ j (success j) ≤ 1 := by
    calc
      _ ≤ μ j Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  apply (ENNReal.tendsto_const_sub_nhds_zero_iff (by simp) hle).1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad
    (Eventually.of_forall (fun _ => zero_le))
  filter_upwards [hgood] with j hj
  have he : success j ∪ bad j = Set.univ := by
    ext z
    simp only [Set.mem_union,Set.mem_univ,iff_true]
    by_cases hz : z ∈ bad j
    · exact Or.inr hz
    · exact Or.inl (hj z hz)
  have hh := measure_union_le (μ := μ j) (success j) (bad j)
  rw [he,measure_univ] at hh
  exact tsub_le_iff_right.mpr (by simpa only [add_comm] using hh)

/-- The standalone event matches the official event definition:
full rank, genuine uninvadable equilibrium, and strict packing accuracy. -/
def standalonePackingEvent (M : ℕ) (σ ρ ε : ℝ) : Set (Fin M × Fin M → ℝ) :=
  {Z | (finitePreference σ Z).det ≠ 0 ∧
    ∃ n r, Equilibrium (finitePreference σ Z) n r ∧ |packingFraction n-ρ| < ε}

/-- Assemble both full lower tails and both restricted lower tails.
Every saddle on the good event has inactive truncations, and both
continuous lower support cutoffs control the exact survival count. -/
theorem GaussianPopulationSolution.fixed_population_packing_limit
    {σ : ℝ} (p : GaussianPopulationSolution (1/10) σ) (hσ : 0 < σ)
    (KR KS KN : ℝ) (hKR1 : 1 ≤ KR)
    (hKR : ‖p.r‖ < KR) (hKS : ‖p.s‖ < KS) (hKN : ‖p.n‖ < KN)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun j => gaussianProduct (Fin (j+1) × Fin (j+1))
      (standalonePackingEvent (j+1) σ (populationPacking p.n) ε))
      atTop (𝓝 1) := by
  classical
  let V := populationSignedSlackPayoff p.r p.s p.n (1/10) σ
  let ρ := populationPacking p.n
  let η := ε/2
  have hη : 0 < η := by unfold η; positivity
  have hKR0 : 0 < KR := (norm_nonneg _).trans_lt hKR
  have hKS0 : 0 < KS := (norm_nonneg _).trans_lt hKS
  have hKN0 : 0 < KN := (norm_nonneg _).trans_lt hKN
  obtain ⟨δ,hδ,hA,hB⟩ := p.packing_cutoffs_close hσ η hη
  let A := ∫ z,softSupport δ (p.n z) ∂populationGaussianLaw
  let B := ∫ z,softSupport δ (p.s z) ∂populationGaussianLaw
  obtain ⟨dF,hdF,hF⟩ := p.forward_bad_tail hσ KR KS KN hKR hKS hKN δ η hδ hη
  obtain ⟨dR,hdR,hR⟩ := p.reverse_bad_tail (by norm_num) hσ KR KS KN hKR1 hKR hKS hKN δ η hδ hη
  let τ := min dF dR/2
  have hτ : 0 < τ := div_pos (lt_min hdF hdR) (by norm_num)
  have hτF : τ < dF := by
    have h := min_le_left dF dR
    unfold τ
    linarith only [h,hdF]
  have hτR : τ < dR := by
    have h := min_le_right dF dR
    unfold τ
    linarith only [h,hdR]
  let F0 (j : ℕ) := finitePrimaryForwardEvent (j+1) (empiricalPrimalSet (j+1) KR KS)
    KN σ (1/10) (V-τ)
  let R0 (j : ℕ) := finitePrimaryReverseEvent (j+1) (empiricalBall (j+1) KN)
    KR KS σ (1/10) (-V-τ)
  let F1 (j : ℕ) := finitePrimaryForwardEvent (j+1) (forwardBadDomain (j+1) KR KS δ B η)
    KN σ (1/10) (V+dF)
  let R1 (j : ℕ) := finitePrimaryReverseEvent (j+1) (reverseBadDomain (j+1) KN δ A η)
    KR KS σ (1/10) (-V+dR)
  let D (j : ℕ) : Set (Fin (j+1) × Fin (j+1) → ℝ) :=
    {Z | (finitePreference σ Z).det = 0}
  let μ (j : ℕ) := gaussianProduct (Fin (j+1) × Fin (j+1))
  let Bad (j : ℕ) := F0 j ∪ (R0 j ∪ (F1 j ∪ (R1 j ∪ D j)))
  have hF0 : Tendsto (fun j => μ j (F0 j)) atTop (𝓝 0) :=
    p.forward_global_lower_tail hσ KR KS KN hKR0.le hKS0.le hKN.le τ hτ
  have hR0 : Tendsto (fun j => μ j (R0 j)) atTop (𝓝 0) :=
    p.reverse_global_lower_tail hσ KR KS KN hKR1 hKR hKS hKN0.le τ hτ
  have hF1 : Tendsto (fun j => μ j (F1 j)) atTop (𝓝 0) := hF
  have hR1 : Tendsto (fun j => μ j (R1 j)) atTop (𝓝 0) := hR
  have hD (j : ℕ) : μ j (D j)=0 := by
    have hh := finitePreference_full_rank (M := j+1) (by omega) σ hσ
    simpa [ae_iff,μ,D] using hh
  have hDb : Tendsto (fun j => μ j (D j)) atTop (𝓝 0) := by
    simpa only [hD] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
  have hsum : Tendsto (fun j => μ j (F0 j)+(μ j (R0 j)+(μ j (F1 j)+(μ j (R1 j)+μ j (D j)))))
      atTop (𝓝 0) := by
    simpa only [add_zero] using hF0.add (hR0.add (hF1.add (hR1.add hDb)))
  have hbad : Tendsto (fun j => μ j (Bad j)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le)
    intro j
    calc
      μ j (Bad j) ≤ μ j (F0 j)+μ j (R0 j ∪ (F1 j ∪ (R1 j ∪ D j))) := measure_union_le _ _
      _ ≤ μ j (F0 j)+(μ j (R0 j)+μ j (F1 j ∪ (R1 j ∪ D j))) :=
        add_le_add le_rfl (measure_union_le _ _)
      _ ≤ μ j (F0 j)+(μ j (R0 j)+(μ j (F1 j)+μ j (R1 j ∪ D j))) :=
        add_le_add le_rfl (add_le_add le_rfl (measure_union_le _ _))
      _ ≤ _ := add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (measure_union_le _ _)))
  letI (j : ℕ) : IsProbabilityMeasure (μ j) := by unfold μ gaussianProduct; infer_instance
  apply measure_tendsto_one_of_eventual_good (fun j => Fin (j+1) × Fin (j+1) → ℝ)
    μ (fun j => standalonePackingEvent (j+1) σ ρ ε) Bad _ hbad
  obtain ⟨J,hJ⟩ := exists_nat_gt (V+τ)
  filter_upwards [eventually_ge_atTop J] with j hj
  intro Z hgood
  have h0 : Z ∉ F0 j := fun h => hgood (Or.inl h)
  have h1 : Z ∉ R0 j := fun h => hgood (Or.inr (Or.inl h))
  have h2 : Z ∉ F1 j := fun h => hgood (Or.inr (Or.inr (Or.inl h)))
  have h3 : Z ∉ R1 j := fun h => hgood (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have h4 : Z ∉ D j := fun h => hgood (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hM : 0 < j+1 := by omega
  let C := finitePreference σ Z
  obtain ⟨x,hx,n,hn,hmax,hmin⟩ := finitePrimary_saddle_exists (j+1) hM KR KS KN
    hKR1 hKS0.le hKN0.le C (1/10)
  let v := finitePrimaryPayoff C x.1 x.2 n (1/10)
  have hvl : V-τ ≤ v := by
    by_contra! hv
    apply h0
    exact ⟨x,hx,fun y hy => (hmax y hy).trans_lt hv⟩
  have hvu : v ≤ V+τ := by
    by_contra! hv
    apply h1
    refine ⟨n,hn,?_⟩
    intro y hy
    have hh := hmin y hy
    change -finitePrimaryPayoff C y.1 y.2 n (1/10) < -V-τ
    change v ≤ finitePrimaryPayoff C y.1 y.2 n (1/10) at hh
    linarith only [hv,hh]
  have hxgood : x ∉ forwardBadDomain (j+1) KR KS δ B η := by
    intro h
    apply h2
    refine ⟨x,h,?_⟩
    intro y hy
    exact (hmax y hy).trans_lt (show v < V+dF by linarith only [hvu,hτF])
  have hngood : n ∉ reverseBadDomain (j+1) KN δ A η := by
    intro h
    apply h3
    refine ⟨n,h,?_⟩
    intro y hy
    have hh := hmin y hy
    change -finitePrimaryPayoff C y.1 y.2 n (1/10) < -V+dR
    change v ≤ finitePrimaryPayoff C y.1 y.2 n (1/10) at hh
    linarith only [hvl,hh,hτR]
  have hrB : empiricalNorm x.1 < KR := by
    by_contra! h
    exact hxgood ⟨hx,Or.inl h⟩
  have hsB : empiricalNorm x.2 < KS := by
    by_contra! h
    exact hxgood ⟨hx,Or.inr (Or.inl h)⟩
  have hnB : empiricalNorm n < KN := by
    by_contra! h
    exact hngood ⟨hn,Or.inl h⟩
  have hsl : B-η < finiteCutoffAverage δ x.2 := by
    by_contra! h
    exact hxgood ⟨hx,Or.inr (Or.inr h)⟩
  have hnl : A-η < finiteCutoffAverage δ n := by
    by_contra! h
    exact hngood ⟨hn,Or.inr h⟩
  have hJ' : (J:ℝ) ≤ ((j+1:ℕ):ℝ) := by exact_mod_cast (show J≤j+1 by omega)
  have hvM : v < ((j+1:ℕ):ℝ) := by linarith only [hvu,hJ,hJ']
  have hrf := finitePrimary_floor_inactive_of_value hM C KR KS KN hKN0.le
    x.1 x.2 n (1/10) hx.1 hmax hvM
  obtain ⟨heq,hslack⟩ := finitePrimary_interior_equilibrium hM C KR KS KN
    hKR0 hKS0 hKN0 x.1 x.2 n hrf hx.2.2 hrB hsB hnB hmax hmin
  have hcomp (i : Fin (j+1)) : n i*x.2 i=0 := by
    have hh := (heq.2 i).2.2
    rw [hslack]
    unfold invasionSlack
    nlinarith only [hh]
  have hNcut : ρ-ε < finiteCutoffAverage δ n := by
    change ρ-η < A at hA
    unfold η at hnl hA
    linarith only [hnl,hA]
  have hScut : 1-ρ-ε < finiteCutoffAverage δ x.2 := by
    change 1-ρ-η < B at hB
    unfold η at hsl hB
    linarith only [hsl,hB]
  have hpack := packing_close_of_two_cutoffs hM n x.2 δ ρ ε hδ hε hcomp hNcut hScut
  exact ⟨h4,n,x.1,heq,hpack⟩

/-- The complete standalone mathematical target, with the exact
Gaussian law, preference matrix, equilibrium, packing ratio and indexing
of PC-000830. Its eventual official submission uses the original names. -/
theorem weak_disorder_packing_standalone :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧
      ∀ σ : ℝ, 0 < σ → σ < σ₀ →
        ∃ ρ : ℝ, (1 : ℝ)/2 < ρ ∧ ρ ≤ 1 ∧
          ∀ ε : ℝ, 0 < ε →
            Tendsto (fun j : ℕ => gaussianProduct (Fin (j+1) × Fin (j+1))
              (standalonePackingEvent (j+1) σ ρ ε)) atTop (𝓝 1) := by
  obtain ⟨KR,hKR1,σ₀,hσ₀,hpop⟩ := gaussianPopulation_exists_packing_majority
  refine ⟨σ₀,hσ₀,?_⟩
  intro σ hσ hσlt
  obtain ⟨KN,hKN0,KS,hKS0,p,hr,hn,hs,hmajority⟩ := hpop σ hσ hσlt
  have hρ : populationPacking p.n ≤ 1 := by
    have hh := p.packing_complement hσ
    have h0 : 0 ≤ populationPacking p.s := measureReal_nonneg
    linarith only [hh,h0]
  refine ⟨populationPacking p.n,hmajority,hρ,?_⟩
  intro ε hε
  exact p.fixed_population_packing_limit hσ KR KS KN hKR1 hr hs hn ε hε

#print axioms total_balance
#print axioms total_abundance_bound
#print axioms zero_disorder_equilibrium
#print axioms zero_disorder_packing
#print axioms softSupport_nonneg
#print axioms softSupport_le_indicator
#print axioms support_sandwich
#print axioms normalized_support_sandwich
#print axioms packing_converges_in_measure_of_cutoffs
#print axioms equilibrium_load
#print axioms equilibrium_resource_unique
#print axioms equilibrium_unique_of_injective

#print axioms gordon_covariance_factorization
#print axioms gordon_covariance_nonneg
#print axioms gordon_covariance_same_left
#print axioms gordon_covariance_same_right
#print axioms ray_distance_sq
#print axioms restricted_minmax_localization
#print axioms weak_disorder_error_margin

#print axioms packing_bad_probability_of_cutoffs
#print axioms packing_success_probability_of_bad_bounds

#print axioms standardGaussianDensity_hasDerivAt
#print axioms standardGaussianDensity_derivative_integrable
#print axioms standardGaussian_integration_by_parts

#print axioms gordonRowScore_nonneg
#print axioms gordonEventScore_nonneg
#print axioms gordonRowScore_update
#print axioms gordon_cross_row_mixed_derivative
#print axioms gordon_hessian_contraction_nonneg

#print axioms gordonEventScore_update_two
#print axioms gordonEventScore_cross_row_derivative

#print axioms standardGaussianPi_integration_by_parts

#print axioms gaussianLinearImage_continuous
#print axioms gaussianLinearImage_coordinate_derivative
#print axioms gaussianLinear_stein

#print axioms standardGaussianPi_eval_integrable
#print axioms standardGaussianPi_coordinate_mul_integrable
#print axioms gaussianLinear_expectation_contraction

#print axioms gaussianLinear_expectation_hasDerivAt
#print axioms gaussian_interpolation_covariance

#print axioms gaussianSmoothComparison

#print axioms gordonRowScore_chain
#print axioms gordonEventScore_chain
#print axioms gordonGradient_continuous
#print axioms gordonGradient_bound

#print axioms gordonHessian_continuous
#print axioms gordonHessian_cross_nonneg
#print axioms gordonEventScore_bound
#print axioms gordonHessian_bound
#print axioms gordonGradient_chain

#print axioms gordonSmoothEventComparison
#print axioms smoothTransition_derivative_bounds

#print axioms gordonCutoff_eventually_indicator
#print axioms gordonEventScore_eq_indicator
#print axioms gordonEventScore_cutoff_limit
#print axioms gordonStrictEvent_measurable
#print axioms gordonSmoothScore_probability_limit

#print axioms gordonFiniteStrictComparison

#print axioms finiteMinmax_gt_iff
#print axioms gordonFiniteLowerTailComparison

#print axioms lowerTailComparison_of_pointwise_limits
#print axioms finiteMinmax_net_error

#print axioms standardGaussian_nonpositive_half
#print axioms gordon_remove_scalar_factor_two

#print axioms compact_finite_net
#print axioms compactMinmax_attainment
#print axioms compactMinmax_net_convergence

#print axioms compactMinmaxValue_eq_of_attainment
#print axioms finiteMinmax_continuous
#print axioms gordonCompactLowerTailComparison

#print axioms gordonMatrixVector_orthogonal
#print axioms gordonMatrixCoeff_covariance
#print axioms gordonVectorCoeff_covariance
#print axioms gordonActualCovariance_order
#print axioms gordonActualCovariance_same_min
#print axioms gordonMatrixCoeff_expand
#print axioms gordonVectorCoeff_expand

#print axioms gordonCompactComparison_reindex
#print axioms gordonAugmentedMatrixComparison

#print axioms gaussianProduct_sum_rectangle
#print axioms gaussianProduct_sum_left_event
#print axioms gaussianProduct_sum_right_event
#print axioms gaussianProduct_unit_nonpositive
#print axioms compactMinmaxValue_mono
#print axioms gordonMatrixLowerTailComparison

#print axioms dualLoad_continuous
#print axioms dualScore_continuous
#print axioms dualScore_pos_load
#print axioms dualScore_log_eq
#print axioms dualLog_coercive_bound
#print axioms dualLog_exists_maximizer

#print axioms dualLog_coordinate_derivative
#print axioms dualLog_maximizer_equilibrium
#print axioms equilibrium_exists_signed

#print axioms resourceCost_ge_one
#print axioms resourceCost_tangent
#print axioms slackLagrangian_expand
#print axioms slackLagrangian_at_feasible
#print axioms equilibrium_slack_saddle
#print axioms equilibrium_resource_optimal
#print axioms resource_floor_inactive

#print axioms coordinatePerturb_zero
#print axioms coordinatePerturb_continuous
#print axioms coordinatePerturb_sum_mul
#print axioms resourceCost_coordinate_derivative
#print axioms resourceObjective_coordinate_derivative
#print axioms slackLagrangian_multiplier_derivative
#print axioms slackLagrangian_slack_derivative
#print axioms slackLagrangian_resource_derivative
#print axioms coordinateNormSq_continuous
#print axioms interior_compact_slack_saddle_equilibrium

#print axioms hilbert_bidual_surjective
#print axioms hilbert_weakCompact_of_closed_bounded_convex
#print axioms hilbert_weak_lsc_of_closed_convex_sublevels
#print axioms hilbert_population_saddle_of_sublevels

#print axioms population_multiplier_ball_max
#print axioms population_multiplier_saddle
#print axioms population_saddle_norm_bounds

#print axioms extendedResourceCost_lsc
#print axioms extendedResourceCost_measurable
#print axioms extendedResourceCost_convex
#print axioms populationResourceEnergy_positive_ae
#print axioms populationResourceEnergy_closed_sublevel
#print axioms populationResourceEnergy_convex_sublevel
#print axioms populationResourceEnergy_weak_lsc

#print axioms populationResourceEnergy_jensen
#print axioms populationPositiveCone_closed
#print axioms populationPositiveCone_convex
#print axioms populationPositiveCone_zero
#print axioms populationDomain_closed
#print axioms populationDomain_bounded
#print axioms populationDomain_convex
#print axioms populationDomain_zero
#print axioms populationDomain_weakCompact

#print axioms populationResourceEnergy_finite_jensen
#print axioms linear_norm_convex
#print axioms populationResourceEnergy_perturbed_sublevels
#print axioms weak_quasiconvex_of_sublevels
#print axioms populationResourceEnergy_perturbed_weak

#print axioms populationPayoff_resource_weak
#print axioms populationPayoff_consumer_weak
#print axioms populationPayoff_exists_saddle

#print axioms populationGaussian_fst_memLp
#print axioms populationGaussian_snd_memLp
#print axioms populationGaussianG_ae
#print axioms populationGaussianH_ae
#print axioms populationGaussianOne_ae
#print axioms populationGaussian_fst_integral
#print axioms populationGaussian_snd_integral
#print axioms standardGaussian_second_moment
#print axioms populationGaussian_fst_second_moment
#print axioms populationGaussian_snd_second_moment
#print axioms populationGaussianG_norm
#print axioms populationGaussianH_norm
#print axioms populationGaussianOne_norm
#print axioms populationGaussianG_centered
#print axioms populationGaussianH_centered
#print axioms populationGaussianOne_feasible
#print axioms populationGaussianOne_energy
#print axioms gaussianPopulation_exists_saddle

#print axioms populationSign_measurable
#print axioms populationSign_bounds
#print axioms populationSign_mul
#print axioms populationReferenceFn_measurable
#print axioms populationReferenceFn_bounds
#print axioms populationReferenceFn_memLp
#print axioms populationReference_ae
#print axioms populationReference_positive_bounded
#print axioms populationReference_norm_bound
#print axioms populationReference_mean_bound
#print axioms populationReference_energy_finite
#print axioms populationGaussian_abs_snd_integral_pos
#print axioms populationReference_H
#print axioms populationReference_H_neg
#print axioms populationReference_feasible

#print axioms population_inner_integral_mul
#print axioms population_inner_mul_integrable
#print axioms population_inner_nonneg
#print axioms populationResourceEnergy_ge_one
#print axioms populationResourceEnergy_real_ge_one
#print axioms populationPayoff_real_eq
#print axioms populationGaussianTail_memLp
#print axioms populationGaussianTail_ae
#print axioms populationGaussianTail_positive
#print axioms populationGaussianTail_norm_sq
#print axioms populationGaussianTail_antitone
#print axioms populationGaussianTail_nat_norm_sq_limit
#print axioms populationGaussianTail_small
#print axioms populationGaussian_tail_split

#print axioms standardGaussian_positive_second_moment
#print axioms populationGaussian_positive_norm_sq
#print axioms populationGaussian_positive_correlation
#print axioms populationPositiveCone_add
#print axioms populationPositiveCone_smul
#print axioms populationGaussianOne_positive
#print axioms populationGaussian_mean_nonneg
#print axioms populationGaussian_mean_le_norm
#print axioms populationResourceEnergy_nonzero
#print axioms populationGaussian_resource_test

#print axioms populationReferenceD_pos
#print axioms populationReference_linear_bound
#print axioms populationReference_weakDisorder_upper
#print axioms populationPayoff_coe_real
#print axioms gaussianPopulation_exists_normInterior_saddle

#print axioms extendedResourceCost_ge_one
#print axioms extendedResourceCost_eq_one_iff
#print axioms populationResourceEnergy_eq_one_ae
#print axioms populationGaussian_energy_one_unique
#print axioms populationGaussianTail_nonzero
#print axioms populationGaussianTail_correlation
#print axioms gaussianPopulation_saddle_consumer_nonzero
#print axioms gaussianPopulation_saddle_H_strict

#print axioms populationResourceEnergy_integrable
#print axioms relative_log_factor_bounds
#print axioms relative_log_integrable
#print axioms relative_log_integral_derivative
#print axioms relativeDirection_memLp
#print axioms relativeDirection_ae
#print axioms relativeDirection_perturb_ae

#print axioms populationRelativeEnergy_formula
#print axioms populationRelativeEnergy_derivative
#print axioms hilbert_norm_affine_derivative
#print axioms populationRelativePayoff_derivative

#print axioms populationRelativePayoff_stationary
#print axioms gaussianPopulation_resource_coefficient_integrable
#print axioms gaussianPopulation_resource_euler

#print axioms hilbert_single_constraint_multiplier
#print axioms populationConsumerPayoff_derivative
#print axioms populationConsumer_polar

#print axioms populationPositivePart_memLp
#print axioms populationPositivePart_ae
#print axioms populationPositivePart_positive
#print axioms populationPositiveCone_polar_nonpositive
#print axioms populationPositiveCone_projection_formula
#print axioms gaussianPopulation_consumer_euler

#print axioms populationScalar_consumer_mono
#print axioms populationScalar_consumer_tail

#print axioms positive_covariance_of_ae_mono_tail
#print axioms standardGaussian_unbounded_right

#print axioms gaussianPopulation_strict_correlation_of_euler

#print axioms gaussianPopulation_euler_no_multiplier

#print axioms populationEnergy_tangent
#print axioms populationSlackCoeff_ae
#print axioms gaussianPopulation_slack_of_euler
#print axioms population_norm_support_gap
#print axioms gaussianPopulation_signed_multiplier_saddle

#print axioms populationResourceGradient_ae
#print axioms populationSignedSlackPayoff_expand
#print axioms gaussianPopulation_signed_resource_gap
#print axioms gaussianPopulation_signed_slack_saddle

#print axioms populationGaussian_graph_null
#print axioms gaussianPopulation_zero_boundary_null

#print axioms populationGaussian_mean_integral
#print axioms gaussianPopulation_resource_inner_balance
#print axioms gaussianPopulation_mass_balance
#print axioms gaussianPopulation_support_complement

#print axioms resource_ratio_sqrt_gap
#print axioms resource_ratio_tangent
#print axioms populationEnergy_ratio_gap
#print axioms population_ray_anchor_bound

#print axioms gaussianPopulation_exists_normInterior_saddle_ge_one
#print axioms gaussianPopulation_exists_signed_solution
#print axioms GaussianPopulationSolution.zero_boundary_null

#print axioms GaussianPopulationSolution.resource_gap_decomposition
#print axioms GaussianPopulationSolution.reciprocal_anchor
#print axioms GaussianPopulationSolution.forward_resource_bound

#print axioms populationSignedSlackPayoff_ball
#print axioms populationSlackCoeff_lipschitz
#print axioms populationResourceEnergy_scale_near
#print axioms populationGaussian_mean_pos

#print axioms GaussianPopulationSolution.mass_balance
#print axioms GaussianPopulationSolution.resource_mean_lt_one
#print axioms GaussianPopulationSolution.reverse_ray_test_formula

#print axioms population_slack_distance_sq_bound
#print axioms GaussianPopulationSolution.forward_slack_bound

#print axioms GaussianPopulationSolution.reverse_ray_strict_test

#print axioms GaussianPopulationSolution.reverse_ray_distance_bound

#print axioms populationSignedSlackPayoff_continuous_multiplier
#print axioms GaussianPopulationSolution.reverse_localization_sequence

#print axioms softSupport_continuous
#print axioms softSupport_le_one
#print axioms softSupport_ordered_gap
#print axioms softSupport_abs_gap
#print axioms softSupport_nat_pointwise
#print axioms populationPacking_integral
#print axioms populationPositiveIndicator_integrable
#print axioms populationSoftSupport_tendsto
#print axioms GaussianPopulationSolution.packing_complement
#print axioms GaussianPopulationSolution.packing_cutoffs_close

#print axioms standardGaussian_pdf_le_one
#print axioms standardGaussian_interval_real_le
#print axioms populationGaussian_snd_measureReal
#print axioms populationGaussian_extinction_smallball
#print axioms population_square_tail

#print axioms GaussianPopulationSolution.consumer_mean_bound
#print axioms gaussianPopulation_signed_noise_norm_uniform
#print axioms gaussianPopulation_signed_noise_uniform
#print axioms populationConstantResource_energy
#print axioms GaussianPopulationSolution.zero_disorder_energy_gap

#print axioms resourceCost_zeroDisorder_inverse_gap
#print axioms population_zero_disorder_inverse_tail
#print axioms GaussianPopulationSolution.extinction_bound
#print axioms gaussianPopulation_exists_packing_majority

#print axioms GaussianEqualMassPartition.step_memLp
#print axioms GaussianEqualMassPartition.step_ae
#print axioms GaussianEqualMassPartition.integral_array
#print axioms GaussianEqualMassPartition.inner_step
#print axioms GaussianEqualMassPartition.norm_step
#print axioms GaussianEqualMassPartition.mean_step
#print axioms GaussianEqualMassPartition.step_positive
#print axioms GaussianEqualMassPartition.integral_test
#print axioms GaussianEqualMassPartition.energy_step
#print axioms GaussianEqualMassPartition.auxiliary_payoff
#print axioms populationPayoff_noise_error

#print axioms gaussianSliceMass_mono

#print axioms gaussianSliceMass_increment

#print axioms gaussianSliceMass_continuous

#print axioms gaussianSnd_tail

#print axioms populationGaussian_exists_subset_mass

#print axioms populationGaussian_allocate_masses

#print axioms population_integral_abs_le_norm

#print axioms populationSoftSupport_integrable

#print axioms populationSoftSupport_integral_gap

#print axioms GaussianEqualMassPartition.softSupport_gap

#print axioms GaussianEqualMassPartition.complete_partial

#print axioms gaussianEqualMassPartition_exists

#print axioms GaussianEqualMassPartition.match_labels

#print axioms empiricalLabelCount_pos

#print axioms empiricalLabelCount_sum_const

#print axioms GaussianEqualMassPartition.maximal_label_match

#print axioms gaussianMatched_mass_error

#print axioms GaussianEqualMassPartition.coordinate_distance_sq

#print axioms GaussianEqualMassPartition.coordinate_match_bound

#print axioms GaussianPopulationSolution.forward_localization_sequence

#print axioms populationSoftSupport_continuous_integral

#print axioms gaussianSample_eval_law

#print axioms gaussianSample_strong_law

#print axioms gaussianSample_strong_law_countable

#print axioms gaussianSample_prefix_law

#print axioms populationSimpleApprox_pointwise

#print axioms populationSimpleApprox_error_le

#print axioms populationSimpleApprox_error_integrable

#print axioms populationSimpleApprox_error_tendsto

#print axioms populationSimpleLabel_fiber_measurable

#print axioms GaussianEqualMassPartition.simple_coordinate_error

#print axioms GaussianEqualMassPartition.approx_coordinate_error

#print axioms populationJoint_approx_bound

#print axioms gaussianSample_strong_law_fin
#print axioms gaussianSample_label_strong_law
#print axioms gaussianSample_joint_approximation

#print axioms gaussianSample_ae_all
#print axioms gaussianSample_resource_energy_floor
#print axioms gaussianSample_fields_and_positive
#print axioms empiricalResourceEnergy_scale
#print axioms gaussianSample_scaled_resource_energy
#print axioms GaussianEqualMassPartition.step_smul

#print axioms gaussianSample_joint_partition_sequence

#print axioms empiricalAuxiliaryPayoff_coeff
#print axioms GaussianEqualMassPartition.auxiliary_noise_error
#print axioms GaussianEqualMassPartition.empirical_cauchy
#print axioms GaussianEqualMassPartition.empirical_norm_smul
#print axioms GaussianEqualMassPartition.empirical_inner_smul_self
#print axioms empirical_multiplier_ball_max
#print axioms empiricalAuxiliaryPayoff_ball

#print axioms empirical_resource_floor_of_energy_tendsto
#print axioms GaussianPopulationSolution.sample_approximation
#print axioms GaussianPopulationSampleApprox.scaled_resource_feasible

#print axioms GaussianEqualMassPartition.step_slack_coeff
#print axioms GaussianEqualMassPartition.slack_coeff_error
#print axioms GaussianEqualMassPartition.forward_value_error
#print axioms GaussianPopulationSolution.forward_value_min

#print axioms GaussianPopulationSampleApprox.field_error_tendsto
#print axioms GaussianPopulationSampleApprox.forward_value_close
#print axioms populationForwardValue_tendsto
#print axioms GaussianPopulationSampleApprox.forward_test_limit
#print axioms GaussianPopulationSampleApprox.forward_localization

#print axioms populationSignedSlackPayoff_test_error
#print axioms GaussianPopulationSampleApprox.reverse_test_close
#print axioms GaussianPopulationSampleApprox.reverse_scaled_test_close

#print axioms GaussianPopulationSampleApprox.forward_uniform_lower
#print axioms GaussianPopulationSampleApprox.slack_feasible
#print axioms GaussianPopulationSampleApprox.reverse_localization

#print axioms standardGaussian_polynomial_ne_zero
#print axioms standardGaussianPi_mvPolynomial_ne_zero
#print axioms gaussianProduct_mvPolynomial_ne_zero
#print axioms affine_gaussian_matrix_det_ne_zero

#print axioms empiricalNorm_le_iff
#print axioms empiricalNorm_lt_iff
#print axioms empiricalNorm_continuous
#print axioms empiricalBall_closed
#print axioms empiricalBall_compact
#print axioms empiricalBall_convex
#print axioms empiricalResourceSet_closed
#print axioms empiricalSlackSet_closed
#print axioms empiricalResourceSet_compact
#print axioms empiricalSlackSet_compact
#print axioms empiricalResourceSet_convex
#print axioms empiricalSlackSet_convex
#print axioms empiricalBall_nonempty
#print axioms empiricalSlackSet_nonempty
#print axioms empiricalResourceSet_nonempty
#print axioms empiricalPrimalSet_compact
#print axioms empiricalPrimalSet_convex
#print axioms empiricalPrimalSet_nonempty

#print axioms flooredResourceEnergy_continuous
#print axioms flooredResourceEnergy_eq
#print axioms finitePrimaryPayoff_continuous
#print axioms finitePrimaryPayoff_eq
#print axioms resourceCost_convex_positive
#print axioms finitePrimaryPayoff_convex
#print axioms finitePrimaryPayoff_concave
#print axioms finitePrimary_saddle_exists

#print axioms GaussianPopulationSolution.forward_deterministic_gap
#print axioms GaussianPopulationSampleApprox.forward_gap
#print axioms GaussianPopulationSampleApprox.reverse_scaled_test_uniform
#print axioms GaussianPopulationSampleApprox.reverse_uniform_lower

#print axioms gaussianPairPrefix_law


#print axioms finitePreference_full_rank
#print axioms finitePrimaryPayoff_affine


#print axioms GaussianPopulationSolution.reverse_two_ray_tests
#print axioms GaussianPopulationSolution.reverse_deterministic_three_test_gap
#print axioms GaussianPopulationSolution.reverse_empirical_gap
#print axioms finitePrimary_interior_equilibrium


#print axioms compactMinmaxValue_lt_iff_row
#print axioms compactMinmaxValue_le_iff_row
#print axioms compactMinmaxValue_eq_saddle
#print axioms compactMinmaxValue_abs_le
#print axioms affineCompactMinmax_continuous
#print axioms measure_tendsto_zero_of_ae_eventually_not
#print axioms gaussianPrefix_event_tendsto_zero
#print axioms finitePrimary_floor_inactive_of_value
#print axioms packing_close_of_two_cutoffs


#print axioms euclidean_norm_eq_empirical
#print axioms normalizedGordon_forward
#print axioms gaussianProduct_neg_law
#print axioms gaussianProduct_neg_reindex_event
#print axioms normalizedGordon_reverse
#print axioms finitePrimaryPayoff_mean_eq
#print axioms finitePrimaryPayoff_noise_eq
#print axioms empiricalAuxiliaryPayoff_noise_eq


#print axioms strictRowEvent_eq_minmax
#print axioms closedRowEvent_eq_minmax
#print axioms closedRowEvent_measurable_affine
#print axioms normalizedMatrixNoise_continuous
#print axioms normalizedFieldNoise_continuous
#print axioms normalizedGordon_forward_rows
#print axioms normalizedGordon_reverse_rows
#print axioms normalizedFieldNoise_eq_sum
#print axioms normalizedFieldCoeff_continuous
#print axioms normalizedField_forward_event_measurable
#print axioms normalizedField_reverse_event_measurable


#print axioms GaussianPopulationSolution.forward_empirical_gap
#print axioms finiteAuxiliaryExtendedPayoff_prefix
#print axioms finiteMeanShift_continuous
#print axioms finiteForwardEvent_tendsto_zero
#print axioms finiteReverseEvent_tendsto_zero
#print axioms GaussianPopulationSolution.forward_global_lower_tail
#print axioms GaussianPopulationSolution.reverse_global_lower_tail


#print axioms finiteCutoffAverage_continuous
#print axioms forwardBadDomain_compact
#print axioms reverseBadDomain_compact
#print axioms GaussianEqualMassPartition.norm_distance_of_boundary
#print axioms GaussianEqualMassPartition.cutoff_distance_of_bad
#print axioms GaussianPopulationSolution.forward_bad_tail
#print axioms GaussianPopulationSolution.reverse_bad_tail
#print axioms measure_tendsto_one_of_eventual_good
#print axioms GaussianPopulationSolution.fixed_population_packing_limit
#print axioms weak_disorder_packing_standalone


end PC830Aux


open scoped BigOperators Topology
open Filter MeasureTheory ProbabilityTheory


/-- Checker-facing theorem with the original name, statement and definitions. -/
theorem pc000830_weak_disorder_packing :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧
      ∀ σ : ℝ, 0 < σ → σ < σ₀ →
        ∃ ρ : ℝ, (1 : ℝ) / 2 < ρ ∧ ρ ≤ 1 ∧
          ∀ ε : ℝ, 0 < ε →
            Tendsto (fun n : ℕ =>
                PC000830.gaussianMatrixLaw (n + 1) (PC000830.packingEvent (n + 1) σ ρ ε))
              atTop (𝓝 1) := by
  exact PC830Aux.weak_disorder_packing_standalone

#print axioms pc000830_weak_disorder_packing
