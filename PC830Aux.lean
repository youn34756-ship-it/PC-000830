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
  simp [nsmul_eq_mul, hm]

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

#print axioms total_balance
#print axioms total_abundance_bound
#print axioms zero_disorder_equilibrium
#print axioms zero_disorder_packing

end PC830Aux
