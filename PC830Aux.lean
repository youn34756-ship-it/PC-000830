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

#print axioms total_balance

end PC830Aux
