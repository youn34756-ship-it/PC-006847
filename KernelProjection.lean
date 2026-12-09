import Mathlib

open scoped BigOperators Matrix ComplexOrder
open Unitary

namespace PhysicsCommons.PC006847

noncomputable section

/-- A rank-m kernel projector for every 2m by 3m block matrix. -/
theorem exists_kernel_projector {m : ℕ}
    (B : Matrix (Fin (2*m)) (Fin 3 × Fin m) ℂ) :
    ∃ Q : Matrix (Fin 3 × Fin m) (Fin 3 × Fin m) ℂ,
      Q.IsHermitian ∧ Q * Q = Q ∧ Q.trace = (m : ℂ) ∧
      (Bᴴ * B) * Q = 0 := by
  classical
  let G := Bᴴ * B
  have hG : G.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self B
  have hrank : G.rank ≤ 2*m := by
    dsimp [G]
    rw [Matrix.rank_conjTranspose_mul_self]
    simpa using Matrix.rank_le_card_height B
  let Z := Finset.univ.filter (fun i : Fin 3 × Fin m => hG.eigenvalues i = 0)
  have hcard : m ≤ Z.card := by
    have hr := hG.rank_eq_card_non_zero_eigs
    have hs := Fintype.card_subtype_compl (fun i : Fin 3 × Fin m => hG.eigenvalues i ≠ 0)
    have hz : Fintype.card {i : Fin 3 × Fin m // ¬ hG.eigenvalues i ≠ 0} = Z.card := by
      simp [Z, Fintype.card_subtype]
    rw [hz, ← hr] at hs
    simp only [Fintype.card_prod, Fintype.card_fin] at hs
    omega
  obtain ⟨J,hJ,hJcard⟩ := Finset.exists_subset_card_eq hcard
  let U : Matrix (Fin 3 × Fin m) (Fin 3 × Fin m) ℂ := hG.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := by
    exact Unitary.coe_star_mul_self hG.eigenvectorUnitary
  have hU' : U * Uᴴ = 1 := by
    exact Unitary.coe_mul_star_self hG.eigenvectorUnitary
  let E := Matrix.diagonal (fun i : Fin 3 × Fin m => if i ∈ J then (1 : ℂ) else 0)
  let L := Matrix.diagonal (fun i : Fin 3 × Fin m => (hG.eigenvalues i : ℂ))
  have hE : Eᴴ = E := by
    ext i j
    by_cases h : i = j
    · subst j
      by_cases hi : i ∈ J <;> simp [E,hi]
    · simp [E, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]
  have hE2 : E * E = E := by
    simp only [E, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    by_cases hi : i ∈ J <;> simp [hi]
  have hEL : L * E = 0 := by
    rw [show (0 : Matrix (Fin 3 × Fin m) (Fin 3 × Fin m) ℂ) =
      Matrix.diagonal (fun _ => (0 : ℂ)) by simp]
    simp only [L,E,Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    by_cases hi : i ∈ J
    · have hz : hG.eigenvalues i = 0 := by
        simpa [Z] using hJ hi
      simp [hi,hz]
    · simp [hi]
  have htrace : E.trace = (m : ℂ) := by
    simp [E, Matrix.trace_diagonal, Finset.sum_boole, hJcard]
  have hspec : G = U * L * Uᴴ := by
    change G = U * L * star U
    simpa only [conjStarAlgAut_apply, U, L, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hG.spectral_theorem
  let Q := U * E * Uᴴ
  have hQ : Q.IsHermitian := by
    change (U * E * Uᴴ)ᴴ = U * E * Uᴴ
    simp [Matrix.conjTranspose_mul, hE, Matrix.mul_assoc]
  refine ⟨Q,hQ,?_,?_,?_⟩
  · dsimp [Q]
    calc
      U * E * Uᴴ * (U * E * Uᴴ) = U * E * (Uᴴ * U) * E * Uᴴ := by noncomm_ring
      _ = U * E * Uᴴ := by rw [hU, mul_one, mul_assoc U E E, hE2]
  · dsimp [Q]
    rw [Matrix.trace_mul_cycle, hU, one_mul, htrace]
  · change G * Q = 0
    rw [hspec]
    dsimp [Q]
    calc
      U * L * Uᴴ * (U * E * Uᴴ) = U * L * (Uᴴ * U) * E * Uᴴ := by noncomm_ring
      _ = 0 := by rw [hU, mul_one, mul_assoc U L E, hEL, mul_zero, zero_mul]

#print axioms exists_kernel_projector

end
end PhysicsCommons.PC006847
