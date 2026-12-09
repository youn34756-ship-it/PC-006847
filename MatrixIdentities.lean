import Mathlib

open scoped BigOperators Matrix

namespace PhysicsCommons.PC006847.MatrixIdentities

noncomputable section
variable {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]

/-- Swap the system labels, without swapping either bath label. -/
def sysTranspose (M : Matrix (Fin 3 × b) (Fin 3 × a) ℂ) :
    Matrix (Fin 3 × b) (Fin 3 × a) ℂ :=
  fun i j => M (j.1,i.2) (i.1,j.2)

/-- Unnormalized partial trace over the three-dimensional system. -/
def partialTrace (M : Matrix (Fin 3 × a) (Fin 3 × b) ℂ) :
    Matrix a b ℂ :=
  fun i j => ∑ s : Fin 3, M (s,i) (s,j)

@[simp] theorem sysTranspose_involutive
    (M : Matrix (Fin 3 × b) (Fin 3 × a) ℂ) :
    sysTranspose (sysTranspose M) = M := by
  ext i j
  rfl

@[simp] theorem partialTrace_sysTranspose
    (M : Matrix (Fin 3 × a) (Fin 3 × b) ℂ) :
    partialTrace (sysTranspose M) = partialTrace M := by
  rfl

/-- A stronger form of the partial-trace identity used for the projection square. -/
theorem partialTrace_mul_sysTranspose
    (M : Matrix (Fin 3 × a) (Fin 3 × b) ℂ)
    (N : Matrix (Fin 3 × b) (Fin 3 × c) ℂ) :
    partialTrace (sysTranspose M * sysTranspose N) = partialTrace (M * N) := by
  classical
  ext i j
  simp only [partialTrace, Matrix.mul_apply, sysTranspose, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem partialTrace_projection_square
    (Q : Matrix (Fin 3 × a) (Fin 3 × a) ℂ) (hQ : Q * Q = Q) :
    partialTrace (sysTranspose Q * sysTranspose Q) = partialTrace Q := by
  rw [partialTrace_mul_sysTranspose, hQ]

theorem trace_partialTrace (M : Matrix (Fin 3 × a) (Fin 3 × a) ℂ) :
    Matrix.trace (partialTrace M) = Matrix.trace M := by
  classical
  simp only [Matrix.trace, Matrix.diag, partialTrace, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem trace_mul_sysTranspose
    (M : Matrix (Fin 3 × a) (Fin 3 × b) ℂ)
    (N : Matrix (Fin 3 × b) (Fin 3 × a) ℂ) :
    Matrix.trace (sysTranspose M * sysTranspose N) = Matrix.trace (M * N) := by
  rw [← trace_partialTrace, partialTrace_mul_sysTranspose, trace_partialTrace]

def skewPart (V : Matrix (Fin 3 × b) (Fin 3 × a) ℂ) :
    Matrix (Fin 3 × b) (Fin 3 × a) ℂ :=
  fun i j => (V i j - sysTranspose V i j)/2

theorem skewPart_anti (V : Matrix (Fin 3 × b) (Fin 3 × a) ℂ) :
    sysTranspose (skewPart V) = -skewPart V := by
  ext i j
  simp only [sysTranspose, skewPart, Matrix.neg_apply]
  ring

theorem skewPart_diag (V : Matrix (Fin 3 × b) (Fin 3 × a) ℂ)
    (i : Fin 3) (x : b) (y : a) : skewPart V (i,x) (i,y) = 0 := by
  simp [skewPart, sysTranspose]

/-- Blocks indexed by the omitted system label. -/
def blocks (V : Matrix (Fin 3 × b) (Fin 3 × a) ℂ) :
    Matrix b (Fin 3 × a) ℂ :=
  fun x j =>
    if j.1 = 0 then skewPart V (1,x) (2,j.2)
    else if j.1 = 1 then skewPart V (2,x) (0,j.2)
    else skewPart V (0,x) (1,j.2)

/-- I_3 tensor T. -/
def bathLift (T : Matrix a a ℂ) : Matrix (Fin 3 × a) (Fin 3 × a) ℂ :=
  fun i j => if i.1 = j.1 then T i.2 j.2 else 0

/-- Recover every skew block from the three independent blocks. -/
theorem skewPart_blocks (V : Matrix (Fin 3 × b) (Fin 3 × a) ℂ)
    (i j : Fin 3) (x : b) (y : a) :
    skewPart V (i,x) (j,y) =
      if i = j then 0 else
      if i = 0 ∧ j = 1 then blocks V x (2,y) else
      if i = 1 ∧ j = 2 then blocks V x (0,y) else
      if i = 2 ∧ j = 0 then blocks V x (1,y) else
      if i = 1 ∧ j = 0 then -blocks V x (2,y) else
      if i = 2 ∧ j = 1 then -blocks V x (0,y) else -blocks V x (1,y) := by
  fin_cases i <;> fin_cases j <;> simp [blocks, skewPart, sysTranspose] <;> ring

/-- The Gram identity at the core of the dimension-independent estimate. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem skew_gram_identity (V : Matrix (Fin 3 × b) (Fin 3 × a) ℂ) :
    (skewPart V)ᴴ * skewPart V =
      bathLift (partialTrace ((blocks V)ᴴ * blocks V)) -
        sysTranspose ((blocks V)ᴴ * blocks V) := by
  classical
  ext i j
  rcases i with ⟨i,x⟩
  rcases j with ⟨j,y⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sub_apply,
    Fintype.sum_prod_type, partialTrace, sysTranspose, bathLift]
  simp only [Fin.sum_univ_three, skewPart_blocks]
  fin_cases i <;> fin_cases j <;>
    simp [Finset.sum_neg_distrib, star_neg] <;> abel

#print axioms partialTrace_mul_sysTranspose
#print axioms trace_mul_sysTranspose
#print axioms skew_gram_identity
end
end PhysicsCommons.PC006847.MatrixIdentities
