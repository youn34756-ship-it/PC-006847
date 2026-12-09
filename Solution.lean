import Mathlib



open scoped BigOperators Matrix

/-
PC-006847: independent partial formalization. No official checker pass
is claimed. The remaining task is the uniform matrix bound (see proof.md).
-/
namespace PhysicsCommons.PC006847

noncomputable section

abbrev OneBitDilation (m : ℕ) :=
  Matrix (Fin 3 × Fin (2 * m)) (Fin 3 × Fin m) ℂ

def symmetricWeight {m : ℕ} (V : OneBitDilation m) : ℝ :=
  (∑ i : Fin 3, ∑ j : Fin 3, ∑ b : Fin (2 * m), ∑ a : Fin m,
      Complex.normSq ((V (i, b) (j, a) + V (j, b) (i, a)) / 2)) / (3 * (m : ℝ))

def oneBitSymmetricWeights : Set ℝ :=
  {p | ∃ (m : ℕ) (V : OneBitDilation m), 0 < m ∧ Vᴴ * V = 1 ∧ p = symmetricWeight V}

def candidate : ℝ := (3 - 2 * Real.sqrt 2) / 6

def cstar : ℝ := 3 - 2 * Real.sqrt 2

private theorem sqrt_two_sq : (Real.sqrt 2)^2 = 2 :=
  Real.sq_sqrt (by norm_num)

private theorem sqrt_two_lt_ten_sevenths : Real.sqrt 2 < 10 / 7 := by
  have hn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  by_contra! h
  have hp := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ Real.sqrt 2 + 10 / 7 by linarith)
  nlinarith [sqrt_two_sq]

theorem candidate_beats_record : (1 / 23328 : ℝ) < candidate := by
  unfold candidate
  linarith [sqrt_two_lt_ten_sevenths]

theorem cstar_bounds : 0 < cstar ∧ cstar < 1 / 3 := by
  have hn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hlo : (4 / 3 : ℝ) < Real.sqrt 2 := by
    by_contra! h
    have hp := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 4 / 3 + Real.sqrt 2 by linarith)
    nlinarith [sqrt_two_sq]
  unfold cstar
  constructor <;> linarith [sqrt_two_lt_ten_sevenths]

theorem tangent_identity (c r : ℝ) (hc : 0 < c) (hc' : c < 1/3)
    (hr : 0 ≤ r) (hr' : r ≤ 3) :
    1/(1-c) + c*(r-1)/(1-c)^2 - (1-(r-1)^2/4)/(1-c*r) =
      (1+c)*(1-3*c)*(r-1)^2/(4*(1-c)^2*(1-c*r)) := by
  have h1 : 0 < 1-c := by linarith
  have h2 : 0 < 1-c*r := by nlinarith [mul_nonneg (le_of_lt hc) (sub_nonneg.mpr hr')]
  field_simp [ne_of_gt h1, ne_of_gt h2] <;> ring

theorem tangent_bound (c r : ℝ) (hc : 0 < c) (hc' : c < 1/3)
    (hr : 0 ≤ r) (hr' : r ≤ 3) :
    (1-(r-1)^2/4)/(1-c*r) ≤ 1/(1-c) + c*(r-1)/(1-c)^2 := by
  have h1 : 0 < 1-c := by linarith
  have h2 : 0 < 1-c*r := by nlinarith [mul_nonneg (le_of_lt hc) (sub_nonneg.mpr hr')]
  have h3 : 0 < 1-3*c := by linarith
  apply sub_nonneg.mp
  rw [tangent_identity c r hc hc' hr hr']
  positivity

theorem summed_tangent {m : ℕ} (r : Fin m → ℝ) (c : ℝ)
    (hc : 0 < c) (hc' : c < 1/3)
    (hr : ∀ a, 0 ≤ r a ∧ r a ≤ 3) (hs : ∑ a, r a = (m : ℝ)) :
    (∑ a, (1-(r a-1)^2/4)/(1-c*r a)) ≤ (m : ℝ)/(1-c) := by
  calc
    _ ≤ ∑ a : Fin m, (1/(1-c) + c*(r a-1)/(1-c)^2) :=
      Finset.sum_le_sum (fun a _ => tangent_bound c (r a) hc hc' (hr a).1 (hr a).2)
    _ = (m : ℝ)/(1-c) := by
      have hz : (∑ a : Fin m, (r a - 1)) = 0 := by
        rw [Finset.sum_sub_distrib, hs]
        simp
      calc
        _ = (∑ a : Fin m, (1/(1-c) : ℝ)) +
              ∑ a : Fin m, (c/(1-c)^2)*(r a-1) := by
          rw [Finset.sum_add_distrib]
          congr 1
          apply Finset.sum_congr rfl
          intro a _
          ring
        _ = _ := by
          rw [← Finset.mul_sum, hz]
          simp <;> ring

/- The scalar completion of the square used on each real/imaginary
   coordinate of the Hilbert--Schmidt estimate. -/
theorem weighted_square (b t x y : ℝ) (hb : 0 < b) :
    -b*y^2 - 2*t*x*y ≤ t^2*x^2/b := by
  apply (le_div_iff₀ hb).2
  nlinarith [sq_nonneg (b*y+t*x)]

theorem cstar_value :
    1/(1-cstar) + 2/(1+cstar) = 3/2 + Real.sqrt 2 := by
  obtain ⟨hc,hc'⟩ := cstar_bounds
  have h₁ : 1-cstar ≠ 0 := by linarith
  have h₂ : 1+cstar ≠ 0 := by linarith
  have ha : 1/(1-cstar) = (1+Real.sqrt 2)/2 := by
    apply (div_eq_iff h₁).2
    unfold cstar
    nlinarith [sqrt_two_sq]
  have hb : 2/(1+cstar) = 1+Real.sqrt 2/2 := by
    apply (div_eq_iff h₂).2
    unfold cstar
    nlinarith [sqrt_two_sq]
  rw [ha,hb]
  ring

/-- Scalar part of the uniform estimate; the matrix-to-scalar
    reduction is not assumed to have been formalized. -/
theorem scalar_global_bound {m : ℕ} (a c : ℝ) (r : Fin m → ℝ)
    (hc : 0 < c) (hc' : c < 1/3)
    (hr : ∀ j, 0 ≤ r j ∧ r j ≤ 3)
    (hs : ∑ j, r j = (m : ℝ))
    (ha : a ≤ 3*(m:ℝ)/(1+c)+2*c*m/(1+c)^2+
      (4*c^2/(1+c)^2)*(∑ j, (1-(r j-1)^2/4)/(1-c*r j))) :
    a ≤ (m:ℝ)*(1/(1-c)+2/(1+c)) := by
  have h₁ : 1-c ≠ 0 := by linarith
  have h₂ : 1+c ≠ 0 := by linarith
  have h := mul_le_mul_of_nonneg_left (summed_tangent r c hc hc' hr hs)
    (show 0 ≤ 4*c^2/(1+c)^2 by positivity)
  calc
    _ ≤ 3*(m:ℝ)/(1+c)+2*c*m/(1+c)^2+
        (4*c^2/(1+c)^2)*((m:ℝ)/(1-c)) := by linarith
    _ = _ := by field_simp [h₁,h₂] <;> ring

def realWitness (i : Fin 3 × Fin 2) (j : Fin 3 × Fin 1) : ℝ :=
  if i.1 = 0 ∧ i.2 = 1 ∧ j.1 = 2 then -Real.sqrt 2 / 2
  else if i.1 = 1 ∧ i.2 = 0 ∧ j.1 = 2 then Real.sqrt 2 / 2
  else if i.1 = 2 ∧ i.2 = 0 ∧ j.1 = 1 then -1
  else if i.1 = 2 ∧ i.2 = 1 ∧ j.1 = 0 then 1
  else 0

def explicitWitness : OneBitDilation 1 := fun i j => (realWitness i j : ℂ)

private theorem realWitness_inner (i j : Fin 3 × Fin 1) :
    (∑ k : Fin 3 × Fin 2, realWitness k i * realWitness k j) =
      if i = j then 1 else 0 := by
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    norm_num [realWitness, Fintype.sum_prod_type, Fin.sum_univ_succ] <;>
    nlinarith [sqrt_two_sq]

theorem explicitWitness_isometry : explicitWitnessᴴ * explicitWitness = 1 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  calc
    _ = ((∑ k : Fin 3 × Fin 2, realWitness k i * realWitness k j : ℝ) : ℂ) := by
      simp only [Matrix.conjTranspose_apply, explicitWitness, Complex.star_def,
        Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul]
    _ = _ := by
      rw [realWitness_inner]
      by_cases h : i = j <;> simp [Matrix.one_apply, h]

private theorem normSq_avg_real (x y : ℝ) :
    Complex.normSq (((x : ℂ) + (y : ℂ)) / 2) = ((x+y)/2)^2 := by
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  rw [← Complex.ofReal_add, h2, ← Complex.ofReal_div, Complex.normSq_ofReal]
  ring

theorem explicitWitness_weight : symmetricWeight explicitWitness = candidate := by
  unfold symmetricWeight explicitWitness
  simp only [normSq_avg_real]
  norm_num [realWitness, Fin.sum_univ_succ, candidate] <;>
    nlinarith [sqrt_two_sq]

theorem candidate_mem : candidate ∈ oneBitSymmetricWeights := by
  exact ⟨1, explicitWitness, by decide, explicitWitness_isometry, explicitWitness_weight.symm⟩

/-- Conditional assembly only: the hypothesis remains to be proved. -/
theorem minimum_of_uniform_bound
    (h : ∀ (m : ℕ) (V : OneBitDilation m), 0 < m → Vᴴ * V = 1 →
        candidate ≤ symmetricWeight V) :
    ∃ p : ℝ, (1 / 23328 : ℝ) < p ∧ IsLeast oneBitSymmetricWeights p := by
  refine ⟨candidate, candidate_beats_record, candidate_mem, ?_⟩
  intro p hp
  obtain ⟨m,V,hm,hV,rfl⟩ := hp
  exact h m V hm hV

#print axioms candidate_beats_record
#print axioms candidate_mem
#print axioms minimum_of_uniform_bound

end
end PhysicsCommons.PC006847


open scoped BigOperators Matrix ComplexOrder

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

/-- The inverse of the three independent skew block extraction. -/
def skewFromBlocks (B : Matrix b (Fin 3 × a) ℂ) :
    Matrix (Fin 3 × b) (Fin 3 × a) ℂ :=
  fun i j =>
    if i.1 = j.1 then 0 else
    if i.1 = 0 ∧ j.1 = 1 then B i.2 (2,j.2) else
    if i.1 = 1 ∧ j.1 = 2 then B i.2 (0,j.2) else
    if i.1 = 2 ∧ j.1 = 0 then B i.2 (1,j.2) else
    if i.1 = 1 ∧ j.1 = 0 then -B i.2 (2,j.2) else
    if i.1 = 2 ∧ j.1 = 1 then -B i.2 (0,j.2) else -B i.2 (1,j.2)

theorem skewPart_eq_fromBlocks (V : Matrix (Fin 3 × b) (Fin 3 × a) ℂ) :
    skewPart V = skewFromBlocks (blocks V) := by
  ext i j
  exact skewPart_blocks V i.1 j.1 i.2 j.2

set_option maxHeartbeats 3000000 in
theorem fromBlocks_gram (B : Matrix b (Fin 3 × a) ℂ) :
    (skewFromBlocks B)ᴴ * skewFromBlocks B =
      bathLift (partialTrace (Bᴴ * B)) - sysTranspose (Bᴴ * B) := by
  classical
  ext i j
  rcases i with ⟨i,x⟩
  rcases j with ⟨j,y⟩
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sub_apply,
      Fintype.sum_prod_type, Fin.sum_univ_three, partialTrace, sysTranspose,
      bathLift, skewFromBlocks, Finset.sum_neg_distrib, star_neg] <;> abel

section LiftTrace

variable [DecidableEq a]

@[simp] theorem bathLift_one :
    bathLift (1 : Matrix a a ℂ) = 1 := by
  ext i j
  rcases i with ⟨i,x⟩
  rcases j with ⟨j,y⟩
  by_cases h : i = j <;> simp [bathLift, Matrix.one_apply, h]

@[simp] theorem bathLift_add (A B : Matrix a a ℂ) :
    bathLift (A+B) = bathLift A + bathLift B := by
  ext i j
  by_cases h : i.1 = j.1 <;> simp [bathLift,h]

@[simp] theorem bathLift_sub (A B : Matrix a a ℂ) :
    bathLift (A-B) = bathLift A - bathLift B := by
  ext i j
  by_cases h : i.1 = j.1 <;> simp [bathLift,h]

@[simp] theorem bathLift_smul (t : ℝ) (A : Matrix a a ℂ) :
    bathLift (t • A) = t • bathLift A := by
  ext i j
  by_cases h : i.1 = j.1 <;> simp [bathLift,h]

@[simp] theorem bathLift_adjoint (A : Matrix a a ℂ) :
    (bathLift A)ᴴ = bathLift Aᴴ := by
  ext i j
  by_cases h : i.1 = j.1
  · simp [bathLift,h,Matrix.conjTranspose_apply]
  · simp [bathLift,h,Ne.symm h,Matrix.conjTranspose_apply]

@[simp] theorem bathLift_mul (A B : Matrix a a ℂ) :
    bathLift A * bathLift B = bathLift (A*B) := by
  classical
  ext i j
  rcases i with ⟨i,x⟩
  rcases j with ⟨j,y⟩
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,bathLift,Fintype.sum_prod_type,Fin.sum_univ_three]

@[simp] theorem partialTrace_add (A B : Matrix (Fin 3 × a) (Fin 3 × a) ℂ) :
    partialTrace (A+B) = partialTrace A + partialTrace B := by
  ext i j
  simp [partialTrace,Finset.sum_add_distrib]

@[simp] theorem partialTrace_sub (A B : Matrix (Fin 3 × a) (Fin 3 × a) ℂ) :
    partialTrace (A-B) = partialTrace A - partialTrace B := by
  ext i j
  simp [partialTrace,Finset.sum_sub_distrib]

@[simp] theorem partialTrace_smul (t : ℝ) (A : Matrix (Fin 3 × a) (Fin 3 × a) ℂ) :
    partialTrace (t • A) = t • partialTrace A := by
  ext i j
  simp [partialTrace,Finset.smul_sum]

@[simp] theorem partialTrace_bathLift (T : Matrix a a ℂ) :
    partialTrace (bathLift T) = (3 : ℝ) • T := by
  ext i j
  simp [partialTrace,bathLift,Fin.sum_univ_three] <;> ring

@[simp] theorem partialTrace_one :
    partialTrace (1 : Matrix (Fin 3 × a) (Fin 3 × a) ℂ) = (3 : ℝ) • (1 : Matrix a a ℂ) := by
  rw [← bathLift_one,partialTrace_bathLift]

theorem partialTrace_mul_bathLift (M : Matrix (Fin 3 × a) (Fin 3 × a) ℂ)
    (T : Matrix a a ℂ) :
    partialTrace (M * bathLift T) = partialTrace M * T := by
  classical
  ext i j
  simp [partialTrace,bathLift,Matrix.mul_apply,Fintype.sum_prod_type,
    Fin.sum_univ_three,add_mul,Finset.sum_add_distrib]

theorem partialTrace_bathLift_mul (T : Matrix a a ℂ)
    (M : Matrix (Fin 3 × a) (Fin 3 × a) ℂ) :
    partialTrace (bathLift T * M) = T * partialTrace M := by
  classical
  ext i j
  simp [partialTrace,bathLift,Matrix.mul_apply,Fintype.sum_prod_type,
    Fin.sum_univ_three,mul_add,Finset.sum_add_distrib]

theorem trace_bathLift_mul (T : Matrix a a ℂ)
    (M : Matrix (Fin 3 × a) (Fin 3 × a) ℂ) :
    (bathLift T * M).trace = (T * partialTrace M).trace := by
  rw [← trace_partialTrace,partialTrace_bathLift_mul]

theorem trace_mul_bathLift (M : Matrix (Fin 3 × a) (Fin 3 × a) ℂ)
    (T : Matrix a a ℂ) :
    (M * bathLift T).trace = (partialTrace M * T).trace := by
  rw [← trace_partialTrace,partialTrace_mul_bathLift]

theorem partialTrace_posSemidef (M : Matrix (Fin 3 × a) (Fin 3 × a) ℂ)
    (hM : M.PosSemidef) : (partialTrace M).PosSemidef := by
  classical
  have h : partialTrace M = ∑ s : Fin 3,
      M.submatrix (fun i : a => (s,i)) (fun i : a => (s,i)) := by
    ext i j
    simp [partialTrace,Matrix.sum_apply,Matrix.submatrix_apply]
  rw [h]
  exact Matrix.posSemidef_sum _ (fun s _ => hM.submatrix _)

theorem reduction_of_projection
    (Q : Matrix (Fin 3 × a) (Fin 3 × a) ℂ)
    (hQ : Q.IsHermitian) (hQ2 : Q*Q=Q) :
    (bathLift (partialTrace Q) - sysTranspose Q).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (skewFromBlocks Q)
  rw [fromBlocks_gram,hQ.eq,hQ2] at h
  exact h

end LiftTrace

#print axioms fromBlocks_gram
#print axioms partialTrace_bathLift_mul
#print axioms reduction_of_projection

#print axioms partialTrace_mul_sysTranspose
#print axioms trace_mul_sysTranspose
#print axioms skew_gram_identity
end
end PhysicsCommons.PC006847.MatrixIdentities


open scoped BigOperators Matrix ComplexOrder

namespace PhysicsCommons.PC006847.TraceEstimate

noncomputable section
variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]

def trR (M : Matrix n n ℂ) : ℝ := M.trace.re

@[simp] theorem trR_add (A B : Matrix n n ℂ) :
    trR (A+B) = trR A + trR B := by simp [trR, Matrix.trace_add]

@[simp] theorem trR_sub (A B : Matrix n n ℂ) :
    trR (A-B) = trR A - trR B := by simp [trR, Matrix.trace_sub]

@[simp] theorem trR_smul (t : ℝ) (A : Matrix n n ℂ) :
    trR (t • A) = t * trR A := by
  simp [trR, Matrix.trace_smul, Complex.real_smul]

@[simp] theorem trR_one : trR (1 : Matrix n n ℂ) = (Fintype.card n : ℝ) := by
  simp [trR, Matrix.trace_one]

@[simp] theorem trR_zero : trR (0 : Matrix n n ℂ) = 0 := by
  simp [trR]

@[simp] theorem trR_adjoint (A : Matrix n n ℂ) :
    trR Aᴴ = trR A := by simp [trR, Matrix.trace_conjTranspose, Complex.star_def]

theorem trR_mul_comm (A : Matrix n p ℂ) (B : Matrix p n ℂ) :
    trR (A*B) = trR (B*A) := by rw [trR,trR,Matrix.trace_mul_comm]

theorem trR_cross (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (X Y : Matrix p n ℂ) :
    trR (H*(Xᴴ*Y)) = trR (H*(Yᴴ*X)) := by
  calc
    _ = trR ((H*(Xᴴ*Y))ᴴ) := (trR_adjoint _).symm
    _ = trR ((Yᴴ*X)*H) := by simp [Matrix.conjTranspose_mul,hH.eq]
    _ = _ := trR_mul_comm _ _

theorem trR_psd_nonneg (T : Matrix n n ℂ) (hT : T.PosSemidef) : 0 ≤ trR T :=
  (Complex.nonneg_iff.mp hT.trace_nonneg).1

theorem trR_weighted_nonneg (T : Matrix n n ℂ) (hT : T.PosSemidef)
    (X : Matrix p n ℂ) : 0 ≤ trR (T*(Xᴴ*X)) := by
  classical
  have h := trR_psd_nonneg (X*T*Xᴴ) (hT.mul_mul_conjTranspose_same X)
  calc
    0 ≤ trR (X*T*Xᴴ) := h
    _ = trR (X*(T*Xᴴ)) := by rw [Matrix.mul_assoc]
    _ = trR ((T*Xᴴ)*X) := trR_mul_comm _ _
    _ = _ := by rw [Matrix.mul_assoc]

/-- The weighted completion of the square, with a genuinely arbitrary bath. -/
theorem weighted_matrix_square (V Z : Matrix p n ℂ) (K T U : Matrix n n ℂ)
    (t : ℝ) (hV : Vᴴ*V=1) (hK : K.IsHermitian) (hU : U.IsHermitian)
    (hT : T.PosSemidef) (hTU : T*U=1) :
    -trR (T*(Zᴴ*Z)) - 2*t*trR (K*(Vᴴ*Z)) ≤ t^2*trR (U*(K*K)) := by
  let W := V*K*U
  have hz : T*(Wᴴ*Z) = K*(Vᴴ*Z) := by
    dsimp [W]
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hU.eq,hK.eq]
    calc
      _ = (T*U)*K*Vᴴ*Z := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hTU,one_mul]; simp only [Matrix.mul_assoc]
  have hc : trR (T*(Zᴴ*W)) = trR (K*(Vᴴ*Z)) := by
    rw [trR_cross T hT.isHermitian Z W,hz]
  have hww : T*(Wᴴ*W) = (K*K)*U := by
    dsimp [W]
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hU.eq,hK.eq]
    calc
      _ = (T*U)*K*(Vᴴ*V)*K*U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hTU,hV,one_mul,mul_one]
  have hp := trR_weighted_nonneg T hT (Z+t • W)
  simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,star_trivial,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    trR_add,trR_smul] at hp
  rw [hc,hz,hww,trR_mul_comm (K*K) U] at hp
  nlinarith

/-- The first quadratic expansion for the skew part, after separating its
    isometric component. All hypotheses are exact matrix or trace equalities. -/
theorem shifted_trace_identity (V A : Matrix p n ℂ) (H K : Matrix n n ℂ)
    (c s : ℝ) (hcs : s*(1+c)=1) (hV : Vᴴ*V=1)
    (hH : H.IsHermitian) (hK : K.IsHermitian)
    (hKH : H=K+(1/2 : ℝ) • 1)
    (horth : trR (Vᴴ*A) = trR (Aᴴ*A))
    (hzero : trR (H*(Aᴴ*A))=0) :
    let D : Matrix n n ℂ := 1+(2*c) • H
    let Z := A-s • V
    trR (Aᴴ*A) =
      s*(Fintype.card n : ℝ) - 2*c*s^2*trR K -
      4*c*s*trR (K*(Vᴴ*Z)) - trR (D*(Zᴴ*Z)) := by
  dsimp only
  have hcross : trR (Vᴴ*A) = trR (Aᴴ*V) := by
    calc
      _ = trR ((Vᴴ*A)ᴴ) := (trR_adjoint _).symm
      _ = _ := by simp [Matrix.conjTranspose_mul]
  have hcrossH := trR_cross H hH V A
  have hcrossK := trR_cross K hK V A
  have hHA : trR (H*(Vᴴ*A)) = trR (K*(Vᴴ*A)) + (1/2)*trR (Vᴴ*A) := by
    rw [hKH,Matrix.add_mul,Matrix.smul_mul,one_mul,trR_add,trR_smul]
  have htrH : trR H = trR K + (1/2)*(Fintype.card n : ℝ) := by
    rw [hKH,trR_add,trR_smul,trR_one]
  simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,star_trivial,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,one_mul,trR_add,trR_sub,trR_smul,hV,
    trR_one,mul_one,hzero]
  rw [← hcross,← hcrossH,hHA,htrH,horth]
  have hs : s^2*(1+c)=s := by linear_combination s*hcs
  nlinarith [hcs,hs, congrArg (fun x : ℝ => x*trR (Aᴴ*A)) hcs,
    congrArg (fun x : ℝ => x*(Fintype.card n : ℝ)) hs]

#print axioms weighted_matrix_square
#print axioms shifted_trace_identity

end
end PhysicsCommons.PC006847.TraceEstimate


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


open scoped BigOperators Matrix ComplexOrder
open Unitary
open PhysicsCommons.PC006847.MatrixIdentities
open PhysicsCommons.PC006847.TraceEstimate

namespace PhysicsCommons.PC006847
noncomputable section
abbrev Bath (m : ℕ) := Matrix (Fin m) (Fin m) ℂ
abbrev SysBath (m : ℕ) := Matrix (Fin 3 × Fin m) (Fin 3 × Fin m) ℂ

def dualH {m : ℕ} (Q : SysBath m) : SysBath m :=
  (1/2 : ℝ) • bathLift (partialTrace Q) - sysTranspose Q

def dualK {m : ℕ} (Q : SysBath m) : SysBath m :=
  dualH Q - (1/2 : ℝ) • 1

theorem sysTranspose_adjoint {a b : Type*}
    (X : Matrix (Fin 3 × a) (Fin 3 × b) ℂ) :
    (sysTranspose X)ᴴ = sysTranspose Xᴴ := by
  ext i j
  rfl

theorem partialTrace_adjoint {a : Type*}
    (X : Matrix (Fin 3 × a) (Fin 3 × a) ℂ) :
    (partialTrace X)ᴴ = partialTrace Xᴴ := by
  ext i j
  simp [partialTrace, Matrix.conjTranspose_apply, star_sum]

theorem skewPart_formula {a b : Type*}
    (V : Matrix (Fin 3 × b) (Fin 3 × a) ℂ) :
    skewPart V = (1/2 : ℝ) • (V-sysTranspose V) := by
  ext i j
  simp [skewPart,Complex.real_smul]
  ring

theorem skewPart_orthogonal {m : ℕ} (V : OneBitDilation m) :
    trR (Vᴴ * skewPart V) = trR ((skewPart V)ᴴ * skewPart V) := by
  have hnorm : trR ((sysTranspose V)ᴴ * sysTranspose V) = trR (Vᴴ*V) := by
    rw [sysTranspose_adjoint,trR,trace_mul_sysTranspose]
    rfl
  have hcross : trR ((sysTranspose V)ᴴ*V) = trR (Vᴴ*sysTranspose V) := by
    calc
      _ = trR (((sysTranspose V)ᴴ*V)ᴴ) := (trR_adjoint _).symm
      _ = _ := by simp [Matrix.conjTranspose_mul]
  rw [skewPart_formula]
  simp only [Matrix.conjTranspose_smul,star_trivial,Matrix.conjTranspose_sub,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,trR_sub,trR_smul]
  rw [hnorm,hcross]
  ring

private theorem hsumRe {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  change Complex.reLm (∑ i ∈ s, f i) = ∑ i ∈ s, Complex.reLm (f i)
  exact map_sum Complex.reLm f s

theorem symmetricWeight_complement {m : ℕ} (V : OneBitDilation m) (hm : 0 < m)
    (hV : Vᴴ*V=1) :
    symmetricWeight V = 1-trR ((skewPart V)ᴴ*skewPart V)/(3*(m:ℝ)) := by
  let S : OneBitDilation m := (1/2 : ℝ) • (V+sysTranspose V)
  have hentry (i j : Fin 3) (b : Fin (2*m)) (a : Fin m) :
      S (i,b) (j,a) = (V (i,b) (j,a) + V (j,b) (i,a))/2 := by
    simp [S,sysTranspose,Complex.real_smul]
    ring
  have hnormEntry (z : ℂ) : (star z * z).re = Complex.normSq z := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  have hsum : symmetricWeight V = trR (Sᴴ*S)/(3*(m:ℝ)) := by
    unfold symmetricWeight trR
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, hsumRe, starRingEnd_apply, hnormEntry, hentry]
    let f (i j : Fin 3) (b : Fin (2*m)) (a : Fin m) :=
      Complex.normSq ((V (i,b) (j,a) + V (j,b) (i,a))/2)
    change (∑ i, ∑ j, ∑ b, ∑ a, f i j b a) =
      ∑ j, ∑ a, ∑ i, ∑ b, f i j b a
    calc
      _ = ∑ j, ∑ i, ∑ b, ∑ a, f i j b a := Finset.sum_comm
      _ = ∑ j, ∑ i, ∑ a, ∑ b, f i j b a := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        exact Finset.sum_comm
  have hnorm : trR ((sysTranspose V)ᴴ * sysTranspose V) = trR (Vᴴ*V) := by
    rw [sysTranspose_adjoint,trR,trace_mul_sysTranspose]
    rfl
  have hcross : trR ((sysTranspose V)ᴴ*V) = trR (Vᴴ*sysTranspose V) := by
    calc
      _ = trR (((sysTranspose V)ᴴ*V)ᴴ) := (trR_adjoint _).symm
      _ = _ := by simp [Matrix.conjTranspose_mul]
  have htotal : trR (Sᴴ*S)+trR ((skewPart V)ᴴ*skewPart V) = 3*(m:ℝ) := by
    rw [skewPart_formula]
    dsimp [S]
    simp only [Matrix.conjTranspose_smul,star_trivial,Matrix.conjTranspose_add,
      Matrix.conjTranspose_sub,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,
      Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,trR_add,trR_sub,trR_smul,hnorm,hcross,hV,trR_one,
      Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [hsum]
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  field_simp [hm']
  linarith

theorem dualH_hermitian {m : ℕ} (Q : SysBath m) (hQ : Q.IsHermitian) :
    (dualH Q).IsHermitian := by
  change (dualH Q)ᴴ = dualH Q
  simp [dualH,Matrix.conjTranspose_smul,partialTrace_adjoint,sysTranspose_adjoint,hQ.eq]

theorem dualK_hermitian {m : ℕ} (Q : SysBath m) (hQ : Q.IsHermitian) :
    (dualK Q).IsHermitian := by
  change (dualK Q)ᴴ = dualK Q
  simp [dualK,Matrix.conjTranspose_smul,(dualH_hermitian Q hQ).eq]

theorem dualH_partialTrace {m : ℕ} (Q : SysBath m) :
    partialTrace (dualH Q) = (1/2 : ℝ) • partialTrace Q := by
  simp only [dualH,partialTrace_sub,partialTrace_smul,partialTrace_bathLift,
    partialTrace_sysTranspose,smul_smul]
  module

theorem dualH_square {m : ℕ} (Q : SysBath m) (hQ2 : Q*Q=Q) :
    partialTrace (dualH Q * dualH Q) =
      partialTrace Q - (1/4 : ℝ) • (partialTrace Q * partialTrace Q) := by
  simp only [dualH,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    partialTrace_sub,partialTrace_smul,bathLift_mul,partialTrace_bathLift,
    partialTrace_bathLift_mul,partialTrace_mul_bathLift,partialTrace_sysTranspose,
    partialTrace_projection_square Q hQ2,smul_smul]
  module

theorem dualK_square {m : ℕ} (Q : SysBath m) (hQ2 : Q*Q=Q) :
    partialTrace (dualK Q * dualK Q) =
      (3/4 : ℝ) • (1 : Bath m) + (1/2 : ℝ) • partialTrace Q -
      (1/4 : ℝ) • (partialTrace Q * partialTrace Q) := by
  simp only [dualK,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    mul_one,one_mul,partialTrace_sub,partialTrace_smul,dualH_square Q hQ2,
    dualH_partialTrace,partialTrace_one,smul_smul]
  module

theorem dualK_trace {m : ℕ} (Q : SysBath m) (ht : Q.trace = (m:ℂ)) :
    trR (dualK Q) = -(m:ℝ) := by
  have h : trR (dualH Q) = (1/2 : ℝ)*(m:ℝ) := by
    unfold trR
    rw [← trace_partialTrace,dualH_partialTrace,Matrix.trace_smul,trace_partialTrace,ht]
    simp [Complex.real_smul]
  simp only [dualK,trR_sub,trR_smul,trR_one,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_ofNat,h]
  ring

theorem dualH_orthogonal {m : ℕ} (Q : SysBath m) (V : OneBitDilation m)
    (hGQ : ((blocks V)ᴴ * blocks V) * Q = 0) :
    trR (dualH Q * ((skewPart V)ᴴ * skewPart V)) = 0 := by
  let G := (blocks V)ᴴ * blocks V
  have hQG : (Q*G).trace = 0 := by rw [Matrix.trace_mul_comm,show G*Q=0 from hGQ]; simp
  rw [skew_gram_identity]
  change trR (dualH Q * (bathLift (partialTrace G) - sysTranspose G)) = 0
  simp only [dualH,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,trR_sub,trR_smul]
  have h1 : trR (bathLift (partialTrace Q) * bathLift (partialTrace G)) =
      3*trR (partialTrace Q * partialTrace G) := by
    rw [bathLift_mul,trR,← trace_partialTrace,partialTrace_bathLift]
    simp [Matrix.trace_smul,Complex.real_smul,trR]
  have h2 : trR (bathLift (partialTrace Q) * sysTranspose G) =
      trR (partialTrace Q * partialTrace G) := by
    unfold trR
    rw [trace_bathLift_mul,partialTrace_sysTranspose]
  have h3 : trR (sysTranspose Q * bathLift (partialTrace G)) =
      trR (partialTrace Q * partialTrace G) := by
    unfold trR
    rw [trace_mul_bathLift,partialTrace_sysTranspose]
  have h4 : trR (sysTranspose Q * sysTranspose G) = 0 := by
    unfold trR
    rw [trace_mul_sysTranspose,hQG]
    simp
  rw [h1,h2,h3,h4]
  ring

theorem projection_psd {m : ℕ} (Q : SysBath m) (hQ : Q.IsHermitian)
    (hQ2 : Q*Q=Q) : Q.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self Q
  rwa [hQ.eq,hQ2] at h

theorem complement_projection_psd {m : ℕ} (Q : SysBath m) (hQ : Q.IsHermitian)
    (hQ2 : Q*Q=Q) : (1-Q).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (1-Q)
  simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hQ.eq,
    Matrix.sub_mul,Matrix.mul_sub,one_mul,mul_one,hQ2,sub_self,sub_zero] at h
  exact h

theorem bath_bounds {m : ℕ} (Q : SysBath m) (hQ : Q.IsHermitian)
    (hQ2 : Q*Q=Q) : (partialTrace Q).PosSemidef ∧
        ((3 : ℝ) • (1 : Bath m) - partialTrace Q).PosSemidef := by
  refine ⟨partialTrace_posSemidef _ (projection_psd Q hQ hQ2),?_⟩
  have h := partialTrace_posSemidef _ (complement_projection_psd Q hQ hQ2)
  rwa [partialTrace_sub,partialTrace_one] at h

theorem dual_difference_psd {m : ℕ} (Q : SysBath m) (hQ : Q.IsHermitian)
    (hQ2 : Q*Q=Q) (c : ℝ) (hc : 0 ≤ c) :
    (1+(2*c) • dualH Q - bathLift (1-c • partialTrace Q)).PosSemidef := by
  have h := (reduction_of_projection Q hQ hQ2).smul
    (show 0 ≤ 2*c by positivity)
  convert h using 1
  simp only [dualH,bathLift_sub,bathLift_one,bathLift_smul,smul_sub,smul_smul]
  module

#print axioms dualH_orthogonal
#print axioms dualK_square
#print axioms symmetricWeight_complement
#print axioms dual_difference_psd
end
end PhysicsCommons.PC006847


open scoped BigOperators Matrix ComplexOrder
open Unitary
open PhysicsCommons.PC006847.MatrixIdentities
open PhysicsCommons.PC006847.TraceEstimate

namespace PhysicsCommons.PC006847
noncomputable section

private theorem re_sum_pc {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  change Complex.reLm (∑ i ∈ s, f i) = ∑ i ∈ s, Complex.reLm (f i)
  exact map_sum Complex.reLm f s

/-- Conjugation by a fixed unitary, viewed as a real-linear multiplicative map. -/
def uConj {m : ℕ} (U : Bath m) (X : Bath m) : Bath m := U*X*Uᴴ

@[simp] theorem uConj_add {m : ℕ} (U X Y : Bath m) :
    uConj U (X+Y) = uConj U X + uConj U Y := by
  simp [uConj,Matrix.mul_add,Matrix.add_mul]

@[simp] theorem uConj_sub {m : ℕ} (U X Y : Bath m) :
    uConj U (X-Y) = uConj U X - uConj U Y := by
  simp [uConj,Matrix.mul_sub,Matrix.sub_mul]

@[simp] theorem uConj_smul {m : ℕ} (U X : Bath m) (t : ℝ) :
    uConj U (t • X) = t • uConj U X := by
  simp [uConj,Matrix.mul_smul,Matrix.smul_mul]

theorem uConj_one {m : ℕ} (U : Bath m) (hU : U*Uᴴ=1) :
    uConj U 1 = 1 := by simp [uConj,hU]

theorem uConj_mul {m : ℕ} (U X Y : Bath m) (hU : Uᴴ*U=1) :
    uConj U (X*Y) = uConj U X * uConj U Y := by
  unfold uConj
  calc
    _ = U*X*(Uᴴ*U)*Y*Uᴴ := by rw [hU,mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by noncomm_ring

theorem uConj_trace {m : ℕ} (U X : Bath m) (hU : Uᴴ*U=1) :
    trR (uConj U X) = trR X := by
  unfold trR uConj
  rw [Matrix.trace_mul_cycle,hU,one_mul]

theorem uConj_hermitian {m : ℕ} (U X : Bath m) (hX : X.IsHermitian) :
    (uConj U X).IsHermitian := by
  change (U*X*Uᴴ)ᴴ = U*X*Uᴴ
  simp [Matrix.conjTranspose_mul,hX.eq,Matrix.mul_assoc]

theorem bathLift_diagonal {m : ℕ} (x : Fin m → ℂ) :
    bathLift (Matrix.diagonal x) = Matrix.diagonal (fun i : Fin 3 × Fin m => x i.2) := by
  ext i j
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,b⟩
  by_cases h : i=j <;> by_cases h' : a=b <;> simp [bathLift, Matrix.diagonal_apply,h,h']

theorem bathLift_conj {m : ℕ} (U X : Bath m) :
    bathLift (uConj U X) = bathLift U * bathLift X * (bathLift U)ᴴ := by
  simp only [uConj,bathLift_mul,bathLift_adjoint]

theorem diag_real_hermitian {m : ℕ} (f : Fin m → ℝ) :
    (Matrix.diagonal (fun i => (f i : ℂ))).IsHermitian := by
  change (Matrix.diagonal (fun i => (f i : ℂ)))ᴴ = _
  ext i j
  by_cases h : i=j
  · subst j; simp
  · simp [Matrix.diagonal_apply_ne _ h,Matrix.diagonal_apply_ne _ (Ne.symm h)]

theorem diag_real_psd {m : ℕ} (f : Fin m → ℝ) (hf : ∀ j, 0 ≤ f j) :
    (Matrix.diagonal (fun i => (f i : ℂ))).PosSemidef :=
  Matrix.PosSemidef.diagonal (fun j => Complex.nonneg_iff.mpr ⟨by simpa using hf j, by simp⟩)

set_option maxHeartbeats 2000000 in
theorem bath_spectral_certificate {m : ℕ} (R : Bath m) (hR : R.PosSemidef)
    (hR3 : ((3 : ℝ) • (1 : Bath m) - R).PosSemidef)
    (ht : R.trace = (m:ℂ)) (c : ℝ) (hc : 0<c) (hc' : c<1/3) :
    ∃ (r : Fin m → ℝ) (W : Bath m),
      (∀ j, 0 ≤ r j ∧ r j ≤ 3) ∧ (∑ j, r j = (m:ℝ)) ∧
      (bathLift (1-c • R)).PosSemidef ∧
      W.IsHermitian ∧ (1-c • R)*W=1 ∧
      trR (W*((3/4 : ℝ) • (1 : Bath m)+(1/2 : ℝ) • R-
        (1/4 : ℝ) • (R*R))) =
          ∑ j, (1-(r j-1)^2/4)/(1-c*r j) := by
  classical
  let r := hR.isHermitian.eigenvalues
  let U : Bath m := hR.isHermitian.eigenvectorUnitary
  let D := Matrix.diagonal (fun j : Fin m => (r j : ℂ))
  have hU : Uᴴ*U=1 := Unitary.coe_star_mul_self hR.isHermitian.eigenvectorUnitary
  have hU' : U*Uᴴ=1 := Unitary.coe_mul_star_self hR.isHermitian.eigenvectorUnitary
  have hspec : R = uConj U D := by
    change R = U*D*star U
    simpa only [conjStarAlgAut_apply,U,D,r,Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hR.isHermitian.spectral_theorem
  have hDiagUpper : ((3 : ℝ) • (1 : Bath m)-D).PosSemidef := by
    have hh := hR3.conjTranspose_mul_mul_same U
    have he : Uᴴ*((3 : ℝ) • (1 : Bath m)-R)*U = (3 : ℝ) • (1 : Bath m)-D := by
      rw [hspec]
      simp only [uConj,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
        one_mul,mul_one]
      have he' : Uᴴ*(U*D*Uᴴ)*U = D := by
        calc
          _ = (Uᴴ*U)*D*(Uᴴ*U) := by noncomm_ring
          _ = D := by simp [hU]
      rw [he',hU]
    rwa [he] at hh
  have hr : ∀ j, 0 ≤ r j ∧ r j ≤ 3 := by
    intro j
    refine ⟨hR.eigenvalues_nonneg j,?_⟩
    have hp := (Complex.nonneg_iff.mp (hDiagUpper.diag_nonneg (i:=j))).1
    simpa [D,Complex.real_smul,Matrix.one_apply,sub_nonneg] using hp
  have hsum : ∑ j, r j = (m:ℝ) := by
    have h := congrArg Complex.re hR.isHermitian.trace_eq_sum_eigenvalues
    simpa [ht,r,re_sum_pc,RCLike.ofReal_eq_complex_ofReal] using h.symm
  let b : Fin m → ℝ := fun j => 1-c*r j
  have hb : ∀ j, 0<b j := by
    intro j
    dsimp [b]
    nlinarith [mul_nonneg hc.le (sub_nonneg.mpr (hr j).2)]
  let E := Matrix.diagonal (fun j : Fin m => (b j : ℂ))
  let F := Matrix.diagonal (fun j : Fin m => ((1/b j : ℝ):ℂ))
  let W := uConj U F
  have hE : E = 1-c • D := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp [E,D,b,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_mul]
    · simp [E,D,Matrix.diagonal_apply_ne _ hij,Matrix.one_apply,hij]
  have hB : 1-c • R = uConj U E := by
    rw [hE,uConj_sub,uConj_smul,uConj_one U hU',← hspec]
  have hEF : E*F=1 := by
    rw [show (1 : Bath m) = Matrix.diagonal (fun _ : Fin m => (1:ℂ)) by simp]
    simp only [E,F,Matrix.diagonal_mul_diagonal]
    congr 1
    ext j
    change (b j : ℂ)*((1/b j : ℝ):ℂ)=1
    rw [← Complex.ofReal_mul]
    have h : b j*(1/b j)=1 := by field_simp [ne_of_gt (hb j)]
    rw [h, Complex.ofReal_one]
  have hTW : (1-c • R)*W=1 := by
    rw [hB,show W = uConj U F by rfl,← uConj_mul U E F hU,hEF,uConj_one U hU']
  have hT : (bathLift (1-c • R)).PosSemidef := by
    rw [hB,bathLift_conj,bathLift_diagonal]
    apply Matrix.PosSemidef.mul_mul_conjTranspose_same
    apply Matrix.PosSemidef.diagonal
    intro i
    exact Complex.nonneg_iff.mpr ⟨by simpa [E] using (hb i.2).le, by simp [E]⟩
  let P := Matrix.diagonal (fun j : Fin m => ((1-(r j-1)^2/4 : ℝ):ℂ))
  have hP : (3/4 : ℝ) • (1 : Bath m)+(1/2 : ℝ) • D-
        (1/4 : ℝ) • (D*D) = P := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp only [D,P,Matrix.diagonal_mul_diagonal,Matrix.sub_apply,Matrix.add_apply,
        Matrix.smul_apply,Matrix.one_apply_eq,Matrix.diagonal_apply_eq,Complex.real_smul]
      push_cast
      ring
    · simp [D,P,Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply_ne _ hij,
        Matrix.one_apply,hij]
  have hP' : (3/4 : ℝ) • (1 : Bath m)+(1/2 : ℝ) • R-
        (1/4 : ℝ) • (R*R) = uConj U P := by
    rw [← hP,uConj_sub,uConj_add,uConj_smul,uConj_smul,uConj_smul,
      uConj_one U hU',uConj_mul U D D hU,← hspec]
  refine ⟨r,W,hr,hsum,hT,uConj_hermitian U F (diag_real_hermitian _),hTW,?_⟩
  rw [hP',show W = uConj U F by rfl,← uConj_mul U F P hU,uConj_trace U _ hU]
  simp only [trR,F,P,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,re_sum_pc,
    ← Complex.ofReal_mul,Complex.ofReal_re]
  apply Finset.sum_congr rfl
  intro j _
  dsimp [b]
  ring

#print axioms bath_spectral_certificate

end
end PhysicsCommons.PC006847


open scoped BigOperators Matrix ComplexOrder
open PhysicsCommons.PC006847.MatrixIdentities
open PhysicsCommons.PC006847.TraceEstimate

namespace PhysicsCommons.PC006847
noncomputable section

set_option maxHeartbeats 2000000 in
theorem uniform_symmetric_bound (m : ℕ) (V : OneBitDilation m)
    (hm : 0 < m) (hV : Vᴴ*V=1) : candidate ≤ symmetricWeight V := by
  classical
  obtain ⟨Q,hQ,hQ2,hQt,hGQ⟩ := exists_kernel_projector (blocks V)
  let R := partialTrace Q
  let H := dualH Q
  let K := dualK Q
  let A := skewPart V
  let c := cstar
  obtain ⟨hc,hc'⟩ := cstar_bounds
  change 0 < c at hc
  change c < 1/3 at hc'
  let s := 1/(1+c)
  have hk : 0 < 1+c := by linarith
  have hcs : s*(1+c)=1 := by dsimp [s]; field_simp [ne_of_gt hk]
  let D : SysBath m := 1+(2*c) • H
  let T := bathLift (1-c • R)
  let Z := A-s • V
  obtain ⟨hR,hR3⟩ := bath_bounds Q hQ hQ2
  have hRt : R.trace = (m:ℂ) := by dsimp [R]; rw [trace_partialTrace,hQt]
  obtain ⟨r,W,hr,hrs,hT,hW,hTW,hspec⟩ :=
    bath_spectral_certificate R hR hR3 hRt c hc hc'
  let U := bathLift W
  have hU : U.IsHermitian := by
    change (bathLift W)ᴴ = bathLift W
    rw [bathLift_adjoint,hW.eq]
  have hTU : T*U=1 := by dsimp [T,U]; rw [bathLift_mul,hTW,bathLift_one]
  have hK : K.IsHermitian := dualK_hermitian Q hQ
  have hH : H.IsHermitian := dualH_hermitian Q hQ
  have hHK : H=K+(1/2 : ℝ) • 1 := by dsimp [K,dualK,H]; abel
  have htraceK : trR K = -(m:ℝ) := dualK_trace Q hQt
  have hzero : trR (H*(Aᴴ*A))=0 := dualH_orthogonal Q V hGQ
  have horth : trR (Vᴴ*A)=trR (Aᴴ*A) := skewPart_orthogonal V
  have hdiff : (D-T).PosSemidef := dual_difference_psd Q hQ hQ2 c hc.le
  have hdiff' : trR (T*(Zᴴ*Z)) ≤ trR (D*(Zᴴ*Z)) := by
    have h := trR_weighted_nonneg (D-T) hdiff Z
    rw [Matrix.sub_mul,trR_sub] at h
    linarith
  have hshift := shifted_trace_identity V A H K c s hcs hV hH hK hHK horth hzero
  change trR (Aᴴ*A) =
    s*(Fintype.card (Fin 3 × Fin m):ℝ) - 2*c*s^2*trR K -
      4*c*s*trR (K*(Vᴴ*Z)) - trR (D*(Zᴴ*Z)) at hshift
  rw [htraceK,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_ofNat] at hshift
  have hsquare := weighted_matrix_square V Z K T U (2*c*s) hV hK hU hT hTU
  have htrace : trR (U*(K*K)) = ∑ j, (1-(r j-1)^2/4)/(1-c*r j) := by
    unfold trR U
    rw [trace_bathLift_mul]
    change (W * partialTrace (dualK Q * dualK Q)).trace.re = _
    rw [dualK_square Q hQ2]
    exact hspec
  rw [htrace] at hsquare
  have hmain : trR (Aᴴ*A) ≤ s*(3*(m:ℝ))+2*c*s^2*(m:ℝ) +
      (2*c*s)^2*(∑ j, (1-(r j-1)^2/4)/(1-c*r j)) := by
    linarith
  have hscalar : trR (Aᴴ*A) ≤ 3*(m:ℝ)/(1+c)+2*c*m/(1+c)^2+
      (4*c^2/(1+c)^2)*(∑ j, (1-(r j-1)^2/4)/(1-c*r j)) := by
    calc
      _ ≤ _ := hmain
      _ = _ := by dsimp [s]; field_simp [ne_of_gt hk] <;> ring
  have hfinal := scalar_global_bound (trR (Aᴴ*A)) c r hc hc' hr hrs hscalar
  change trR (Aᴴ*A) ≤ (m:ℝ)*(1/(1-cstar)+2/(1+cstar)) at hfinal
  rw [cstar_value] at hfinal
  rw [symmetricWeight_complement V hm hV]
  change candidate ≤ 1-trR (Aᴴ*A)/(3*(m:ℝ))
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hratio : trR (Aᴴ*A)/(3*(m:ℝ)) ≤ (3/2+Real.sqrt 2)/3 := by
    apply (div_le_iff₀ (show 0 < 3*(m:ℝ) by positivity)).2
    linarith [hfinal]
  unfold candidate
  linarith

#print axioms uniform_symmetric_bound
end
end PhysicsCommons.PC006847

open PhysicsCommons.PC006847 in
theorem wernerHolevoOneBitMinimum :
    ∃ p : ℝ, (1 / 23328 : ℝ) < p ∧ IsLeast oneBitSymmetricWeights p :=
  minimum_of_uniform_bound uniform_symmetric_bound

#print axioms wernerHolevoOneBitMinimum
