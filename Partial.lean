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
      simp only [Finset.sum_add_distrib, Finset.sum_div, ← Finset.mul_sum,
        Finset.sum_sub_distrib, hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sub_self, mul_zero, zero_div, add_zero]
      ring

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
  simp only [Matrix.conjTranspose_apply, explicitWitness, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum, realWitness_inner]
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
