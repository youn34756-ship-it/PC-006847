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
