import DualProjection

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
