import MatrixIdentities
import TraceEstimate
import KernelProjection
import Partial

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
  have hsumRe {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
      (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
    change Complex.reLm (∑ i ∈ s, f i) = ∑ i ∈ s, Complex.reLm (f i)
    exact map_sum Complex.reLm f s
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
  have he : (1-Q)ᴴ*(1-Q) = 1-Q := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hQ.eq]
    calc
      _ = 1-Q-Q+Q*Q := by noncomm_ring
      _ = _ := by rw [hQ2]; abel
  simpa only [he] using Matrix.posSemidef_conjTranspose_mul_self (1-Q)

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
