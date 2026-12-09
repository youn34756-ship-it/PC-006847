import BathSpectrum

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
