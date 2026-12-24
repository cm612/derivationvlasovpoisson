module

public import ChaosF.Section3.Proofs.VelA

/-! # Part F, Section 3: velocity centres, sums over labels and centres (FILE VelB, prefix `vlc_`)

The derivative of the sum of bumps `Work.bumps` in the velocity variable, and the balance of one pair (label, centre)
along the flow. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The bumps `Σ_{α : u < t_α} ψ((v - z_α)/R)` of `Work.bumps` with the speed scale `R`, in the velocity variable. -/
lemma vlc_bumps_eq {n : ℕ} (R : ℝ) (c : Fin n → Phase) (t : Fin n → ℝ) (u : ℝ) (x v : Pos) :
    Work.bumps vlc_psi 1 R c t False u (x, v) =
      ∑ α ∈ Finset.univ.filter (fun α => u < t α), vlc_psi (R⁻¹ • (v - (c α).2)) := by
  simp [Work.bumps]

/-- The velocity derivative of one bump `ψ((v - z)/R)`. -/
lemma vlc_hasFDeriv_scaled (R : ℝ) (z v : Pos) :
    HasFDerivAt (fun v => vlc_psi (R⁻¹ • (v - z))) (R⁻¹ • fderiv ℝ vlc_psi (R⁻¹ • (v - z))) v := by
  have hψ : HasFDerivAt vlc_psi (fderiv ℝ vlc_psi (R⁻¹ • (v - z))) (R⁻¹ • (v - z)) :=
    ((vlc_psi_contDiff.differentiable (by simp)) _).hasFDerivAt
  have hl := ((hasFDerivAt_id (𝕜 := ℝ) v).sub_const z).const_smul R⁻¹
  have h := hψ.comp v hl
  have e : (fderiv ℝ vlc_psi (R⁻¹ • (v - z))).comp (R⁻¹ • ContinuousLinearMap.id ℝ Pos) =
      R⁻¹ • fderiv ℝ vlc_psi (R⁻¹ • (v - z)) := by
    ext w
    simp
  rw [e] at h
  exact h

/-- The derivative of the sum of bumps in the velocity variable, applied to a vector. -/
lemma vlc_fderiv_bumps {n : ℕ} (R : ℝ) (c : Fin n → Phase) (t : Fin n → ℝ) (u : ℝ) (x v w : Pos) :
    fderiv ℝ (fun v => Work.bumps vlc_psi 1 R c t False u (x, v)) v w =
      ∑ α ∈ Finset.univ.filter (fun α => u < t α), R⁻¹ * fderiv ℝ vlc_psi (R⁻¹ • (v - (c α).2)) w := by
  have hfun : (fun v => Work.bumps vlc_psi 1 R c t False u (x, v)) =
      fun v => ∑ α ∈ Finset.univ.filter (fun α => u < t α), vlc_psi (R⁻¹ • (v - (c α).2)) := by
    funext v; exact vlc_bumps_eq R c t u x v
  rw [hfun]
  have hs := HasFDerivAt.fun_sum (u := Finset.univ.filter (fun α => u < t α))
    (fun α (_ : α ∈ Finset.univ.filter (fun α => u < t α)) => vlc_hasFDeriv_scaled R (c α).2 v)
  rw [hs.fderiv]
  simp [smul_eq_mul]

end ChaosF.Proofs
