module

public import ChaosF.Section3.Proofs.VelC1

/-! # Part F, Section 3: velocity centres, the sum over labels and centres (FILE VelC2, prefix `vlc_`)

For labels `i ∈ I` with entry times `e i`, paths `v i` and accelerations `a i`, and centres `z α` at times `τ α`:
`∑_α ∑_{i : e i ≤ τ α} ψ((v_i(τ_α) - z_α)/R)` equals the time integral over `[0, t]` of
`∑_{i : e i ≤ u} ∑_{α : u < τ_α} ∇ψ((v_i(u) - z_α)/R)[R⁻¹ a_i(u)]`, which is the derivative in the velocity
of the sum of bumps `Σ_{α : u < τ_α} ψ((v - z_α)/R)` at `v_i(u)`, applied to `a_i(u)` (`vlc_fderiv_bumps`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- The integrand of one (label, centre) balance is continuous on `[0, t]`. -/
lemma vlc_g_cont (v a : ℝ → Pos) (z : Pos) (R : ℝ) (tf : ℝ)
    (hv : ∀ u ∈ Icc 0 tf, HasDerivWithinAt v (a u) (Icc 0 tf) u) (hac : ContinuousOn a (Icc 0 tf)) :
    ContinuousOn (fun u => fderiv ℝ vlc_psi (R⁻¹ • (v u - z)) (R⁻¹ • a u)) (Icc 0 tf) := by
  have hvc : ContinuousOn v (Icc 0 tf) := fun u hu => (hv u hu).continuousWithinAt
  have hgc : ContinuousOn (fun u => R⁻¹ • (v u - z)) (Icc 0 tf) :=
    (hvc.sub continuousOn_const).const_smul R⁻¹
  have h1 : ContinuousOn (fun u => fderiv ℝ vlc_psi (R⁻¹ • (v u - z))) (Icc 0 tf) :=
    (vlc_psi_contDiff.continuous_fderiv (by simp)).comp_continuousOn hgc
  exact h1.clm_apply (hac.const_smul R⁻¹)

/-- The sum over labels and centres of the balances at the centre times equals the time integral of the
velocity derivative of the sum of the bumps still active, along the accelerations. -/
lemma vlc_sum_eq_integral {ι : Type*} (I : Finset ι) {n : ℕ} {t R : ℝ} (ht : 0 ≤ t)
    (e : ι → ℝ) (v a : ι → ℝ → Pos) (z : Fin n → Pos) (τ : Fin n → ℝ)
    (hτ : ∀ α, 0 ≤ τ α ∧ τ α ≤ t) (he : ∀ i ∈ I, 0 ≤ e i ∧ e i ≤ t)
    (hv : ∀ i ∈ I, ∀ u ∈ Icc 0 t, HasDerivWithinAt (v i) (a i u) (Icc 0 t) u)
    (hac : ∀ i ∈ I, ContinuousOn (a i) (Icc 0 t))
    (h0 : ∀ i ∈ I, ∀ α, e i ≤ τ α → vlc_psi (R⁻¹ • (v i (e i) - z α)) = 0) :
    ∑ α : Fin n, ∑ i ∈ I.filter (fun i => e i ≤ τ α), vlc_psi (R⁻¹ • (v i (τ α) - z α)) =
      ∫ u in (0 : ℝ)..t, ∑ i ∈ I.filter (fun i => e i ≤ u), ∑ α ∈ Finset.univ.filter (fun α => u < τ α),
        fderiv ℝ vlc_psi (R⁻¹ • (v i u - z α)) (R⁻¹ • a i u) := by
  have hT_int : ∀ i ∈ I, ∀ α : Fin n, IntervalIntegrable ((Ico (e i) (τ α)).indicator
      (fun u => fderiv ℝ vlc_psi (R⁻¹ • (v i u - z α)) (R⁻¹ • a i u))) volume 0 t := fun i hi α =>
    vlc_ind_int measurableSet_Ico ht (vlc_g_cont (v i) (a i) (z α) R t (hv i hi) (hac i hi))
  have hT_val : ∀ i ∈ I, ∀ α : Fin n, ∫ u in (0 : ℝ)..t, (Ico (e i) (τ α)).indicator
      (fun u => fderiv ℝ vlc_psi (R⁻¹ • (v i u - z α)) (R⁻¹ • a i u)) u =
        if e i ≤ τ α then vlc_psi (R⁻¹ • (v i (τ α) - z α)) else 0 := by
    intro i hi α
    by_cases h : e i ≤ τ α
    · rw [if_pos h, vlc_ind_Ico (he i hi).1 h (hτ α).2 (vlc_g_cont (v i) (a i) (z α) R t (hv i hi) (hac i hi)),
        vlc_balance (v i) (a i) (z α) R t (e i) (τ α) (he i hi).1 h (hτ α).2 (hv i hi) (hac i hi)
          (h0 i hi α h)]
    · rw [if_neg h]
      have hz : (Ico (e i) (τ α)).indicator
          (fun u => fderiv ℝ vlc_psi (R⁻¹ • (v i u - z α)) (R⁻¹ • a i u)) = fun _ => 0 := by
        funext u
        exact Set.indicator_of_notMem (fun hu : u ∈ Ico (e i) (τ α) => h (hu.1.trans (le_of_lt hu.2))) _
      rw [hz, intervalIntegral.integral_zero]
  have step1 : ∑ α : Fin n, ∑ i ∈ I.filter (fun i => e i ≤ τ α), vlc_psi (R⁻¹ • (v i (τ α) - z α)) =
      ∑ i ∈ I, ∑ α : Fin n, ∫ u in (0 : ℝ)..t, (Ico (e i) (τ α)).indicator
        (fun u => fderiv ℝ vlc_psi (R⁻¹ • (v i u - z α)) (R⁻¹ • a i u)) u := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun α _ => ?_))
    exact (hT_val i hi α).symm
  have hpt : ∀ u : ℝ, ∑ i ∈ I.filter (fun i => e i ≤ u), ∑ α ∈ Finset.univ.filter (fun α => u < τ α),
      fderiv ℝ vlc_psi (R⁻¹ • (v i u - z α)) (R⁻¹ • a i u) =
        ∑ i ∈ I, ∑ α : Fin n, (Ico (e i) (τ α)).indicator
          (fun u => fderiv ℝ vlc_psi (R⁻¹ • (v i u - z α)) (R⁻¹ • a i u)) u := by
    intro u
    simp only [Finset.sum_filter, Set.indicator_apply, Set.mem_Ico]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h1 : e i ≤ u <;> simp [h1]
  rw [step1, intervalIntegral.integral_congr (fun u _ => hpt u), intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [intervalIntegral.integral_finsetSum]
    · intro α _
      exact hT_int i hi α
  · intro i hi
    have hs := IntervalIntegrable.sum (Finset.univ : Finset (Fin n)) (fun α _ => hT_int i hi α)
    convert hs using 1
    funext x
    simp [Finset.sum_apply]

end ChaosF.Proofs
