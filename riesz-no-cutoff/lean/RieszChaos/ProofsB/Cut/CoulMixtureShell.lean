module

public import RieszChaos.ProofsB.Cut.CoulMixtureMidpoint

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Filter Set Finset
open scoped Topology

theorem cut_coul_mixture_shell_transport (D : CutTrial)
    {P : ℝ → (N : ℕ) → ConfigObservable N} (hP : cut_coul_mixture_midpoint_data D P)
    {N : ℕ} (hN : 2 ≤ N) :
    Measurable (Function.uncurry (cut_coul_shell_correction P N)) ∧
    TransportDifferentiable D.T (D.S N) (cut_coul_shell_correction P N) ∧
    ∀ s ∈ Icc 0 D.T, MicroIntegrable D.T (D.F N) (D.S N)
      (cut_coul_shell_correction P N) (cut_coul_shell_kernel (D.F N) D.χ N) s := by
  let n := cut_coul_shell_count_at N
  let R := cut_coul_shell_top_at N
  let Pk := fun k => P (cut_coul_shell_param N k) N
  let β := fun k => shellSymmetrisedKernel 2 D.χ (R/(2:ℝ)^k) (D.F N)
  have hK (k : ℕ) (hk : k < n) :=
    cut_coul_shell_param_spec hN (show k ≤ cut_coul_shell_count_at N from hk.le)
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.measurable_fun_sum _ fun k hk => hP.measurable _ (hK k (Finset.mem_range.mp hk)).1 N
  · intro s hs Z hZ
    apply DifferentiableWithinAt.fun_sum
    intro k hk
    exact hP.transport _ (hK k (Finset.mem_range.mp hk)).1 N s hs Z hZ
  · intro s hs
    have hT (k : ℕ) (hk : k < n) : TransportDifferentiable D.T (D.S N) (Pk k) :=
      hP.transport _ (hK k hk).1 N
    have hI (k : ℕ) (hk : k < n) : MicroIntegrable D.T (D.F N) (D.S N) (Pk k) (β k) s := by
      unfold β
      rw [← (hK k hk).2]
      exact hP.integrable _ (hK k hk).1 N s hs
    have hzero : Integrable (fun Z : Config N => pairKernelAverage (fun _ _ => 0) Z)
        (productLaw (D.F N) s N) := by
      simp only [indg_pairAvg_zero]
      exact integrable_zero _ _ _
    change MicroIntegrable D.T (D.F N) (D.S N) (fun r Z => ∑ k ∈ Finset.range n, Pk k r Z)
      (fun r z w => ∑ k ∈ Finset.range n, β k r z w) s
    simpa only [add_zero] using
      (indg_micro_sum n Pk β (fun _ _ _ => 0) (profileTimeInterval_subset hs)
        (cut_coul_ae_collisionFree (D.meas N (by omega) s (profileTimeInterval_subset hs)) N) hT hI hzero)


set_option maxHeartbeats 650000 in
theorem cut_coul_mixture_shell_sup (D : CutTrial)
    {P : ℝ → (N : ℕ) → ConfigObservable N} (hP : cut_coul_mixture_midpoint_data D P) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ Z, |cut_coul_shell_correction P N s Z| ≤ 1 := by
  obtain ⟨B,hB,δ,hδ,K,hK,H⟩ := hP.bounded
  let c := (Real.log 2)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (Real.log_nonneg (by norm_num))
  have hlim : Tendsto (fun N : ℕ => c*K*(N : ℝ)^(-(δ/2))) atTop (𝓝 0) := by
    have hh := ((tendsto_rpow_neg_atTop (show 0 < δ/2 by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (c*K)
    simpa only [mul_zero,Function.comp_apply] using hh
  have hlim₁ := hlim.eventually (Iic_mem_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [H,cut_coul_shell_count (show 0 < δ/2 by positivity),
    eventually_ge_atTop (2 : ℕ),hlim₁] with N H hn hN hlimN
  intro s hs Z
  let n := cut_coul_shell_count_at N
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hsum : |cut_coul_shell_correction P N s Z| ≤ (n:ℝ) * (K*(N:ℝ)^(-δ)) := calc
    _ ≤ ∑ k ∈ Finset.range n, |P (cut_coul_shell_param N k) N s Z| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range n, K*(N:ℝ)^(-δ) := by
      apply Finset.sum_le_sum
      intro k hk
      have hz := (cut_coul_shell_param_spec hN (Finset.mem_range.mp hk).le).1
      exact (hB _ hz N s hs Z).trans (by simpa only [mul_one] using H _ hz)
    _ = _ := by simp [nsmul_eq_mul]
  refine hsum.trans ?_
  calc
    _ ≤ (c*(N:ℝ)^(δ/2))*(K*(N:ℝ)^(-δ)) := by
      exact mul_le_mul_of_nonneg_right hn (by positivity)
    _ = c*K*(N:ℝ)^(-(δ/2)) := by
      rw [show (c*(N:ℝ)^(δ/2))*(K*(N:ℝ)^(-δ)) =
        (c*K)*((N:ℝ)^(δ/2)*(N:ℝ)^(-δ)) by ring, ← Real.rpow_add hNp]
      congr 2
      ring
    _ ≤ _ := hlimN


set_option maxHeartbeats 690000 in
theorem cut_coul_mixture_shell_error (D : CutTrial)
    {P : ℝ → (N : ℕ) → ConfigObservable N} (hP : cut_coul_mixture_midpoint_data D P)
    (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Icc 0 D.T, microCoulombError D.T (D.F N) (D.S N)
        (cut_coul_shell_correction P N) (cut_coul_shell_kernel (D.F N) D.χ N) s ≤ C*(N:ℝ)^ε := by
  obtain ⟨σ,hσ,hResid⟩ := hP.error
  obtain ⟨A,hA,HA⟩ := hP.first (ε/2) (by positivity)
  obtain ⟨B,hB,HB⟩ := hResid (ε/2) (by positivity)
  let c := (Real.log 2)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (Real.log_nonneg (by norm_num))
  refine ⟨c*(2*A+2*B),by positivity,?_⟩
  filter_upwards [HA,HB,cut_coul_shell_count (show 0 < ε/2 by positivity),
    eventually_ge_atTop (2 : ℕ)] with N HA HB hn hN
  intro s hs
  let n := cut_coul_shell_count_at N
  let R := cut_coul_shell_top_at N
  let Pk := fun k => P (cut_coul_shell_param N k) N
  let β := fun k => shellSymmetrisedKernel 2 D.χ (R/(2:ℝ)^k) (D.F N)
  let q : ℝ → Phase → Phase → ℝ := fun _ _ _ => 0
  let H := (N:ℝ)^coulombOmega
  let I := (N:ℝ)^(-coulombOmega)
  let u := (N:ℝ)^(ε/2)
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hH : 0 ≤ H := Real.rpow_nonneg hNp.le _
  have hI : 0 ≤ I := Real.rpow_nonneg hNp.le _
  have hu : 0 ≤ u := Real.rpow_nonneg hNp.le _
  have hHI : H*I = 1 := by
    dsimp [H,I]
    rw [← Real.rpow_add hNp,add_neg_cancel,Real.rpow_zero]
  have hK (k : ℕ) (hk : k < n) :=
    cut_coul_shell_param_spec hN (show k ≤ cut_coul_shell_count_at N from hk.le)
  have hT (k : ℕ) (hk : k < n) : TransportDifferentiable D.T (D.S N) (Pk k) :=
    hP.transport _ (hK k hk).1 N
  have hM (k : ℕ) (hk : k < n) : MicroIntegrable D.T (D.F N) (D.S N) (Pk k) (β k) s := by
    unfold β
    rw [← (hK k hk).2]
    exact hP.integrable _ (hK k hk).1 N s hs
  have hnorm (k : ℕ) (hk : k < n) : configL1Norm (D.F N) s (Pk k s) ≤ A*u*(2*I) := by
    have hz := (hK k hk).1
    have h := HA _ hz s hs
    have hp := (cut_coul_shell_rates (N := N) (cut_coul_shell_param N k) σ hσ (by omega)).1
    have hi : 0 ≤ configL1Norm (D.F N) s (P (cut_coul_shell_param N k) N s) :=
      integral_nonneg fun _ => abs_nonneg _
    have hj : 0 ≤ Real.sqrt ((expScalesCoulomb (cut_coul_shell_param N k)).h N) *
        (expScalesCoulomb (cut_coul_shell_param N k)).r N ^ (expScalesCoulomb (cut_coul_shell_param N k)).d +
        (expScalesCoulomb (cut_coul_shell_param N k)).L N * (expScalesCoulomb (cut_coul_shell_param N k)).H N := by
      simp only [expScalesCoulomb,expScales,lengthScale]
      positivity
    rw [Real.norm_of_nonneg hi,Real.norm_of_nonneg hj] at h
    exact h.trans (mul_le_mul_of_nonneg_left hp (mul_nonneg hA hu))
  have hres (k : ℕ) (hk : k < n) : midResidualL1 D.T (D.F N) (D.S N) (Pk k) (β k) s ≤ B*u*(2*H) := by
    have hz := (hK k hk).1
    have h := HB _ hz s hs
    have hp := (cut_coul_shell_rates (N := N) (cut_coul_shell_param N k) σ hσ (by omega)).2
    have hi : 0 ≤ midResidualL1 D.T (D.F N) (D.S N) (P (cut_coul_shell_param N k) N)
        (shellSymmetrisedKernel 2 D.χ ((expScalesCoulomb (cut_coul_shell_param N k)).r N) (D.F N)) s :=
      integral_nonneg fun _ => abs_nonneg _
    have hj : 0 ≤ (expScalesCoulomb (cut_coul_shell_param N k)).h N ^ (-(1:ℝ) / 2) *
        (expScalesCoulomb (cut_coul_shell_param N k)).r N ^ (expScalesCoulomb (cut_coul_shell_param N k)).d +
        (N:ℝ)^(-σ) * (expScalesCoulomb (cut_coul_shell_param N k)).H N := by
      simp only [expScalesCoulomb,expScales,lengthScale]
      positivity
    rw [Real.norm_of_nonneg hi,Real.norm_of_nonneg hj] at h
    unfold β
    rw [← (hK k hk).2]
    exact h.trans (mul_le_mul_of_nonneg_left hp (mul_nonneg hB hu))
  have hq : Integrable (fun Z : Config N => pairKernelAverage (q s) Z) (productLaw (D.F N) s N) := by
    simp only [q,indg_pairAvg_zero]
    exact integrable_zero _ _ _
  have hq₁ : configL1Norm (D.F N) s (fun Z : Config N => pairKernelAverage (q s) Z) ≤ 0 := by
    simp [configL1Norm,q,indg_pairAvg_zero]
  have hS₁ : configL1Norm (D.F N) s (cut_coul_shell_correction P N s) ≤ (n:ℝ) * (A*u*(2*I)) := calc
    _ ≤ ∑ k ∈ Finset.range n, configL1Norm (D.F N) s (Pk k s) :=
      cut_coul_shell_first_sum _ fun k hk => (hM k hk).1
    _ ≤ ∑ _ ∈ Finset.range n, A*u*(2*I) := Finset.sum_le_sum fun k hk => hnorm k (Finset.mem_range.mp hk)
    _ = _ := by simp [nsmul_eq_mul]
  have hS₂ : midResidualL1 D.T (D.F N) (D.S N) (cut_coul_shell_correction P N)
      (cut_coul_shell_kernel (D.F N) D.χ N) s ≤ (n:ℝ) * (B*u*(2*H)) := by
    have Hsum := indg_L1_sum n Pk β q (profileTimeInterval_subset hs)
      (cut_coul_ae_collisionFree (D.meas N (by omega) s (profileTimeInterval_subset hs)) N) hT hM hq
      (fun _ => B*u*(2*H)) hres 0 hq₁
    change configL1Norm (D.F N) s (fun Z =>
      particleTransportDerivative D.T (D.S N) (fun r Z => ∑ k ∈ Finset.range n, Pk k r Z) s Z +
        pairKernelAverage (fun z z' => ∑ k ∈ Finset.range n, β k s z z') Z) ≤ _
    simpa only [q,add_zero,Finset.sum_const,Finset.card_range,nsmul_eq_mul] using Hsum
  change H * configL1Norm (D.F N) s (cut_coul_shell_correction P N s) +
    I * midResidualL1 D.T (D.F N) (D.S N) (cut_coul_shell_correction P N) (cut_coul_shell_kernel (D.F N) D.χ N) s ≤ _
  calc
    _ ≤ H*((n:ℝ)*(A*u*(2*I))) + I*((n:ℝ)*(B*u*(2*H))) :=
      add_le_add (mul_le_mul_of_nonneg_left hS₁ hH) (mul_le_mul_of_nonneg_left hS₂ hI)
    _ = (H*I) * ((n:ℝ) * ((2*A+2*B)*u)) := by ring
    _ ≤ (c*u) * ((2*A+2*B)*u) := by
      rw [hHI,one_mul]
      exact mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by
      rw [show (c*u)*((2*A+2*B)*u) = c*(2*A+2*B)*(u*u) by ring]
      unfold u
      rw [← Real.rpow_add hNp,show ε/2+ε/2=ε by ring]

end RieszChaos.ProofsB
