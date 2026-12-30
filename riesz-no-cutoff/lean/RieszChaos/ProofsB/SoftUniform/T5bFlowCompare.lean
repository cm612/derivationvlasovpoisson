module
public import RieszChaos.ProofsB.SoftUniform.T5bFieldClean
public import RieszChaos.ProofsB.SoftUniform.T1aFrame
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
@[expose] public section
open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace ENNReal NNReal
namespace RieszChaos.ProofsB.SoftUniform
open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- Elementary upper bound for the scalar Grönwall expression when the
coefficient is at least `1`, the forcing is nonnegative and time is in `[0,T]`. -/
lemma sun_gronwall_exp_bound {K ε t T : ℝ} (hK1 : 1 ≤ K) (hε : 0 ≤ ε)
    (ht0 : 0 ≤ t) (htT : t ≤ T) :
    gronwallBound 0 K ε t ≤ ε * Real.exp (K * T) := by
  have hKpos : K ≠ 0 := by linarith
  have hK0 : 0 ≤ K := by linarith
  rw [gronwallBound_of_K_ne_0 hKpos]
  simp only [zero_mul, zero_add]
  have hkt0 : 0 ≤ K * t := mul_nonneg hK0 ht0
  have hkT : K * t ≤ K * T := mul_le_mul_of_nonneg_left htT hK0
  have hexp_le : Real.exp (K * t) ≤ Real.exp (K * T) := Real.exp_le_exp.mpr hkT
  have hexp1 : Real.exp (K * t) - 1 ≤ Real.exp (K * T) := by
    linarith [Real.one_le_exp hkt0]
  have hdiv : ε / K ≤ ε := by
    rw [div_le_iff₀ (by linarith : 0 < K)]
    nlinarith [hε, hK1]
  have hnonneg : 0 ≤ Real.exp (K * t) - 1 := by linarith [Real.one_le_exp hkt0]
  calc ε / K * (Real.exp (K * t) - 1)
      ≤ ε * (Real.exp (K * t) - 1) := mul_le_mul_of_nonneg_right hdiv hnonneg
    _ ≤ ε * Real.exp (K * T) := mul_le_mul_of_nonneg_left hexp1 hε

/-- The exact Coulomb Vlasov field is Lipschitz on phase space with constant
`1 + B.field_lipschitz`. -/
lemma sun_exact_vlasovField_lip {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd)
    {t : ℝ} (ht : t ∈ softTimeInterval T0) (w w' : Phase) :
    ‖vlasovField 2 f t w - vlasovField 2 f t w'‖ ≤
      (1 + B.field_lipschitz) * ‖w - w'‖ := by
  have hL0 : 0 ≤ B.field_lipschitz := B.field_lipschitz_nonneg
  have hE := sun_exact_field_lip_pos h ht w.1 w'.1
  have hfst : ‖w.1 - w'.1‖ ≤ ‖w - w'‖ := by
    rw [← Prod.fst_sub]
    exact norm_fst_le _
  have hsnd : ‖w.2 - w'.2‖ ≤ ‖w - w'‖ := by
    rw [← Prod.snd_sub]
    exact norm_snd_le _
  have hE' : ‖kernelRieszField (rieszKernel 2) f t w.1 -
      kernelRieszField (rieszKernel 2) f t w'.1‖ ≤ B.field_lipschitz * ‖w - w'‖ :=
    hE.trans (mul_le_mul_of_nonneg_left hfst hL0)
  have hsub : vlasovField 2 f t w - vlasovField 2 f t w' =
      (w.2 - w'.2,
        kernelRieszField (rieszKernel 2) f t w.1 -
          kernelRieszField (rieszKernel 2) f t w'.1) := rfl
  rw [hsub, Prod.norm_def]
  apply max_le
  · calc ‖w.2 - w'.2‖ ≤ ‖w - w'‖ := hsnd
      _ ≤ (1 + B.field_lipschitz) * ‖w - w'‖ := by
        nlinarith [norm_nonneg (w - w'), B.field_lipschitz_nonneg]
  · calc ‖kernelRieszField (rieszKernel 2) f t w.1 -
          kernelRieszField (rieszKernel 2) f t w'.1‖
        ≤ B.field_lipschitz * ‖w - w'‖ := hE'
      _ ≤ (1 + B.field_lipschitz) * ‖w - w'‖ := by
        nlinarith [norm_nonneg (w - w'), B.field_lipschitz_nonneg]

/-- Flow comparison: the regularised characteristic frame of `fd N` and the
exact classical characteristic frame of `f` differ by `O(d_N)` on `[0,T0]`,
uniformly in `N ≥ 1`, time and phase point. -/
theorem sun_flow_dist_regularisedFrame (σ T0 : ℝ) (χ : ℝ → ℝ) (B : SoftBounds)
    (hσ0 : 0 < σ) (hT0 : 0 < T0) (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ},
        SoftSetup σ T0 χ B f fd →
        ∀ (Φd : ℕ → ℝ → ℝ → Phase → Phase) (Φ : ℝ → ℝ → Phase → Phase),
          (∀ N : ℕ, 1 ≤ N →
            sun_KernelSoftVlasovFrameOn
              (regularisedKernel 2 χ (softCutoffScale σ N)) T0 (fd N) (Φd N)) →
          SoftVlasovFrameFields T0 f Φ →
          ∀ N : ℕ, 1 ≤ N → ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
            dist (Φd N t 0 z) (Φ t 0 z) ≤
              C * softCutoffScale σ N := by
  obtain ⟨Cfield, hCfield0, hfield⟩ := sun_field_diff_clean σ T0 χ B hσ0 hT0 hχ
  let L : ℝ := B.field_lipschitz
  have hL0 : 0 ≤ L := B.field_lipschitz_nonneg
  let K : ℝ≥0 := ⟨1 + L, by linarith⟩
  have hKco : (K : ℝ) = 1 + L := rfl
  have hK1 : 1 ≤ (K : ℝ) := by rw [hKco]; linarith
  let C : ℝ := Cfield * Real.exp ((1 + L) * T0)
  have hC0 : 0 ≤ C := mul_nonneg hCfield0 (Real.exp_pos _).le
  refine ⟨C, hC0, ?_⟩
  intro f fd h Φd Φ hΦd hΦ N hN t ht z
  let d : ℝ := softCutoffScale σ N
  have hd0 : 0 ≤ d := softCutoffScale_nonneg σ N
  have h0mem : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  let γd : ℝ → Phase := fun r => Φd N r 0 z
  let γ : ℝ → Phase := fun r => Φ r 0 z
  let f' : ℝ → Phase := fun r =>
    kernelVlasovField (regularisedKernel 2 χ d) (fd N) r (γd r)
  let g' : ℝ → Phase := fun r => vlasovField 2 f r (γ r)
  have hIcc_sub : Set.Icc (0 : ℝ) t ⊆ softTimeInterval T0 :=
    fun r hr => ⟨hr.1, hr.2.trans ht.2⟩
  have hcont_d : ContinuousOn γd (Set.Icc 0 t) := by
    have hsoft : ContinuousOn γd (softTimeInterval T0) := by
      intro r hr
      exact ((hΦd N hN).deriv r hr 0 h0mem z).continuousWithinAt
    exact hsoft.mono hIcc_sub
  have hcont : ContinuousOn γ (Set.Icc 0 t) := by
    have hsoft : ContinuousOn γ (softTimeInterval T0) := by
      intro r hr
      exact (hΦ.deriv r hr 0 h0mem z).continuousWithinAt
    exact hsoft.mono hIcc_sub
  have hder_d : ∀ r ∈ Set.Ico (0 : ℝ) t, HasDerivWithinAt γd (f' r) (Set.Ici r) r := by
    intro r hr
    have hr0 : 0 ≤ r := hr.1
    have hrT : r < T0 := lt_of_lt_of_le hr.2 ht.2
    have hrI : r ∈ softTimeInterval T0 := ⟨hr0, hrT.le⟩
    exact sun_hasDerivWithinAt_Ici_of_soft hr0 hrT ((hΦd N hN).deriv r hrI 0 h0mem z)
  have hder : ∀ r ∈ Set.Ico (0 : ℝ) t, HasDerivWithinAt γ (g' r) (Set.Ici r) r := by
    intro r hr
    have hr0 : 0 ≤ r := hr.1
    have hrT : r < T0 := lt_of_lt_of_le hr.2 ht.2
    have hrI : r ∈ softTimeInterval T0 := ⟨hr0, hrT.le⟩
    exact svb_hasDerivWithinAt_Ici_of_profile hr0 hrT (hΦ.deriv r hrI 0 h0mem z)
  have hlip : ∀ r ∈ Set.Ico (0 : ℝ) t,
      LipschitzOnWith K (vlasovField 2 f r) (Set.univ : Set Phase) := by
    intro r hr
    have hrI : r ∈ softTimeInterval T0 := hIcc_sub ⟨hr.1, hr.2.le⟩
    refine LipschitzOnWith.of_dist_le_mul ?_
    intro w _ w' _
    rw [dist_eq_norm, dist_eq_norm]
    have h := sun_exact_vlasovField_lip h hrI w w'
    simpa [hKco] using h
  have hf_bound : ∀ r ∈ Set.Ico (0 : ℝ) t,
      dist (f' r) (vlasovField 2 f r (γd r)) ≤ Cfield * d := by
    intro r hr
    have hrI : r ∈ softTimeInterval T0 := hIcc_sub ⟨hr.1, hr.2.le⟩
    let xd : Pos := position (γd r)
    have hE := hfield h N hN r hrI xd
    have hsub : f' r - vlasovField 2 f r (γd r) =
        ((0 : Pos),
          kernelRieszField (regularisedKernel 2 χ d) (fd N) r xd -
            kernelRieszField (rieszKernel 2) f r xd) := by
      simp [f', kernelVlasovField, vlasovField, kernelRieszField, rieszField, xd]
    rw [dist_eq_norm, hsub, Prod.norm_def]
    simpa using hE
  have hg_bound : ∀ r ∈ Set.Ico (0 : ℝ) t,
      dist (g' r) (vlasovField 2 f r (γ r)) ≤ 0 := by
    intro r hr
    simp [g']
  have ha : dist (γd 0) (γ 0) ≤ 0 := by
    have hd0 : γd 0 = z := (hΦd N hN).identity 0 h0mem z
    have hf0 : γ 0 = z := hΦ.identity 0 h0mem z
    simp [γd, γ, hd0, hf0]
  have hmain := dist_le_of_approx_trajectories_ODE_of_mem
    (v := fun r w => vlasovField 2 f r w) (s := fun _ => (Set.univ : Set Phase))
    (K := K) (f := γd) (g := γ) (f' := f') (g' := g')
    (a := 0) (b := t) (εf := Cfield * d) (εg := 0) (δ := 0)
    hlip hcont_d hder_d hf_bound (fun _ _ => Set.mem_univ _)
    hcont hder hg_bound (fun _ _ => Set.mem_univ _) ha t ⟨ht.1, le_rfl⟩
  have hgron := sun_gronwall_exp_bound (K := (K : ℝ)) (ε := Cfield * d)
    (t := t) (T := T0) hK1 (mul_nonneg hCfield0 hd0) ht.1 ht.2
  calc dist (Φd N t 0 z) (Φ t 0 z) = dist (γd t) (γ t) := rfl
    _ ≤ gronwallBound 0 (K : ℝ) (Cfield * d + 0) (t - 0) := hmain
    _ = gronwallBound 0 (K : ℝ) (Cfield * d) t := by simp
    _ ≤ (Cfield * d) * Real.exp ((K : ℝ) * T0) := hgron
    _ = C * d := by
      rw [hKco]
      dsimp [C]
      ring

end RieszChaos.ProofsB.SoftUniform
