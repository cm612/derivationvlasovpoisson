module
public import RepulsiveChaos.Fast.Passage.AffineMetric

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

theorem affine_excursion_le_dim (D : ℝ) (hD : 0 < D) (d : ℕ) (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      p.D=D → N₀ ≤ p.N → StressData p a → p.sigma ≤ 1/2 →
      ∀ (P : CoordinateProj d) (H s rho c : ℝ), speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
      0 < c → c ≤ 1 → FastGeometryAt c K →
      ∀ tests : FrameTests d, tests.Valid →
      (∀ b ∈ tests.frames, ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2)) →
      ∀ (i j : Fin n) (e : ℝ × ℝ), i ≠ j → retainedExcursion a H s rho i j e →
      fastPassage p a H c i j e → fastExteriorGood a H c i j e →
      excursionAffine a P H tests i j e ≤ C*(impactParameter a H i j e+excursionDirection a H i j e+metricKappa p+
        (e.2-e.1)*(∫ τ in Icc e.1 e.2,kineticRow p a P H τ tests i+kineticRow p a P H τ tests j)) := by
  obtain ⟨C₁,hC₁,hframe⟩ := affine_frame_metric_bound d K hK
  obtain ⟨C₂,hC₂,hweight⟩ := FastProofs.frame_weight_sum
  obtain ⟨N₀,hball⟩ := marked_ball_membership D hD
  refine ⟨C₁*(C₂+1),by positivity,N₀,?_⟩
  intro n p a hp hN ha hσ P H s rho c hH hs hrho hc hc1 hgeom tests htests hb i j e hij he hf hg
  let Q := impactParameter a H i j e+excursionDirection a H i j e+metricKappa p
  let w (b : Frame) := excursionFrameWeight a H b i e
  let F (b : Frame) (τ : ℝ) := frameChi a H τ b i*metricKinetic p a P H τ b (tests.test b) i+
    frameChi a H τ b j*metricKinetic p a P H τ b (tests.test b) j
  have hW : (∑ b ∈ tests.frames,w b) ≤ C₂ := by
    exact (Finset.sum_le_sum (fun b _ => min_le_left _ _)).trans (hweight tests.frames (scaledV a H e.1 i))
  have hQ : 0 ≤ Q := by
    obtain ⟨t,ht,hrt,_⟩ := impact_geometry_checked a H (StressChord.speedScale_pos hH) s rho K hK hrho p ha hs i j e hij he
      (fun τ hτ => (hgeom p a ha hσ H s rho hH hs hrho i j e hij he hf hg τ hτ).1)
    exact add_nonneg (add_nonneg ((norm_nonneg _).trans hrt) (crossNorm_nonneg _ _)) (by unfold metricKappa; positivity)
  have hlen : 0 ≤ e.2-e.1 := sub_nonneg.mpr he.1.2.1.le
  have hFI (b : Frame) (hb' : b ∈ tests.frames) : IntegrableOn (F b) (Icc e.1 e.2) :=
    (((weightedKinetic_cont p a ha P H s hH hs b _ (htests b hb').1 i).add
      (weightedKinetic_cont p a ha P H s hH hs b _ (htests b hb').1 j)).integrableOn_Icc).mono_set (retained_time_mem he)
  have hFsum : (∑ b ∈ tests.frames,∫ τ in Icc e.1 e.2,F b τ) =
      ∫ τ in Icc e.1 e.2,kineticRow p a P H τ tests i+kineticRow p a P H τ tests j := by
    rw [← integral_finsetSum _ hFI]
    apply setIntegral_congr_fun measurableSet_Icc
    intro τ _
    simp only [F,kineticRow]
    rw [Finset.sum_add_distrib]
  have hInt : 0 ≤ ∫ τ in Icc e.1 e.2,kineticRow p a P H τ tests i+kineticRow p a P H τ tests j :=
    integral_nonneg fun τ => add_nonneg (kineticRow_nn p a P H τ tests (fun b hb => (htests b hb).1) i)
      (kineticRow_nn p a P H τ tests (fun b hb => (htests b hb).1) j)
  unfold excursionAffine
  change (∑ b ∈ tests.frames,w b*(∫ u in Icc 0 1,‖excursionVector a P H e.2 b (tests.test b) i j u-
    excursionVector a P H e.1 b (tests.test b) i j u‖)) ≤ _
  calc
    _ ≤ ∑ b ∈ tests.frames,C₁*(w b*Q+(e.2-e.1)*(∫ τ in Icc e.1 e.2,F b τ)) := by
      apply Finset.sum_le_sum
      intro b hb'
      exact hframe p a ha hσ P H s rho c hc hc1 hgeom hH hs hrho b _ (htests b hb')
        (hball p a hp hN ha P H s hH hs b (hb b hb')) i j e hij he hf hg
    _ = C₁*((∑ b ∈ tests.frames,w b)*Q+(e.2-e.1)*(∫ τ in Icc e.1 e.2,kineticRow p a P H τ tests i+kineticRow p a P H τ tests j)) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hFsum]
    _ ≤ C₁*(C₂*Q+(e.2-e.1)*(∫ τ in Icc e.1 e.2,kineticRow p a P H τ tests i+kineticRow p a P H τ tests j)) :=
      mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_right hW hQ) _) hC₁.le
    _ ≤ _ := by
      change _ ≤ C₁*(C₂+1)*(Q+(e.2-e.1)*(∫ τ in Icc e.1 e.2,kineticRow p a P H τ tests i+kineticRow p a P H τ tests j))
      nlinarith [mul_nonneg hC₁.le hQ,mul_nonneg hC₂.le (mul_nonneg hlen hInt),mul_nonneg hC₁.le (mul_nonneg hC₂.le (mul_nonneg hlen hInt))]

/-- Uniform version across d=1,2; the constants are independent of n,p,a,H and the frame family. -/
theorem affine_excursion_le_at (D : ℝ) (hD : 0 < D) (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
      p.D=D → N₀ ≤ p.N → StressData p a → p.sigma ≤ 1/2 →
      ∀ (P : CoordinateProj d) (H s rho c : ℝ), (d=1 ∨ d=2) → speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
      0 < c → c ≤ 1 → FastGeometryAt c K →
      ∀ tests : FrameTests d, tests.Valid →
      (∀ b ∈ tests.frames, ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2)) →
      ∀ (i j : Fin n) (e : ℝ × ℝ), i ≠ j → retainedExcursion a H s rho i j e →
      fastPassage p a H c i j e → fastExteriorGood a H c i j e →
      excursionAffine a P H tests i j e ≤ C*(impactParameter a H i j e+excursionDirection a H i j e+metricKappa p+
        (e.2-e.1)*(∫ τ in Icc e.1 e.2,kineticRow p a P H τ tests i+kineticRow p a P H τ tests j)) := by
  obtain ⟨C₁,hC₁,N₁,h₁⟩ := affine_excursion_le_dim D hD 1 K hK
  obtain ⟨C₂,hC₂,N₂,h₂⟩ := affine_excursion_le_dim D hD 2 K hK
  refine ⟨C₁+C₂,by positivity,max N₁ N₂,?_⟩
  intro n d p a hp hN ha hσ P H s rho c hd hH hs hrho hc hc1 hgeom tests htests hb i j e hij he hf hg
  have hQ : 0 ≤ impactParameter a H i j e+excursionDirection a H i j e+metricKappa p+
        (e.2-e.1)*(∫ τ in Icc e.1 e.2,kineticRow p a P H τ tests i+kineticRow p a P H τ tests j) := by
    obtain ⟨t,ht,hrt,_⟩ := impact_geometry_checked a H (StressChord.speedScale_pos hH) s rho K hK hrho p ha hs i j e hij he
      (fun τ hτ => (hgeom p a ha hσ H s rho hH hs hrho i j e hij he hf hg τ hτ).1)
    exact add_nonneg (add_nonneg (add_nonneg ((norm_nonneg _).trans hrt) (crossNorm_nonneg _ _)) (by unfold metricKappa; positivity))
      (mul_nonneg (sub_nonneg.mpr he.1.2.1.le) (integral_nonneg fun τ => add_nonneg
        (kineticRow_nn p a P H τ tests (fun b hb => (htests b hb).1) i) (kineticRow_nn p a P H τ tests (fun b hb => (htests b hb).1) j)))
  rcases hd with rfl|rfl
  · exact (h₁ p a hp ((le_max_left _ _).trans hN) ha hσ P H s rho c hH hs hrho hc hc1 hgeom tests htests hb i j e hij he hf hg).trans
      (mul_le_mul_of_nonneg_right (by linarith) hQ)
  · exact (h₂ p a hp ((le_max_right _ _).trans hN) ha hσ P H s rho c hH hs hrho hc hc1 hgeom tests htests hb i j e hij he hf hg).trans
      (mul_le_mul_of_nonneg_right (by linarith) hQ)

end RepulsiveChaos
