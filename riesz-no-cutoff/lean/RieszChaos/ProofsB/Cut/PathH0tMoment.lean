module

public import RieszChaos.ProofsB.Cut.PathH0tMajorant
public import RieszChaos.ProofsB.Cut.SwcMarkMoment
public import RieszChaos.ProofsB.Cut.SwcPolynomialMoments

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter S11
open scoped ENNReal

theorem cut_path_h0t_newton_le {N : ℕ} (α : ℝ) (Z : Config N) :
    1 + ‖RieszChaos.rieszParticleField α Z‖ ≤ crudeH α Z := by
  unfold crudeH
  apply add_le_add_right
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)).2
  intro k
  have heq : RieszChaos.rieszParticleField α Z k =
      (velocity (Z k), S10.newtonAccel α N Z k) := by
    change (configVelocity Z k, RieszChaos.rieszAcceleration α Z k) = _
    unfold RieszChaos.rieszAcceleration S10.newtonAccel
    rw [one_div]
    rfl
  rw [heq, Prod.norm_def]
  apply le_trans _ (Finset.single_le_sum
    (f := fun p : Fin N => ‖velocity (Z p)‖ + ‖S10.newtonAccel α N Z p‖)
    (fun _ _ => by positivity) (Finset.mem_univ k))
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

/-- Hölder combines finite fourth moments of each mark with the
(4/3) moment of the Newton field. -/
theorem cut_path_h0t_mark_newton {N : ℕ} {μ : Measure (Config N)}
    (α : ℝ) (k : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hmark : ∀ l : Fin N, ∃ A ≥ 0, (∫⁻ Z,
      ENNReal.ofReal ((japaneseBracket (Z l)^k)^4) ∂μ) ≤ ENNReal.ofReal A)
    (hnewton : ∃ B ≥ 0, (∫⁻ Z, ENNReal.ofReal ((crudeH α Z)^(4/3:ℝ)) ∂μ) ≤ ENNReal.ofReal B) :
    Integrable (fun Z => (C * ∑ l, japaneseBracket (Z l)^k) *
      (1 + ‖RieszChaos.rieszParticleField α Z‖)) μ := by
  obtain ⟨B,hB,hnewton⟩ := hnewton
  have hpart (l : Fin N) : Integrable (fun Z => japaneseBracket (Z l)^k *
      (1 + ‖RieszChaos.rieszParticleField α Z‖)) μ := by
    obtain ⟨A,hA,hmark⟩ := hmark l
    let W := fun Z : Config N => japaneseBracket (Z l)^k
    let H := fun Z : Config N => crudeH α Z
    have hc : Continuous (fun z : Phase => japaneseBracket z) := by
      unfold japaneseBracket phaseNormSq
      fun_prop
    have hW : Measurable W := (hc.measurable.comp (measurable_pi_apply l)).pow_const _
    have hW₀ (Z) : 0 ≤ W Z := pow_nonneg (japaneseBracket_pos _).le _
    have hH : Measurable H := measurable_crudeH
    have hH₀ := crudeH_nonneg (N := N) α
    have hi : Integrable (fun Z => W Z * H Z) μ := by
      refine ⟨(hW.mul hH).aestronglyMeasurable,?_⟩
      change (∫⁻ Z, ‖W Z * H Z‖ₑ ∂μ) < ⊤
      have hn (Z : Config N) : ‖W Z * H Z‖ = W Z * H Z :=
        Real.norm_of_nonneg (mul_nonneg (hW₀ Z) (hH₀ Z))
      simp_rw [← ofReal_norm,hn]
      exact (cut_swc_holder_product hW hH hW₀ hH₀ hA hB hmark hnewton).trans_lt
        ENNReal.ofReal_lt_top
    have hF := (cut_asm_newton_meas α N).norm
    refine hi.mono' (hW.mul (measurable_const.add hF)).aestronglyMeasurable ?_
    filter_upwards with Z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW₀ Z) (by positivity))]
    exact mul_le_mul_of_nonneg_left (cut_path_h0t_newton_le α Z) (hW₀ Z)
  simpa only [Finset.sum_mul, mul_assoc] using
    (integrable_finsetSum Finset.univ (fun l _ => hpart l)).const_mul C

/-- Ordinary regimes have the moments required for any fixed polynomial
jet growth constant. -/
theorem cut_path_h0t_mark_newton_ordinary (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g) {N : ℕ} (hN : 1 ≤ N)
    (s : ℝ) (hs : s ∈ Icc 0 D.T) (k : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    Integrable (fun Z : Config N => (C * ∑ l, japaneseBracket (Z l)^k) *
      (1 + ‖RieszChaos.rieszParticleField D.α Z‖)) (productLaw (D.F N) s N) := by
  rw [hF N]
  apply cut_path_h0t_mark_newton D.α k hC
  · intro l
    obtain ⟨M,hM,HM⟩ := cut_swc_mark_moment hf k 4
    refine ⟨M,hM,le_trans (lintegral_mono fun Z => ?_) (HM s (profileTimeInterval_subset hs) N l l)⟩
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (pow_nonneg (japaneseBracket_pos (Z l)).le k)
      (le_add_of_nonneg_right (pow_nonneg (japaneseBracket_pos _).le _)) _)
  · obtain ⟨M,P,hM,HM⟩ := exists_productLaw_crudeH_rpow43_le hf D.hα
      (by linarith [predictionRow_d_nonneg D.hrow,D.hd])
    exact ⟨M*(N:ℝ)^P,by positivity,(HM s hs N hN).1⟩

end RieszChaos.ProofsB
