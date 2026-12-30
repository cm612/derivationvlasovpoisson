module

public import RieszChaos.ProofsB.ZeroSub.ZscBackwardHS
public import RieszChaos.ProofsB.ZeroSub.ZsbRemove
public import RieszChaos.ProofsB.ZeroSub.ZscPairMoment
public import RieszChaos.ProofsB.VarSup.ProcessModulus

/-! # Uniform modulus for the regular quadratic approximations -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
variable {D : LinearisedData α T f} {χ : ℝ → ℝ}

noncomputable def zsc_quad (P : ZsbArray D F χ) {R : ℝ} (hR : 0 < R)
    (n : ℕ) (z : Config n) (t : processTimeInterval T) : ℝ :=
  if hn : 1 ≤ n then
    pairKernelAverage (fun x y => -(P R hR n hn).P 0 t x y) z +
      m (A_t_R (P R hR n hn).UR t)
  else 0

private theorem zsc_pair_neg {n : ℕ} (K : Phase → Phase → ℝ) (z : Config n) :
    pairKernelAverage (fun x y => -K x y) z = -pairKernelAverage K z := by
  unfold pairKernelAverage
  simp only [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split <;> simp

theorem zsc_quad_modulus (H : ZsbFamily α T f F (rieszField α f))
    {P : ZsbArray D F χ} (hp : ZsbRegular P)
    {R : ℝ} (hR : 0 < R) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n : ℕ, ∀ hn : 1 ≤ n, ∀ t u : processTimeInterval T,
      let B := P R hR n hn
      kernelHSNorm (vlasovMeasure (F n) 0) (B.P 0 t - B.P 0 u) +
        |m (A_t_R B.UR t) - m (A_t_R B.UR u)| ≤ C * |(t : ℝ) - u|)
    {ε : ℝ} (he : 0 < ε) {δ : ℝ≥0∞} (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ n, initialProductLaw (F n 0) n
      {z | ∃ s t, s ≤ t ∧ dist s t < r ∧
        ε < |zsc_quad P hR n z t - zsc_quad P hR n z s|} ≤ δ := by
  let _ : ∀ n, IsProbabilityMeasure (initialProductLaw (F n 0) n) :=
    fun n => zz_init_prob (H.prob n 0 (zov_zero_mem H.hT)) n
  have h0 := zov_zero_mem H.hT
  refine varSup_process_modulus H.hT (zsc_quad P hR) ?_ (L := 4*C^2) (by positivity) ?_ he hd
  · intro n z
    by_cases hn : 1 ≤ n
    · let B := P R hR n hn
      have hc (i j : Fin n) :
          Continuous (fun t : processTimeInterval T => -B.P 0 t (z i) (z j)) := by
        apply Continuous.neg
        exact (hp.1 R hR n hn).comp_continuous
          ((continuous_const.prodMk continuous_subtypeVal).prodMk
            (continuous_const (y := (z i,z j))))
          (fun t => ⟨⟨h0, mem_profileTimeInterval_of_mem_processTimeInterval t.2⟩, mem_univ _⟩)
      have hf : Continuous (fun t : processTimeInterval T => m (A_t_R B.UR t)) := by
        apply (show LipschitzWith ⟨C, hC⟩ _ from LipschitzWith.of_dist_le_mul (fun t u => ?_)).continuous
        rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
        exact (le_add_of_nonneg_left (kernelHSNorm_nonneg _ _)).trans (hbound n hn t u)
      change Continuous (fun t => zsc_quad P hR n z t)
      simp only [zsc_quad, dite_eq_left hn]
      refine Continuous.add ?_ hf
      unfold pairKernelAverage
      exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun j _ => by
          by_cases hij : i < j
          · simpa only [if_pos hij] using hc i j
          · simpa only [if_neg hij] using (continuous_const (y := (0 : ℝ))))
    · change Continuous (fun t => zsc_quad P hR n z t)
      simpa only [zsc_quad, dite_eq_right hn] using
        (continuous_const : Continuous (fun _ : processTimeInterval T => (0 : ℝ)))
  · intro n s t
    by_cases hn : 1 ≤ n
    · let μ := vlasovMeasure (F n) 0
      let _ : IsProbabilityMeasure μ := zer_oneParticle_isProb (F n 0) (H.prob n 0 h0)
      let B := P R hR n hn
      let K := B.P 0 t
      let J := B.P 0 s
      let c := m (A_t_R B.UR t)
      let d := m (A_t_R B.UR s)
      have hs := mem_profileTimeInterval_of_mem_processTimeInterval s.2
      have ht := mem_profileTimeInterval_of_mem_processTimeInterval t.2
      obtain ⟨hKm, hK2⟩ := zsc_backward_hs H hp hR hn h0 ht
      obtain ⟨hJm, hJ2⟩ := zsc_backward_hs H hp hR hn h0 hs
      have hdiff : Measurable (Function.uncurry (K-J)) := hKm.sub hJm
      have hmem : MemLp (Function.uncurry (K-J)) 2 (μ.prod μ) := hK2.sub hJ2
      have hc : IsSeparatelyCentred μ (K-J) := by
        constructor <;> intro z
        · change (∫ w, K z w - J z w ∂μ) = 0
          rw [integral_sub (zsc_backward_slice H hp hR hn h0 ht z)
            (zsc_backward_slice H hp hR hn h0 hs z), (B.centred 0 h0 t ht).1 z,
            (B.centred 0 h0 s hs).1 z, sub_zero]
        · change (∫ w, K w z - J w z ∂μ) = 0
          have he : (fun w => K w z - J w z) = fun w => K z w - J z w :=
            funext fun w => congrArg₂ Sub.sub (B.symmetric 0 h0 t ht w z) (B.symmetric 0 h0 s hs w z)
          rw [he]
          rw [integral_sub (zsc_backward_slice H hp hR hn h0 ht z)
            (zsc_backward_slice H hp hR hn h0 hs z), (B.centred 0 h0 t ht).1 z,
            (B.centred 0 h0 s hs).1 z, sub_zero]
      have hB := hbound n hn t s
      have hKn : kernelHSNorm μ (K-J) ≤ C * dist s t := by
        rw [dist_comm s t, Subtype.dist_eq, Real.dist_eq]
        exact (le_add_of_nonneg_right (abs_nonneg _)).trans hB
      have hcd : |-c - -d| ≤ C * dist s t := by
        rw [dist_comm s t, Subtype.dist_eq, Real.dist_eq, neg_sub_neg, abs_sub_comm]
        exact (le_add_of_nonneg_left (kernelHSNorm_nonneg _ _)).trans hB
      have hm := zsc_pair_moment (n := n) hdiff hmem hc (-c) (-d) C (dist s t) hKn hcd
      have he (z : Config n) : (zsc_quad P hR n z t - zsc_quad P hR n z s)^2 =
          ((pairKernelAverage K z + -c) - (pairKernelAverage J z + -d))^2 := by
        simp only [zsc_quad, dite_eq_left hn, zsc_pair_neg]
        change (-pairKernelAverage K z + c - (-pairKernelAverage J z + d))^2 = _
        ring
      simp_rw [he]
      exact hm
    · refine ⟨?_, ?_⟩
      · simp [zsc_quad, dite_eq_right hn]
      · simp only [zsc_quad, dite_eq_right hn, sub_self, zero_pow (by norm_num : 2 ≠ 0),
          integral_zero]
        positivity

#print axioms zsc_pair_neg
#print axioms zsc_quad
#print axioms zsc_quad_modulus

end RieszChaos.ProofsB
