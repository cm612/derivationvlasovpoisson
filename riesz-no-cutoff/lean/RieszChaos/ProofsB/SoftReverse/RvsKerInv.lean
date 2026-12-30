module

public import RieszChaos.ProofsB.SoftReverse.RvsKerMass

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

variable {Ω : Type} [MeasurableSpace Ω]

/-- Hilbert–Schmidt sandwich: `‖P X Q‖_HS ≤ ‖P‖ ‖Q‖ ‖X‖_HS`. -/
lemma hs_sandwich {μ : Measure Ω} {X : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (P Q : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (hX : IsHilbertSchmidt X) :
    ∃ hPXQ : IsHilbertSchmidt (P * X * Q),
      hsNorm (P * X * Q) hPXQ ≤ ‖P‖ * (‖Q‖ * hsNorm X hX) := by
  obtain ⟨hPX, bPX⟩ := isHilbertSchmidt_comp_bounded_left P X hX
  have hPXm : IsHilbertSchmidt (P * X) := hPX
  obtain ⟨hPXQ, bPXQ⟩ := isHilbertSchmidt_comp_bounded_right (P * X) Q hPXm
  refine ⟨hPXQ, ?_⟩
  have h1 := bPXQ hPXQ
  have h2 := bPX hPXm
  calc hsNorm (P * X * Q) hPXQ ≤ ‖Q‖ * hsNorm (P * X) hPXm := h1
    _ ≤ ‖Q‖ * (‖P‖ * hsNorm X hX) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = ‖P‖ * (‖Q‖ * hsNorm X hX) := by ring

namespace RvsFeat

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}

section Inv

variable [IsProbabilityMeasure μ]

lemma adj_norm_le (F : RvsFeat μ m) (f : Lp ℝ 2 μ) : ‖F.adj f‖ ≤ ‖f‖ := by
  have h1 : inner ℝ (F.adj f) (F.adj f) = inner ℝ f (F.emb (F.adj f)) := F.adj_inner f (F.adj f)
  have h3 : ‖F.adj f‖ ^ 2 ≤ ‖f‖ * ‖F.adj f‖ := by
    rw [← real_inner_self_eq_norm_sq, h1]
    calc inner ℝ f (F.emb (F.adj f)) ≤ ‖f‖ * ‖F.emb (F.adj f)‖ := real_inner_le_norm _ _
      _ = ‖f‖ * ‖F.adj f‖ := by rw [F.emb_norm]
  nlinarith [norm_nonneg f, norm_nonneg (F.adj f)]

lemma Th_norm_le (F : RvsFeat μ m) (h : RvsV m →L[ℝ] RvsV m) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ x, ‖h x‖ ≤ c * ‖x‖) : ‖F.Th h‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc0 (fun f => ?_)
  rw [Th_apply, F.emb_norm]
  calc ‖h (F.adj f)‖ ≤ c * ‖F.adj f‖ := hc _
    _ ≤ c * ‖f‖ := mul_le_mul_of_nonneg_left (F.adj_norm_le f) hc0

lemma Th_add (F : RvsFeat μ m) (h k : RvsV m →L[ℝ] RvsV m) :
    F.Th (h + k) = F.Th h + F.Th k := by
  refine ContinuousLinearMap.ext fun f => ?_
  simp [Th_apply]

lemma Th_zero (F : RvsFeat μ m) : F.Th (0 : RvsV m →L[ℝ] RvsV m) = 0 := by
  refine ContinuousLinearMap.ext fun f => ?_
  simp [Th_apply]

lemma Th_mul (F : RvsFeat μ m) (h k : RvsV m →L[ℝ] RvsV m) :
    F.Th h * F.Th k = F.Th (h * k) := by
  refine ContinuousLinearMap.ext fun f => ?_
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, Th_apply, F.adj_emb]

lemma Th_inv_aux (F : RvsFeat μ m) {h k : RvsV m →L[ℝ] RvsV m}
    (hk : (1 + h) * (1 + k) = 1) : (1 + F.Th h) * (1 + F.Th k) = 1 := by
  have hz : h + k + h * k = 0 := by
    have e : (1 + h) * (1 + k) = 1 + (h + k + h * k) := by noncomm_ring
    rw [e] at hk
    simpa using hk
  have e : (1 + F.Th h) * (1 + F.Th k) = 1 + F.Th (h + k + h * k) := by
    rw [Th_add, Th_add, ← Th_mul]
    noncomm_ring
  rw [e, hz, Th_zero, add_zero]

/-- Norm bound for the inverse: `(1+T)(1+D) = 1`, `‖T‖ ≤ c` give `‖1+D‖(1-c) ≤ 1`. -/
lemma inv_norm_le {T D : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {c : ℝ} (hc : ‖T‖ ≤ c)
    (h : (1 + T) * (1 + D) = 1) : ‖1 + D‖ * (1 - c) ≤ 1 := by
  have h' : (1 + D) + T * (1 + D) = 1 := by
    have e : (1 + T) * (1 + D) = (1 + D) + T * (1 + D) := by noncomm_ring
    rw [← e]
    exact h
  have e : (1 + D) = 1 - T * (1 + D) := eq_sub_of_add_eq h'
  have h1 : ‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ ≤ 1 := by
    rw [ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  have h2 : ‖T * (1 + D)‖ ≤ c * ‖1 + D‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  have h3 : ‖1 + D‖ ≤ ‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ + ‖T * (1 + D)‖ :=
    (congrArg norm e).le.trans (norm_sub_le _ _)
  nlinarith

/-- **K7.** Inverse perturbation: with `(1+h)(1+d) = 1`, `‖T‖ ≤ 1/8`, `‖h‖ ≤ 1/7` and
`(1+T)(1+D) = 1 = (1+D)(1+T)`, the operator `D` is Hilbert–Schmidt and
`|√(rvsHS d) − ‖D‖_HS| ≤ 2ε`. -/
theorem rvs_ker_inverse (F : RvsFeat μ m) (h : RvsV m →L[ℝ] RvsV m)
    (hh : h.toLinearMap.IsSymmetric) (hh7 : ∀ x, ‖h x‖ ≤ 1 / 7 * ‖x‖)
    (d : RvsV m →L[ℝ] RvsV m) (hd : d.toLinearMap.IsSymmetric)
    (hdinv : (1 + h) * (1 + d) = 1)
    {H : Ω → Ω → ℝ} (hH : IsHilbertSchmidtKernel μ H)
    {T D : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator H T)
    (hT8 : ‖T‖ ≤ 1 / 8)
    (hD1 : (1 + T) * (1 + D) = 1) (hD2 : (1 + D) * (1 + T) = 1)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∫ p : Ω × Ω, (H p.1 p.2 - F.Kh h p.1 p.2) ^ 2 ∂(μ.prod μ) ≤ ε ^ 2) :
    ∃ hD : IsHilbertSchmidt D, |Real.sqrt (rvsHS d) - hsNorm D hD| ≤ 2 * ε := by
  have hTHS : IsHilbertSchmidt T :=
    RieszChaos.Proofs.isHilbertSchmidt_of_representsIntegralOperator_proof hH hT
  obtain ⟨b, lam, heig, hbd⟩ := rvs_spec h hh
  have hh7' : ‖h‖ ≤ 1 / 7 := ContinuousLinearMap.opNorm_le_bound h (by norm_num) hh7
  have hlam : ∀ i, 1 + lam i ≠ 0 := fun i => by
    have hl := abs_le.1 ((hbd i).trans hh7')
    intro h0
    linarith [hl.1]
  -- two-sided inverse
  have hdinv2 : (1 + d) * (1 + h) = 1 := by
    have h1 : (1 + h).toLinearMap ∘ₗ (1 + d).toLinearMap = LinearMap.id := by
      refine LinearMap.ext fun x => ?_
      have := congrArg (fun S : RvsV m →L[ℝ] RvsV m => S x) hdinv
      simpa using this
    have h2 := (LinearMap.comp_eq_id_comm ℝ (RvsV m)).mp h1
    refine ContinuousLinearMap.ext fun x => ?_
    have := LinearMap.congr_fun h2 x
    simpa using this
  -- eigenvalues of d on the eigenbasis of h
  have hdeig : ∀ i, d (b i) = ((1 + lam i)⁻¹ - 1) • b i := by
    intro i
    have hb : (1 + h) (b i) = (1 + lam i) • b i := by
      simp [heig i, add_smul]
    have hk : (1 + d) ((1 + lam i) • b i) = b i := by
      rw [← hb]
      have := congrArg (fun S : RvsV m →L[ℝ] RvsV m => S (b i)) hdinv2
      simpa using this
    have h3 : (1 + lam i) • (1 + d) (b i) = b i := by
      rw [← map_smul]
      exact hk
    have h4 : (1 + d) (b i) = (1 + lam i)⁻¹ • b i := by
      calc (1 + d) (b i) = (1 + lam i)⁻¹ • ((1 + lam i) • (1 + d) (b i)) := by
            rw [smul_smul, inv_mul_cancel₀ (hlam i), one_smul]
        _ = (1 + lam i)⁻¹ • b i := by rw [h3]
    have h5 : d (b i) = (1 + d) (b i) - b i := by
      rw [show (1 + d) (b i) = b i + d (b i) by simp]
      abel
    rw [h5, h4, sub_smul, one_smul]
  have hd_hs := F.hsNorm_Th_sq d hd b (fun i => (1 + lam i)⁻¹ - 1) hdeig
  have hsqrt : Real.sqrt (rvsHS d) = hsNorm (F.Th d) (F.Th_hs d hd) := by
    rw [← hd_hs, Real.sqrt_sq (hsNorm_nonneg _ _)]
  -- algebra of T_h, T_d
  have hTh1 : (1 + F.Th h) * (1 + F.Th d) = 1 := F.Th_inv_aux hdinv
  have hTh2 : (1 + F.Th d) * (1 + F.Th h) = 1 := F.Th_inv_aux hdinv2
  have hD_n : ‖1 + D‖ ≤ 8 / 7 := by
    have := inv_norm_le hT8 hD1
    linarith
  have hTd_n : ‖1 + F.Th d‖ ≤ 7 / 6 := by
    have hc : ‖F.Th h‖ ≤ 1 / 7 := F.Th_norm_le h (by norm_num) hh7
    have := inv_norm_le hc hTh1
    linarith
  -- kernel bounds
  have hε' : ∫ p : Ω × Ω, (F.Kh h p.1 p.2 - H p.1 p.2) ^ 2 ∂(μ.prod μ) ≤ ε ^ 2 := by
    refine le_of_eq_of_le ?_ hε
    exact integral_congr_ae (Eventually.of_forall fun p => by ring)
  obtain ⟨hX1, hX1b, -⟩ := diff_bounds (F.kernel_hs h) hH (F.rep_Th h hh) hT
    (fun g => F.Kh_section_integrable h g) (fun g => section_integrable hH g) hε0 hε'
  obtain ⟨hX2, hX2b, -⟩ := diff_bounds hH (F.kernel_hs h) hT (F.rep_Th h hh)
    (fun g => section_integrable hH g) (fun g => F.Kh_section_integrable h g) hε0 hε
  -- factorisations
  have key1 : (1 + D) * (F.Th h - T) * (1 + F.Th d) = D - F.Th d := by
    have e : (1 + D) * (F.Th h - T) * (1 + F.Th d)
        = (1 + D) * ((1 + F.Th h) * (1 + F.Th d)) - ((1 + D) * (1 + T)) * (1 + F.Th d) := by
      simp only [mul_assoc, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one]
      abel
    rw [e, hTh1, hD2]
    simp only [mul_one, one_mul]
    abel
  have key2 : (1 + F.Th d) * (T - F.Th h) * (1 + D) = F.Th d - D := by
    have e : (1 + F.Th d) * (T - F.Th h) * (1 + D)
        = (1 + F.Th d) * ((1 + T) * (1 + D)) - ((1 + F.Th d) * (1 + F.Th h)) * (1 + D) := by
      simp only [mul_assoc, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one]
      abel
    rw [e, hD1, hTh2]
    simp only [mul_one, one_mul]
    abel
  obtain ⟨hA, bA⟩ := hs_sandwich (1 + D) (1 + F.Th d) hX1
  obtain ⟨hB, bB⟩ := hs_sandwich (1 + F.Th d) (1 + D) hX2
  have hDT : IsHilbertSchmidt (D - F.Th d) := by
    rw [← key1]
    exact hA
  have hTDD : IsHilbertSchmidt (F.Th d - D) := by
    rw [← key2]
    exact hB
  have hsDT : hsNorm (D - F.Th d) hDT ≤ 2 * ε := by
    rw [hsNorm_congr_op key1.symm hDT hA]
    refine bA.trans ?_
    calc ‖1 + D‖ * (‖1 + F.Th d‖ * hsNorm (F.Th h - T) hX1)
        ≤ 8 / 7 * (7 / 6 * ε) :=
          mul_le_mul hD_n (mul_le_mul hTd_n hX1b (hsNorm_nonneg _ _) (by norm_num))
            (mul_nonneg (norm_nonneg _) (hsNorm_nonneg _ _)) (by norm_num)
      _ ≤ 2 * ε := by linarith
  have hsTD : hsNorm (F.Th d - D) hTDD ≤ 2 * ε := by
    rw [hsNorm_congr_op key2.symm hTDD hB]
    refine bB.trans ?_
    calc ‖1 + F.Th d‖ * (‖1 + D‖ * hsNorm (T - F.Th h) hX2)
        ≤ 7 / 6 * (8 / 7 * ε) :=
          mul_le_mul hTd_n (mul_le_mul hD_n hX2b (hsNorm_nonneg _ _) (by norm_num))
            (mul_nonneg (norm_nonneg _) (hsNorm_nonneg _ _)) (by norm_num)
      _ ≤ 2 * ε := by linarith
  -- D is Hilbert–Schmidt: D = -T(1+D)
  have hTT : IsHilbertSchmidt (T * (1 + D)) :=
    (isHilbertSchmidt_comp_bounded_right T (1 + D) hTHS).1
  have hDHS : IsHilbertSchmidt D := by
    have e : D = -(T * (1 + D)) := by
      have h' : (1 + D) + T * (1 + D) = 1 := by
        have e' : (1 + T) * (1 + D) = (1 + D) + T * (1 + D) := by noncomm_ring
        rw [← e']
        exact hD1
      have h'' : 1 + D = 1 - T * (1 + D) := eq_sub_of_add_eq h'
      calc D = (1 + D) - 1 := by abel
        _ = (1 - T * (1 + D)) - 1 := congrArg (fun x => x - 1) h''
        _ = -(T * (1 + D)) := by abel
    rw [e]
    have h2 := isHilbertSchmidt_smul _ hTT (-1)
    simpa [neg_smul, one_smul] using h2
  refine ⟨hDHS, ?_⟩
  rw [hsqrt]
  have hadd1 : IsHilbertSchmidt ((D - F.Th d) + F.Th d) := by
    rw [sub_add_cancel]
    exact hDHS
  have up := hsNorm_add_le hDT (F.Th_hs d hd) hadd1
  rw [hsNorm_congr_op (sub_add_cancel D (F.Th d)) hadd1 hDHS] at up
  have hadd2 : IsHilbertSchmidt ((F.Th d - D) + D) := by
    rw [sub_add_cancel]
    exact F.Th_hs d hd
  have down := hsNorm_add_le hTDD hDHS hadd2
  rw [hsNorm_congr_op (sub_add_cancel (F.Th d) D) hadd2 (F.Th_hs d hd)] at down
  rw [abs_sub_le_iff]
  constructor <;> linarith

end Inv

end RvsFeat

end RieszChaos.ProofsB
