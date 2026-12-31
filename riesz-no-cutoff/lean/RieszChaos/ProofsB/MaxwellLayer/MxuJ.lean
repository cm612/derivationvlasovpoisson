module

public import RieszChaos.ProofsB.MaxwellLayer.MxuI

/-! # Corrections: additivity, homogeneity and the crude bound of `Good` -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- A symbol with uniform polynomial bounds has a polynomial bound of the size of the symbol. -/
lemma mxj_symbol_bound {T : ℝ} {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds T a) :
    ∃ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      ‖a s z‖ ≤ M * japaneseBracket z ^ k := by
  obtain ⟨k, C, hC, H⟩ := ha.bound 0
  exact ⟨k, C, hC, fun s hs z => by simpa [norm_iteratedFDeriv_zero] using H s hs z⟩

/-- The sum of two symbols has the sum of the centred kernels. -/
lemma mxj_B_add_K {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {a b : Phase → Pos} (ka kb : ℕ)
    (ha : Measurable a) (hb : Measurable b) {Ma Mb : ℝ} (hMa : 0 ≤ Ma) (hMb : 0 ≤ Mb)
    (hba : ∀ z, ‖a z‖ ≤ Ma * japaneseBracket z ^ ka)
    (hbb : ∀ z, ‖b z‖ ≤ Mb * japaneseBracket z ^ kb) {N : ℕ} (Z : Config N) :
    B f s (fun z => a z + b z) (rieszKernel 2) Z = B f s a (rieszKernel 2) Z + B f s b (rieszKernel 2) Z :=
  mxi_B_add h ka kb (RieszChaos.Proofs.pr_rieszKernel_measurable 2) (fun y => rieszKernel_neg 2 y)
    zero_le_one
    (fun y => by rw [norm_rieszKernel_two, one_mul]; exact le_add_of_nonneg_right zero_le_one)
    hs ha hb hMa hMb hba hbb Z

/-- The transport derivative is additive, at every configuration where the two summands are
differentiable. -/
lemma mxj_transport_add {N : ℕ} {T : ℝ} {S : ℝ → Config N → Config N}
    {P Q : ℝ → Config N → ℝ} {s : ℝ} (Z : Config N)
    (hP : DifferentiableWithinAt ℝ (fun t : ℝ => P t (S (t - s) Z)) (profileTimeInterval T) s)
    (hQ : DifferentiableWithinAt ℝ (fun t : ℝ => Q t (S (t - s) Z)) (profileTimeInterval T) s) :
    particleTransportDerivative T S (fun t Z' => P t Z' + Q t Z') s Z =
      particleTransportDerivative T S P s Z + particleTransportDerivative T S Q s Z := by
  unfold particleTransportDerivative
  exact derivWithin_add hP hQ

/-- The transport derivative commutes with scalar multiples, at differentiable configurations. -/
lemma mxj_transport_smul {N : ℕ} {T : ℝ} {S : ℝ → Config N → Config N}
    {P : ℝ → Config N → ℝ} {s : ℝ} (r : ℝ) (Z : Config N)
    (hP : DifferentiableWithinAt ℝ (fun t : ℝ => P t (S (t - s) Z)) (profileTimeInterval T) s) :
    particleTransportDerivative T S (fun t Z' => r * P t Z') s Z =
      r * particleTransportDerivative T S P s Z := by
  unfold particleTransportDerivative
  exact derivWithin_const_mul r hP

/-- The transport derivative of the zero observable vanishes. -/
lemma mxj_transport_zero {N : ℕ} {T : ℝ} {S : ℝ → Config N → Config N} (s : ℝ) (Z : Config N) :
    particleTransportDerivative T S (fun _ _ => (0 : ℝ)) s Z = 0 := by
  unfold particleTransportDerivative
  simp

/-- Along a product law, almost every configuration is collision-free. -/
lemma mxj_ae_free {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) (N : ℕ) :
    ∀ᵐ Z : Config N ∂(productLaw f s N), IsCollisionFree Z := by
  have hnull := productMeasure_collisionSet_eq_zero (mxk_meas_of_cont h hs) N
  rw [ae_iff]
  refine measure_mono_null (fun Z hZ => ?_) hnull
  by_contra hc
  exact hZ ((isCollisionFree_iff_not_mem_collisionSet Z).mpr hc)

/-- The first norm of the pair average is integrable, for a symbol with uniform polynomial bounds,
and bounded by four times the first norm of the kernel. -/
lemma mxj_pA {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) (k : ℕ)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds T a) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ z, ‖a s z‖ ≤ M * japaneseBracket z ^ k) {N : ℕ} :
    Integrable (fun Z : Config N => pairKernelAverage
        (separatelyCentredKernel (vlasovMeasure f s) (symbolKernel 2 a s)) Z) (productLaw f s N) ∧
      ∫ Z : Config N, |pairKernelAverage
          (separatelyCentredKernel (vlasovMeasure f s) (symbolKernel 2 a s)) Z|
            ∂(productLaw f s N) ≤
        4 * (N : ℝ) * ∫ p : Phase × Phase, |ker (a s) (rieszKernel 2) p.1 p.2|
          ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
  obtain ⟨hm, hj, hr, hc⟩ := mxi_symbol_first h k ha hs hM hb
  obtain ⟨Φ, hΦ⟩ := mxe_frame h
  haveI : IsProbabilityMeasure (vlasovMeasure f s) := mxe_prob h hΦ hs
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hz : ∀ Z : Config 0, pairKernelAverage
        (separatelyCentredKernel (vlasovMeasure f s) (symbolKernel 2 a s)) Z = 0 :=
      fun Z => RieszChaos.pairKernelAverage_of_le_one (by norm_num) _ Z
    refine ⟨(integrable_zero _ _ _).congr (ae_of_all _ fun Z => (hz Z).symm), ?_⟩
    simp [hz]
  · exact mxk_first hN hm hj hr hc

/-- Additivity of `Good`: the corrections add, and so do their transport residuals. -/
theorem mxu_good_add : MxuGoodAdd := by
  intro T f h ε N S a b C D ha hb hGa hGb
  obtain ⟨P, hPm, hPT, hPb, hPmi, hPres⟩ := hGa
  obtain ⟨Q, hQm, hQT, hQb, hQmi, hQres⟩ := hGb
  refine ⟨fun t Z => P t Z + Q t Z, hPm.add hQm,
    fun s hs Z hZ => (hPT s hs Z hZ).add (hQT s hs Z hZ),
    fun s hs Z => by
      show |P s Z + Q s Z| ≤ C + D
      exact (abs_add_le _ _).trans (add_le_add (hPb s hs Z) (hQb s hs Z)), ?_, ?_⟩
  · intro s hs'
    have hs : s ∈ profileTimeInterval T := ⟨hs'.1, by linarith [hs'.2]⟩
    obtain ⟨hPi1, hPi2⟩ := hPmi s hs'
    obtain ⟨hQi1, hQi2⟩ := hQmi s hs'
    obtain ⟨ka, Ma, hMa, hba⟩ := mxj_symbol_bound ha.1
    obtain ⟨kb, Mb, hMb, hbb⟩ := mxj_symbol_bound hb.1
    have hmA := (ha.1.smooth s hs).continuous.measurable
    have hmB := (hb.1.smooth s hs).continuous.measurable
    have hae := mxj_ae_free h hs N
    refine ⟨hPi1.add hQi1, ?_⟩
    have hsum : Integrable (fun Z : Config N => particleTransportDerivative T S P s Z +
        pairKernelAverage (separatelyCentredKernel (vlasovMeasure f s) (symbolKernel 2 a s)) Z +
        (particleTransportDerivative T S Q s Z +
        pairKernelAverage (separatelyCentredKernel (vlasovMeasure f s) (symbolKernel 2 b s)) Z))
        (productLaw f s N) := hPi2.add hQi2
    refine hsum.congr ?_
    filter_upwards [hae] with Z hZ
    have hPd := hPT s hs Z hZ
    have hQd := hQT s hs Z hZ
    have e1 := mxj_transport_add (T := T) (S := S) (P := P) (Q := Q) Z hPd hQd
    have e2 : pairKernelAverage (separatelyCentredKernel (vlasovMeasure f s)
        (symbolKernel 2 (a + b) s)) Z = pairKernelAverage (separatelyCentredKernel (vlasovMeasure f s)
        (symbolKernel 2 a s)) Z + pairKernelAverage (separatelyCentredKernel (vlasovMeasure f s)
        (symbolKernel 2 b s)) Z :=
      mxj_B_add_K h hs ka kb hmA hmB hMa hMb (hba s hs) (hbb s hs) Z
    rw [e1, e2]
    ring
  · intro s hs'
    have hs : s ∈ profileTimeInterval T := ⟨hs'.1, by linarith [hs'.2]⟩
    obtain ⟨-, hPi2⟩ := hPmi s hs'
    obtain ⟨-, hQi2⟩ := hQmi s hs'
    obtain ⟨ka, Ma, hMa, hba⟩ := mxj_symbol_bound ha.1
    obtain ⟨kb, Mb, hMb, hbb⟩ := mxj_symbol_bound hb.1
    have hmA := (ha.1.smooth s hs).continuous.measurable
    have hmB := (hb.1.smooth s hs).continuous.measurable
    have hae := mxj_ae_free h hs N
    have hXa : Integrable (fun Z : Config N => particleTransportDerivative T S P s Z +
        B f s (a s) (rieszKernel 2) Z) (productLaw f s N) := hPi2
    have hXb : Integrable (fun Z : Config N => particleTransportDerivative T S Q s Z +
        B f s (b s) (rieszKernel 2) Z) (productLaw f s N) := hQi2
    have hkey : ∀ᵐ Z ∂(productLaw f s N),
        particleTransportDerivative T S (fun t Z' => P t Z' + Q t Z') s Z +
          B f s ((a + b) s) (rieszKernel 2) Z =
        (particleTransportDerivative T S P s Z + B f s (a s) (rieszKernel 2) Z) +
          (particleTransportDerivative T S Q s Z + B f s (b s) (rieszKernel 2) Z) := by
      filter_upwards [hae] with Z hZ
      rw [mxj_transport_add Z (hPT s hs Z hZ) (hQT s hs Z hZ)]
      have e : B f s ((a + b) s) (rieszKernel 2) Z =
          B f s (a s) (rieszKernel 2) Z + B f s (b s) (rieszKernel 2) Z :=
        mxj_B_add_K h hs ka kb hmA hmB hMa hMb (hba s hs) (hbb s hs) Z
      rw [e]
      ring
    have hres1 := hPres s hs'
    have hres2 := hQres s hs'
    unfold configL1Norm at hres1 hres2 ⊢
    calc ∫ Z : Config N, |particleTransportDerivative T S (fun t Z' => P t Z' + Q t Z') s Z +
          B f s ((a + b) s) (rieszKernel 2) Z| ∂(productLaw f s N)
        = ∫ Z : Config N, |(particleTransportDerivative T S P s Z + B f s (a s) (rieszKernel 2) Z) +
            (particleTransportDerivative T S Q s Z + B f s (b s) (rieszKernel 2) Z)| ∂(productLaw f s N) :=
          integral_congr_ae (hkey.mono fun Z hZ => congrArg abs hZ)
      _ ≤ ∫ Z : Config N, (|particleTransportDerivative T S P s Z + B f s (a s) (rieszKernel 2) Z| +
            |particleTransportDerivative T S Q s Z + B f s (b s) (rieszKernel 2) Z|) ∂(productLaw f s N) :=
          integral_mono (hXa.add hXb).abs (hXa.abs.add hXb.abs) (fun Z => abs_add_le _ _)
      _ = (∫ Z : Config N, |particleTransportDerivative T S P s Z + B f s (a s) (rieszKernel 2) Z|
            ∂(productLaw f s N)) +
          ∫ Z : Config N, |particleTransportDerivative T S Q s Z + B f s (b s) (rieszKernel 2) Z|
            ∂(productLaw f s N) :=
          integral_add hXa.abs hXb.abs
      _ ≤ C * (N : ℝ) ^ (coulombOmega + ε) + D * (N : ℝ) ^ (coulombOmega + ε) :=
          add_le_add hres1 hres2
      _ = (C + D) * (N : ℝ) ^ (coulombOmega + ε) := by ring

/-- Homogeneity of `Good`: the correction is multiplied by `r`, and so is its transport residual. -/
theorem mxu_good_smul : MxuGoodSmul := by
  intro T f h ε N S a C r ha hGa
  obtain ⟨P, hPm, hPT, hPb, hPmi, hPres⟩ := hGa
  refine ⟨fun t Z => r * P t Z, hPm.const_mul r, fun s hs Z hZ => (hPT s hs Z hZ).const_mul r,
    fun s hs Z => by
      show |r * P s Z| ≤ |r| * C
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hPb s hs Z) (abs_nonneg r), ?_, ?_⟩
  · intro s hs'
    have hs : s ∈ profileTimeInterval T := ⟨hs'.1, by linarith [hs'.2]⟩
    obtain ⟨hPi1, hPi2⟩ := hPmi s hs'
    have hae := mxj_ae_free h hs N
    refine ⟨hPi1.const_mul r, ?_⟩
    have hkey : ∀ᵐ Z ∂(productLaw f s N),
        particleTransportDerivative T S (fun t Z' => r * P t Z') s Z +
          B f s ((r • a) s) (rieszKernel 2) Z =
        r * (particleTransportDerivative T S P s Z + B f s (a s) (rieszKernel 2) Z) := by
      filter_upwards [hae] with Z hZ
      rw [mxj_transport_smul r Z (hPT s hs Z hZ)]
      have e : B f s ((r • a) s) (rieszKernel 2) Z = r * B f s (a s) (rieszKernel 2) Z :=
        mxi_B_smul f s r (a s) (rieszKernel 2) Z
      rw [e]
      ring
    exact (hPi2.const_mul r).congr (hkey.mono fun Z hZ => hZ.symm)
  · intro s hs'
    have hs : s ∈ profileTimeInterval T := ⟨hs'.1, by linarith [hs'.2]⟩
    have hae := mxj_ae_free h hs N
    have hres := hPres s hs'
    unfold configL1Norm at hres ⊢
    have hkey : ∀ᵐ Z ∂(productLaw f s N),
        |particleTransportDerivative T S (fun t Z' => r * P t Z') s Z +
          B f s ((r • a) s) (rieszKernel 2) Z| =
        |r| * |particleTransportDerivative T S P s Z + B f s (a s) (rieszKernel 2) Z| := by
      filter_upwards [hae] with Z hZ
      rw [mxj_transport_smul r Z (hPT s hs Z hZ)]
      have e : B f s ((r • a) s) (rieszKernel 2) Z = r * B f s (a s) (rieszKernel 2) Z :=
        mxi_B_smul f s r (a s) (rieszKernel 2) Z
      rw [e, ← mul_add, abs_mul]
    calc ∫ Z : Config N, |particleTransportDerivative T S (fun t Z' => r * P t Z') s Z +
          B f s ((r • a) s) (rieszKernel 2) Z| ∂(productLaw f s N)
        = ∫ Z : Config N, |r| * |particleTransportDerivative T S P s Z +
            B f s (a s) (rieszKernel 2) Z| ∂(productLaw f s N) := integral_congr_ae hkey
      _ = |r| * ∫ Z : Config N, |particleTransportDerivative T S P s Z +
            B f s (a s) (rieszKernel 2) Z| ∂(productLaw f s N) :=
          integral_const_mul _ _
      _ ≤ |r| * (C * (N : ℝ) ^ (coulombOmega + ε)) :=
          mul_le_mul_of_nonneg_left hres (abs_nonneg r)
      _ = |r| * C * (N : ℝ) ^ (coulombOmega + ε) := by ring

/-- The crude bound of `Good`: the correction is zero, and the transport residual is the pair
average of the symbol, bounded by the first norm of the kernel. -/
theorem mxu_good_crude : MxuGoodCrude := by
  intro T f h k
  obtain ⟨K₀, hK₀, hbd⟩ := mxu_ker_bound h k
  refine ⟨4 * K₀, by linarith, ?_⟩
  intro ε hε N S a ha q hq hb
  refine ⟨fun _ _ => (0 : ℝ), measurable_const, fun s hs Z hZ => differentiableWithinAt_const (0 : ℝ),
    fun s hs Z => by
      show |(0 : ℝ)| ≤ (N : ℝ) * (4 * K₀) * q
      rw [abs_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (by linarith)) hq, ?_, ?_⟩
  · intro s hs'
    have hs : s ∈ profileTimeInterval T := ⟨hs'.1, by linarith [hs'.2]⟩
    obtain ⟨hpA, -⟩ := mxj_pA h k ha.1 hs hq (hb s hs) (N := N)
    refine ⟨integrable_zero _ _ _, ?_⟩
    exact hpA.congr (ae_of_all _ fun Z => by simp [mxj_transport_zero])
  · intro s hs'
    have hs : s ∈ profileTimeInterval T := ⟨hs'.1, by linarith [hs'.2]⟩
    obtain ⟨-, hpA⟩ := mxj_pA h k ha.1 hs hq (hb s hs) (N := N)
    have hK := (hbd s hs (a s) (ha.1.smooth s hs).continuous.measurable q hq (hb s hs)).2.2
    unfold configL1Norm
    have hD0 : ∀ Z : Config N, particleTransportDerivative T S (fun _ _ => (0 : ℝ)) s Z +
        B f s (a s) (rieszKernel 2) Z = pairKernelAverage
          (separatelyCentredKernel (vlasovMeasure f s) (symbolKernel 2 (a) s)) Z := by
      intro Z
      rw [mxj_transport_zero, zero_add]
      rfl
    have hC0 : 0 ≤ (N : ℝ) * (4 * K₀) * q :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (by linarith)) hq
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have hz : ∀ Z : Config 0, |particleTransportDerivative T S (fun _ _ => (0 : ℝ)) s Z +
          B f s (a s) (rieszKernel 2) Z| = 0 := fun Z => by
        rw [hD0 Z, RieszChaos.pairKernelAverage_of_le_one (by norm_num), abs_zero]
      simp [hz]
    · have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (coulombOmega + ε) :=
        Real.one_le_rpow (by exact_mod_cast hN) (by unfold coulombOmega; linarith)
      calc ∫ Z : Config N, |particleTransportDerivative T S (fun _ _ => (0 : ℝ)) s Z +
            B f s (a s) (rieszKernel 2) Z| ∂(productLaw f s N)
          = ∫ Z : Config N, |pairKernelAverage
              (separatelyCentredKernel (vlasovMeasure f s) (symbolKernel 2 (a) s)) Z|
                ∂(productLaw f s N) := integral_congr_ae (ae_of_all _ fun Z => by simp only [hD0 Z])
        _ ≤ 4 * (N : ℝ) * (K₀ * q) := hpA.trans (mul_le_mul_of_nonneg_left hK (by positivity))
        _ = ((N : ℝ) * (4 * K₀) * q) * 1 := by ring
        _ ≤ ((N : ℝ) * (4 * K₀) * q) * (N : ℝ) ^ (coulombOmega + ε) :=
            mul_le_mul_of_nonneg_left h1 hC0

end RieszChaos.ProofsB.Mxw
