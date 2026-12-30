module

public import RieszChaos.ProofsB.Lead.SfnA
public import RieszChaos.ProofsB.Lead.LkiC
public import RieszChaos.ProofsB.I1TraceLog.TraceLogPerturb
public import RieszChaos.ProofsB.KernelNorm
public import RieszChaos.Proofs.KernelHS
public import RieszChaos.ProofsB.E4Inc.E4IncPhysRowPairCore
public import RieszChaos.ProofsB.ExactCoulombLeadingDefs

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal InnerProduct InnerProductSpace
namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- Negation of a represented operator. -/
lemma incRep_neg {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : Phase → Phase → ℝ} {B : ℝ}
    (hKm : Measurable (Function.uncurry K)) (hKb : ∀ x y, |K x y| ≤ B)
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator K T) :
    RepresentsIntegralOperator (fun x y => -K x y) (-T) := by
  intro f
  have hf : Integrable (fun y => (f : Phase → ℝ) y) μ := (Lp.memLp f).integrable one_le_two
  have hi : ∀ x, Integrable (fun y => K x y * (f : Phase → ℝ) y) μ := fun x =>
    hf.bdd_mul ((hKm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hKb x y)
  have hneg : ∀ᵐ x ∂μ, (((-T) f : Lp ℝ 2 μ) : Phase → ℝ) x = -((T f : Lp ℝ 2 μ) : Phase → ℝ) x := by
    filter_upwards [Lp.coeFn_neg (T f)] with x hx
    have e1 : (-T) f = -(T f) := rfl
    rw [e1, hx, Pi.neg_apply]
  filter_upwards [hT f, hneg] with x h1 h2
  rw [h2, h1, ← integral_neg]
  congr 1
  funext y
  simp only [neg_mul]

/-- Difference of two represented operators. -/
lemma incRep_sub {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K K' : Phase → Phase → ℝ} {B B' : ℝ}
    (hKm : Measurable (Function.uncurry K)) (hKb : ∀ x y, |K x y| ≤ B)
    (hK'm : Measurable (Function.uncurry K')) (hK'b : ∀ x y, |K' x y| ≤ B')
    {T T' : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hT : RepresentsIntegralOperator K T) (hT' : RepresentsIntegralOperator K' T') :
    RepresentsIntegralOperator (fun x y => K x y - K' x y) (T - T') := by
  intro f
  have hf : Integrable (fun y => (f : Phase → ℝ) y) μ := (Lp.memLp f).integrable one_le_two
  have hi : ∀ x, Integrable (fun y => K x y * (f : Phase → ℝ) y) μ := fun x =>
    hf.bdd_mul ((hKm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hKb x y)
  have hi' : ∀ x, Integrable (fun y => K' x y * (f : Phase → ℝ) y) μ := fun x =>
    hf.bdd_mul ((hK'm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hK'b x y)
  have hsub : ∀ᵐ x ∂μ, (((T - T') f : Lp ℝ 2 μ) : Phase → ℝ) x
      = ((T f : Lp ℝ 2 μ) : Phase → ℝ) x - ((T' f : Lp ℝ 2 μ) : Phase → ℝ) x := by
    filter_upwards [Lp.coeFn_sub (T f) (T' f)] with x hx
    have e1 : (T - T') f = T f - T' f := rfl
    rw [e1, hx, Pi.sub_apply]
  filter_upwards [hT f, hT' f, hsub] with x h1 h2 h3
  rw [h3, h1, h2, ← integral_sub (hi x) (hi' x)]
  congr 1
  funext y
  simp only [sub_mul]

/-- A bounded kernel representing a bounded operator gives a Hilbert--Schmidt
operator with HS norm at most the uniform bound `B` of the kernel. -/
lemma incHS_of_kernel {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : Phase → Phase → ℝ} (hKm : Measurable (Function.uncurry K))
    {B : ℝ} (hB0 : 0 ≤ B) (hKb : ∀ x y, |K x y| ≤ B)
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator K T) :
    ∃ h : IsHilbertSchmidt T, hsNorm T h ≤ B := by
  have hK : IsHilbertSchmidtKernel μ K := by
    unfold IsHilbertSchmidtKernel
    refine MemLp.of_bound hKm.aestronglyMeasurable B (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    exact hKb p.1 p.2
  have hHS : IsHilbertSchmidt T := isHilbertSchmidt_of_representsIntegralOperator_proof hK hT
  refine ⟨hHS, ?_⟩
  have hsq : kernelHSNormSq μ K ≤ B ^ 2 := by
    unfold kernelHSNormSq
    calc ∫ p : Phase × Phase, (K p.1 p.2) ^ 2 ∂(μ.prod μ)
        ≤ ∫ _p : Phase × Phase, B ^ 2 ∂(μ.prod μ) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun p => sq_nonneg _)
            (integrable_const _)
            (Filter.Eventually.of_forall fun p =>
              (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (hKb p.1 p.2) 2))
      _ = B ^ 2 := by simp
  refine (hsNorm_le_kernelHSNorm_of_representsIntegralOperator hK hT hHS).trans ?_
  unfold kernelHSNorm
  calc Real.sqrt (kernelHSNormSq μ K) ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt hsq
    _ = B := Real.sqrt_sq hB0

/-- Eigenvalue gap from a uniform lower quadratic-form bound on `I + A`. -/
lemma incGap_of_lower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : E →L[ℝ] E} (res : HasSpectralResolution A) {c : ℝ}
    (hlow : ∀ x : E, c * ‖x‖ ^ 2 ≤ ⟪x + A x, x⟫_ℝ) : ∀ i, c ≤ 1 + res.lam i := by
  intro i
  have h := hlow (res.b i)
  have hn : ‖res.b i‖ = 1 := res.b.orthonormal.1 i
  rw [res.eigen i, hn] at h
  have hip : ⟪res.b i + res.lam i • res.b i, res.b i⟫_ℝ = 1 + res.lam i := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
    ring
  rw [hip] at h
  linarith

/-- Lower quadratic bound `c ‖x‖² ≤ ⟪x + A x, x⟫` for `A = -P_{0,t}` from the
uniform inverse bound `‖x‖ ≤ M ‖U_{t,0} x‖`. -/
lemma incLowerQuad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) {M : ℝ} (hM : 0 < M)
    (hlow : ∀ x : E, ‖x‖ ≤ M * ‖U x‖) (x : E) :
    (1 / M ^ 2) * ‖x‖ ^ 2 ≤
      ⟪x + (-(1 - (ContinuousLinearMap.adjoint U) ∘L U)) x, x⟫_ℝ := by
  have hx : x + (-(1 - (ContinuousLinearMap.adjoint U) ∘L U)) x
      = ContinuousLinearMap.adjoint U (U x) := by
    have e1 : (-(1 - (ContinuousLinearMap.adjoint U) ∘L U)) x = -(x - ContinuousLinearMap.adjoint U (U x)) := by
      rfl
    rw [e1]
    abel
  rw [hx, ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  have h2 : ‖x‖ ^ 2 ≤ (M * ‖U x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hlow x) 2
  rw [mul_pow] at h2
  have hM2 : 0 < M ^ 2 := by positivity
  calc (1 / M ^ 2) * ‖x‖ ^ 2 ≤ (1 / M ^ 2) * (M ^ 2 * ‖U x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ‖U x‖ ^ 2 := by field_simp

set_option maxHeartbeats 800000 in
/-- **Continuity of the exact-Coulomb spectral log mass.** For each `N ≥ 1` the map
`t ↦ m(A_t^d)` is continuous on `[0,T0]`. -/
theorem inc_mass_continuousOn {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) :
    ∀ N : ℕ, 1 ≤ N → ContinuousOn (fun t => exactCoulombLeadingMass D N t)
      (softTimeInterval T0) := by
  intro N hN
  obtain ⟨C, hC0, hC⟩ := sfn_U_norm D
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  obtain ⟨Cinc, hCinc0, hinc⟩ := lead_Pkernel_increment D
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) := E4Inc.e4_prob0 D
  have h0T : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, D.base.hT0.le⟩
  have hd : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega)
  have hM : (0 : ℝ) < C + 1 := by linarith
  -- uniform spectral gap of `I + A_t = U_{t,0}^* U_{t,0}`
  have hgap_lower : ∀ t ∈ softTimeInterval T0, ∀ x : Lp ℝ 2 (vlasovMeasure f 0),
      (1 / (C + 1) ^ 2) * ‖x‖ ^ 2 ≤ ⟪x + (A_t_R (D.ops.Ud N) t) x, x⟫_ℝ := by
    intro t ht x
    have hU : ‖D.ops.Ud N 0 t‖ ≤ C := hC N hN t ht 0 h0T
    have hcomp := (D.ops.Ud_prop N).composition 0 h0T t ht 0 h0T
    have hid := (D.ops.Ud_prop N).identity 0 h0T
    have hlow : ∀ y : Lp ℝ 2 (vlasovMeasure f 0), ‖y‖ ≤ (C + 1) * ‖D.ops.Ud N t 0 y‖ := by
      intro y
      have hy : D.ops.Ud N 0 t (D.ops.Ud N t 0 y) = y := by
        have := congrArg (fun T => T y) hcomp
        simp only [ContinuousLinearMap.comp_apply, hid] at this
        exact this
      have h1 : ‖D.ops.Ud N 0 t (D.ops.Ud N t 0 y)‖ ≤ C * ‖D.ops.Ud N t 0 y‖ :=
        (ContinuousLinearMap.le_opNorm (D.ops.Ud N 0 t) (D.ops.Ud N t 0 y)).trans
          (mul_le_mul_of_nonneg_right hU (norm_nonneg _))
      rw [hy] at h1
      nlinarith [norm_nonneg (D.ops.Ud N t 0 y)]
    exact incLowerQuad (D.ops.Ud N t 0) hM hlow x
  have hgap : ∀ t (ht : t ∈ softTimeInterval T0), ∀ i,
      1 / (C + 1) ^ 2 ≤ 1 + (D.ops.spectral_A N t ht).lam i :=
    fun t ht => incGap_of_lower (D.ops.spectral_A N t ht) (hgap_lower t ht)
  -- Hilbert--Schmidt bounds from the kernels
  have hmeasP : ∀ s ∈ softTimeInterval T0,
      Measurable (Function.uncurry (D.ops.Pkernel N 0 s)) := fun s hs =>
    (D.ops.Pkernel_phase_contDiff N 0 h0T s hs).continuous.measurable
  have hPb : ∀ s ∈ softTimeInterval T0, ∀ x y,
      |D.ops.Pkernel N 0 s x y| ≤ CP / softCutoffScale σ N :=
    fun s hs x y => hCP N hN 0 h0T s hs x y
  have hAHS : ∀ s ∈ softTimeInterval T0, ∃ h : IsHilbertSchmidt (A_t_R (D.ops.Ud N) s),
      hsNorm (A_t_R (D.ops.Ud N) s) h ≤ CP / softCutoffScale σ N := by
    intro s hs
    have hrep := incRep_neg (hmeasP s hs) (hPb s hs) (D.ops.Pkernel_rep N 0 h0T s hs)
    exact incHS_of_kernel (K := fun x y => -D.ops.Pkernel N 0 s x y) (hmeasP s hs).neg
      (div_nonneg hCP0 hd.le) (fun x y => by rw [abs_neg]; exact hPb s hs x y) hrep
  -- increments of the kernel
  have hPdiff : ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0, ∀ x y,
      |D.ops.Pkernel N 0 s x y - D.ops.Pkernel N 0 t x y|
        ≤ Cinc * |t - s| / softCutoffScale σ N ^ 2 := by
    have key : ∀ a ∈ softTimeInterval T0, ∀ b ∈ softTimeInterval T0, a ≤ b → ∀ x y,
        |D.ops.Pkernel N 0 a x y - D.ops.Pkernel N 0 b x y|
          ≤ Cinc * (b - a) / softCutoffScale σ N ^ 2 := by
      intro a ha b hb hab x y
      have := hinc N hN 0 a b le_rfl ha.1 hab hb.2 x y
      rw [abs_sub_comm]
      exact this
    intro s hs t ht x y
    rcases le_total s t with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact key s hs t ht h x y
    · have e : |t - s| = s - t := by
        rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr h)
      rw [e, abs_sub_comm]
      exact key t ht s hs h x y
  have hBA : ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0,
      ∃ h : IsHilbertSchmidt (A_t_R (D.ops.Ud N) t - A_t_R (D.ops.Ud N) s),
        hsNorm (A_t_R (D.ops.Ud N) t - A_t_R (D.ops.Ud N) s) h
          ≤ Cinc * |t - s| / softCutoffScale σ N ^ 2 := by
    intro s hs t ht
    have heq : A_t_R (D.ops.Ud N) t - A_t_R (D.ops.Ud N) s
        = P_R (D.ops.Ud N) 0 s - P_R (D.ops.Ud N) 0 t := by
      unfold A_t_R
      abel
    have hrep : RepresentsIntegralOperator
        (fun x y => D.ops.Pkernel N 0 s x y - D.ops.Pkernel N 0 t x y)
        (A_t_R (D.ops.Ud N) t - A_t_R (D.ops.Ud N) s) := by
      rw [heq]
      exact incRep_sub (hmeasP s hs) (hPb s hs) (hmeasP t ht) (hPb t ht)
        (D.ops.Pkernel_rep N 0 h0T s hs) (D.ops.Pkernel_rep N 0 h0T t ht)
    exact incHS_of_kernel (K := fun x y => D.ops.Pkernel N 0 s x y - D.ops.Pkernel N 0 t x y)
      ((hmeasP s hs).sub (hmeasP t ht))
      (div_nonneg (mul_nonneg hCinc0 (abs_nonneg _)) (sq_nonneg _))
      (fun x y => hPdiff s hs t ht x y) hrep
  -- Lipschitz estimate in `t`
  set Lc : ℝ := (1 / (2 * (1 / (C + 1) ^ 2))) * ((CP / softCutoffScale σ N) +
    (CP / softCutoffScale σ N)) * (Cinc / softCutoffScale σ N ^ 2) with hLc
  have hL0 : 0 ≤ Lc := by
    rw [hLc]
    refine mul_nonneg (mul_nonneg (by positivity) (add_nonneg (div_nonneg hCP0 hd.le)
      (div_nonneg hCP0 hd.le))) (div_nonneg hCinc0 (sq_nonneg _))
  have hLip : ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0,
      |exactCoulombLeadingMass D N s - exactCoulombLeadingMass D N t|
        ≤ Lc * |t - s| := by
    intro s hs t ht
    obtain ⟨hA, hsA⟩ := hAHS s hs
    obtain ⟨hB, hsB⟩ := hAHS t ht
    obtain ⟨hAB, hsAB⟩ := hBA s hs t ht
    have hc : (0 : ℝ) < 1 / (C + 1) ^ 2 := by positivity
    have hm := RieszChaos.I1.abs_m_sub_le_hsNorm (D.ops.spectral_A N s hs)
      (D.ops.spectral_A N t ht) hA hB hAB hc (hgap s hs) (hgap t ht)
    unfold exactCoulombLeadingMass
    refine hm.trans ?_
    have h2 : hsNorm (A_t_R (D.ops.Ud N) s) hA + hsNorm (A_t_R (D.ops.Ud N) t) hB
        ≤ CP / softCutoffScale σ N + CP / softCutoffScale σ N := add_le_add hsA hsB
    have hn1 : 0 ≤ 1 / (2 * (1 / (C + 1) ^ 2)) := by positivity
    have hn2 : 0 ≤ (CP / softCutoffScale σ N + CP / softCutoffScale σ N) :=
      add_nonneg (div_nonneg hCP0 hd.le) (div_nonneg hCP0 hd.le)
    have hsn : 0 ≤ hsNorm (A_t_R (D.ops.Ud N) t - A_t_R (D.ops.Ud N) s) hAB :=
      Real.sqrt_nonneg _
    calc 1 / (2 * (1 / (C + 1) ^ 2)) *
          (hsNorm (A_t_R (D.ops.Ud N) s) hA + hsNorm (A_t_R (D.ops.Ud N) t) hB) *
          hsNorm (A_t_R (D.ops.Ud N) t - A_t_R (D.ops.Ud N) s) hAB
        ≤ 1 / (2 * (1 / (C + 1) ^ 2)) * (CP / softCutoffScale σ N + CP / softCutoffScale σ N) *
          (Cinc * |t - s| / softCutoffScale σ N ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 hn1) hsAB hsn (mul_nonneg hn1 hn2)
      _ = Lc * |t - s| := by
          rw [hLc]
          ring
  refine (LipschitzOnWith.of_dist_le_mul (K := Lc.toNNReal) (fun x hx y hy => ?_)).continuousOn
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hL0, abs_sub_comm x y]
  exact hLip x hx y hy

end RieszChaos.ProofsB
