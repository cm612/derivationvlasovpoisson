module

public import RieszChaos.ProofsB.SoftReverse.SdfcHsMain
public import RieszChaos.ProofsB.ExactCoulombProjection
public import RieszChaos.ProofsB.Lead.LimCovG
public import RieszChaos.ProofsB.SchattenDuhamel

/-! # C4: `sdfc_quart` (prefix `sdfc_`)

Operator bound `‖famA U s‖ ≤ C s` from the `U_eq` integral, and the composition kernel
`∫ A_t(z,y) A_u(y,w) dμ(y)` representing `famA t ∘L famA u`; then the Hilbert–Schmidt bound
`‖A_t A_u‖_HS ≤ ‖A_min‖_op ‖A_max‖_HS`. -/

@[expose] public section
set_option autoImplicit false

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open RieszChaos RieszChaos.Proofs

/-- `‖famA U s‖ ≤ (2M² + M⁴) s` for a Lead family on `[0,τ]` with `τ ≤ 1`. -/
lemma sdfc_famA_op {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T U : ℝ → H →L[ℝ] H} {τ M K w : ℝ} (F : LeadFamily T U τ M K w) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) τ) (hτ1 : τ ≤ 1) :
    ‖famA U s‖ ≤ (2 * M ^ 2 + M ^ 4) * s := by
  have hs0 : 0 ≤ s := hs.1
  have hsτ : s ≤ τ := hs.2
  have hs1 : s ≤ 1 := hsτ.trans hτ1
  have hM0 : 0 ≤ M := by linarith [F.one_le]
  have hX : ‖U s - 1‖ ≤ M ^ 2 * s := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    have hint := F.U_eq s hs x
    have e : (U s - 1) x = -∫ r in (0 : ℝ)..s, T r (U r x) := by
      change U s x - x = _
      rw [hint]; abel
    rw [e, norm_neg]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s)
      (C := M * (M * ‖x‖)) (f := fun r => T r (U r x)) (by
        intro r hr
        rw [Set.uIoc_of_le hs0] at hr
        have hrτ : r ∈ Icc (0 : ℝ) τ := ⟨hr.1.le, hr.2.trans hsτ⟩
        obtain ⟨hS, hle⟩ := F.T_four r hrτ
        have hT : ‖T r‖ ≤ M := (LimCovG.lim_op_le_schatten4 (T r) hS).trans hle
        have hUr : ‖U r x‖ ≤ M * ‖x‖ :=
          (ContinuousLinearMap.le_opNorm (U r) x).trans
            (mul_le_mul_of_nonneg_right (F.U_bd r hrτ) (norm_nonneg x))
        calc ‖T r (U r x)‖ ≤ ‖T r‖ * ‖U r x‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ M * (M * ‖x‖) := mul_le_mul hT hUr (norm_nonneg _) hM0)
    rw [sub_zero, abs_of_nonneg hs0] at hb
    calc ‖∫ r in (0 : ℝ)..s, T r (U r x)‖ ≤ M * (M * ‖x‖) * s := hb
      _ = M ^ 2 * s * ‖x‖ := by ring
  have hid := LimCovG.lim_A_identity (U s)
  have e : famA U s = (ContinuousLinearMap.adjoint (U s - 1)).comp (U s - 1)
      + ContinuousLinearMap.adjoint (U s - 1) + (U s - 1) := by
    unfold famA; rw [← hid]; abel
  have hadj : ‖ContinuousLinearMap.adjoint (U s - 1)‖ = ‖U s - 1‖ :=
    LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (U s - 1)
  have h1 : ‖(ContinuousLinearMap.adjoint (U s - 1)).comp (U s - 1)‖ ≤
      ‖U s - 1‖ * ‖U s - 1‖ := by
    have := ContinuousLinearMap.opNorm_comp_le (ContinuousLinearMap.adjoint (U s - 1)) (U s - 1)
    rw [hadj] at this
    exact this
  have hy0 : 0 ≤ ‖U s - 1‖ := norm_nonneg _
  calc ‖famA U s‖ ≤ ‖(ContinuousLinearMap.adjoint (U s - 1)).comp (U s - 1)‖
        + ‖ContinuousLinearMap.adjoint (U s - 1)‖ + ‖U s - 1‖ := by
          rw [e]
          have t1 := norm_add_le ((ContinuousLinearMap.adjoint (U s - 1)).comp (U s - 1)
            + ContinuousLinearMap.adjoint (U s - 1)) (U s - 1)
          have t2 := norm_add_le ((ContinuousLinearMap.adjoint (U s - 1)).comp (U s - 1))
            (ContinuousLinearMap.adjoint (U s - 1))
          linarith
    _ ≤ ‖U s - 1‖ * ‖U s - 1‖ + ‖U s - 1‖ + ‖U s - 1‖ := by
          rw [hadj]; linarith
    _ ≤ (M ^ 2 * s) * (M ^ 2 * s) + M ^ 2 * s + M ^ 2 * s := by
          have hXX : ‖U s - 1‖ * ‖U s - 1‖ ≤ (M ^ 2 * s) * (M ^ 2 * s) :=
            mul_le_mul hX hX hy0 (by positivity)
          linarith
    _ = M ^ 4 * s * s + 2 * M ^ 2 * s := by ring
    _ ≤ M ^ 4 * s * 1 + 2 * M ^ 2 * s := by
          have : M ^ 4 * s * s ≤ M ^ 4 * s * 1 :=
            mul_le_mul_of_nonneg_left hs1 (by positivity)
          linarith
    _ = (2 * M ^ 2 + M ^ 4) * s := by ring

/-- Bounds and measurability of the kernel `A_t` (curried). -/
lemma sdfc_A_bdd {C' d T : ℝ} {μ : Measure Phase} {W : ℝ → Phase → Phase → ℝ}
    (ops : SdyOps C' d T μ W) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    Measurable (Function.uncurry (sdfcAk ops t)) ∧
      ∀ z z' : Phase, |sdfcAk ops t z z'| ≤ |C' / d| := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, ht0.trans htT⟩
  have ht : t ∈ softTimeInterval T := ⟨ht0, htT⟩
  refine ⟨(ops.P_C1 0 h0 t ht).continuous.neg.measurable, fun z z' => ?_⟩
  have h := ops.P_sup 0 h0 t ht z z'
  show |-ops.P 0 t z z'| ≤ |C' / d|
  rw [abs_neg]
  exact h.trans (le_abs_self _)

/-- The composition kernel represents `famA t ∘L famA u`, is Hilbert–Schmidt, and its
squared HS norm is the kernel integral. -/
lemma sdfc_comp_hs {C' d T : ℝ} {μ : Measure Phase} [IsProbabilityMeasure μ]
    {W : ℝ → Phase → Phase → ℝ} (ops : SdyOps C' d T μ W) {t u : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hu0 : 0 ≤ u) (huT : u ≤ T) :
    ∃ hC : IsHilbertSchmidt (famA (fun r => ops.U r 0) t ∘L famA (fun r => ops.U r 0) u),
      ∫ p, (∫ y, sdfcAk ops t p.1 y * sdfcAk ops u y p.2 ∂μ) ^ 2 ∂(μ.prod μ) =
        hsNorm _ hC ^ 2 := by
  obtain ⟨hrepT, -⟩ := sdfc_famA_rep ops ht0 htT
  obtain ⟨hrepU, hHSU⟩ := sdfc_famA_rep ops hu0 huT
  obtain ⟨hmT, hbT⟩ := sdfc_A_bdd ops ht0 htT
  obtain ⟨hmU, hbU⟩ := sdfc_A_bdd ops hu0 huT
  have hrepC := representsIntegralOperator_kernelComposition (μ := μ) hmT hmU
    (abs_nonneg (C' / d)) (abs_nonneg (C' / d)) hbT hbU hrepT hrepU
  have hmemC : IsHilbertSchmidtKernel μ (kernelComposition μ (sdfcAk ops t) (sdfcAk ops u)) :=
    hk_isHilbertSchmidtKernel (measurable_kernelComposition (μ := μ) hmT hmU)
      (fun z z' => by
        rw [Real.norm_eq_abs]
        exact abs_kernelComposition_le (μ := μ) hmT hmU (abs_nonneg _) (abs_nonneg _)
          hbT hbU z z')
  have hC := (isHilbertSchmidt_comp_bounded_left (famA (fun r => ops.U r 0) t)
    (famA (fun r => ops.U r 0) u) hHSU).1
  refine ⟨hC, ?_⟩
  have key := krn_hsNorm_sq_eq hmemC hrepC hC
  rw [key]
  rfl


set_option maxHeartbeats 400000 in
/-- **C4.** `∫ (∫_y A_t(z,y) A_u(y,w))² dμ(z,w) ≤ C₇ (min t u)² (max t u · ℓ)` eventually in `N`. -/
theorem sdfc_quart {C₁ T : ℝ} {μ : Measure Phase} {N₀ : ℕ} {d ℓ : ℕ → ℝ}
    {W : ℕ → ℝ → Phase → Phase → ℝ} {β : ℝ → ℝ} {Cβ C₂ K : ℝ}
    {O : ∀ N : ℕ, N₀ ≤ N → SdyOps C₁ (d N) T μ (W N)}
    (h : SdfcHyp C₁ T μ N₀ d ℓ W β Cβ C₂ K O) :
    ∃ C₇ : ℝ, ∀ᶠ N in atTop, ∀ hN : N₀ ≤ N, ∀ t ∈ softTimeInterval T, ∀ u ∈ softTimeInterval T,
      ∫ p, (∫ y, sdfcAk (O N hN) t p.1 y * sdfcAk (O N hN) u y p.2 ∂μ) ^ 2 ∂(μ.prod μ) ≤
        C₇ * (min t u) ^ 2 * (max t u * ℓ N) := by
  haveI := h.prob
  obtain ⟨M, hM1, C₄, hC₄, hfam⟩ := h.fam
  obtain ⟨C₅, hC5⟩ := (sdfc_hs h).2
  obtain ⟨K1, hK1, N₁, hfam1⟩ := hfam 1 one_pos le_rfl
  have hT1 : T ≤ 1 := h.T_le
  refine ⟨(2 * M ^ 2 + M ^ 4) ^ 2 * |C₅|, ?_⟩
  filter_upwards [hC5, eventually_ge_atTop N₁, h.ℓ_top.eventually_ge_atTop 0] with N hC5N hN1 hℓ0
  intro hN
  obtain ⟨w, -, -, hLF⟩ := hfam1 N hN hN1
  have hop : ∀ s, 0 ≤ s → s ≤ T →
      ‖famA (fun r => (O N hN).U r 0) s‖ ≤ (2 * M ^ 2 + M ^ 4) * s := fun s hs0 hsT =>
    sdfc_famA_op hLF ⟨hs0, hsT⟩ hT1
  -- left factor bounded (t ≤ u), right factor HS
  have key1 : ∀ t u : ℝ, 0 ≤ t → t ≤ u → u ≤ T →
      ∫ p, (∫ y, sdfcAk (O N hN) t p.1 y * sdfcAk (O N hN) u y p.2 ∂μ) ^ 2 ∂(μ.prod μ) ≤
        (2 * M ^ 2 + M ^ 4) ^ 2 * |C₅| * t ^ 2 * (u * ℓ N) := by
    intro t u ht0 htu huT
    obtain ⟨hC, hEq⟩ := sdfc_comp_hs (O N hN) ht0 (htu.trans huT) (ht0.trans htu) huT
    obtain ⟨hAu, hAuEq⟩ := sdfc_hsA_sq (O N hN) (ht0.trans htu) huT
    have hbd := (isHilbertSchmidt_comp_bounded_left (famA (fun r => (O N hN).U r 0) t)
      (famA (fun r => (O N hN).U r 0) u) hAu).2 hC
    have hn : hsNorm _ hC ≤ (2 * M ^ 2 + M ^ 4) * t * hsNorm _ hAu :=
      le_trans hbd (mul_le_mul_of_nonneg_right (hop t ht0 (htu.trans huT)) (hsNorm_nonneg _ _))
    have hsq : hsNorm _ hC ^ 2 ≤ ((2 * M ^ 2 + M ^ 4) * t * hsNorm _ hAu) ^ 2 :=
      pow_le_pow_left₀ (hsNorm_nonneg _ _) hn 2
    have hI : ∫ p, (sdfcAk (O N hN) u p.1 p.2) ^ 2 ∂(μ.prod μ) ≤ |C₅| * u * ℓ N := by
      have h1 := hC5N hN u ⟨ht0.trans htu, huT⟩
      have h2 : C₅ * u * ℓ N ≤ |C₅| * u * ℓ N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₅)
          (ht0.trans htu)) hℓ0
      linarith
    rw [hEq]
    calc hsNorm _ hC ^ 2 ≤ ((2 * M ^ 2 + M ^ 4) * t * hsNorm _ hAu) ^ 2 := hsq
      _ = (2 * M ^ 2 + M ^ 4) ^ 2 * t ^ 2 * hsNorm _ hAu ^ 2 := by ring
      _ ≤ (2 * M ^ 2 + M ^ 4) ^ 2 * t ^ 2 * (|C₅| * u * ℓ N) := by
          rw [hAuEq]
          exact mul_le_mul_of_nonneg_left hI (by positivity)
      _ = (2 * M ^ 2 + M ^ 4) ^ 2 * |C₅| * t ^ 2 * (u * ℓ N) := by ring
  -- right factor bounded (u ≤ t), left factor HS
  have key2 : ∀ t u : ℝ, 0 ≤ u → u ≤ t → t ≤ T →
      ∫ p, (∫ y, sdfcAk (O N hN) t p.1 y * sdfcAk (O N hN) u y p.2 ∂μ) ^ 2 ∂(μ.prod μ) ≤
        (2 * M ^ 2 + M ^ 4) ^ 2 * |C₅| * u ^ 2 * (t * ℓ N) := by
    intro t u hu0 hut htT
    obtain ⟨hC, hEq⟩ := sdfc_comp_hs (O N hN) (hu0.trans hut) htT hu0 (hut.trans htT)
    obtain ⟨hAt, hAtEq⟩ := sdfc_hsA_sq (O N hN) (hu0.trans hut) htT
    have hbd := sd_hsNorm_comp_right_le hAt hC
    have hn : hsNorm _ hC ≤ (2 * M ^ 2 + M ^ 4) * u * hsNorm _ hAt :=
      le_trans hbd (mul_le_mul_of_nonneg_right (hop u hu0 (hut.trans htT)) (hsNorm_nonneg _ _))
    have hsq : hsNorm _ hC ^ 2 ≤ ((2 * M ^ 2 + M ^ 4) * u * hsNorm _ hAt) ^ 2 :=
      pow_le_pow_left₀ (hsNorm_nonneg _ _) hn 2
    have hI : ∫ p, (sdfcAk (O N hN) t p.1 p.2) ^ 2 ∂(μ.prod μ) ≤ |C₅| * t * ℓ N := by
      have h1 := hC5N hN t ⟨hu0.trans hut, htT⟩
      have h2 : C₅ * t * ℓ N ≤ |C₅| * t * ℓ N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₅)
          (hu0.trans hut)) hℓ0
      linarith
    rw [hEq]
    calc hsNorm _ hC ^ 2 ≤ ((2 * M ^ 2 + M ^ 4) * u * hsNorm _ hAt) ^ 2 := hsq
      _ = (2 * M ^ 2 + M ^ 4) ^ 2 * u ^ 2 * hsNorm _ hAt ^ 2 := by ring
      _ ≤ (2 * M ^ 2 + M ^ 4) ^ 2 * u ^ 2 * (|C₅| * t * ℓ N) := by
          rw [hAtEq]
          exact mul_le_mul_of_nonneg_left hI (by positivity)
      _ = (2 * M ^ 2 + M ^ 4) ^ 2 * |C₅| * u ^ 2 * (t * ℓ N) := by ring
  intro t ht u hu
  rcases le_total t u with htu | hut
  · rw [min_eq_left htu, max_eq_right htu]
    exact key1 t u ht.1 htu hu.2
  · rw [min_eq_right hut, max_eq_left hut]
    exact key2 t u hu.1 hut ht.2

end RieszChaos.ProofsB
