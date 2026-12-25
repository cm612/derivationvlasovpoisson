module

public import RieszChaos.ProofsB.E4Inc.E4IncSoftIBP
public import RieszChaos.ProofsB.E4Inc.E4IncPhysicalTriple
public import RieszChaos.ProofsB.ECM1UniformOpNorm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **Cancellation of the repeated-pair mean against the pairing term.**
For a `C¹` pair kernel `Q`, bounded together with `beG Q`, centred in its
second variable, the overall mean of `⟨beG Q, K^a - E^a⟩` equals minus the
double integral of `Q` paired with `ψ_s · (K^a - E^a)`.  The proof is
integration by parts in the velocity variable of the first point. -/
theorem pairOverallMean_beG_eq_neg_pairing
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0)
    {s : ℝ} (hs : s ∈ softTimeInterval T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {a : ℝ} (ha : 0 < a)
    [IsProbabilityMeasure (vlasovMeasure f s)]
    {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2))
    {C Cg : ℝ} (hQb : ∀ z z' : Phase, |Q z z'| ≤ C)
    (hQg : ∀ z z' : Phase, ‖beG Q z z'‖ ≤ Cg)
    (hQ_cent2 : ∀ x : Phase, ∫ y : Phase, Q x y ∂(vlasovMeasure f s) = 0) :
    pairOverallMean (vlasovMeasure f s)
        (fun x y : Phase => inner ℝ (beG Q x y)
          (regularisedForceKernel 2 χ a f s x y))
      = -∫ x : Phase, ∫ y : Phase,
          Q x y * inner ℝ (velocityScore f s x)
            (regularisedForceKernel 2 χ a f s x y)
          ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) := by
  classical
  let μ := vlasovMeasure f s
  let G : Phase → Phase → Pos := fun x y => beG Q x y
  let K : Phase → Phase → Pos := fun x y =>
    regularisedKernel 2 χ a (position x - position y)
  let E : Phase → Pos := fun x => regularisedRieszField 2 χ a f s (position x)
  let L : Phase → Phase → Pos := fun x y => regularisedForceKernel 2 χ a f s x y
  let ψ : Phase → Pos := fun x => velocityScore f s x
  let F_L : Phase → Phase → ℝ := fun x y => inner ℝ (G x y) (L x y)
  let F_K : Phase → Phase → ℝ := fun x y => inner ℝ (G x y) (K x y)
  let P_K : Phase → Phase → ℝ := fun x y => Q x y * inner ℝ (ψ x) (K x y)
  let P_L : Phase → Phase → ℝ := fun x y => Q x y * inner ℝ (ψ x) (L x y)
  obtain ⟨CE, hCE0, hCE⟩ := ecm1_regField_bound hf hT0 hχ
  have hEb : ∀ x : Phase, ‖E x‖ ≤ CE := fun x => hCE a s hs (position x)
  obtain ⟨Bs, hBs0, hBs⟩ := ecm1_score_bound hf
  have hψb : ∀ x : Phase, ‖ψ x‖ ≤ Bs := fun x => hBs s hs x
  have hC0 : 0 ≤ C := le_trans (abs_nonneg (Q 0 0)) (hQb 0 0)
  have hCg0 : 0 ≤ Cg := le_trans (norm_nonneg (beG Q 0 0)) (hQg 0 0)
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hKb : ∀ x y : Phase, ‖K x y‖ ≤ a ^ (-2 : ℝ) := fun x y =>
    pr_regKernel_bound hα hχ ha (position x - position y)
  have hLb : ∀ x y : Phase, ‖L x y‖ ≤ a ^ (-2 : ℝ) + CE := by
    intro x y
    have h : L x y = K x y - E x := rfl
    rw [h]
    exact (norm_sub_le _ _).trans (add_le_add (hKb x y) (hEb x))
  -- measurability
  have hGm : Measurable (fun p : Phase × Phase => G p.1 p.2) := by
    have h := be_beG_measurable hQ
    change Measurable (fun p : Phase × Phase => beG Q p.1 p.2)
    exact h
  have hQm : Measurable (fun p : Phase × Phase => Q p.1 p.2) := by
    have h := hQ.continuous.measurable
    change Measurable (fun p : Phase × Phase => Q p.1 p.2)
    exact h
  have hG0m : Measurable (fun u : Pos => regularisedKernel 2 χ a u) :=
    pr_regKernel_measurable (α := 2) hχ ha
  have hEmPos : Measurable (fun u : Pos => regularisedRieszField 2 χ a f s u) := by
    have h := ecm1_kernel_field_measurable hf hs hG0m
    simpa [regularisedRieszField] using h
  have hEm : Measurable (fun x : Phase => E x) :=
    hEmPos.comp (measurable_fst : Measurable fun x : Phase => x.1)
  have hKm : Measurable (fun p : Phase × Phase => K p.1 p.2) := by
    have hpos1 : Measurable (fun p : Phase × Phase => (p.1).1) :=
      measurable_fst.comp measurable_fst
    have hpos2 : Measurable (fun p : Phase × Phase => (p.2).1) :=
      measurable_fst.comp measurable_snd
    have hbase := hG0m.comp (hpos1.sub hpos2)
    change Measurable (fun p : Phase × Phase =>
      regularisedKernel 2 χ a (p.1.1 - p.2.1))
    exact hbase
  have hLm : Measurable (fun p : Phase × Phase => L p.1 p.2) := by
    have hsub : Measurable (fun p : Phase × Phase =>
        regularisedKernel 2 χ a (position p.1 - position p.2) -
          regularisedRieszField 2 χ a f s (position p.1)) :=
      hKm.sub (hEm.comp measurable_fst)
    change Measurable (fun p : Phase × Phase =>
      regularisedForceKernel 2 χ a f s p.1 p.2)
    simpa [regularisedForceKernel, position] using hsub
  have hψm : Measurable ψ := (ecm1_score_continuous hf hT0 hs).measurable
  -- centring of beG Q in the second variable
  have hG_cent : ∀ x : Phase, ∫ y : Phase, G x y ∂μ = 0 := by
    intro x
    refine beG_cent_of_centred (C := max C Cg) hQ ?_ ?_ hQ_cent2 x
    · intro z z'; exact (hQb z z').trans (le_max_left _ _)
    · intro z z'; exact (hQg z z').trans (le_max_right _ _)
  -- measurability of the four scalar kernels
  have hFLm : Measurable (fun p : Phase × Phase => F_L p.1 p.2) := by
    have hh : Measurable (fun p : Phase × Phase => inner ℝ (G p.1 p.2) (L p.1 p.2)) :=
      continuous_inner.measurable.comp (hGm.prodMk hLm)
    change Measurable (fun p : Phase × Phase => inner ℝ (G p.1 p.2) (L p.1 p.2))
    exact hh
  have hFKm : Measurable (fun p : Phase × Phase => F_K p.1 p.2) := by
    have hh : Measurable (fun p : Phase × Phase => inner ℝ (G p.1 p.2) (K p.1 p.2)) :=
      continuous_inner.measurable.comp (hGm.prodMk hKm)
    change Measurable (fun p : Phase × Phase => inner ℝ (G p.1 p.2) (K p.1 p.2))
    exact hh
  have hPKm : Measurable (fun p : Phase × Phase => P_K p.1 p.2) := by
    have hinner : Measurable (fun p : Phase × Phase => inner ℝ (ψ p.1) (K p.1 p.2)) :=
      continuous_inner.measurable.comp ((hψm.comp measurable_fst).prodMk hKm)
    have hh : Measurable (fun p : Phase × Phase =>
        Q p.1 p.2 * inner ℝ (ψ p.1) (K p.1 p.2)) := hQm.mul hinner
    change Measurable (fun p : Phase × Phase =>
      Q p.1 p.2 * inner ℝ (ψ p.1) (K p.1 p.2))
    exact hh
  have hPLm : Measurable (fun p : Phase × Phase => P_L p.1 p.2) := by
    have hinner : Measurable (fun p : Phase × Phase => inner ℝ (ψ p.1) (L p.1 p.2)) :=
      continuous_inner.measurable.comp ((hψm.comp measurable_fst).prodMk hLm)
    have hh : Measurable (fun p : Phase × Phase =>
        Q p.1 p.2 * inner ℝ (ψ p.1) (L p.1 p.2)) := hQm.mul hinner
    change Measurable (fun p : Phase × Phase =>
      Q p.1 p.2 * inner ℝ (ψ p.1) (L p.1 p.2))
    exact hh
  -- uniform bounds for integrability
  have hFL_bd : ∀ x y : Phase,
      |F_L x y| ≤ Cg * (a ^ (-2 : ℝ) + CE) := by
    intro x y
    calc |inner ℝ (G x y) (L x y)|
        ≤ ‖G x y‖ * ‖L x y‖ := abs_real_inner_le_norm _ _
      _ ≤ Cg * (a ^ (-2 : ℝ) + CE) :=
          mul_le_mul (hQg x y) (hLb x y) (norm_nonneg _) hCg0
  have hFK_bd : ∀ x y : Phase, |F_K x y| ≤ Cg * a ^ (-2 : ℝ) := by
    intro x y
    calc |inner ℝ (G x y) (K x y)|
        ≤ ‖G x y‖ * ‖K x y‖ := abs_real_inner_le_norm _ _
      _ ≤ Cg * a ^ (-2 : ℝ) :=
          mul_le_mul (hQg x y) (hKb x y) (norm_nonneg _) hCg0
  have hPK_bd : ∀ x y : Phase, |P_K x y| ≤ C * (Bs * a ^ (-2 : ℝ)) := by
    intro x y
    have hinner : |inner ℝ (ψ x) (K x y)| ≤ Bs * a ^ (-2 : ℝ) := by
      calc |inner ℝ (ψ x) (K x y)| ≤ ‖ψ x‖ * ‖K x y‖ := abs_real_inner_le_norm _ _
        _ ≤ Bs * a ^ (-2 : ℝ) := mul_le_mul (hψb x) (hKb x y) (norm_nonneg _) hBs0
    rw [abs_mul]
    exact mul_le_mul (hQb x y) hinner (abs_nonneg _) hC0
  have hPL_bd : ∀ x y : Phase,
      |P_L x y| ≤ C * (Bs * (a ^ (-2 : ℝ) + CE)) := by
    intro x y
    have hinner : |inner ℝ (ψ x) (L x y)| ≤ Bs * (a ^ (-2 : ℝ) + CE) := by
      calc |inner ℝ (ψ x) (L x y)| ≤ ‖ψ x‖ * ‖L x y‖ := abs_real_inner_le_norm _ _
        _ ≤ Bs * (a ^ (-2 : ℝ) + CE) :=
            mul_le_mul (hψb x) (hLb x y) (norm_nonneg _) hBs0
    rw [abs_mul]
    exact mul_le_mul (hQb x y) hinner (abs_nonneg _) hC0
  have hFL_int : Integrable (fun p : Phase × Phase => F_L p.1 p.2) (μ.prod μ) :=
    integrable_bdd_prob hFLm (fun p => hFL_bd p.1 p.2)
  have hFK_int : Integrable (fun p : Phase × Phase => F_K p.1 p.2) (μ.prod μ) :=
    integrable_bdd_prob hFKm (fun p => hFK_bd p.1 p.2)
  have hPK_int : Integrable (fun p : Phase × Phase => P_K p.1 p.2) (μ.prod μ) :=
    integrable_bdd_prob hPKm (fun p => hPK_bd p.1 p.2)
  have hPL_int : Integrable (fun p : Phase × Phase => P_L p.1 p.2) (μ.prod μ) :=
    integrable_bdd_prob hPLm (fun p => hPL_bd p.1 p.2)
  have hG_slice : ∀ x : Phase, Integrable (fun y : Phase => G x y) μ := by
    intro x
    refine Integrable.of_bound
      (hGm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable Cg ?_
    filter_upwards with y
    exact hQg x y
  -- step 1: removing the field from the first slot, as a product integral
  have hHm : Measurable (fun p : Phase × Phase => inner ℝ (G p.1 p.2) (E p.1)) := by
    have hE_fst : Measurable (fun p : Phase × Phase => E p.1) := hEm.comp measurable_fst
    have hh : Measurable (fun p : Phase × Phase => inner ℝ (G p.1 p.2) (E p.1)) :=
      continuous_inner.measurable.comp (hGm.prodMk hE_fst)
    exact hh
  have hH_bd : ∀ x y : Phase, |inner ℝ (G x y) (E x)| ≤ Cg * CE := by
    intro x y
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hQg x y) (hEb x) (norm_nonneg _) hCg0)
  have hH_int : Integrable (fun p : Phase × Phase => inner ℝ (G p.1 p.2) (E p.1))
      (μ.prod μ) := integrable_bdd_prob hHm (fun p => hH_bd p.1 p.2)
  have hH_prod_zero : ∫ p : Phase × Phase, inner ℝ (G p.1 p.2) (E p.1)
      ∂(μ.prod μ) = 0 := by
    rw [integral_prod (fun p : Phase × Phase => inner ℝ (G p.1 p.2) (E p.1)) hH_int]
    have hrow : ∀ x : Phase, ∫ y : Phase, inner ℝ (G x y) (E x) ∂μ = 0 := by
      intro x
      calc ∫ y : Phase, inner ℝ (G x y) (E x) ∂μ
          = ∫ y : Phase, inner ℝ (E x) (G x y) ∂μ := by
              apply integral_congr_ae
              filter_upwards with y
              exact (real_inner_comm (G x y) (E x)).symm
        _ = inner ℝ (E x) (∫ y : Phase, G x y ∂μ) := integral_inner (hG_slice x) (E x)
        _ = 0 := by rw [hG_cent x]; simp
    have hcongr_int : ∫ x : Phase, ∫ y : Phase, inner ℝ (G x y) (E x) ∂μ ∂μ = 0 := by
      have h : ∫ x : Phase, ∫ y : Phase, inner ℝ (G x y) (E x) ∂μ ∂μ =
          ∫ x : Phase, (0 : ℝ) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall hrow)
      simpa using h
    simpa only [Prod.fst, Prod.snd] using hcongr_int
  have hFL_eq_FK : ∫ p : Phase × Phase, F_L p.1 p.2 ∂(μ.prod μ) =
      ∫ p : Phase × Phase, F_K p.1 p.2 ∂(μ.prod μ) := by
    have hpt : ∀ p : Phase × Phase, F_L p.1 p.2 =
        F_K p.1 p.2 - inner ℝ (G p.1 p.2) (E p.1) := by
      intro p
      dsimp [F_L, F_K, G, K, L, E]
      rw [regularisedForceKernel, inner_sub_right]
    calc ∫ p : Phase × Phase, F_L p.1 p.2 ∂(μ.prod μ)
        = ∫ p : Phase × Phase, (F_K p.1 p.2 - inner ℝ (G p.1 p.2) (E p.1))
            ∂(μ.prod μ) := by
              apply integral_congr_ae
              filter_upwards with p
              exact hpt p
      _ = (∫ p : Phase × Phase, F_K p.1 p.2 ∂(μ.prod μ)) -
            ∫ p : Phase × Phase, inner ℝ (G p.1 p.2) (E p.1) ∂(μ.prod μ) :=
              integral_sub hFK_int hH_int
      _ = ∫ p : Phase × Phase, F_K p.1 p.2 ∂(μ.prod μ) := by
              rw [hH_prod_zero, sub_zero]
  -- step 2: integration by parts in velocity
  have hibp : ∀ y : Phase,
      ∫ x : Phase, inner ℝ (G x y) (K x y) ∂μ =
        -∫ x : Phase, Q x y * inner ℝ (ψ x) (K x y) ∂μ := by
    intro y
    let q : Phase → ℝ := fun w => Q w y
    have hq : ContDiff ℝ 1 q := by
      dsimp [q]
      exact hQ.comp (contDiff_id.prodMk contDiff_const)
    have hqb : ∀ z : Phase, |q z| ≤ C := fun z => hQb z y
    have hqg : ∀ z : Phase, ‖gradient (fun v : Pos => q (z.1, v)) z.2‖ ≤ Cg := by
      intro z
      have h := hQg z y
      simpa [q, beG] using h
    let c : Pos → Pos := fun u => regularisedKernel 2 χ a (u - y.1)
    have hcm : Measurable c :=
      hG0m.comp (measurable_id.sub measurable_const)
    have hcI : Integrable (fun w : Phase => ‖c w.1‖) μ := by
      have hm : Measurable (fun w : Phase => ‖c w.1‖) :=
        (hcm.comp (measurable_fst : Measurable fun w : Phase => w.1)).norm
      refine Integrable.of_bound hm.aestronglyMeasurable (a ^ (-2 : ℝ)) ?_
      filter_upwards with w
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
        pr_regKernel_bound hα hχ ha (w.1 - y.1)
    have hqb' : ∀ z : Phase, |q z| ≤ max C Cg :=
      fun z => (hQb z y).trans (le_max_left _ _)
    have hqg' : ∀ z : Phase, ‖gradient (fun v : Pos => q (z.1, v)) z.2‖ ≤ max C Cg :=
      fun z => (hqg z).trans (le_max_right _ _)
    have hkey := soft_be_ibp (C := max C Cg) hf hs hq hqb' hqg' hcm hcI
    simpa [G, K, q, c, beG, position] using hkey
  have hFK_eq_neg_PK : ∫ p : Phase × Phase, F_K p.1 p.2 ∂(μ.prod μ) =
      -∫ p : Phase × Phase, P_K p.1 p.2 ∂(μ.prod μ) := by
    rw [integral_prod_symm (fun p : Phase × Phase => F_K p.1 p.2) hFK_int,
      integral_prod_symm (fun p : Phase × Phase => P_K p.1 p.2) hPK_int]
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall hibp)
  -- step 3: replacing K^a by the centred kernel K^a - E^a, as a product integral
  have hR_int : Integrable (fun p : Phase × Phase =>
      Q p.1 p.2 * inner ℝ (ψ p.1) (E p.1)) (μ.prod μ) := by
    have hE_meas : Measurable (fun p : Phase × Phase => inner ℝ (ψ p.1) (E p.1)) := by
      have hh : Measurable (fun p : Phase × Phase => inner ℝ (ψ p.1) (E p.1)) :=
        continuous_inner.measurable.comp
          ((hψm.comp measurable_fst).prodMk (hEm.comp measurable_fst))
      exact hh
    refine integrable_bdd_prob (hQm.mul hE_meas) (C := C * (Bs * CE)) (fun p => ?_)
    have hinner : |inner ℝ (ψ p.1) (E p.1)| ≤ Bs * CE :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hψb p.1) (hEb p.1) (norm_nonneg _) hBs0)
    rw [abs_mul]
    exact mul_le_mul (hQb p.1 p.2) hinner (abs_nonneg _) hC0
  have hR_prod_zero : ∫ p : Phase × Phase,
      Q p.1 p.2 * inner ℝ (ψ p.1) (E p.1) ∂(μ.prod μ) = 0 := by
    rw [integral_prod (fun p : Phase × Phase =>
      Q p.1 p.2 * inner ℝ (ψ p.1) (E p.1)) hR_int]
    have hrow : ∀ x : Phase,
        ∫ y : Phase, Q x y * inner ℝ (ψ x) (E x) ∂μ = 0 := by
      intro x
      calc ∫ y : Phase, Q x y * inner ℝ (ψ x) (E x) ∂μ
          = (∫ y : Phase, Q x y ∂μ) * inner ℝ (ψ x) (E x) := by
              rw [integral_mul_const]
        _ = 0 := by rw [hQ_cent2 x, zero_mul]
    have hcongr_int : ∫ x : Phase, ∫ y : Phase,
        Q x y * inner ℝ (ψ x) (E x) ∂μ ∂μ = 0 := by
      have h : ∫ x : Phase, ∫ y : Phase,
          Q x y * inner ℝ (ψ x) (E x) ∂μ ∂μ = ∫ x : Phase, (0 : ℝ) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall hrow)
      simpa using h
    simpa only [Prod.fst, Prod.snd] using hcongr_int
  have hPK_eq_PL : ∫ p : Phase × Phase, P_K p.1 p.2 ∂(μ.prod μ) =
      ∫ p : Phase × Phase, P_L p.1 p.2 ∂(μ.prod μ) := by
    have hpt : ∀ p : Phase × Phase, P_K p.1 p.2 =
        P_L p.1 p.2 + Q p.1 p.2 * inner ℝ (ψ p.1) (E p.1) := by
      intro p
      dsimp [P_K, P_L, K, L, E]
      rw [regularisedForceKernel, inner_sub_right]
      ring
    calc ∫ p : Phase × Phase, P_K p.1 p.2 ∂(μ.prod μ)
        = ∫ p : Phase × Phase,
            (P_L p.1 p.2 + Q p.1 p.2 * inner ℝ (ψ p.1) (E p.1)) ∂(μ.prod μ) := by
              apply integral_congr_ae
              filter_upwards with p
              exact hpt p
      _ = (∫ p : Phase × Phase, P_L p.1 p.2 ∂(μ.prod μ)) +
            ∫ p : Phase × Phase, Q p.1 p.2 * inner ℝ (ψ p.1) (E p.1) ∂(μ.prod μ) :=
              integral_add hPL_int hR_int
      _ = ∫ p : Phase × Phase, P_L p.1 p.2 ∂(μ.prod μ) := by
              rw [hR_prod_zero, add_zero]
  -- conclusion
  calc pairOverallMean μ (fun x y : Phase => inner ℝ (beG Q x y)
        (regularisedForceKernel 2 χ a f s x y))
      = ∫ p : Phase × Phase, F_L p.1 p.2 ∂(μ.prod μ) := rfl
    _ = ∫ p : Phase × Phase, F_K p.1 p.2 ∂(μ.prod μ) := hFL_eq_FK
    _ = -∫ p : Phase × Phase, P_K p.1 p.2 ∂(μ.prod μ) := hFK_eq_neg_PK
    _ = -∫ p : Phase × Phase, P_L p.1 p.2 ∂(μ.prod μ) := by rw [hPK_eq_PL]
    _ = -∫ x : Phase, ∫ y : Phase,
          Q x y * inner ℝ (velocityScore f s x)
            (regularisedForceKernel 2 χ a f s x y)
          ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) := by
          rw [integral_prod (fun p : Phase × Phase => P_L p.1 p.2) hPL_int]

end RieszChaos.ProofsB.E4Inc
