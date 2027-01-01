module

public import VPFPChaos.Tracking.S2.SmoothCont
public import VPFPChaos.Tracking.S2.DerivativeBound
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Order.Basic

/-!
# Continuity of the flow derivative and `C¹` regularity of the endpoint map (S2)

Starting from `trkS2_varSol_diff_le` and the finite-basis operator-norm bound
`trkS2_clm_norm_le_basis_sum`, we prove:

* `trkS2_varSol_tendsto`: each coordinate of the variational solution depends
  continuously on the initial phase of the base trajectory;
* `trkS2_varLin_continuous`: the endpoint variational linear map is continuous
  as a map into `Phase →L[ℝ] Phase`;
* `trkS2_contDiff_endpoint`: the endpoint map of a `C¹`-in-phase Carathéodory flow
  is `ContDiff ℝ 1`;
* `trkS2_flowMap_contDiff`: specialisation to the canonical fixed-noise reference
  flow `trkS2_flowMap` of block S2.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S2

open CoulombCutoff MeasureTheory Set Metric Filter Topology
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal Topology

/-! ## Independence of the variational solution from the measurability proof -/

/-- The chosen variational solution does not depend on the proof of measurability
of the base path. -/
lemma trkS2_varSol_congr_meas {F : ℝ → Phase → Phase} {T L M s : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    {γ : ℝ → Phase} (hγ₁ hγ₂ : Measurable γ) (hs : 0 ≤ s) (hsT : s ≤ T)
    (z : Phase) (u : ℝ) (hu : u ∈ Icc s T) :
    trkS2_varSol hFB hC1 hγ₁ hs hsT z u =
      trkS2_varSol hFB hC1 hγ₂ hs hsT z u := by
  have hvc : trkS2_FieldBound (trkS2_varField F T γ) T L 0 :=
    (trkS2_varField_bound hFB (fun r hr => (hC1 r hr).differentiable one_ne_zero)
      hγ₁).bound
  obtain ⟨h₁, h₁0, -⟩ := trkS2_varSol_spec hFB hC1 hγ₁ hs hsT z
  obtain ⟨h₂, h₂0, -⟩ := trkS2_varSol_spec hFB hC1 hγ₂ hs hsT z
  exact trkS2_sol_unique hvc hs h₁ h₂ z h₁0 h₂0 u hu

/-! ## Continuity of the variational solution in the base trajectory -/

/-- The variational solution along a family of Carathéodory solutions depends
continuously on the initial phase of the base trajectory. -/
lemma trkS2_varSol_tendsto {F : ℝ → Phase → Phase} {T L M s : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    (hs : 0 ≤ s) (hsT : s ≤ T)
    {γ : Phase → ℝ → Phase}
    (hγsol : ∀ z, trkS2_IsSolOn F s T (γ z))
    (hγ0 : ∀ z, γ z s = z)
    (hγmeas : ∀ z, Measurable (γ z))
    (z : Phase) (h : Phase) (u : ℝ) (hu : u ∈ Icc s T) :
    Tendsto (fun y : Phase => trkS2_varSol hFB hC1 (hγmeas y) hs hsT h u)
      (𝓝 z) (𝓝 (trkS2_varSol hFB hC1 (hγmeas z) hs hsT h u)) := by
  set E : ℝ := Real.exp (L * (T - s)) with hEdef
  have hEnn : 0 ≤ E := (Real.exp_pos _).le
  let η : Phase → ℝ → Phase := fun y => trkS2_varSol hFB hC1 (hγmeas y) hs hsT h
  let G : Phase → ℝ → ℝ := fun y r =>
    ‖trkS2_varField F T (γ y) r (η y r) - trkS2_varField F T (γ z) r (η y r)‖
  -- Uniform Lipschitz bound on the base trajectories in the initial phase.
  have hγlip : ∀ r ∈ Icc s T,
      LipschitzWith ⟨E, hEnn⟩ (fun y : Phase => γ y r) := by
    intro r hr
    refine LipschitzWith.of_dist_le_mul (K := ⟨E, hEnn⟩) ?_
    intro y₁ y₂
    rw [dist_eq_norm, dist_eq_norm]
    have hle := trkS2_sol_lip hFB hs (hγsol y₁) (hγsol y₂) y₁ y₂
      (hγ0 y₁) (hγ0 y₂) r hr
    calc ‖γ y₁ r - γ y₂ r‖ ≤ ‖y₁ - y₂‖ * E := hle
      _ = E * ‖y₁ - y₂‖ := mul_comm _ _
  -- Pointwise convergence of the linearized fields in the initial phase.
  have hApoint : ∀ r ∈ Icc s T,
      Tendsto (fun y : Phase => fderiv ℝ (F r) (γ y r)) (𝓝 z)
        (𝓝 (fderiv ℝ (F r) (γ z r))) := by
    intro r hr
    have hrT : r ∈ Icc (0 : ℝ) T := ⟨hs.trans hr.1, hr.2⟩
    have hcont : Continuous (fun x : Phase => fderiv ℝ (F r) x) :=
      (hC1 r hrT).continuous_fderiv one_ne_zero
    exact (hcont.tendsto (γ z r)).comp ((hγlip r hr).continuous.tendsto z)
  -- Measurability in time of the integrand.
  have hGmeas : ∀ y : Phase, Measurable (fun r : ℝ => G y r) := by
    intro y
    obtain ⟨-, -, hηmeas⟩ := trkS2_varSol_spec hFB hC1 (hγmeas y) hs hsT h
    have h1 := trkS2_varField_apply_measurable hFB hC1 (hγmeas y) hηmeas
    have h2 := trkS2_varField_apply_measurable hFB hC1 (hγmeas z) hηmeas
    exact (h1.sub h2).norm
  -- Uniform bound on the integrand.
  have hbound_const : ∀ y : Phase, ∀ r ∈ Icc s T,
      G y r ≤ 2 * L * (‖h‖ * E) := by
    intro y r hr
    have hrT : r ∈ Icc (0 : ℝ) T := ⟨hs.trans hr.1, hr.2⟩
    have hηnorm : ‖η y r‖ ≤ ‖h‖ * E :=
      trkS2_varSol_norm_le hFB hC1 (hγmeas y) hs hsT h r hr
    have hv₁ : trkS2_varField F T (γ y) r = fderiv ℝ (F r) (γ y r) := by
      funext w; simp [trkS2_varField, hrT]
    have hv₀ : trkS2_varField F T (γ z) r = fderiv ℝ (F r) (γ z r) := by
      funext w; simp [trkS2_varField, hrT]
    have hA₁ := trkS2_refField_fderiv_norm_le hFB hrT (γ y r)
    have hA₀ := trkS2_refField_fderiv_norm_le hFB hrT (γ z r)
    have hdiff_norm : ‖fderiv ℝ (F r) (γ y r) - fderiv ℝ (F r) (γ z r)‖ ≤
        2 * L := by
      calc ‖fderiv ℝ (F r) (γ y r) - fderiv ℝ (F r) (γ z r)‖
          ≤ ‖fderiv ℝ (F r) (γ y r)‖ + ‖fderiv ℝ (F r) (γ z r)‖ :=
            norm_sub_le _ _
        _ ≤ L + L := add_le_add hA₁ hA₀
        _ = 2 * L := by ring
    have hLnn : 0 ≤ 2 * L := by linarith [hFB.L_nonneg]
    calc G y r
        = ‖(fderiv ℝ (F r) (γ y r) - fderiv ℝ (F r) (γ z r)) (η y r)‖ := by
          simp only [G, η, hv₁, hv₀]
          rfl
      _ ≤ ‖fderiv ℝ (F r) (γ y r) - fderiv ℝ (F r) (γ z r)‖ * ‖η y r‖ :=
          (fderiv ℝ (F r) (γ y r) - fderiv ℝ (F r) (γ z r)).le_opNorm _
      _ ≤ (2 * L) * (‖h‖ * E) :=
          mul_le_mul hdiff_norm hηnorm (norm_nonneg _) hLnn
  -- Pointwise convergence of the integrand to zero.
  have hGlim : ∀ᵐ r ∂volume, r ∈ Set.uIoc s T →
      Tendsto (fun y : Phase => G y r) (𝓝 z) (𝓝 0) := by
    refine Filter.Eventually.of_forall fun r hr => ?_
    rw [uIoc_of_le hsT] at hr
    have hrIcc : r ∈ Icc s T := ⟨hr.1.le, hr.2⟩
    have hrT : r ∈ Icc (0 : ℝ) T := ⟨hs.trans hrIcc.1, hrIcc.2⟩
    have hdiff : Tendsto
        (fun y : Phase => fderiv ℝ (F r) (γ y r) - fderiv ℝ (F r) (γ z r))
        (𝓝 z) (𝓝 0) := by
      simpa using (hApoint r hrIcc).sub
        (tendsto_const_nhds (x := fderiv ℝ (F r) (γ z r)) (f := 𝓝 z))
    have hnormdiff : Tendsto
        (fun y : Phase =>
          ‖fderiv ℝ (F r) (γ y r) - fderiv ℝ (F r) (γ z r)‖)
        (𝓝 z) (𝓝 0) := by
      simpa using hdiff.norm
    have hrhs : Tendsto
        (fun y : Phase =>
          ‖fderiv ℝ (F r) (γ y r) - fderiv ℝ (F r) (γ z r)‖ * (‖h‖ * E))
        (𝓝 z) (𝓝 0) := by
      simpa using hnormdiff.mul_const (‖h‖ * E)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds (x := (0 : ℝ))) hrhs (fun y => norm_nonneg _) ?_
    intro y
    have hηnorm : ‖η y r‖ ≤ ‖h‖ * E :=
      trkS2_varSol_norm_le hFB hC1 (hγmeas y) hs hsT h r hrIcc
    have hv₁ : trkS2_varField F T (γ y) r = fderiv ℝ (F r) (γ y r) := by
      funext w; simp [trkS2_varField, hrT]
    have hv₀ : trkS2_varField F T (γ z) r = fderiv ℝ (F r) (γ z r) := by
      funext w; simp [trkS2_varField, hrT]
    calc G y r
        = ‖(fderiv ℝ (F r) (γ y r) - fderiv ℝ (F r) (γ z r)) (η y r)‖ := by
          simp only [G, η, hv₁, hv₀]
          rfl
      _ ≤ ‖fderiv ℝ (F r) (γ y r) - fderiv ℝ (F r) (γ z r)‖ * ‖η y r‖ :=
          (fderiv ℝ (F r) (γ y r) - fderiv ℝ (F r) (γ z r)).le_opNorm _
      _ ≤ ‖fderiv ℝ (F r) (γ y r) - fderiv ℝ (F r) (γ z r)‖ * (‖h‖ * E) :=
          mul_le_mul_of_nonneg_left hηnorm (norm_nonneg _)
  -- Dominated convergence for the interval integral.
  have hDCT : Tendsto (fun y : Phase => ∫ r in s..T, G y r) (𝓝 z) (𝓝 0) := by
    have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (a := s) (b := T) (l := 𝓝 z)
      (F := fun (y : Phase) (r : ℝ) => G y r)
      (f := fun _ : ℝ => (0 : ℝ))
      (bound := fun _ : ℝ => 2 * L * (‖h‖ * E))
      (Filter.Eventually.of_forall fun y =>
        (hGmeas y).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y =>
        Filter.Eventually.of_forall fun r hr =>
          by
            rw [uIoc_of_le hsT] at hr
            have hnn : 0 ≤ G y r := norm_nonneg _
            have hle := hbound_const y r ⟨hr.1.le, hr.2⟩
            simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using hle)
      intervalIntegrable_const hGlim
    simpa using h
  -- Grönwall bound and squeeze.
  have hbound_tendsto : Tendsto (fun y : Phase => E * ∫ r in s..T, G y r)
      (𝓝 z) (𝓝 0) := by
    simpa using hDCT.const_mul E
  have hsubnorm : Tendsto
      (fun y : Phase => ‖trkS2_varSol hFB hC1 (hγmeas y) hs hsT h u -
        trkS2_varSol hFB hC1 (hγmeas z) hs hsT h u‖)
      (𝓝 z) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds (x := (0 : ℝ))) hbound_tendsto
      (fun y => norm_nonneg _) ?_
    intro y
    have hgr := trkS2_varSol_diff_le hFB hC1 hs hsT (hγmeas y) (hγmeas z) h u hu
    calc ‖trkS2_varSol hFB hC1 (hγmeas y) hs hsT h u -
          trkS2_varSol hFB hC1 (hγmeas z) hs hsT h u‖
        ≤ E * ∫ r in s..T, G y r := hgr
      _ = E * ∫ r in s..T, G y r := rfl
  have hsub : Tendsto
      (fun y : Phase => trkS2_varSol hFB hC1 (hγmeas y) hs hsT h u -
        trkS2_varSol hFB hC1 (hγmeas z) hs hsT h u)
      (𝓝 z) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hsubnorm
  have hsum := hsub.add
    (tendsto_const_nhds
      (x := trkS2_varSol hFB hC1 (hγmeas z) hs hsT h u) (f := 𝓝 z))
  have hfun : (fun y : Phase =>
      (trkS2_varSol hFB hC1 (hγmeas y) hs hsT h u -
        trkS2_varSol hFB hC1 (hγmeas z) hs hsT h u) +
        trkS2_varSol hFB hC1 (hγmeas z) hs hsT h u) =
      fun y : Phase => trkS2_varSol hFB hC1 (hγmeas y) hs hsT h u := by
    funext y
    abel
  rw [hfun] at hsum
  simpa using hsum

/-! ## Continuity of the variational endpoint linear map -/

/-- The endpoint variational linear map `z ↦ (h ↦ η_{z,h}(u))` is continuous as a
map into the operator norm on `Phase →L[ℝ] Phase`. -/
lemma trkS2_varLin_continuous {F : ℝ → Phase → Phase} {T L M s : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    (hs : 0 ≤ s) (hsT : s ≤ T)
    {γ : Phase → ℝ → Phase}
    (hγsol : ∀ z, trkS2_IsSolOn F s T (γ z))
    (hγ0 : ∀ z, γ z s = z)
    (hγmeas : ∀ z, Measurable (γ z))
    (u : ℝ) (hu : u ∈ Icc s T) :
    Continuous (fun z : Phase =>
      trkS2_varLin hFB hC1 (hγmeas z) hs hsT z u hu) := by
  obtain ⟨C, hCnn, hCbound⟩ := trkS2_clm_norm_le_basis_sum Phase
  let Lmap : Phase → (Phase →L[ℝ] Phase) :=
    fun z => trkS2_varLin hFB hC1 (hγmeas z) hs hsT z u hu
  have hcoord : ∀ i, Continuous (fun z : Phase => Lmap z (Module.finBasis ℝ Phase i)) := by
    intro i
    rw [continuous_iff_continuousAt]
    intro z₀
    have h := trkS2_varSol_tendsto hFB hC1 hs hsT hγsol hγ0 hγmeas z₀
      (Module.finBasis ℝ Phase i) u hu
    have h' : Tendsto (fun z : Phase => Lmap z (Module.finBasis ℝ Phase i))
        (𝓝 z₀) (𝓝 (Lmap z₀ (Module.finBasis ℝ Phase i))) := by
      simpa [Lmap, trkS2_varLin_apply] using h
    exact h'
  rw [continuous_iff_continuousAt]
  intro z₀
  have hterm : ∀ i, Continuous
      (fun z : Phase => ‖Lmap z (Module.finBasis ℝ Phase i) -
        Lmap z₀ (Module.finBasis ℝ Phase i)‖) :=
    fun i => ((hcoord i).sub continuous_const).norm
  have hsumcont : Continuous
      (fun z : Phase => ∑ i, ‖Lmap z (Module.finBasis ℝ Phase i) -
        Lmap z₀ (Module.finBasis ℝ Phase i)‖) :=
    continuous_finsetSum _ (fun i _ => hterm i)
  have hsum_at : Tendsto
      (fun z : Phase => ∑ i, ‖Lmap z (Module.finBasis ℝ Phase i) -
        Lmap z₀ (Module.finBasis ℝ Phase i)‖) (𝓝 z₀) (𝓝 0) := by
    simpa using hsumcont.tendsto z₀
  have hmul : Tendsto
      (fun z : Phase => C * ∑ i, ‖Lmap z (Module.finBasis ℝ Phase i) -
        Lmap z₀ (Module.finBasis ℝ Phase i)‖) (𝓝 z₀) (𝓝 0) := by
    simpa using hsum_at.const_mul C
  have hbound_norm : Tendsto (fun z : Phase => ‖Lmap z - Lmap z₀‖) (𝓝 z₀) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝 z₀))
      hmul (fun z => norm_nonneg _) ?_
    intro z
    have hb := hCbound (Lmap z - Lmap z₀)
    have hsum_eq : ∑ i, ‖(Lmap z - Lmap z₀) (Module.finBasis ℝ Phase i)‖ =
        ∑ i, ‖Lmap z (Module.finBasis ℝ Phase i) -
          Lmap z₀ (Module.finBasis ℝ Phase i)‖ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rfl
    calc ‖Lmap z - Lmap z₀‖
        ≤ C * ∑ i, ‖(Lmap z - Lmap z₀) (Module.finBasis ℝ Phase i)‖ := hb
      _ = C * ∑ i, ‖Lmap z (Module.finBasis ℝ Phase i) -
            Lmap z₀ (Module.finBasis ℝ Phase i)‖ := by rw [hsum_eq]
  have hsub : Tendsto (fun z : Phase => Lmap z - Lmap z₀) (𝓝 z₀) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hbound_norm
  have hsum' := hsub.add (tendsto_const_nhds (x := Lmap z₀) (f := 𝓝 z₀))
  have hfun : (fun z : Phase => (Lmap z - Lmap z₀) + Lmap z₀) = Lmap := by
    funext z
    abel
  rw [hfun] at hsum'
  change Tendsto Lmap (𝓝 z₀) (𝓝 (Lmap z₀))
  simpa using hsum'

/-! ## `C¹` regularity of the endpoint map and of the reference flow -/

/-- For a `C¹`-in-phase Carathéodory field, the endpoint map of the flow family is
`ContDiff ℝ 1`. -/
theorem trkS2_contDiff_endpoint {F : ℝ → Phase → Phase} {T L M s : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    (hs : 0 ≤ s) (hsT : s ≤ T)
    {γ : Phase → ℝ → Phase}
    (hγsol : ∀ z, trkS2_IsSolOn F s T (γ z))
    (hγ0 : ∀ z, γ z s = z)
    (hγmeas : ∀ z, Measurable (γ z))
    (u : ℝ) (hu : u ∈ Icc s T) :
    ContDiff ℝ 1 (fun z : Phase => γ z u) := by
  refine contDiff_one_iff_hasFDerivAt.mpr
    ⟨fun z => trkS2_varLin hFB hC1 (hγmeas z) hs hsT z u hu, ?_, ?_⟩
  · exact trkS2_varLin_continuous hFB hC1 hs hsT hγsol hγ0 hγmeas u hu
  · intro z
    exact trkS2_hasFDerivAt_endpoint hFB hC1 hs hsT hγsol hγ0 hγmeas z u hu

/-- The endpoint map of the chosen reference solution `trkS2_refFlow` is `ContDiff ℝ 1`. -/
theorem trkS2_refFlow_contDiff
    {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hE : trkS2_FieldData T C₀ E)
    (hE_cd : ∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun x : Pos => E t x))
    (hT : 0 ≤ T) (hν : 0 ≤ ν)
    (p : C(ℝ≥0, Pos)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    ContDiff ℝ 1 (fun z : Phase => trkS2_refFlow hE hT hν p s z t) := by
  have hsT : s ≤ T := hst.trans htT
  have hs_mem : s ∈ Icc (0 : ℝ) T := ⟨hs, hsT⟩
  obtain ⟨L, M, hFB⟩ := trkS2_refField_fieldBound hT hν hE p hs hsT
  have hC1 : ∀ r ∈ Icc (0 : ℝ) T,
      ContDiff ℝ 1 (fun z : Phase => trkS2_refField T ν E p s r z) :=
    fun r hr => trkS2_refField_contDiff hT hE_cd ν s p hr
  refine trkS2_contDiff_endpoint (F := trkS2_refField T ν E p s) hFB hC1 hs hsT
    (γ := fun z => trkS2_refFlow hE hT hν p s z) ?_ ?_ ?_ t ⟨hst, htT⟩
  · intro z
    exact (trkS2_refFlow_spec hE hT hν p hs_mem z).1
  · intro z
    exact (trkS2_refFlow_spec hE hT hν p hs_mem z).2.1
  · intro z
    exact (trkS2_refFlow_spec hE hT hν p hs_mem z).2.2

/-- The canonical fixed-noise reference flow map `trkS2_flowMap` is `ContDiff ℝ 1` in
the initial phase, uniformly in the noise path and the times `s ≤ t` in `[0,T]`. -/
theorem trkS2_flowMap_contDiff
    {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hE : trkS2_FieldData T C₀ E)
    (hE_cd : ∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun x : Pos => E t x))
    (hT : 0 ≤ T) (hν : 0 ≤ ν)
    (p : C(ℝ≥0, Pos)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    ContDiff ℝ 1 (trkS2_flowMap hE hT hν p s t) := by
  have hcont := trkS2_refFlow_contDiff hE hE_cd hT hν p hs hst htT
  have hfun : (fun z : Phase =>
      ((trkS2_refFlow hE hT hν p s z t).1,
        (trkS2_refFlow hE hT hν p s z t).2 + trkS2_noise ν p s t)) =
      trkS2_flowMap hE hT hν p s t := by
    funext z
    simp only [trkS2_flowMap]
    rw [dite_eq_left ⟨⟨hs, hst.trans htT⟩, ⟨hst, htT⟩⟩]
  rw [← hfun]
  have haff : ContDiff ℝ 1
      (fun w : Phase => (w.1, w.2 + trkS2_noise ν p s t)) :=
    contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
  exact haff.comp hcont

/-- Wrapper with the exact Eulerian assumptions of `Interface.trkS2Flow`: the canonical
reference flow map is `ContDiff ℝ 1` in the initial phase. -/
theorem trkS2_flowMap_contDiff_of_field
    {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hT : 0 < T) (hν : 0 ≤ ν)
    (hE_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀)
    (hE_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖)
    (hE_cd : ∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun x : Pos => E t x))
    (hE_meas : ∀ x : Pos, Measurable (fun t : ℝ => E t x))
    (p : C(ℝ≥0, Pos)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    ContDiff ℝ 1
      (trkS2_flowMap
        ⟨hE_bdd, hE_lip, fun r hr => (hE_cd r hr).continuous, hE_meas⟩
        hT.le hν p s t) := by
  exact trkS2_flowMap_contDiff _ hE_cd hT.le hν p hs hst htT

/-- Assembly of the fixed-noise flow part `trkS2Flow` from the `C¹` theorem above,
phase-volume preservation being kept as an explicit hypothesis. -/
theorem trkS2Flow_of_flowMapVolumePreserving
    (hVol : ∀ (T C₀ : ℝ) (E : ℝ → Pos → Pos) (ν : ℝ)
      (hE : trkS2_FieldData T C₀ E) (hν : 0 ≤ ν) (hT : 0 ≤ T),
      ∀ (p : C(ℝ≥0, Pos)) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T →
        Measure.map (trkS2_flowMap hE hT hν p s t) volume = volume) :
    trkS2Flow := by
  intro T C₀ m κ hT _hm _hκ
  refine ⟨Real.exp ((1 + max C₀ 0) * T), Real.exp_pos _, ?_⟩
  intro ν hν0 _hν1 E hE_bdd hE_lip hE_cd hE_meas
  let hE : trkS2_FieldData T C₀ E :=
    ⟨hE_bdd, hE_lip, fun r hr => (hE_cd r hr).continuous, hE_meas⟩
  refine ⟨trkS2_flowMap hE hT.le hν0, ?_, ?_, ?_, ?_⟩
  · exact trkS2_flowMap_flowEq hE hT.le hν0
  · intro p s t hs hst htT
    exact trkS2_flowMap_contDiff hE hE_cd hT.le hν0 p hs hst htT
  · intro p s t hs hst htT
    exact hVol T C₀ E ν hE hν0 hT.le p s t hs hst htT
  · intro p s t hs hst htT z
    exact trkS2_deriv_bound_of_flowEq (hE_lip := hE_lip)
      (trkS2_flowMap_flowEq hE hT.le hν0) p s t hs hst htT z

end VPFPChaos.Tracking.S2
