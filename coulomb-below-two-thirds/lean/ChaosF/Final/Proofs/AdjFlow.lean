module

public import ChaosF.Final.Proofs.AdjDefs
public import RepulsiveChaos.Final.Example.FlowJet
public import RepulsiveChaos.Final.Example.Velocity
public import RepulsiveChaos.Final.Example.Kernel
public import RepulsiveChaos.Final.Example.HolderJet
public import CoulombCutoff.Infra.Potential.LocalIntegrability
public import Mathlib.Analysis.ODE.ExistUnique

/-! # ADJ, J1: regularity of the flow of the self-consistent field on the window `adj_I T pad`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology RepulsiveChaos RepulsiveChaos.ExampleSplit CoulombCutoff
open scoped ContDiff

/-- `e^{-c‖u‖} ‖K(u)‖` is integrable. -/
theorem adj_flow_kernel_integrable {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : Pos => expW c u * ‖coulombKernel 1 u‖) := by
  have hmeas : AEStronglyMeasurable (coulombKernel (1 : ℝ)) (volume : Measure Pos) := by
    refine Measurable.aestronglyMeasurable ?_
    unfold coulombKernel
    fun_prop
  have h1 : Integrable ((Metric.ball (0 : Pos) 1).indicator (fun u => ‖coulombKernel 1 u‖)) :=
    (integrable_indicator_iff measurableSet_ball).2 (integrableOn_coulombKernel_ball 1 one_pos).norm
  refine (h1.add (expW_integrable hc)).mono' ?_ (ae_of_all _ fun u => ?_)
  · refine AEStronglyMeasurable.mul ?_ hmeas.norm
    unfold expW
    exact (by fun_prop : Continuous fun u : Pos => Real.exp (-c * ‖u‖)).aestronglyMeasurable
  · have he : 0 ≤ expW c u := expW_nonneg c u
    have he1 : expW c u ≤ 1 := by
      unfold expW
      exact Real.exp_le_one_iff.2 (by nlinarith [norm_nonneg u])
    rw [Real.norm_of_nonneg (mul_nonneg he (norm_nonneg _)), Pi.add_apply]
    by_cases hu : u ∈ Metric.ball (0 : Pos) 1
    · rw [indicator_of_mem hu]
      have := mul_le_of_le_one_left (norm_nonneg (coulombKernel 1 u)) he1
      linarith
    · rw [indicator_of_notMem hu, zero_add]
      have hu' : 1 ≤ ‖u‖ := by simpa using hu
      have hk : ‖coulombKernel 1 u‖ ≤ 1 := by
        rw [norm_coulombKernel_eq, abs_one, one_mul]
        exact Real.rpow_le_one_of_one_le_of_nonpos hu' (by norm_num)
      exact mul_le_of_le_one_right he hk

/-- Data of the field: `C^4` with a Hölder top derivative and joint continuity, on the window. -/
theorem adj_flow_field_jet {T pad : ℝ} {f : ℝ → Phase → ℝ} (hT : 0 < T) (hpad : 0 < pad)
    (hD : adj_Data T pad f) (cl : ℝ → ↥(adj_I T pad)) (hcl : Continuous cl)
    (hfix : ∀ t : ↥(adj_I T pad), cl t = t) :
    JetH unitW 0 4 Pos (fun t : ↥(adj_I T pad) => RepulsiveChaos.E f t) := by
  have hab : -(pad / 2) ≤ T + pad / 2 := by linarith
  have hsub : ∀ t : ↥(adj_I T pad), (t : ℝ) ∈ paddedWindow T pad := by
    intro t
    have h : (t : ℝ) ∈ Icc (-(pad / 2)) (T + pad / 2) := t.2
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  obtain ⟨C, c, hC, hc, hdec⟩ := hD.extra.1
  have hf4 : ∀ t : ↥(adj_I T pad), ContDiff ℝ 4 (f t) := by
    intro t
    have h : ContDiff ℝ ∞ (fun z : Phase => f (t : ℝ) z) := by
      rw [← contDiffOn_univ]
      exact hD.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun z _ => ⟨hsub t, mem_univ _⟩)
    exact h.of_le (WithTop.coe_le_coe.2 (le_top : (4 : ℕ∞) ≤ ⊤))
  have hfb : ∀ t : ↥(adj_I T pad), ∀ j ≤ 4, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C * expW c z := by
    intro t j hj z
    refine (hdec t (hsub t) z j (by omega)).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    unfold expW
    apply Real.exp_le_exp.2
    have h : ‖z‖ ≤ ‖z.1‖ + ‖z.2‖ := by
      rw [Prod.norm_def]
      exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left h hc.le]
  have hfabs : ∀ t : ↥(adj_I T pad), ∀ x v : Pos,
      ‖f t (x, v)‖ ≤ C * Real.exp (-c * (‖x‖ + ‖v‖)) := by
    intro t x v
    have := hdec t (hsub t) (x, v) 0 (by omega)
    rwa [norm_iteratedFDeriv_zero] at this
  have hsplit : ∀ x v : Pos, Real.exp (-c * (‖x‖ + ‖v‖)) = expW c x * expW c v := by
    intro x v
    unfold expW
    rw [← Real.exp_add]
    ring_nf
  have hfcont : Continuous (fun p : (↥(adj_I T pad)) × Phase => f p.1 p.2) :=
    hD.smooth.continuousOn.comp_continuous
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨hsub p.1, mem_univ _⟩)
  -- the density
  set ρ : ↥(adj_I T pad) → Pos → ℝ := fun t x => ∫ v : Pos, f t (x, v) with hρ
  have hρc : Continuous (fun p : (↥(adj_I T pad)) × Pos => ρ p.1 p.2) := by
    refine continuous_of_dominated (bound := fun v => C * expW c v) ?_ ?_
      ((expW_integrable hc).const_mul C) ?_
    · intro p
      exact (hfcont.comp (continuous_const.prodMk
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    · intro p
      refine ae_of_all _ fun v => (hfabs p.1 p.2 v).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      rw [hsplit]
      refine mul_le_of_le_one_left (expW_nonneg c v) ?_
      unfold expW
      exact Real.exp_le_one_iff.2 (by nlinarith [norm_nonneg p.2])
    · refine ae_of_all _ fun v => ?_
      exact hfcont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  set R : ℝ := ∫ v : Pos, expW c v with hR
  have hR0 : 0 ≤ R := integral_nonneg fun v => expW_nonneg c v
  have hρb : ∀ t x, ‖ρ t x‖ ≤ C * R * expW c x := by
    intro t x
    have h : ‖ρ t x‖ ≤ ∫ v : Pos, C * expW c x * expW c v := by
      refine norm_integral_le_of_norm_le ((expW_integrable hc).const_mul _)
        (ae_of_all _ fun v => ?_)
      refine (hfabs t x v).trans_eq ?_
      rw [hsplit]
      ring
    rw [integral_const_mul] at h
    exact h.trans_eq (by rw [← hR]; ring)
  have hEk : ∀ t : ℝ, RepulsiveChaos.E f t = kernelConv 1 (fun x : Pos => ∫ v : Pos, f t (x, v)) :=
    fun t => selfField_eq_kernelConv 1 f t
  have hEcont : Continuous (fun p : ℝ × Pos => RepulsiveChaos.E f (cl p.1) p.2) := by
    have he : (fun p : ℝ × Pos => RepulsiveChaos.E f (cl p.1) p.2) =
        fun p => ∫ u : Pos, ρ (cl p.1) (p.2 - u) • coulombKernel 1 u := by
      funext p
      rw [hEk]
      unfold kernelConv
      rw [← integral_sub_left_eq_self (fun y => ρ (cl p.1) y • coulombKernel 1 (p.2 - y)) volume p.2]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      simp only [sub_sub_cancel, hρ]
    rw [he]
    have hmeas : AEStronglyMeasurable (coulombKernel (1 : ℝ)) (volume : Measure Pos) := by
      refine Measurable.aestronglyMeasurable ?_
      unfold coulombKernel
      fun_prop
    refine continuous_iff_continuousAt.2 fun p0 => ?_
    refine continuousAt_of_dominated
      (bound := fun u => C * R * Real.exp (c * (‖p0.2‖ + 1)) * (expW c u * ‖coulombKernel 1 u‖))
      ?_ ?_ ((adj_flow_kernel_integrable hc).const_mul _) ?_
    · refine Eventually.of_forall fun p => ?_
      have h1 : AEStronglyMeasurable (fun u : Pos => ρ (cl p.1) (p.2 - u)) volume :=
        (hρc.comp (continuous_const.prodMk
          (continuous_const.sub continuous_id))).aestronglyMeasurable
      exact h1.smul hmeas
    · have hnb : ∀ᶠ p : ℝ × Pos in 𝓝 p0, ‖p.2‖ ≤ ‖p0.2‖ + 1 := by
        have ht : Tendsto (fun p : ℝ × Pos => ‖p.2‖) (𝓝 p0) (𝓝 ‖p0.2‖) :=
          (continuous_snd.norm).tendsto p0
        exact ht.eventually_le_const (by linarith)
      filter_upwards [hnb] with p hp
      refine ae_of_all _ fun u => ?_
      rw [norm_smul]
      have hexp : expW c (p.2 - u) ≤ Real.exp (c * (‖p0.2‖ + 1)) * expW c u := by
        unfold expW
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        have h1 : ‖u‖ ≤ ‖p.2 - u‖ + ‖p.2‖ := by
          have := norm_sub_le p.2 (p.2 - u)
          rw [sub_sub_cancel] at this
          linarith
        nlinarith [mul_le_mul_of_nonneg_left (h1.trans (add_le_add le_rfl hp)) hc.le]
      have h2 := (hρb (cl p.1) (p.2 - u)).trans
        (mul_le_mul_of_nonneg_left hexp (mul_nonneg hC.le hR0))
      calc ‖ρ (cl p.1) (p.2 - u)‖ * ‖coulombKernel 1 u‖
          ≤ (C * R * (Real.exp (c * (‖p0.2‖ + 1)) * expW c u)) * ‖coulombKernel 1 u‖ :=
            mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ = _ := by ring
    · refine ae_of_all _ fun u => ?_
      have h1 : Continuous (fun p : ℝ × Pos => ρ (cl p.1) (p.2 - u)) :=
        hρc.comp ((hcl.comp continuous_fst).prodMk (continuous_snd.sub continuous_const))
      have h2 : Continuous (fun p : ℝ × Pos => ρ (cl p.1) (p.2 - u) • coulombKernel 1 u) :=
        h1.smul continuous_const
      exact h2.continuousAt
  obtain ⟨R₀, hR₀, hV⟩ := ex_velocity_integral 4 hc
  obtain ⟨C₀, hC₀, hK⟩ := kernelConv_holder_top 4
  have hall : ∀ t ∈ Icc (-(pad / 2)) (T + pad / 2),
      ContDiff ℝ 4 (RepulsiveChaos.E f (cl t)) ∧
      (∀ j ≤ 4, ∀ x, ‖iteratedFDeriv ℝ j (RepulsiveChaos.E f (cl t)) x‖ ≤ C₀ * (|C| * R₀)) ∧
      ∀ x y : Pos, ‖x - y‖ ≤ 1 →
        ‖iteratedFDeriv ℝ 4 (RepulsiveChaos.E f (cl t)) x -
            iteratedFDeriv ℝ 4 (RepulsiveChaos.E f (cl t)) y‖ ≤
          C₀ * (|C| * R₀) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
    intro t _
    obtain ⟨h1, h2, h3, h4⟩ := hV C (f (cl t)) (hf4 (cl t)) (hfb (cl t))
    obtain ⟨k1, k2, k3⟩ := hK _ _ h1 h3 h2 h4
    rw [hEk]
    exact ⟨k1, fun j hj x => k2 j hj x, k3⟩
  have hj := jet_of_holder_uniform_aux (β := 1 / 2) (by norm_num) (by norm_num) 4
    (g := fun t : ℝ => RepulsiveChaos.E f (cl t)) (a := -(pad / 2)) (b := T + pad / 2)
    hEcont.continuousOn (C₀ * (|C| * R₀))
    (fun t ht => (hall t ht).1)
    (fun t ht j hj1 _ x => (hall t ht).2.1 j hj1 x)
    (fun t ht x y hxy => (hall t ht).2.2 x y hxy)
  have hj0 := jet_mono_exponent (β' := 0) (β := 1 / 2) le_rfl (by norm_num) 4 hj
  have he : (fun t : ↥(adj_I T pad) => RepulsiveChaos.E f (cl t)) =
      fun t : ↥(adj_I T pad) => RepulsiveChaos.E f t := by
    funext t
    rw [hfix]
  rw [← he]
  exact hj0

/-- **J1**: the flow is a jet of order four on the window. -/
theorem adj_flow {T pad : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} (hT : 0 < T) (hpad : 0 < pad)
    (hD : adj_Data T pad f) (hΦ : ReferenceFlow T pad f Φ) : adj_J1Stmt T pad Φ := by
  have hab : -(pad / 2) ≤ T + pad / 2 := by linarith
  have hsub : ∀ t ∈ Icc (-(pad / 2)) (T + pad / 2), t ∈ paddedWindow T pad :=
    fun t h => ⟨by linarith [h.1], by linarith [h.2]⟩
  let cl : ℝ → ↥(adj_I T pad) := fun t => projIcc (-(pad / 2)) (T + pad / 2) hab t
  have hcl : Continuous cl := continuous_projIcc (h := hab)
  have hfix : ∀ t : ↥(adj_I T pad), cl t = t := fun t => projIcc_val hab t
  have hE := adj_flow_field_jet hT hpad hD cl hcl hfix
  have ops := flow_jet_ops
  have hG : JetH unitW 0 4 Pos (fun (t : ℝ) x => RepulsiveChaos.E f (cl t) x) := ops.reindex 4 hE hcl
  let F : ℝ → Phase → Phase := vlasovField (fun t x => RepulsiveChaos.E f (cl t) x)
  let L := (ContinuousLinearMap.inl ℝ Pos Pos).comp (ContinuousLinearMap.snd ℝ Pos Pos)
  have hvel : JetH unitW 0 4 Phase (fun (_ : ℝ) y => L y) := ops.linear le_rfl (by norm_num) L
  have hposj : JetH unitW 0 4 Pos (fun t (y : Phase) => RepulsiveChaos.E f (cl t) y.1) := by
    simpa using ops.affine le_rfl 4 (ContinuousLinearMap.fst ℝ Pos Pos) 0 hG
  have hForce := ops.postcomp 4 (ContinuousLinearMap.inr ℝ Pos Pos) hposj
  have hF : JetH unitW 0 4 Phase F := by
    have h := ops.add 4 hvel hForce
    have he : (fun t (z : Phase) => L z + ContinuousLinearMap.inr ℝ Pos Pos (RepulsiveChaos.E f (cl t) z.1)) = F := by
      funext t z
      simp [L, F, vlasovField]
    rw [he] at h
    exact h
  -- the global flow of the clamped field
  have hF' := hF
  rw [JetH] at hF'
  obtain ⟨hFc, hFd, ⟨k, hk⟩, _⟩ := hF'
  let K : NNReal := ⟨max 0 k, le_max_left _ _⟩
  have hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K := fun t x =>
    (by simpa [unitW] using hk t x : ‖fderiv ℝ (F t) x‖ ≤ k).trans (le_max_right _ _)
  have hLip := lipschitzWith_of_fderiv_bound_of_differentiable hFd hK
  obtain ⟨ψ, hψ⟩ := exists_flow_of_lipschitz_timedep (F := F) hFc hLip
  let S : Set (ℝ × ℝ) := Icc (-(pad / 2)) (T + pad / 2) ×ˢ Icc (-(pad / 2)) (T + pad / 2)
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hJ := flow_jet_of ops le_rfl zero_le_one 4 (by norm_num) hF hψ S hSc.isBounded
  let q : ↥(adj_I T pad) × ↥(adj_I T pad) → S := fun p => ⟨((p.1 : ℝ), (p.2 : ℝ)), p.1.2, p.2.2⟩
  have hq : Continuous q :=
    Continuous.subtype_mk ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd)) _
  have hh := ops.reindex 4 hJ hq
  -- identification with `Φ`
  have hid : ∀ u ∈ Icc (-(pad / 2)) (T + pad / 2), ∀ t ∈ Icc (-(pad / 2)) (T + pad / 2), ∀ z,
      ψ u t z = Φ u t z := by
    intro u hu t ht z
    have hΦd : ∀ s ∈ Icc (-(pad / 2)) (T + pad / 2),
        HasDerivAt (fun r => Φ r t z) (F s (Φ s t z)) s := by
      intro s hs
      have h := hΦ.deriv t (hsub t ht) s (hsub s hs) z
      have hcls : (cl s : ℝ) = s := by
        simp only [cl]
        rw [projIcc_of_mem hab hs]
      simpa only [F, vlasovField, hcls] using h
    have hψd : ∀ s, HasDerivAt (fun r => ψ r t z) (F s (ψ s t z)) s := fun s => hψ.deriv t z s
    have h0 : ψ t t z = Φ t t z := by rw [hψ.self, hΦ.self t (hsub t ht)]
    have hlip : ∀ s, LipschitzOnWith K (F s) univ := fun s => (hLip s).lipschitzOnWith
    rcases le_total t u with htu | htu
    · have hsubI : Icc t u ⊆ Icc (-(pad / 2)) (T + pad / 2) := Icc_subset_Icc ht.1 hu.2
      exact ODE_solution_unique_of_mem_Icc_right (v := F) (s := fun _ => univ) (K := K) (a := t) (b := u)
        (f := fun r => ψ r t z) (g := fun r => Φ r t z) (fun s _ => hlip s)
        (fun s _ => (hψd s).continuousAt.continuousWithinAt)
        (fun s _ => (hψd s).hasDerivWithinAt) (fun _ _ => mem_univ _)
        (fun s hs => (hΦd s (hsubI hs)).continuousAt.continuousWithinAt)
        (fun s hs => (hΦd s (hsubI (Ico_subset_Icc_self hs))).hasDerivWithinAt) (fun _ _ => mem_univ _)
        h0 (right_mem_Icc.2 htu)
    · have hsubI : Icc u t ⊆ Icc (-(pad / 2)) (T + pad / 2) := Icc_subset_Icc hu.1 ht.2
      exact ODE_solution_unique_of_mem_Icc_left (v := F) (s := fun _ => univ) (K := K) (a := u) (b := t)
        (f := fun r => ψ r t z) (g := fun r => Φ r t z) (fun s _ => hlip s)
        (fun s _ => (hψd s).continuousAt.continuousWithinAt)
        (fun s _ => (hψd s).hasDerivWithinAt) (fun _ _ => mem_univ _)
        (fun s hs => (hΦd s (hsubI hs)).continuousAt.continuousWithinAt)
        (fun s hs => (hΦd s (hsubI (Ioc_subset_Icc_self hs))).hasDerivWithinAt) (fun _ _ => mem_univ _)
        h0 (left_mem_Icc.2 htu)
  have he : (fun (p : ↥(adj_I T pad) × ↥(adj_I T pad)) y => ψ (q p).1.1 (q p).1.2 y) =
      (fun (p : ↥(adj_I T pad) × ↥(adj_I T pad)) y => Φ (p.1 : ℝ) (p.2 : ℝ) y) := by
    funext p y
    exact hid _ p.1.2 _ p.2.2 y
  rw [he] at hh
  exact hh

end ChaosF.Proofs
