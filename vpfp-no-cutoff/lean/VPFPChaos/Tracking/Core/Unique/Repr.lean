module

public import VPFPChaos.Tracking.Core.Unique.MaxPrinciple
public import VPFPChaos.Tracking.Core.Close.Time
public import VPFPChaos.Tracking.Core.Reg.Bound
public import VPFPChaos.Tracking.Core.Reg.Cont
public import VPFPChaos.Tracking.Core.Kolm.Markov
public import VPFPChaos.Tracking.Core.Kolm.Expansion
public import VPFPChaos.Tracking.Core.Kolm.Backward
public import VPFPChaos.Tracking.A4.KernelBounds
public import VPFPChaos.Tracking.RefData

/-!
# Representation of the backward test by the reference flow

`trkC_backward_repr`: for a backward-test `u` of `trkP3_Backward` type, with terminal value
`J_a(y, ·)`, `u s z = ∫ J_a(y, (Φ^w_{s,t} z).1) dW(w)` on `[0,t]`.

Proof: the difference of `u` and the right side `U = trkCK_U` satisfies the backward equation,
vanishes at `t` and is bounded, so the maximum principle `trkCU_maxPrinciple` gives `u − U ≤ 0`
and `U − u ≤ 0`.  `trkC_backward_bound` follows from `trkA4_Ja_bound`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory Set Filter Topology
open VPFPChaos.Tracking.S2 VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal InnerProductSpace

/-- The equal-time flow map is the identity. -/
theorem trkCU_flowMap_self {T C₀ ν : ℝ} {E : ℝ → Pos → Pos} (hE : trkS2_FieldData T C₀ E)
    (hT : 0 ≤ T) (hν : 0 ≤ ν) (w : C(ℝ≥0, Pos)) {t : ℝ} (ht : t ∈ Icc 0 T) (z : Phase) :
    trkS2_flowMap hE hT hν w t t z = z := by
  unfold trkS2_flowMap
  rw [dif_pos ⟨ht, ⟨le_rfl, ht.2⟩⟩]
  have hspec := (trkS2_refFlow_spec hE hT hν w ht z).2.1
  simp only [hspec, trkS2_noise, sub_self, smul_zero, add_zero]

/-- The equal-time integral of `J_a` along the flow is `J_a` itself. -/
theorem trkCU_integral_self {T C₀ ν : ℝ} {E : ℝ → Pos → Pos} (hE : trkS2_FieldData T C₀ E)
    (hT : 0 ≤ T) (hν : 0 ≤ ν) (W : Measure C(ℝ≥0, Pos)) [IsProbabilityMeasure W]
    (φ : Pos → ℝ) (a : ℝ) (y : Pos) (jc : Fin 3) {t : ℝ} (ht : t ∈ Icc 0 T) (z : Phase) :
    ∫ w : C(ℝ≥0, Pos), trkP3_Ja φ a y (trkS2_flowMap hE hT hν w t t z).1 jc ∂W
      = trkP3_Ja φ a y z.1 jc := by
  simp only [trkCU_flowMap_self hE hT hν _ ht z]
  simp

/-- Evaluation of a difference of continuous linear maps. -/
theorem trkCU_clm_sub_apply {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A B : D →L[ℝ] F) (v : D) :
    (A - B) v = A v - B v := rfl

/-- The sub-lemma: the difference of two solutions of the backward equation solves it. -/
theorem trkCU_pde_sub {f g : ℝ → Phase → ℝ} {E : ℝ → Pos → Pos} {ν s : ℝ} {z : Phase}
    (hf : ContDiff ℝ 2 (fun v : Phase => f s v)) (hg : ContDiff ℝ 2 (fun v : Phase => g s v))
    (hfd : DifferentiableAt ℝ (fun r => f r z) s) (hgd : DifferentiableAt ℝ (fun r => g r z) s)
    (hpf : fderiv ℝ (fun r => f r z) s 1 + inner ℝ z.2 (gradient (fun x => f s (x, z.2)) z.1)
      + inner ℝ (E s z.1) (gradient (fun v => f s (z.1, v)) z.2)
      + ν * Laplacian.laplacian (fun v => f s (z.1, v)) z.2 = 0)
    (hpg : fderiv ℝ (fun r => g r z) s 1 + inner ℝ z.2 (gradient (fun x => g s (x, z.2)) z.1)
      + inner ℝ (E s z.1) (gradient (fun v => g s (z.1, v)) z.2)
      + ν * Laplacian.laplacian (fun v => g s (z.1, v)) z.2 = 0) :
    fderiv ℝ (fun r => f r z - g r z) s 1
      + inner ℝ z.2 (gradient (fun x => f s (x, z.2) - g s (x, z.2)) z.1)
      + inner ℝ (E s z.1) (gradient (fun v => f s (z.1, v) - g s (z.1, v)) z.2)
      + ν * Laplacian.laplacian (fun v => f s (z.1, v) - g s (z.1, v)) z.2 = 0 := by
  have hx : DifferentiableAt ℝ (fun x : Pos => f s (x, z.2)) z.1 :=
    ((hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)) z.1
  have hxg : DifferentiableAt ℝ (fun x : Pos => g s (x, z.2)) z.1 :=
    ((hg.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)) z.1
  have hv : DifferentiableAt ℝ (fun v : Pos => f s (z.1, v)) z.2 :=
    ((hf.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)) z.2
  have hvg : DifferentiableAt ℝ (fun v : Pos => g s (z.1, v)) z.2 :=
    ((hg.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)) z.2
  have hC2v : ContDiffAt ℝ 2 (fun v : Pos => f s (z.1, v)) z.2 :=
    (hf.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have hC2vg : ContDiffAt ℝ 2 (fun v : Pos => g s (z.1, v)) z.2 :=
    (hg.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have hL : Laplacian.laplacian (fun v : Pos => f s (z.1, v) - g s (z.1, v)) z.2
      = Laplacian.laplacian (fun v : Pos => f s (z.1, v)) z.2
        - Laplacian.laplacian (fun v : Pos => g s (z.1, v)) z.2 :=
    ContDiffAt.laplacian_sub hC2v hC2vg
  simp only [trkCU_inner_gradient] at hpf hpg ⊢
  have e1 : fderiv ℝ (fun r => f r z - g r z) s
      = fderiv ℝ (fun r => f r z) s - fderiv ℝ (fun r => g r z) s := fderiv_sub hfd hgd
  have e2 : fderiv ℝ (fun x : Pos => f s (x, z.2) - g s (x, z.2)) z.1
      = fderiv ℝ (fun x : Pos => f s (x, z.2)) z.1 - fderiv ℝ (fun x : Pos => g s (x, z.2)) z.1 :=
    fderiv_sub hx hxg
  have e3 : fderiv ℝ (fun v : Pos => f s (z.1, v) - g s (z.1, v)) z.2
      = fderiv ℝ (fun v : Pos => f s (z.1, v)) z.2 - fderiv ℝ (fun v : Pos => g s (z.1, v)) z.2 :=
    fderiv_sub hv hvg
  rw [hL, e1, e2, e3]
  simp only [trkCU_clm_sub_apply]
  linear_combination hpf - hpg

/-- Comparison of two solutions: `f − g ≤ 0` on `[0,t]`, from the maximum principle. -/
theorem trkCU_max_pair {E : ℝ → Pos → Pos} {ν C₀ t Mf Mg : ℝ} {f g : ℝ → Phase → ℝ}
    (ht : 0 < t) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hE : ∀ s ∈ Icc 0 t, ∀ x, ‖E s x‖ ≤ C₀)
    (hfc : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2) (Icc 0 t ×ˢ univ))
    (hgc : ContinuousOn (fun p : ℝ × Phase => g p.1 p.2) (Icc 0 t ×ˢ univ))
    (hfb : ∀ s ∈ Icc 0 t, ∀ z, |f s z| ≤ Mf) (hgb : ∀ s ∈ Icc 0 t, ∀ z, |g s z| ≤ Mg)
    (hfe : ∀ z, f t z ≤ g t z)
    (hfd : ∀ s ∈ Ioo 0 t, ∀ z, DifferentiableAt ℝ (fun r => f r z) s)
    (hgd : ∀ s ∈ Ioo 0 t, ∀ z, DifferentiableAt ℝ (fun r => g r z) s)
    (hfC2 : ∀ s ∈ Ioo 0 t, ContDiff ℝ 2 (fun z => f s z))
    (hgC2 : ∀ s ∈ Ioo 0 t, ContDiff ℝ 2 (fun z => g s z))
    (hfp : ∀ s ∈ Ioo 0 t, ∀ z : Phase,
      fderiv ℝ (fun r => f r z) s 1 + inner ℝ z.2 (gradient (fun x => f s (x, z.2)) z.1)
        + inner ℝ (E s z.1) (gradient (fun v => f s (z.1, v)) z.2)
        + ν * Laplacian.laplacian (fun v => f s (z.1, v)) z.2 = 0)
    (hgp : ∀ s ∈ Ioo 0 t, ∀ z : Phase,
      fderiv ℝ (fun r => g r z) s 1 + inner ℝ z.2 (gradient (fun x => g s (x, z.2)) z.1)
        + inner ℝ (E s z.1) (gradient (fun v => g s (z.1, v)) z.2)
        + ν * Laplacian.laplacian (fun v => g s (z.1, v)) z.2 = 0) :
    ∀ s ∈ Icc 0 t, ∀ z, f s z - g s z ≤ 0 := by
  refine trkCU_maxPrinciple (M := Mf + Mg) (w := fun s z => f s z - g s z) ht hν0 hν1 hE
    (hfc.sub hgc) ?_ ?_ ?_ ?_ ?_
  · intro s hs z
    calc |f s z - g s z| ≤ |f s z| + |g s z| := abs_sub _ _
      _ ≤ Mf + Mg := add_le_add (hfb s hs z) (hgb s hs z)
  · intro z
    linarith [hfe z]
  · intro s hs z
    exact (hfd s hs z).sub (hgd s hs z)
  · intro s hs
    exact (hfC2 s hs).sub (hgC2 s hs)
  · intro s hs z
    exact trkCU_pde_sub (hfC2 s hs) (hgC2 s hs) (hfd s hs z) (hgd s hs z) (hfp s hs z)
      (hgp s hs z)

/-- **Representation of the backward test.** -/
theorem trkC_backward_repr {T C₀ ν : ℝ} {E : ℝ → Pos → Pos} (hT : 0 < T) (hν0 : 0 ≤ ν)
    (hν1 : ν ≤ 1) (hField : trkS2_FieldData T C₀ E)
    (hE_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bd : ∀ j : ℕ, ∃ M : ℝ, ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set Pos),
      ‖iteratedFDeriv ℝ j (fun p : ℝ × Pos => E p.1 p.2) q‖ ≤ M)
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {t : ℝ} (ht : t ∈ Icc 0 T)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hB : trkP3_Backward ν t E u Gfun)
    {φ : Pos → ℝ} (hφ : trkP3_Mollifier φ) {a : ℝ} (ha : 0 < a) (y : Pos) (jc : Fin 3)
    (hterm : ∀ z, u t z = trkP3_Ja φ a y z.1 jc) :
    ∀ s ∈ Icc 0 t, ∀ z, u s z = ∫ w : C(ℝ≥0, Pos),
      trkP3_Ja φ a y (trkS2_flowMap hField hT.le hν0 w s t z).1 jc ∂W := by
  haveI := hW.isProbabilityMeasure
  have hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2) := hE_smooth.continuous
  have hEm : Measurable (fun p : ℝ × Pos => E p.1 p.2) := hEc.measurable
  have hEb : ∀ s ∈ Icc 0 t, ∀ x, ‖E s x‖ ≤ C₀ := fun s hs x =>
    hField.bounded s ⟨hs.1, hs.2.trans ht.2⟩ x
  have hM := trkCK_markov_proved hField hT hν0 hν1 hEm hφ ha y jc hW t
  have hG := trkCK_gen_proved hW hν1 hE_smooth hE_bd hField hT hν0
  have hBd := trkCR_bound (W := W) hT hν0 hν1 hE_smooth hE_bd hField hφ ha y jc ht
  have hCt := trkCR_cont (W := W) hT hν0 hν1 hE_smooth hE_bd hField hφ ha y jc ht
  have hUeq : ∀ s z, trkCK_U hField hT.le hν0 φ a y jc W t s z
      = ∫ w : C(ℝ≥0, Pos), trkP3_Ja φ a y (trkS2_flowMap hField hT.le hν0 w s t z).1 jc ∂W :=
    fun _ _ => rfl
  intro s hs z
  rw [← hUeq s z]
  rcases hs.2.eq_or_lt with hst | hst
  · rw [hst, hterm z, hUeq t z]
    exact (trkCU_integral_self hField hT.le hν0 W φ a y jc ht z).symm
  have htpos : 0 < t := lt_of_le_of_lt hs.1 hst
  -- the right side `U = trkCK_U` as an element of the comparison class
  have hUc : ContinuousOn (fun p : ℝ × Phase => trkCK_U hField hT.le hν0 φ a y jc W t p.1 p.2)
      (Icc 0 t ×ˢ univ) := by
    have hcm := (continuous_eval_const (0 : Fin 0 → Phase)).comp_continuousOn (hCt 0)
    exact hcm.congr (fun p _ => by simp [iteratedFDeriv_zero_apply])
  obtain ⟨KU, hKU⟩ := hBd 0
  have hUb : ∀ r ∈ Icc 0 t, ∀ q : Phase, |trkCK_U hField hT.le hν0 φ a y jc W t r q| ≤ KU :=
    fun r hr q => by
      have h := (hKU r hr).2 0 le_rfl q
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
      exact h
  have hUd : ∀ r ∈ Ioo 0 t, ∀ q : Phase,
      DifferentiableAt ℝ (fun r' => trkCK_U hField hT.le hν0 φ a y jc W t r' q) r :=
    fun r hr q => (trkCL_hasDerivAt_Ioo hT hν0 ht.1 ht.2 hEc hField hM hG hBd hCt q hr).differentiableAt
  have hUC2 : ∀ r ∈ Ioo 0 t, ContDiff ℝ 2 (fun q => trkCK_U hField hT.le hν0 φ a y jc W t r q) :=
    fun r hr => trkCL_contDiff2 hT hν0 hField hBd (Ioo_subset_Icc_self hr)
  have hUp : ∀ s ∈ Ioo 0 t, ∀ z : Phase,
      fderiv ℝ (fun r => trkCK_U hField hT.le hν0 φ a y jc W t r z) s 1
        + inner ℝ z.2 (gradient (fun x => trkCK_U hField hT.le hν0 φ a y jc W t s (x, z.2)) z.1)
        + inner ℝ (E s z.1) (gradient (fun v => trkCK_U hField hT.le hν0 φ a y jc W t s (z.1, v)) z.2)
        + ν * Laplacian.laplacian (fun v => trkCK_U hField hT.le hν0 φ a y jc W t s (z.1, v)) z.2
        = 0 := by
    intro s hs z
    have h := trkCK_pde_of_hyps hT hν0 ht.1 ht.2 hEc hField hM hG hBd hCt s hs z
    unfold trkCK_Lop at h
    linarith
  -- the solution `u`: joint regularity on the open slab
  have hu_joint : ∀ s ∈ Ioo 0 t, ∀ z : Phase, ContDiffAt ℝ 2 (fun p : ℝ × Phase => u p.1 p.2) (s, z) :=
    fun s hs z => hB.contDiffOn.contDiffAt
      (Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs, mem_univ z⟩)
        (prod_mono Ioo_subset_Icc_self (subset_univ _)))
  have hud : ∀ s ∈ Ioo 0 t, ∀ z : Phase, DifferentiableAt ℝ (fun r => u r z) s :=
    fun s hs z => ((hu_joint s hs z).comp s (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      (by norm_num)
  have huC2 : ∀ s ∈ Ioo 0 t, ContDiff ℝ 2 (fun z => u s z) :=
    fun s hs => contDiff_iff_contDiffAt.mpr
      (fun z => (hu_joint s hs z).comp z (contDiffAt_const.prodMk contDiffAt_id))
  obtain ⟨Mu, hMu⟩ := hB.u_bounded
  have hucont : ContinuousOn (fun p : ℝ × Phase => u p.1 p.2) (Icc 0 t ×ˢ univ) :=
    hB.contDiffOn.continuousOn
  have hUe : ∀ z : Phase, trkCK_U hField hT.le hν0 φ a y jc W t t z = trkP3_Ja φ a y z.1 jc := by
    intro z
    rw [hUeq t z]
    exact trkCU_integral_self hField hT.le hν0 W φ a y jc ht z
  have hend1 : ∀ q : Phase, u t q ≤ trkCK_U hField hT.le hν0 φ a y jc W t t q :=
    fun q => by rw [hUe q, hterm q]
  have hend2 : ∀ q : Phase, trkCK_U hField hT.le hν0 φ a y jc W t t q ≤ u t q :=
    fun q => by rw [hUe q, hterm q]
  have hAB := trkCU_max_pair (E := E) (ν := ν) (C₀ := C₀) (f := fun r q => u r q)
    (g := fun r q => trkCK_U hField hT.le hν0 φ a y jc W t r q) htpos hν0 hν1 hEb hucont hUc
    (fun r hr q => hMu r hr q) (fun r hr q => hUb r hr q) hend1 hud hUd huC2 hUC2 hB.pde hUp
  have hBA := trkCU_max_pair (E := E) (ν := ν) (C₀ := C₀)
    (f := fun r q => trkCK_U hField hT.le hν0 φ a y jc W t r q) (g := fun r q => u r q)
    htpos hν0 hν1 hEb hUc hucont (fun r hr q => hUb r hr q) (fun r hr q => hMu r hr q) hend2
    hUd hud hUC2 huC2 hUp hB.pde
  have h1 : u s z - trkCK_U hField hT.le hν0 φ a y jc W t s z ≤ 0 := hAB s hs z
  have h2 : trkCK_U hField hT.le hν0 φ a y jc W t s z - u s z ≤ 0 := hBA s hs z
  exact le_antisymm (by linarith) (by linarith)

end VPFPChaos.Tracking.Core
