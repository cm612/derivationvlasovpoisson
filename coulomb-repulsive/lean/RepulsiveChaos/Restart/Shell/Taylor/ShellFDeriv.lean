module

public import RepulsiveChaos.Restart.Shell.Taylor.SliceDiff
public import RepulsiveChaos.Restart.Shell.Taylor.GradMeas

/-! ST12 part (the `HasFDerivAt` clause of `shell_taylor`): the derivative in the first mark exists
with value `shellGradient` for almost every pair under `μ ⊗ μ`.  The set of such pairs is
measurable (differentiability set with parameters, measurable Fréchet derivative, measurable
gradient), and its slices are full by `shell_gradient_ae_slice`; Fubini gives the product statement. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology

/-- Joint continuity of `(zz, e) ↦ P(zz.1 + U e, zz.2)` for large `N`. -/
theorem shell_primitive_joint_cont (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      Continuous fun q : (Phase × Phase) × Phase =>
        shellPrimitive δ N late sh f φ t (q.1.1 + stepUnscale N q.2) q.1.2 := by
  rcases le_or_gt pad 0 with hp | hp
  · exact ⟨0, fun N f φ t late sh _ hS => absurd hS.data.pad_pos (not_lt.2 hp)⟩
  obtain ⟨N₂, hN₂⟩ := outer_avgTau_eventually δ hδ' (pad / 2) (by linarith)
  refine ⟨N₂, fun N f φ t late sh hN hS => ?_⟩
  have hN2 : N₂ ≤ N := hN
  have hf := hS.data
  obtain ⟨hr0, -, -, hKc, hKodd, -, hKb, -⟩ := hS.valid
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hS.two_le
  have hNav : avgTau δ N ≤ pad / 2 := hN₂ N hN2
  have hτ : 0 < avgTau δ N := by unfold avgTau; exact Real.rpow_pos_of_pos (by linarith) _
  have hrad : radiusR δ N ≤ avgTau δ N := by
    unfold radiusR avgTau; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hradpos : 0 < radiusR δ N := by unfold radiusR; exact Real.rpow_pos_of_pos (by linarith) _
  have hlag : 0 ≤ lagStart δ N late ∧ lagStart δ N late ≤ lagEnd δ N late ∧
      0 ≤ lagEnd δ N late ∧ lagEnd δ N late ≤ avgTau δ N ∧ lagEnd δ N late ≤ pad / 2 := by
    unfold lagStart lagEnd
    split_ifs <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨ha, hab, hb, hbτ, hbp⟩ := hlag
  have ht : t ∈ paddedWindow T pad := ⟨by linarith [hS.time.1], by linarith [hS.time.2]⟩
  have hcov : Icc t (t + lagEnd δ N late) ⊆ paddedWindow T pad := by
    intro x hx
    exact ⟨by linarith [hS.time.1, hx.1], by linarith [hS.time.2, hx.2, hbp]⟩
  have hQ := gg2_Q_cont hf hKc hKodd hKb hS.flow (a := lagStart δ N late) ht hcov hb hbτ hτ
  have hPeq : ∀ p1 p2 : Phase, shellPrimitive δ N late sh f φ t p1 p2 =
      charge N * ∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
        gg2Integrand f sh.kernel φ t (avgTau δ N) (lagEnd δ N late) p1 p2 u := by
    intro p1 p2
    unfold shellPrimitive
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    unfold gg2Integrand
    rw [tpClamp_of_mem (⟨ha.trans hu.1, hu.2⟩ : u ∈ Icc 0 (lagEnd δ N late))]
  have hQ' : Continuous (fun p : Phase × Phase => shellPrimitive δ N late sh f φ t p.1 p.2) :=
    (hQ.const_mul (charge N)).congr (fun p => (hPeq p.1 p.2).symm)
  have hstep : Continuous (stepUnscale N) := by
    unfold stepUnscale
    have h1 : Continuous fun e : Phase => spacingD N • e.1 := continuous_fst.const_smul (spacingD N)
    exact h1.prodMk continuous_snd
  have h1 : Continuous fun q : (Phase × Phase) × Phase => q.1.1 + stepUnscale N q.2 :=
    (continuous_fst.comp continuous_fst).add (hstep.comp continuous_snd)
  have h2 : Continuous fun q : (Phase × Phase) × Phase => q.1.2 :=
    continuous_snd.comp continuous_fst
  have hmap : Continuous fun q : (Phase × Phase) × Phase => (q.1.1 + stepUnscale N q.2, q.1.2) :=
    h1.prodMk h2
  have hcomp := hQ'.comp hmap
  exact hcomp

/-- A parametric derivative set: `{zz | HasFDerivAt (H zz) (G zz) 0}` is measurable when `H` is
jointly continuous and `G` is measurable. -/
theorem shell_hasFDerivAt_set_measurable {H : (Phase × Phase) → Phase → ℝ}
    (hH : Continuous fun q : (Phase × Phase) × Phase => H q.1 q.2)
    {G : Phase × Phase → Phase →L[ℝ] ℝ} (hG : Measurable G) :
    MeasurableSet {zz : Phase × Phase | HasFDerivAt (H zz) (G zz) 0} := by
  have hD : MeasurableSet {q : (Phase × Phase) × Phase | DifferentiableAt ℝ (H q.1) q.2} :=
    measurableSet_of_differentiableAt_with_param (𝕜 := ℝ) (f := fun (p : Phase × Phase) (e : Phase) => H p e) hH
  have hz0 : Measurable fun zz : Phase × Phase => ((zz, (0 : Phase)) : (Phase × Phase) × Phase) :=
    measurable_id.prodMk (measurable_const : Measurable fun _ : Phase × Phase => (0 : Phase))
  have hD0 : MeasurableSet {zz : Phase × Phase | DifferentiableAt ℝ (H zz) 0} := hD.preimage hz0
  have hm := measurable_fderiv_with_param ℝ (f := fun (p : Phase × Phase) (e : Phase) => H p e) hH
  have hΦ : Measurable fun zz : Phase × Phase => fderiv ℝ (H zz) 0 := hm.comp hz0
  have hS' : MeasurableSet {zz : Phase × Phase | fderiv ℝ (H zz) 0 = G zz} :=
    measurableSet_eq_fun hΦ hG
  have hset : {zz : Phase × Phase | HasFDerivAt (H zz) (G zz) 0} =
      {zz : Phase × Phase | DifferentiableAt ℝ (H zz) 0} ∩ {zz : Phase × Phase | fderiv ℝ (H zz) 0 = G zz} := by
    ext zz
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨h.differentiableAt, h.fderiv⟩
    · rintro ⟨d, e⟩
      rw [← e]
      exact d.hasFDerivAt
  rw [hset]
  exact hD0.inter hS'

/-- The derivative in the first mark is `shellGradient`, almost everywhere on the product measure. -/
theorem shell_fderiv_ae_prod (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ᵐ zz : Phase × Phase ∂((markLaw f t).prod (markLaw f t)),
        HasFDerivAt (fun e : Phase => shellPrimitive δ N late sh f φ t (zz.1+stepUnscale N e) zz.2)
          (shellGradient δ N late sh f φ t zz.1 zz.2) 0 := by
  rcases le_or_gt pad 0 with hp | hp
  · exact ⟨0, fun N f φ t late sh _ hS => absurd hS.data.pad_pos (not_lt.2 hp)⟩
  obtain ⟨N₁, hN₁⟩ := shell_gradient_ae_slice δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh
  obtain ⟨N₃, hN₃⟩ := shellGradient_measurable δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh
  obtain ⟨N₄, hN₄⟩ := shell_primitive_joint_cont δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh
  refine ⟨max (max N₁ N₃) N₄, fun N f φ t late sh hN hS => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN4 : N₄ ≤ N := le_trans (le_max_right _ _) hN
  have hf := hS.data
  have ht : t ∈ paddedWindow T pad := ⟨by linarith [hS.time.1], by linarith [hS.time.2]⟩
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  have hHc := hN₄ N f φ t late sh hN4 hS
  have hmeasG := shell_hasFDerivAt_set_measurable (G := fun zz : Phase × Phase =>
      shellGradient δ N late sh f φ t zz.1 zz.2) (H := fun zz e =>
      shellPrimitive δ N late sh f φ t (zz.1 + stepUnscale N e) zz.2) hHc
      (hN₃ N f φ t late sh hN3 hS)
  have hslice : ∀ z : Phase, ∀ᵐ z' ∂(markLaw f t),
      HasFDerivAt (fun e : Phase => shellPrimitive δ N late sh f φ t (z+stepUnscale N e) z')
        (shellGradient δ N late sh f φ t z z') 0 :=
    hN₁ N f φ t late sh hN1 hS
  exact (Measure.ae_prod_iff_ae_ae hmeasG).2 (ae_of_all _ hslice)

end RepulsiveChaos
