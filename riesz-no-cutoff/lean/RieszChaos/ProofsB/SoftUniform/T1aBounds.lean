module
public import RieszChaos.ProofsB.SoftUniform.T1aFrame
public import RieszChaos.ProofsB.SoftUniform.T1aSupport
public import RieszChaos.Proofs.RegKernelFlow
public import Mathlib.Analysis.Calculus.MeanValue
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
/-!
# Uniform flow bounds for regularised kernel frames (SoftUniform T1a)
Gronwall Lipschitz bounds and derivative bounds for forward and backward
characteristics of a `sun_KernelSoftVlasovFrameOn`, with the explicit
constant `M = exp (max 1 (2 L) T0)` depending only on the spatial field
Lipschitz constant `L` and `T0`.
-/
@[expose] public section
open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace ENNReal NNReal
namespace RieszChaos.ProofsB.SoftUniform
open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
/-! ## Auxiliary Lipschitz comparison -/
lemma sun_norm_position_sub_le_phaseDist (z z' : Phase) :
    ‖position z - position z'‖ ≤ phaseDist z z' := by
  unfold phaseDist phaseNorm phaseNormSq
  change ‖z.1 - z'.1‖ ≤ Real.sqrt (‖z.1 - z'.1‖ ^ 2 + ‖z.2 - z'.2‖ ^ 2)
  have hsq : ‖z.1 - z'.1‖ ^ 2 ≤ ‖z.1 - z'.1‖ ^ 2 + ‖z.2 - z'.2‖ ^ 2 := by
    nlinarith [sq_nonneg ‖z.2 - z'.2‖]
  calc ‖z.1 - z'.1‖ = Real.sqrt (‖z.1 - z'.1‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖z.1 - z'.1‖ ^ 2 + ‖z.2 - z'.2‖ ^ 2) :=
        Real.sqrt_le_sqrt hsq
/-- Lipschitz bound for the kernel-induced Vlasov vector field
`kernelVlasovField K g t = (v, kernelRieszField K g t x)`. -/
lemma sun_kernel_vlasovField_lipschitz {K : Pos → Pos} {g : ℝ → Phase → ℝ}
    {t : ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hfield : ∀ z z' : Phase,
      ‖kernelRieszField K g t (position z) - kernelRieszField K g t (position z')‖ ≤
        L * phaseDist z z')
    (z z' : Phase) :
    ‖kernelVlasovField K g t z - kernelVlasovField K g t z'‖ ≤
      max 1 (2 * L) * ‖z - z'‖ := by
  have hfst : ‖z.2 - z'.2‖ ≤ ‖z - z'‖ := by
    have := norm_snd_le (z - z')
    simpa using this
  have hE : ‖kernelRieszField K g t (position z) -
      kernelRieszField K g t (position z')‖ ≤ max 1 (2 * L) * ‖z - z'‖ := by
    refine (hfield z z').trans ?_
    have hpd := (rk_norm_le_phaseNorm (z - z')).2
    calc L * phaseDist z z' ≤ L * (2 * ‖z - z'‖) :=
          mul_le_mul_of_nonneg_left hpd hL0
      _ = (2 * L) * ‖z - z'‖ := by ring
      _ ≤ max 1 (2 * L) * ‖z - z'‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have hsub : kernelVlasovField K g t z - kernelVlasovField K g t z' =
      (z.2 - z'.2, kernelRieszField K g t (position z) -
        kernelRieszField K g t (position z')) := by
    simp [kernelVlasovField, velocity, position]
  rw [hsub, Prod.norm_def]
  apply max_le
  · calc ‖z.2 - z'.2‖ ≤ ‖z - z'‖ := hfst
      _ = 1 * ‖z - z'‖ := (one_mul _).symm
      _ ≤ max 1 (2 * L) * ‖z - z'‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · exact hE
/-! ## Forward flow Lipschitz and derivative bounds -/
/-- Forward flow Lipschitz bound from the spatial field Lipschitz bound. -/
theorem sun_flow_dist_le {K : Pos → Pos} {T0 : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : sun_KernelSoftVlasovFrameOn K T0 g Φ)
    (hT0 : 0 < T0) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ t ∈ softTimeInterval T0, ∀ x₁ x₂ : Pos,
      ‖kernelRieszField K g t x₁ - kernelRieszField K g t x₂‖ ≤
        L * ‖x₁ - x₂‖) :
    ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
      dist (Φ t 0 z) (Φ t 0 z') ≤
        Real.exp (max 1 (2 * L) * T0) * dist z z' := by
  have hC0 : 0 ≤ max 1 (2 * L) := le_max_of_le_left zero_le_one
  have hLphase : ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
      ‖kernelRieszField K g t (position z) - kernelRieszField K g t (position z')‖ ≤
        L * phaseDist z z' := by
    intro t ht z z'
    exact (hL t ht (position z) (position z')).trans
      (mul_le_mul_of_nonneg_left (sun_norm_position_sub_le_phaseDist z z') hL0)
  have hCo : ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
      ‖kernelVlasovField K g t z - kernelVlasovField K g t z'‖ ≤
        max 1 (2 * L) * ‖z - z'‖ :=
    fun t ht z z' =>
      sun_kernel_vlasovField_lipschitz hL0 (fun a b => hLphase t ht a b) z z'
  have hK : ((max 1 (2 * L)).toNNReal : ℝ) = max 1 (2 * L) :=
    Real.coe_toNNReal _ hC0
  have hvLip : ∀ t ∈ softTimeInterval T0,
      LipschitzOnWith (max 1 (2 * L)).toNNReal (kernelVlasovField K g t) univ := by
    intro t ht
    refine (LipschitzWith.of_dist_le_mul (fun x y => ?_)).lipschitzOnWith
    rw [hK, dist_eq_norm, dist_eq_norm]
    exact hCo t ht x y
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  have hcont : ∀ w : Phase, ContinuousOn (fun r => Φ r 0 w) (softTimeInterval T0) :=
    fun w => hΦ.sun_continuousOn_time h0 w
  have hder : ∀ w : Phase, ∀ r ∈ Ico (0 : ℝ) T0,
      HasDerivWithinAt (fun r => Φ r 0 w) (kernelVlasovField K g r (Φ r 0 w))
        (Ici r) r := by
    intro w r hr
    have hrS : r ∈ softTimeInterval T0 := ⟨hr.1, hr.2.le⟩
    exact sun_hasDerivWithinAt_Ici_of_soft hr.1 hr.2 (hΦ.deriv r hrS 0 h0 w)
  intro t ht z z'
  have ha : dist (Φ 0 0 z) (Φ 0 0 z') ≤ dist z z' := by
    rw [hΦ.identity 0 h0 z, hΦ.identity 0 h0 z']
  have hg := dist_le_of_trajectories_ODE_of_mem (s := fun _ => univ)
    (v := fun r => kernelVlasovField K g r)
    (K := (max 1 (2 * L)).toNNReal) (a := 0) (b := T0)
    (f := fun r => Φ r 0 z) (g := fun r => Φ r 0 z') (δ := dist z z')
    (fun r hr => hvLip r ⟨hr.1, hr.2.le⟩) (hcont z) (hder z)
    (fun _ _ => mem_univ _) (hcont z') (hder z') (fun _ _ => mem_univ _) ha
  have hgt := hg t ⟨ht.1, ht.2⟩
  have hexp : Real.exp ((max 1 (2 * L)).toNNReal * (t - 0)) ≤
      Real.exp (max 1 (2 * L) * T0) := by
    apply Real.exp_le_exp.mpr
    rw [hK]
    nlinarith [ht.2, hC0]
  have hd0 : 0 ≤ dist z z' := dist_nonneg
  calc dist (Φ t 0 z) (Φ t 0 z')
      ≤ dist z z' * Real.exp ((max 1 (2 * L)).toNNReal * (t - 0)) := hgt
    _ ≤ dist z z' * Real.exp (max 1 (2 * L) * T0) :=
        mul_le_mul_of_nonneg_left hexp hd0
    _ = Real.exp (max 1 (2 * L) * T0) * dist z z' := by ring
/-- Forward flow derivative bound with the same Gronwall constant. -/
theorem sun_flow_fderiv_bound {K : Pos → Pos} {T0 : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : sun_KernelSoftVlasovFrameOn K T0 g Φ)
    (hT0 : 0 < T0) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ t ∈ softTimeInterval T0, ∀ x₁ x₂ : Pos,
      ‖kernelRieszField K g t x₁ - kernelRieszField K g t x₂‖ ≤
        L * ‖x₁ - x₂‖) :
    ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
      ‖fderiv ℝ (fun w : Phase => Φ t 0 w) z‖ ≤
        Real.exp (max 1 (2 * L) * T0) := by
  have hM0 : 0 ≤ Real.exp (max 1 (2 * L) * T0) := Real.exp_nonneg _
  intro t ht z
  have hLip : LipschitzWith (Real.exp (max 1 (2 * L) * T0)).toNNReal
      (fun w : Phase => Φ t 0 w) := by
    refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    rw [Real.coe_toNNReal _ hM0]
    exact sun_flow_dist_le hΦ hT0 hL0 hL t ht x y
  have h := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := z) hLip
  calc ‖fderiv ℝ (fun w : Phase => Φ t 0 w) z‖ ≤
        (Real.exp (max 1 (2 * L) * T0)).toNNReal := h
    _ = Real.exp (max 1 (2 * L) * T0) := Real.coe_toNNReal _ hM0
/-! ## Backward flow Lipschitz and derivative bounds -/
/-- Backward flow Lipschitz bound `Φ 0 t` on `[0,T0]` with the same
explicit Gronwall constant. -/
theorem sun_backward_flow_dist_le {K : Pos → Pos} {T0 : ℝ}
    {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : sun_KernelSoftVlasovFrameOn K T0 g Φ) (hT0 : 0 < T0)
    {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ t ∈ softTimeInterval T0, ∀ x₁ x₂ : Pos,
      ‖kernelRieszField K g t x₁ - kernelRieszField K g t x₂‖ ≤
        L * ‖x₁ - x₂‖) :
    ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
      dist (Φ 0 t z) (Φ 0 t z') ≤
        Real.exp (max 1 (2 * L) * T0) * dist z z' := by
  have hC0 : 0 ≤ max 1 (2 * L) := le_max_of_le_left zero_le_one
  have hK : ((max 1 (2 * L)).toNNReal : ℝ) = max 1 (2 * L) :=
    Real.coe_toNNReal _ hC0
  have hLphase : ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
      ‖kernelRieszField K g t (position z) - kernelRieszField K g t (position z')‖ ≤
        L * phaseDist z z' := by
    intro t ht z z'
    exact (hL t ht (position z) (position z')).trans
      (mul_le_mul_of_nonneg_left (sun_norm_position_sub_le_phaseDist z z') hL0)
  intro t ht z z'
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  rcases eq_or_lt_of_le ht.1 with ht0 | htpos
  · subst ht0
    rw [hΦ.identity 0 h0 z, hΦ.identity 0 h0 z']
    have h1 : (1 : ℝ) ≤ Real.exp (max 1 (2 * L) * T0) :=
      Real.one_le_exp (mul_nonneg hC0 hT0.le)
    calc dist z z' = 1 * dist z z' := (one_mul _).symm
      _ ≤ Real.exp (max 1 (2 * L) * T0) * dist z z' :=
          mul_le_mul_of_nonneg_right h1 dist_nonneg
  · have hmem : ∀ r ∈ Icc (0 : ℝ) t, t - r ∈ softTimeInterval T0 := by
      intro r hr
      exact ⟨by linarith [hr.2], by linarith [ht.2, hr.1]⟩
    have hcont : ∀ w : Phase,
        ContinuousOn (fun r : ℝ => Φ (t - r) t w) (Icc 0 t) := by
      intro w
      have hc := hΦ.contDiffOn.continuousOn
      have hmap : ContinuousOn (fun r : ℝ => (t - r, Φ 0 t w)) (Icc 0 t) :=
        ((continuous_const.sub continuous_id).continuousOn).prodMk
          continuous_const.continuousOn
      have hcomp := hc.comp (f := fun r : ℝ => (t - r, Φ 0 t w))
        (s := Icc 0 t)
        (g := fun p : ℝ × Phase => Φ p.1 0 p.2)
        (t := softTimeInterval T0 ×ˢ (Set.univ : Set Phase))
        hmap (fun r hr => ⟨hmem r hr, mem_univ _⟩)
      refine hcomp.congr (fun r hr => ?_)
      exact (hΦ.composition (t - r) (hmem r hr) 0 h0 t ht w).symm
    have hder : ∀ w : Phase, ∀ r ∈ Ico (0 : ℝ) t,
        HasDerivWithinAt (fun r : ℝ => Φ (t - r) t w)
          (-(kernelVlasovField K g (t - r) (Φ (t - r) t w))) (Ici r) r := by
      intro w r hr
      have hτpos : 0 < t - r := by linarith [hr.2, hr.1]
      have hτle : t - r ≤ T0 := by linarith [hr.1, ht.2]
      have hτmem : t - r ∈ softTimeInterval T0 := ⟨hτpos.le, hτle⟩
      have hleft := sun_hasDerivWithinAt_Iic_of_soft (T0 := T0) hτpos hτle
        (hΦ.deriv (t - r) hτmem t ht w)
      have hsub : HasDerivWithinAt (fun ρ : ℝ => t - ρ) (-1 : ℝ) (Ici r) r := by
        have h := (hasDerivAt_id r).const_sub t
        simpa using h.hasDerivWithinAt
      have hmaps : MapsTo (fun ρ : ℝ => t - ρ) (Ici r) (Iic (t - r)) := by
        intro ρ hρ
        simp only [Set.mem_Ici] at hρ
        simp only [Set.mem_Iic]
        linarith
      have hcomp := hleft.scomp r hsub hmaps
      simpa [Function.comp_def, neg_one_smul] using hcomp
    have hvLip' : ∀ r ∈ Ico (0 : ℝ) t,
        LipschitzOnWith (max 1 (2 * L)).toNNReal
          (fun x : Phase => -(kernelVlasovField K g (t - r) x)) univ := by
      intro r hr
      have hs : t - r ∈ softTimeInterval T0 :=
        hmem r ⟨hr.1, hr.2.le⟩
      refine (LipschitzWith.of_dist_le_mul (fun x y => ?_)).lipschitzOnWith
      rw [hK, dist_eq_norm, dist_eq_norm]
      have h := sun_kernel_vlasovField_lipschitz (K := K) (g := g)
        (t := t - r) hL0 (fun a b => hLphase (t - r) hs a b) x y
      rw [show -(kernelVlasovField K g (t - r) x) -
          -(kernelVlasovField K g (t - r) y)
          = -(kernelVlasovField K g (t - r) x -
            kernelVlasovField K g (t - r) y) by abel, norm_neg]
      exact h
    have ha : dist (Φ (t - 0) t z) (Φ (t - 0) t z') ≤ dist z z' := by
      rw [sub_zero, hΦ.identity t ht z, hΦ.identity t ht z']
    have hg := dist_le_of_trajectories_ODE_of_mem (s := fun _ => univ)
      (v := fun r x => -(kernelVlasovField K g (t - r) x))
      (K := (max 1 (2 * L)).toNNReal) (a := 0) (b := t)
      (f := fun r => Φ (t - r) t z) (g := fun r => Φ (t - r) t z')
      (δ := dist z z') hvLip' (hcont z) (hder z) (fun _ _ => mem_univ _)
      (hcont z') (hder z') (fun _ _ => mem_univ _) ha
    have hres := hg t ⟨le_of_lt htpos, le_rfl⟩
    rw [sub_self, sub_zero] at hres
    have hexp : Real.exp ((max 1 (2 * L)).toNNReal * t) ≤
        Real.exp (max 1 (2 * L) * T0) := by
      apply Real.exp_le_exp.mpr
      rw [hK]
      nlinarith [ht.2, hC0, htpos]
    have hd0 : 0 ≤ dist z z' := dist_nonneg
    calc dist (Φ 0 t z) (Φ 0 t z')
        ≤ dist z z' * Real.exp ((max 1 (2 * L)).toNNReal * t) := hres
      _ ≤ dist z z' * Real.exp (max 1 (2 * L) * T0) :=
          mul_le_mul_of_nonneg_left hexp hd0
      _ = Real.exp (max 1 (2 * L) * T0) * dist z z' := by ring
/-- Backward flow derivative bound. -/
theorem sun_backward_flow_fderiv_bound {K : Pos → Pos} {T0 : ℝ}
    {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : sun_KernelSoftVlasovFrameOn K T0 g Φ) (hT0 : 0 < T0)
    {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ t ∈ softTimeInterval T0, ∀ x₁ x₂ : Pos,
      ‖kernelRieszField K g t x₁ - kernelRieszField K g t x₂‖ ≤
        L * ‖x₁ - x₂‖) :
    ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
      ‖fderiv ℝ (fun w : Phase => Φ 0 t w) z‖ ≤
        Real.exp (max 1 (2 * L) * T0) := by
  have hM0 : 0 ≤ Real.exp (max 1 (2 * L) * T0) := Real.exp_nonneg _
  intro t ht z
  have hLip : LipschitzWith (Real.exp (max 1 (2 * L) * T0)).toNNReal
      (fun w : Phase => Φ 0 t w) := by
    refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    rw [Real.coe_toNNReal _ hM0]
    exact sun_backward_flow_dist_le hΦ hT0 hL0 hL t ht x y
  have h := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := z) hLip
  calc ‖fderiv ℝ (fun w : Phase => Φ 0 t w) z‖ ≤
        (Real.exp (max 1 (2 * L) * T0)).toNNReal := h
    _ = Real.exp (max 1 (2 * L) * T0) := Real.coe_toNNReal _ hM0
/-! ## Specialised uniform bounds for the regularised family -/
theorem sun_regularised_flow_dist_le {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) (N : ℕ)
    {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : sun_KernelSoftVlasovFrameOn
      (regularisedKernel 2 χ (softCutoffScale σ N)) T0 (fd N) Φ) :
    ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
      dist (Φ t 0 z) (Φ t 0 z') ≤
        Real.exp (max 1 (2 * B.field_lipschitz) * T0) * dist z z' :=
  sun_flow_dist_le hΦ h.hT0 B.field_lipschitz_nonneg
    (sun_regularisedField_uniform_bounds h N).2.1
theorem sun_regularised_flow_fderiv_bound {σ T0 : ℝ} {χ : ℝ → ℝ}
    {B : SoftBounds} {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) (N : ℕ)
    {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : sun_KernelSoftVlasovFrameOn
      (regularisedKernel 2 χ (softCutoffScale σ N)) T0 (fd N) Φ) :
    ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
      ‖fderiv ℝ (fun w : Phase => Φ t 0 w) z‖ ≤
        Real.exp (max 1 (2 * B.field_lipschitz) * T0) :=
  sun_flow_fderiv_bound hΦ h.hT0 B.field_lipschitz_nonneg
    (sun_regularisedField_uniform_bounds h N).2.1
theorem sun_regularised_backward_flow_dist_le {σ T0 : ℝ} {χ : ℝ → ℝ}
    {B : SoftBounds} {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) (N : ℕ)
    {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : sun_KernelSoftVlasovFrameOn
      (regularisedKernel 2 χ (softCutoffScale σ N)) T0 (fd N) Φ) :
    ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
      dist (Φ 0 t z) (Φ 0 t z') ≤
        Real.exp (max 1 (2 * B.field_lipschitz) * T0) * dist z z' :=
  sun_backward_flow_dist_le hΦ h.hT0 B.field_lipschitz_nonneg
    (sun_regularisedField_uniform_bounds h N).2.1
theorem sun_regularised_backward_flow_fderiv_bound {σ T0 : ℝ} {χ : ℝ → ℝ}
    {B : SoftBounds} {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) (N : ℕ)
    {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : sun_KernelSoftVlasovFrameOn
      (regularisedKernel 2 χ (softCutoffScale σ N)) T0 (fd N) Φ) :
    ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
      ‖fderiv ℝ (fun w : Phase => Φ 0 t w) z‖ ≤
        Real.exp (max 1 (2 * B.field_lipschitz) * T0) :=
  sun_backward_flow_fderiv_bound hΦ h.hT0 B.field_lipschitz_nonneg
    (sun_regularisedField_uniform_bounds h N).2.1
end RieszChaos.ProofsB.SoftUniform
