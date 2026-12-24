module

public import ThermalChaos.Setting.Equilibrium.RegularTwo
public import ThermalChaos.Setting.Equilibrium.Canonical
public import ThermalChaos.Setting.Equilibrium.PotentialBounds
public import ThermalChaos.Setting.Equilibrium.Norm
public import ThermalChaos.Setting.Equilibrium.ReferenceDescent

/-! Part E, block EC6 (`ec_regular_assembly`, `equilibrium_regular_proof`), file 3 of 3. -/

@[expose] public section
namespace ThermalChaos.EquilibriumProofs

open ThermalChaos MeasureTheory Set Filter Topology

/-- Bound constant for `∇W`: zero on the torus, `ω²` on the trap. -/
noncomputable def rg_kappa (g : Geometry) : ℝ :=
  match g with
  | .torus => 0
  | .trap ω => ω ^ 2

theorem rg_kappa_nonneg (g : Geometry) : 0 ≤ rg_kappa g := by
  cases g with
  | torus => simp [rg_kappa]
  | trap ω => simp [rg_kappa, sq_nonneg]

theorem rg_W_contDiff2 (g : Geometry) : ContDiff ℝ 2 (W g) := by
  cases g with
  | torus => unfold W; exact contDiff_const
  | trap ω =>
    show ContDiff ℝ 2 (fun x : Pos => ω ^ 2 * ‖x‖ ^ 2 / 2)
    exact (contDiff_const.mul (contDiff_norm_sq ℝ)).div_const 2

theorem rg_gradient_contDiff (f : Pos → ℝ) (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (gradient f) := by
  have hfun : gradient f = fun x => (InnerProductSpace.toDual ℝ Pos).symm (fderiv ℝ f x) := rfl
  rw [hfun]
  exact (InnerProductSpace.toDual ℝ Pos).symm.toContinuousLinearEquiv.contDiff.comp
    (hf.fderiv_right (m := 1) (by norm_num))

theorem rg_norm_fderiv_gradient (f : Pos → ℝ) (hf : ContDiff ℝ 2 f) (x : Pos) :
    ‖fderiv ℝ (gradient f) x‖ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  have hT : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt
  set L : (Pos →L[ℝ] ℝ) →L[ℝ] Pos :=
    (InnerProductSpace.toDual ℝ Pos).symm.toContinuousLinearEquiv.toContinuousLinearMap with hLdef
  have hG := (L.hasFDerivAt).comp x hT
  have hfun : gradient f = ⇑L ∘ fderiv ℝ f := rfl
  rw [hfun, hG.fderiv]
  have hL : ∀ w : Pos →L[ℝ] ℝ, ‖L w‖ = ‖w‖ := fun w => (InnerProductSpace.toDual ℝ Pos).symm.norm_map w
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (fderiv ℝ (fderiv ℝ f) x)) fun v => ?_
  rw [ContinuousLinearMap.comp_apply, hL]
  exact (fderiv ℝ (fderiv ℝ f) x).le_opNorm v

theorem rg_gradW_trap (ω : ℝ) : gradient (W (.trap ω)) = fun y : Pos => ω ^ 2 • y := by
  funext y
  have h1 := ((hasStrictFDerivAt_norm_sq y).hasFDerivAt).const_mul (ω ^ 2 / 2)
  have hfd : fderiv ℝ (W (.trap ω)) y = ω ^ 2 • innerSL ℝ y := by
    have hW : W (.trap ω) = fun x : Pos => ω ^ 2 / 2 * ‖x‖ ^ 2 := by
      funext x
      show ω ^ 2 * ‖x‖ ^ 2 / 2 = ω ^ 2 / 2 * ‖x‖ ^ 2
      ring
    rw [hW, h1.fderiv]
    ext v
    simp <;> ring
  show (InnerProductSpace.toDual ℝ Pos).symm (fderiv ℝ (W (.trap ω)) y) = ω ^ 2 • y
  apply (InnerProductSpace.toDual ℝ Pos).injective
  rw [LinearIsometryEquiv.apply_symm_apply, hfd]
  ext v
  simp [InnerProductSpace.toDual_apply_apply, rk_innerSL, real_inner_smul_left]

theorem rg_gradW_le (g : Geometry) (x : Pos) : ‖gradient (W g) x‖ ≤ rg_kappa g * ‖x‖ := by
  cases g with
  | torus =>
    have hT : W Geometry.torus = fun _ => (0 : ℝ) := rfl
    rw [hT]
    simp [gradient, rg_kappa]
  | trap ω =>
    rw [rg_gradW_trap ω]
    show ‖ω ^ 2 • x‖ ≤ ω ^ 2 * ‖x‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ω)]

theorem rg_fderiv_gradW_le (g : Geometry) (x : Pos) :
    ‖fderiv ℝ (gradient (W g)) x‖ ≤ rg_kappa g := by
  cases g with
  | torus =>
    have hT : gradient (W Geometry.torus) = fun _ : Pos => (0 : Pos) := by
      have hW0 : W Geometry.torus = fun _ => (0 : ℝ) := rfl
      rw [hW0]
      funext y
      simp [gradient]
    rw [hT]
    simp [rg_kappa]
  | trap ω =>
    rw [rg_gradW_trap ω]
    have hd : fderiv ℝ (fun y : Pos => ω ^ 2 • y) x = ω ^ 2 • ContinuousLinearMap.id ℝ Pos :=
      ((ContinuousLinearMap.id ℝ Pos).hasFDerivAt.const_smul (ω ^ 2)).fderiv
    rw [hd, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ω)]
    have hid : ‖ContinuousLinearMap.id ℝ Pos‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    show ω ^ 2 * ‖ContinuousLinearMap.id ℝ Pos‖ ≤ ω ^ 2
    exact mul_le_of_le_one_right (sq_nonneg ω) hid

theorem rg_rho_gradW (g : Geometry) (F : Pos → ℝ) (K₁ : ℝ) (hF0 : ∀ x, 0 ≤ F x)
    (hX : ∀ ω : ℝ, g = .trap ω → ∀ x, ‖x‖ * F x ≤ K₁) (x : Pos) :
    F x * ‖gradient (W g) x‖ ≤ rg_kappa g * K₁ := by
  have h1 := rg_gradW_le g x
  cases g with
  | torus =>
    have hT : W Geometry.torus = fun _ => (0 : ℝ) := rfl
    have h0 : gradient (W Geometry.torus) x = 0 := by
      rw [hT]; simp [gradient]
    rw [h0]
    simp [rg_kappa]
  | trap ω =>
    have h2 := hX ω rfl x
    calc F x * ‖gradient (W (.trap ω)) x‖ ≤ F x * (rg_kappa (.trap ω) * ‖x‖) :=
          mul_le_mul_of_nonneg_left h1 (hF0 x)
      _ = rg_kappa (.trap ω) * (‖x‖ * F x) := by ring
      _ ≤ rg_kappa (.trap ω) * K₁ := mul_le_mul_of_nonneg_left h2 (rg_kappa_nonneg _)

theorem rg_ext_eq (g : Geometry) (s : Sign) (β : ℝ) (ρ : Position g → ℝ) (x : Pos) :
    extend g (fun y : Position g => canonicalRho g s β ρ y.val) x = canonicalRho g s β ρ x := by
  cases g with
  | torus =>
    have hper : ∀ y k : Pos, k ∈ lattice →
        canonicalRho Geometry.torus s β ρ (y + k) = canonicalRho Geometry.torus s β ρ y := by
      intro y k hk
      unfold canonicalRho thermalShape
      rw [ed_potential_periodic ρ y k hk]
      rfl
    have hk : wrapVec x - x ∈ lattice := by
      intro i
      exact ⟨-⌊x i⌋, by simp [wrapVec]⟩
    have h := hper x (wrapVec x - x) hk
    have e : x + (wrapVec x - x) = wrapVec x := by abel
    rw [e] at h
    exact h
  | trap ω => rfl

theorem rg_r_density (g : Geometry) (s : Sign) (β C : ℝ) (ρ : Position g → ℝ)
    (heq : Equilibrium g s β C ρ) (hcont : Continuous (fun y : Position g => canonicalRho g s β ρ y.val)) :
    probabilityDensity g C (fun y : Position g => canonicalRho g s β ρ y.val) := by
  obtain ⟨hm, hb, hi, hint⟩ := heq.density
  have hae : (fun y : Position g => canonicalRho g s β ρ y.val) =ᵐ[positionMeasure g] ρ :=
    heq.gibbs.mono fun x hx => hx.symm
  refine ⟨hcont.measurable, ?_, ?_, ?_⟩
  · filter_upwards [hae, hb] with x hx hbx
    simpa [hx] using hbx
  · exact hi.congr hae.symm
  · exact (integral_congr_ae hae).trans hint

theorem ec_regular_assembly (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β C : ℝ) (hβ : 0 < β) (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ ρ : Position g → ℝ, Equilibrium g s β C ρ →
      ContDiff ℝ 2 (canonicalRho g s β ρ) ∧ (∀ x, 0 < canonicalRho g s β ρ x) ∧ ContDiff ℝ 2 (potential g ρ) ∧
      ∀ x, ‖fderiv ℝ (E g s ρ) x‖ ≤ B := by
  obtain ⟨K₀, K₁, hK₀, hK₁, hKb⟩ := ec_canonical_bounds g hg s β C hβ hC
  obtain ⟨Bu, hBu0, hBu⟩ := eb_potential_c1 g hg C hC
  obtain ⟨K, hK0, hKc⟩ := ec_potential_c2 g hg
  have hκ := rg_kappa_nonneg g
  have hs1 : ‖s.val‖ = 1 := by cases s <;> norm_num [Sign.val]
  set κ := rg_kappa g with hκdef
  set Lr := β * (κ * K₁ + K₀ * Bu) with hLr
  have hLr0 : 0 ≤ Lr :=
    mul_nonneg hβ.le (add_nonneg (mul_nonneg hκ hK₁.le) (mul_nonneg hK₀.le hBu0.le))
  refine ⟨κ + K * (K₀ + Lr + 1) + 1, ?_, fun ρ heq => ?_⟩
  · have := mul_nonneg hK0.le (by linarith : (0 : ℝ) ≤ K₀ + Lr + 1)
    linarith
  obtain ⟨hU1, -, hUB⟩ := hBu ρ heq.density
  have hN : 0 < thermalNorm g s β ρ := (thermalNorm_facts_proof g hg s β C hβ hC ρ heq.density).2
  obtain ⟨hC1, hpos, hgrad⟩ := ec_canonical_c1 g s β C hβ hC ρ hU1 hN
  set F : Pos → ℝ := canonicalRho g s β ρ with hFdef
  set r : Position g → ℝ := fun y => canonicalRho g s β ρ y.val with hrdef
  have hcont : Continuous r := hC1.continuous.comp continuous_subtypeVal
  have hrdens : probabilityDensity g C r := rg_r_density g s β C ρ heq hcont
  have hext : extend g r = F := funext (rg_ext_eq g s β ρ)
  have hext1 : ContDiff ℝ 1 (extend g r) := by rw [hext]; exact hC1
  have hbnd : ∀ x, |extend g r x| ≤ K₀ := fun x => by
    rw [hext, abs_of_pos (hpos x)]
    exact (hKb ρ heq.density x).1
  have hX : ∀ ω : ℝ, g = .trap ω → ∀ x, ‖x‖ * F x ≤ K₁ := fun ω hω x =>
    (hKb ρ heq.density x).2 ω hω
  have hfdEq : ∀ z, fderiv ℝ F z = (InnerProductSpace.toDual ℝ Pos) (gradient F z) := fun z => by
    rw [gradient, LinearIsometryEquiv.apply_symm_apply]
  have hgradbound : ∀ z, ‖gradient F z‖ ≤ Lr := by
    intro z
    have hE : ‖E g s ρ z‖ ≤ ‖gradient (W g) z‖ + ‖gradient (potential g ρ) z‖ := by
      show ‖-gradient (W g) z + s.val • gradient (potential g ρ) z‖ ≤ _
      calc _ ≤ ‖-gradient (W g) z‖ + ‖s.val • gradient (potential g ρ) z‖ := norm_add_le _ _
        _ = ‖gradient (W g) z‖ + ‖gradient (potential g ρ) z‖ := by
          rw [norm_neg, norm_smul, hs1, one_mul]
    have hWb := rg_rho_gradW g F K₁ (fun x => (hpos x).le) hX z
    have hUb : ‖gradient (potential g ρ) z‖ ≤ Bu := by
      have := hUB z
      linarith [abs_nonneg (potential g ρ z)]
    have hFb : F z * ‖gradient (potential g ρ) z‖ ≤ K₀ * Bu :=
      calc F z * ‖gradient (potential g ρ) z‖ ≤ K₀ * ‖gradient (potential g ρ) z‖ :=
            mul_le_mul_of_nonneg_right (hKb ρ heq.density z).1 (norm_nonneg _)
        _ ≤ K₀ * Bu := mul_le_mul_of_nonneg_left hUb hK₀.le
    rw [hgrad z, norm_smul, Real.norm_of_nonneg (mul_nonneg hβ.le (hpos z).le)]
    calc β * F z * ‖E g s ρ z‖ ≤ β * F z * (‖gradient (W g) z‖ + ‖gradient (potential g ρ) z‖) :=
          mul_le_mul_of_nonneg_left hE (mul_nonneg hβ.le (hpos z).le)
      _ = β * (F z * ‖gradient (W g) z‖ + F z * ‖gradient (potential g ρ) z‖) := by ring
      _ ≤ β * (κ * K₁ + K₀ * Bu) := mul_le_mul_of_nonneg_left (add_le_add hWb hFb) hβ.le
  have hLip : ∀ x y, |extend g r x - extend g r y| ≤ Lr * ‖x - y‖ := by
    intro x y
    rw [hext, ← Real.norm_eq_abs]
    have hF1 : ∀ z, ‖fderiv ℝ F z‖ ≤ Lr := fun z => by
      rw [hfdEq z, LinearIsometryEquiv.norm_map]
      exact hgradbound z
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := F)
      (fun z _ => hC1.differentiable (by norm_num) z) (fun z _ => hF1 z) convex_univ
      (mem_univ x) (mem_univ y)
    simpa only [norm_sub_rev] using this
  obtain ⟨hU2, hb⟩ := hKc C K₀ Lr r hrdens hext1 hbnd hLip
  have hpot : potential g ρ = potential g r := (ec_canonical_rep g s β C ρ heq).2
  have hU2' : ContDiff ℝ 2 (potential g ρ) := by rw [hpot]; exact hU2
  have hb' : ∀ x, ‖iteratedFDeriv ℝ 2 (potential g ρ) x‖ ≤ K * (K₀ + Lr + 1) := by
    intro x
    rw [hpot]
    exact hb x
  have hEC1 : ContDiff ℝ 1 (E g s ρ) := by
    show ContDiff ℝ 1 (fun x => -gradient (W g) x + s.val • gradient (potential g ρ) x)
    exact ((rg_gradient_contDiff _ (rg_W_contDiff2 g)).neg).add
      ((rg_gradient_contDiff _ hU2').const_smul s.val)
  have hfd2 : fderiv ℝ F = fun z => (InnerProductSpace.toDual ℝ Pos) ((β * F z) • E g s ρ z) := by
    funext z
    rw [hfdEq z, hgrad z]
  have hT1 : ContDiff ℝ 1 (fderiv ℝ F) := by
    rw [hfd2]
    exact (InnerProductSpace.toDual ℝ Pos).toContinuousLinearEquiv.contDiff.comp
      ((contDiff_const.mul hC1).smul hEC1)
  have hF2 : ContDiff ℝ 2 F := by
    have h : ContDiff ℝ (1 + 1) F :=
      contDiff_succ_iff_fderiv.2 ⟨hC1.differentiable (by norm_num), fun h => absurd h (by norm_num), hT1⟩
    exact h
  have hEfd : ∀ x, fderiv ℝ (E g s ρ) x =
      -fderiv ℝ (gradient (W g)) x + s.val • fderiv ℝ (gradient (potential g ρ)) x := by
    intro x
    have hW' := ((rg_gradient_contDiff _ (rg_W_contDiff2 g)).differentiable (by norm_num) x).hasFDerivAt
    have hU' := ((rg_gradient_contDiff _ hU2').differentiable (by norm_num) x).hasFDerivAt
    have h := (hW'.neg).add (hU'.const_smul s.val)
    exact h.fderiv
  have hEbound : ∀ x, ‖fderiv ℝ (E g s ρ) x‖ ≤ κ + K * (K₀ + Lr + 1) := by
    intro x
    rw [hEfd x]
    have hA : ‖fderiv ℝ (gradient (W g)) x‖ ≤ κ := rg_fderiv_gradW_le g x
    have hB : ‖fderiv ℝ (gradient (potential g ρ)) x‖ ≤ K * (K₀ + Lr + 1) := by
      refine le_trans (rg_norm_fderiv_gradient _ hU2' x) ?_
      have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1) (f := potential g ρ) (x := x)
      rw [norm_iteratedFDeriv_one] at h
      rw [h]
      exact hb' x
    have hsm : ‖-fderiv ℝ (gradient (W g)) x + s.val • fderiv ℝ (gradient (potential g ρ)) x‖ ≤
        ‖fderiv ℝ (gradient (W g)) x‖ + ‖fderiv ℝ (gradient (potential g ρ)) x‖ := by
      calc _ ≤ ‖-fderiv ℝ (gradient (W g)) x‖ + ‖s.val • fderiv ℝ (gradient (potential g ρ)) x‖ :=
            norm_add_le _ _
        _ = _ := by rw [norm_neg, norm_smul, hs1, one_mul]
    linarith
  refine ⟨hF2, hpos, hU2', fun x => ?_⟩
  have := hEbound x
  linarith

/-- EC6. Regularity assembly (frozen statement). -/
theorem equilibrium_regular_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (β C : ℝ) (hβ : 0 < β) (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ ρ, Equilibrium g s β C ρ →
      ContDiff ℝ 2 (canonicalRho g s β ρ) ∧
      (∀ x, 0 < canonicalRho g s β ρ x) ∧
      ContDiff ℝ 2 (potential g ρ) ∧
      (∀ x, ‖fderiv ℝ (E g s ρ) x‖ ≤ B) ∧
      Integrable (maxwell β) volume ∧ (∫ v, maxwell β v) = 1 ∧
      IsProbabilityMeasure (phaseLaw g β ρ) ∧
      (∀ z : LiftPhase,
        fderiv ℝ (fun w : LiftPhase =>
          canonicalRho g s β ρ w.1 * maxwell β w.2) z (z.2,E g s ρ z.1) = 0) := by
  obtain ⟨B, hB, hA⟩ := ec_regular_assembly g hg s β C hβ hC
  refine ⟨B, hB, fun ρ heq => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hA ρ heq
  obtain ⟨hI, hN, hP, hS⟩ := ec_stationary g hg s β C hβ hC ρ heq (h1.of_le (by norm_num))
  exact ⟨h1, h2, h3, h4, hI, hN, hP, hS⟩

end ThermalChaos.EquilibriumProofs
