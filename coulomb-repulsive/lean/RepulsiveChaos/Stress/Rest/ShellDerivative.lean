module
public import RepulsiveChaos.Stress.Chord.CorrectionPointwise
public import RepulsiveChaos.Stress.Rest.FrozenBudget

@[expose] public section
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal
open StressChord

/-- Shell pointwise bound for the derivative itself, without dividing by the
potentially vanishing primitive c(r). -/
theorem shell_ciDeriv_pointwise (alpha : ℝ) (halpha : 0 < alpha) :
    ∃ Ca C : ℝ, 0 ≤ Ca ∧ 0 ≤ C ∧ ∀ {n d : ℕ} (p : StressParams) (hp : p.Valid) (a : StressPaths n)
      (P : CoordinateProj d) {H : ℝ} (hH : 1 ≤ H) (τ : ℝ) (c : FrameTests d) (hc : c.Valid)
      {b : Frame} (hb : b ∈ c.frames) {i j : Fin n}
      (hband : 1/4 ≤ scaledR a H τ i j ∧ scaledR a H τ i j ≤ 1),
      ell p H * |ciDeriv p a P H τ (c.test b) b i j| ≤
      alpha * pressureTerm p a P H τ b (c.test b) i j + Ca * remA p a P H τ (c.test b) b i j +
      C * (remB p a H τ b i j + remC p a H τ b i j) := by
  obtain ⟨K, hK0, hK⟩ := vw_const
  obtain ⟨Cψ, hCψ0, hCψ⟩ := psi_deriv_le
  have hε : 0 < alpha / 24 := by positivity
  refine ⟨48 * (K + 1 / (alpha / 24)), 48 * (4 * K + 4) * (Cψ + 1), by positivity, by positivity, ?_⟩
  intro n d p hp a P H hH τ c hc b hb i j hband
  have hr : 0 < scaledR a H τ i j := by linarith [hband.1]
  have hH0 : 0 < H := by linarith
  have hφ : AdmissibleTest (c.test b) := hc b hb
  have hn : ‖scaledN a H τ i j‖ = 1 := norm_relN_eq_one a (τ / H) i j hr.ne'
  have hlam : 0 ≤ p.lam := hp.2.2.2.2.2.2.2.1.le
  have hΨ0 : 0 ≤ stressPsi (scaledW a H τ i j) := (stressPsi_facts.2.1 (scaledW a H τ i j)).1
  have hind : (0:ℝ) ≤ (if ‖scaledW a H τ i j‖ ≤ 11 then (1:ℝ) else 0) := by split_ifs <;> norm_num
  have hΨi : stressPsi (scaledW a H τ i j) ≤ (if ‖scaledW a H τ i j‖ ≤ 11 then (1:ℝ) else 0) :=
    (le_abs_self _).trans (abs_psi_le_ind11 _)
  have hS0 : 0 ≤ scaledStress p a H τ i j := by
    unfold scaledStress; exact mul_nonneg hr.le (scaledForce_nonneg p hp a H τ i j)
  have hS2 := stress_le_ell_mu p hp a H τ hH0 i j hr
  have hμ0 : 0 ≤ stressMu (scaledR a H τ i j) := (stressMu_pos' _ hr).le
  have hℓ0 : 0 ≤ ell p H := by unfold ell; exact div_nonneg hlam (sq_nonneg _)
  have hl : 0 ≤ ell p H * stressMu (scaledR a H τ i j) := mul_nonneg hℓ0 hμ0
  have hμ1 : stressMu (scaledR a H τ i j) = 1 := stressMu_eq_one_of_le hband.2
  have hS1 : ell p H / 16 ≤ scaledStress p a H τ i j := by
    let r := scaledR a H τ i j
    have hσ0 : 0 < p.sigma := hp.2.2.2.2.2.1
    have hσ1 : p.sigma < 1 := hp.2.2.2.2.2.2.1
    have hrpow : r ^ (2:ℝ) ≤ r ^ (2-p.sigma) :=
      Real.rpow_le_rpow_of_exponent_ge hr hband.2 (by linarith)
    rw [Real.rpow_two] at hrpow
    have hrr : (1/16:ℝ) ≤ r^2 := by
      have hh : 1/4 ≤ r := hband.1
      nlinarith
    have he : scaledStress p a H τ i j = ell p H * r^(2-p.sigma) := by
      unfold scaledStress scaledForce ell
      rw [dimForce_eq_of_le hσ1 hr hband.2]
      have hh := rpow_one_sub_sigma_mul (σ := p.sigma) hr
      change r*(p.lam*r^(1-p.sigma)/H^2) = p.lam/H^2*r^(2-p.sigma)
      calc
        _ = p.lam / H^2 * (r * r^(1-p.sigma)) := by ring
        _ = _ := by rw [show r*r^(1-p.sigma) = r^(2-p.sigma) from hh.symm]
    rw [he]
    have h := mul_le_mul_of_nonneg_left (hrr.trans hrpow) hℓ0
    linarith
  have hc12 : |ell p H / 2| ≤ 12 * scaledStress p a H τ i j := by
    rw [abs_of_nonneg (by positivity : 0 ≤ ell p H/2)]
    linarith
  have hc24 : |ell p H/2| ≤ 24 * (ell p H * stressMu (scaledR a H τ i j)) := by
    rw [abs_of_nonneg (by positivity : 0 ≤ ell p H/2),hμ1]
    linarith
  have hΘ0 : 0 ≤ thetaW a H b i j τ := by
    unfold thetaW chiU
    exact integral_nonneg fun u => mul_nonneg (velocityWeight_facts.2.1 _).1.le (by positivity)
  have hA0 : 0 ≤ ∫ u in Icc (0:ℝ) 1, velocityWeight (Vu a H τ i j u - frameVec b) *
      quad (c.test b) (Zu a P H τ b i j u) (frameP a P H τ i j) :=
    integral_nonneg fun u => mul_nonneg (velocityWeight_facts.2.1 _).1.le
      (hessian_cauchy hφ (Zu a P H τ b i j u) (frameP a P H τ i j) (Hu a P H τ b i j u)).1
  have hB0 : 0 ≤ ∫ u in Icc (0:ℝ) 1, velocityWeight (Vu a H τ i j u - frameVec b) *
      quad (c.test b) (Zu a P H τ b i j u) (Hu a P H τ b i j u) :=
    integral_nonneg fun u => mul_nonneg (velocityWeight_facts.2.1 _).1.le
      (hessian_cauchy hφ (Zu a P H τ b i j u) (Hu a P H τ b i j u) (Hu a P H τ b i j u)).1
  have hDb : |fderiv ℝ stressPsi (scaledW a H τ i j) (scaledAccel p a H τ i - scaledAccel p a H τ j)| ≤
      Cψ * (if ‖scaledW a H τ i j‖ ≤ 11 then (1:ℝ) else 0) *
        (‖scaledAccel p a H τ i‖ + ‖scaledAccel p a H τ j‖) := by
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ stressPsi (scaledW a H τ i j)).le_opNorm _).trans ?_
    exact mul_le_mul (hCψ _) (norm_sub_le _ _) (norm_nonneg _) (mul_nonneg hCψ0 hind)
  have hE4a := arith_E4a (ell p H / 2)
    (fderiv ℝ stressPsi (scaledW a H τ i j) (scaledAccel p a H τ i - scaledAccel p a H τ j))
    (∫ u in Icc (0:ℝ) 1, ciInner a P H τ (c.test b) b i j u)
    (ell p H * stressMu (scaledR a H τ i j)) (if ‖scaledW a H τ i j‖ ≤ 11 then (1:ℝ) else 0)
    (‖scaledAccel p a H τ i‖ + ‖scaledAccel p a H τ j‖) (thetaW a H b i j τ) Cψ (4 * K + 4)
    hc24 hDb (ciInner_int_bound K hK0 hK a P H τ b (c.test b) hφ i j hn) hl hind
    (by positivity) hΘ0 hCψ0 (by linarith)
  have hSN : scaledStress p a H τ i j * ‖nDot a H τ i j‖ =
      scaledForce p a H τ i j * ‖perpW a H τ i j‖ := by
    have hnd : nDot a H τ i j = (scaledR a H τ i j)⁻¹ • perpW a H τ i j := rfl
    unfold scaledStress
    rw [hnd, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
    calc scaledR a H τ i j * scaledForce p a H τ i j * ((scaledR a H τ i j)⁻¹ * ‖perpW a H τ i j‖)
        = (scaledR a H τ i j * (scaledR a H τ i j)⁻¹) *
            (scaledForce p a H τ i j * ‖perpW a H τ i j‖) := by ring
      _ = scaledForce p a H τ i j * ‖perpW a H τ i j‖ := by rw [mul_inv_cancel₀ hr.ne', one_mul]
  have hE4b := arith_E4b (ell p H / 2) (stressPsi (scaledW a H τ i j))
    (scaledStress p a H τ i j) (ell p H * stressMu (scaledR a H τ i j))
    (if ‖scaledW a H τ i j‖ ≤ 11 then (1:ℝ) else 0)
    (‖scaledAccel p a H τ i‖ + ‖scaledAccel p a H τ j‖) (thetaW a H b i j τ) ‖nDot a H τ i j‖
    (scaledForce p a H τ i j * ‖perpW a H τ i j‖)
    (∫ u in Icc (0:ℝ) 1, velocityWeight (Vu a H τ i j u - frameVec b) *
      quad (c.test b) (Zu a P H τ b i j u) (frameP a P H τ i j))
    (∫ u in Icc (0:ℝ) 1, velocityWeight (Vu a H τ i j u - frameVec b) *
      quad (c.test b) (Zu a P H τ b i j u) (Hu a P H τ b i j u))
    (pressureTerm p a P H τ b (c.test b) i j) (remA p a P H τ (c.test b) b i j)
    (remB p a H τ b i j) (remC p a H τ b i j) K (alpha / 24)
    hc12 hc24 hΨ0 hΨi hind hS0 (by positivity) hΘ0 (norm_nonneg _) hA0 hB0 hε hK0 hl hSN rfl rfl
    (arith_RA _ _ _ _ _ hΨ0 hB0 hS2) rfl
  have hE4b' : |ell p H / 2 *
      (stressPsi (scaledW a H τ i j) * ∫ u in Icc (0 : ℝ) 1, ciInnerDeriv p a P H τ (c.test b) b i j u)| ≤
      24 * (4 * K + 4) * remB p a H τ b i j + 24 * (4 * K + 4) * remC p a H τ b i j +
        24 * (K + 1 / (alpha / 24)) * remA p a P H τ (c.test b) b i j +
        12 * (alpha / 24) * pressureTerm p a P H τ b (c.test b) i j := by
    have hCd := ciInnerDeriv_int_bound K hK0 hK p a P H τ (c.test b) hφ b i j hn (alpha / 24) hε
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCd hΨ0)
      (abs_nonneg (ell p H / 2))
    rw [abs_mul, abs_mul, abs_of_nonneg hΨ0]
    exact le_trans hmul (le_trans (le_of_eq (by ring)) hE4b)
  have hX4 : |ell p H / 2 * ciDeriv p a P H τ (c.test b) b i j| ≤
      |ell p H / 2 * (fderiv ℝ stressPsi (scaledW a H τ i j)
          (scaledAccel p a H τ i - scaledAccel p a H τ j) *
        ∫ u in Icc (0 : ℝ) 1, ciInner a P H τ (c.test b) b i j u)| +
      |ell p H / 2 *
        (stressPsi (scaledW a H τ i j) * ∫ u in Icc (0 : ℝ) 1, ciInnerDeriv p a P H τ (c.test b) b i j u)| := by
    unfold ciDeriv
    rw [mul_add]
    exact abs_add_le _ _
  have hP0 : 0 ≤ pressureTerm p a P H τ b (c.test b) i j :=
    mul_nonneg (mul_nonneg hΨ0 hS0) hA0
  have hRA0 : 0 ≤ remA p a P H τ (c.test b) b i j :=
    mul_nonneg hℓ0 (mul_nonneg (mul_nonneg hμ0 hΨ0) hB0)
  have hRB0 : 0 ≤ remB p a H τ b i j :=
    mul_nonneg (mul_nonneg (mul_nonneg hl hind) (add_nonneg (norm_nonneg _) (norm_nonneg _))) hΘ0
  have hRC0 : 0 ≤ remC p a H τ b i j :=
    mul_nonneg (mul_nonneg (mul_nonneg (scaledForce_nonneg p hp a H τ i j) (norm_nonneg _)) hind) hΘ0
  have hX := hX4.trans (add_le_add hE4a hE4b')
  change |ell p H/2 * ciDeriv p a P H τ (c.test b) b i j| ≤
    24*Cψ*(4*K+4)*remB p a H τ b i j + (24*(4*K+4)*remB p a H τ b i j +
      24*(4*K+4)*remC p a H τ b i j + 24*(K+1/(alpha/24))*remA p a P H τ (c.test b) b i j +
      12*(alpha/24)*pressureTerm p a P H τ b (c.test b) i j) at hX
  have hh : ell p H * |ciDeriv p a P H τ (c.test b) b i j| =
      2 * |(ell p H/2) * ciDeriv p a P H τ (c.test b) b i j| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ell p H/2)]
    ring
  rw [hh]
  have hcoeff : 48 * (4*K+4) * remC p a H τ b i j ≤
      48*(4*K+4)*(Cψ+1)*remC p a H τ b i j := by
    apply mul_le_mul_of_nonneg_right _ hRC0
    nlinarith [mul_nonneg (show 0 ≤ 4*K+4 by linarith) hCψ0]
  linarith only [hX,hcoeff]


/-- B7. The shell derivative budget, with exact frozen coefficients. -/
theorem shell_derivative_budget (alpha : ℝ) (halpha : 0 < alpha) (sigma B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n), p.sigma = sigma → p.extBound = B →
      StressData p a → ∀ (P : CoordinateProj d) H s, (d = 1 ∨ d = 2) → speedScale p H → s ∈ Icc 0 p.T →
      ∀ c : FrameTests d, c.Valid →
      ell p H * ∫ τ in Icc 0 (H * s), ∑ i, ∑ j ∈ Finset.Ioi i,
          (if 1 / 4 ≤ scaledR a H τ i j ∧ scaledR a H τ i j ≤ 1 then
            ∑ b ∈ c.frames, |ciDeriv p a P H τ (c.test b) b i j| else 0) ≤
        C * (p.lam * (p.k : ℝ) ^ 2 + budgetW p a s + budgetT p a s + p.lam * budgetB p a s +
          chordBudgetU p a P H s c) + alpha * (actionFamily p a P H s c).toReal := by
  obtain ⟨Ca,C,hCa,hC,hpt⟩ := shell_ciDeriv_pointwise alpha halpha
  obtain ⟨CB,hCB,hRB⟩ := remB_budget
  obtain ⟨CC,hCC,hRC⟩ := remCD_budget
  refine ⟨Ca+C*(CB*(1+B)+CC)+1,by positivity,?_⟩
  intro n d p a hσ hB' ha P H s hd hH hs c hc
  have hH1 : 1 ≤ H := by obtain ⟨_,_,hh,_⟩ := hH; exact hh
  have hℓ : 0 ≤ ell p H := by unfold ell; exact div_nonneg ha.valid.2.2.2.2.2.2.2.1.le (sq_nonneg _)
  have hlam : 0 ≤ p.lam := ha.valid.2.2.2.2.2.2.2.1.le
  let L := fun τ => ∑ i, ∑ j ∈ Finset.Ioi i,
    if 1/4 ≤ scaledR a H τ i j ∧ scaledR a H τ i j ≤ 1 then
      ∑ b ∈ c.frames, |ciDeriv p a P H τ (c.test b) b i j| else 0
  let A := fun τ => ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i, remA p a P H τ (c.test b) b i j
  let RB := fun τ => ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i, remB p a H τ b i j
  let RC := fun τ => ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i, (remC p a H τ b i j+remD p a H τ b i j)
  let D := fun τ => ∑ b ∈ c.frames, actionDensity p a P H τ b (c.test b)
  obtain ⟨hdens,_⟩ := action_facts p a ha P H s hH hs c hc
  have hDI : IntegrableOn D (Icc 0 (H*s)) := integrable_finsetSum _ (fun b hb => (hdens b hb).1)
  have hAI : IntegrableOn A (Icc 0 (H*s)) :=
    integrable_finsetSum _ (fun b hb => integrable_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => remA_integrable p a ha hH hs P b i j (hc b hb))))
  obtain ⟨hBI,hBbound⟩ := hRB p a ha hH hs c
  obtain ⟨hRI,hRbound⟩ := hRC p a ha hH hs c
  have hBI' : IntegrableOn RB (Icc 0 (H*s)) := hBI
  have hRI' : IntegrableOn RC (Icc 0 (H*s)) := hRI
  have hLI (τ : ℝ) : 0 ≤ L τ := by
    unfold L
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => by split_ifs <;> positivity))
  have hpoint (τ : ℝ) (hτ : τ ∈ Icc 0 (H*s)) : ell p H * L τ ≤
      alpha*D τ + Ca*A τ + C*(RB τ+RC τ) := by
    have hr (i j : Fin n) (hij : i ≠ j) : 0 < scaledR a H τ i j :=
      (pair_radius_regularity p a ha hH hs hij).1 τ hτ
    have hRA (b : Frame) (hb : b ∈ c.frames) (i j : Fin n) : 0 ≤ remA p a P H τ (c.test b) b i j :=
      mul_nonneg hℓ (mul_nonneg (mul_nonneg (stressMu_pos_le_one _).1.le ((stressPsi_facts.2.1 _).1))
        (integral_nonneg (fun u => mul_nonneg (velocityWeight_nonneg _) (quad_nonneg_of_convex (hc b hb).1.1 (hc b hb).2.1 _ _))))
    have hP (b : Frame) (hb : b ∈ c.frames) (i j : Fin n) : 0 ≤ pressureTerm p a P H τ b (c.test b) i j :=
      pressure_nonneg hlam a P H τ b (hc b hb).1.1 (hc b hb).2.1 i j
    have hbound (b : Frame) (hb : b ∈ c.frames) (i j : Fin n) (hij : i ≠ j) :
        ell p H*(if 1/4 ≤ scaledR a H τ i j ∧ scaledR a H τ i j ≤ 1 then
          |ciDeriv p a P H τ (c.test b) b i j| else 0) ≤
        alpha*pressureTerm p a P H τ b (c.test b) i j + Ca*remA p a P H τ (c.test b) b i j +
          C*(remB p a H τ b i j+ (remC p a H τ b i j+remD p a H τ b i j)) := by
      have hB0 := remB_nonneg_F7 p ha.valid a H τ b i j (hr i j hij)
      have hC0 := remC_nonneg_F7 p ha.valid a H τ b i j
      have hD0 := remD_nonneg_F7 p ha.valid a H τ b i j
      by_cases hband : 1/4 ≤ scaledR a H τ i j ∧ scaledR a H τ i j ≤ 1
      · rw [if_pos hband]
        exact (hpt p ha.valid a P hH1 τ c hc hb hband).trans (by
          nlinarith [mul_nonneg hC hD0])
      · rw [if_neg hband,mul_zero]
        exact add_nonneg (add_nonneg (mul_nonneg halpha.le (hP b hb i j)) (mul_nonneg hCa (hRA b hb i j)))
          (mul_nonneg hC (add_nonneg hB0 (add_nonneg hC0 hD0)))
    have he : ell p H * L τ = ∑ b ∈ c.frames,∑ i,∑ j ∈ Finset.Ioi i,
        ell p H*(if 1/4 ≤ scaledR a H τ i j ∧ scaledR a H τ i j ≤ 1 then
          |ciDeriv p a P H τ (c.test b) b i j| else 0) := by
      unfold L
      rw [sum_frame_pair_swap]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      split_ifs <;> simp [Finset.mul_sum]
    rw [he]
    calc
      _ ≤ ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
        (alpha*pressureTerm p a P H τ b (c.test b) i j + Ca*remA p a P H τ (c.test b) b i j +
          C*(remB p a H τ b i j+(remC p a H τ b i j+remD p a H τ b i j))) := by
        exact Finset.sum_le_sum (fun b hb => Finset.sum_le_sum (fun i _ =>
          Finset.sum_le_sum (fun j hj => hbound b hb i j (ne_of_lt (Finset.mem_Ioi.mp hj)))))
      _ = alpha*(∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,pressureTerm p a P H τ b (c.test b) i j) +
          Ca*A τ + C*(RB τ+RC τ) := by
        unfold A RB RC
        simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
      _ ≤ _ := by
        have hh : (∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,pressureTerm p a P H τ b (c.test b) i j) ≤ D τ := by
          unfold D actionDensity
          apply Finset.sum_le_sum
          intro b hb
          exact le_add_of_nonneg_left (Finset.sum_nonneg (fun i _ => kinetic_nonneg p a P H τ b (hc b hb).1.1 (hc b hb).2.1 i))
        linarith [mul_le_mul_of_nonneg_left hh halpha.le]
  have hInt : IntegrableOn (fun τ => alpha*D τ+Ca*A τ+C*(RB τ+RC τ)) (Icc 0 (H*s)) :=
    ((hDI.const_mul alpha).add (hAI.const_mul Ca)).add ((hBI'.add hRI').const_mul C)
  have hIneq : ell p H * (∫ τ in Icc 0 (H*s),L τ) ≤
      ∫ τ in Icc 0 (H*s), alpha*D τ+Ca*A τ+C*(RB τ+RC τ) := by
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg
    · filter_upwards [] with τ; exact mul_nonneg hℓ (hLI τ)
    · exact hInt
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      exact hpoint τ hτ
  have heqD : (∫ τ in Icc 0 (H*s),D τ) = (actionFamily p a P H s c).toReal := by
    unfold D
    rw [integral_finsetSum _ (fun b hb => (hdens b hb).1)]
    exact (action_eq_and_pressure_le p a ha P hH hs c hc).1.symm
  have heqA : (∫ τ in Icc 0 (H*s),A τ) = chordBudgetU p a P H s c := by
    unfold A remA chordBudgetU
    simp_rw [← Finset.mul_sum]
    rw [integral_const_mul]
    rfl
  let Q := fun t => alpha*D t+Ca*A t
  let R := fun t => C*(RB t+RC t)
  have hQI : IntegrableOn Q (Icc 0 (H*s)) := (hDI.const_mul alpha).add (hAI.const_mul Ca)
  have hRsumI : IntegrableOn R (Icc 0 (H*s)) := (hBI'.add hRI').const_mul C
  have heqI : (∫ τ in Icc 0 (H*s),Q τ+R τ) =
      (∫ τ in Icc 0 (H*s),Q τ)+(∫ τ in Icc 0 (H*s),R τ) := integral_add hQI hRsumI
  change ell p H * (∫ τ in Icc 0 (H*s),L τ) ≤ ∫ τ in Icc 0 (H*s),Q τ+R τ at hIneq
  rw [heqI] at hIneq
  have heqQ : (∫ τ in Icc 0 (H*s),Q τ) =
      alpha*(actionFamily p a P H s c).toReal+Ca*chordBudgetU p a P H s c := by
    unfold Q
    have hh : (∫ τ in Icc 0 (H*s),alpha*D τ+Ca*A τ) =
      (∫ τ in Icc 0 (H*s),alpha*D τ)+(∫ τ in Icc 0 (H*s),Ca*A τ) :=
      integral_add (hDI.const_mul alpha) (hAI.const_mul Ca)
    rw [hh,integral_const_mul,integral_const_mul,heqD,heqA]
  have heqR : (∫ τ in Icc 0 (H*s),R τ) =
      C*((∫ τ in Icc 0 (H*s),RB τ)+(∫ τ in Icc 0 (H*s),RC τ)) := by
    unfold R
    rw [integral_const_mul]
    congr 1
    exact integral_add hBI' hRI'
  rw [heqQ,heqR] at hIneq
  have hb' : budgetE a s ≤ B*p.k := by simpa [hB'] using budgetE_le p a ha hs
  have hnn := (budgets_continuous_nonneg p a ha).2.2.2.1 s hs
  have hU : 0 ≤ chordBudgetU p a P H s c := by
    unfold chordBudgetU
    apply mul_nonneg hℓ
    apply integral_nonneg
    intro τ
    exact Finset.sum_nonneg (fun b hb => Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (mul_nonneg (stressMu_pos_le_one _).1.le (stressPsi_facts.2.1 _).1)
        (integral_nonneg (fun u => mul_nonneg (velocityWeight_nonneg _) (quad_nonneg_of_convex (hc b hb).1.1 (hc b hb).2.1 _ _))))))
  let S := p.lam*(p.k:ℝ)^2+budgetW p a s+budgetT p a s+p.lam*budgetB p a s+chordBudgetU p a P H s c
  have hS : 0 ≤ S := by
    unfold S
    nlinarith [hnn.2.2.1, mul_nonneg hlam hnn.2.2.1, mul_nonneg hlam (sq_nonneg (p.k:ℝ))]
  have hWTS : budgetT p a s+budgetW p a s ≤ S := by
    unfold S; nlinarith [mul_nonneg hlam hnn.2.2.1,mul_nonneg hlam (sq_nonneg (p.k:ℝ))]
  have hBS : p.lam*(budgetB p a s+p.k*budgetE a s) ≤ (1+B)*S := by
    have hk : 0 ≤ (p.k:ℝ) := by positivity
    have hE := mul_le_mul_of_nonneg_left hb' (mul_nonneg hlam hk)
    have hB0 := mul_nonneg hlam hnn.2.2.1
    have hK0 := mul_nonneg hlam (sq_nonneg (p.k:ℝ))
    have hBS' : p.lam*budgetB p a s ≤ S := by unfold S; linarith
    have hKS : p.lam*(p.k:ℝ)^2 ≤ S := by unfold S; linarith
    nlinarith [mul_le_mul_of_nonneg_left hKS hB]
  have hUS : chordBudgetU p a P H s c ≤ S := by unfold S; linarith [mul_nonneg hlam hnn.2.2.1,mul_nonneg hlam (sq_nonneg (p.k:ℝ))]
  have h1 := mul_le_mul_of_nonneg_left hUS hCa
  have hBbound' : (∫ τ in Icc 0 (H*s),RB τ) ≤ CB*(p.lam*(budgetB p a s+p.k*budgetE a s)) := by
    nlinarith only [hBbound]
  have h2 := mul_le_mul_of_nonneg_left (hBbound'.trans (mul_le_mul_of_nonneg_left hBS hCB)) hC
  have h3 := mul_le_mul_of_nonneg_left ((show (∫ τ in Icc 0 (H*s),RC τ) ≤ _ from hRbound).trans
    (mul_le_mul_of_nonneg_left hWTS hCC)) hC
  change ell p H*(∫ τ in Icc 0 (H*s), L τ) ≤ _*S+_
  nlinarith only [hIneq,h1,h2,h3,hS]

end RepulsiveChaos.StressRest
